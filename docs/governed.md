# 按预算选择查询与推导计划

同一份只读 Pack 可以服务不同额度的请求。先准备一个不可变请求，比较区间查找和哈希计划的工作量与字节数。执行时从共享池申请预算，按每次实际访问扣费。只有解集消费完成或规则达到不动点，才会交付结果。计划成本是预测，运行中仍有可能拒绝。

## 从 CLI 复验

准备名为 `links.rq` 的查询和已有的 Pack。这里的示例使用[容量语料](../examples/v4_capacity.rs)的谓词。

```sparql
PREFIX : <urn:scale:>
SELECT (COUNT(*) AS ?n) WHERE { ?s :next ?mid . ?mid :next ?end }
```

```bash
bin=target/release/ontokiln
"$bin" query --pack data.pack --query links.rq --estimate
"$bin" query --pack data.pack --query links.rq --max-work 200000000 --max-memory-bytes 21600000 --analyze
"$bin" query --pack data.pack --query links.rq --max-work 200000000 --max-memory-bytes 0
"$bin" query --pack data.pack --infer rules.json --view asserted --estimate
"$bin" query --pack data.pack --infer rules.json --view asserted --max-work 200000000 --max-memory-bytes 67108864
```

`--estimate` 只准备和规划，未传额度时显示工作上限 `u64::MAX` 和 64 MiB 的试算。实际执行必须同时提供两项额度。标准输出只交付成功的答案，标准错误记录用量。加 `--analyze` 可同时查看候选成本。预算拒绝退出码为 2，标准输出为空。旧查询参数仍走原路径。混用旧控制参数、派生链或场景会在求值前报错。

- 查询支持非空基本图模式、合取、单层 GRAPH、SELECT 变量投影、ASK、LIMIT/OFFSET、末尾的 OPTIONAL 组、SELECT DISTINCT 和无分组且不切片的 COUNT(*)、COUNT(DISTINCT ?v)。谓词可以是变量。最多 16 个原子、64 个投影列，变量名沿用 Rule IR 的 ASCII 字母、数字和下划线。拒绝路径、嵌套的右侧 OPTIONAL、FILTER、排序、空白节点模式、嵌套投影等未支持的代数。外部 I/O 仍被禁止。无排序查询遵守多重集语义，改变计划可能改变顺序和切片取到的合法解。
- `--infer` 接受与 build 相同格式的显式正向规则数组或 Rule IR 文档。使用所选视图中的物理四元组，默认 closure。需要从显式事实重新推导时使用 asserted。复用规则规范化、槽位分配、编译、绑定、回滚和类型过滤。每轮固定上一轮新增的事实，后续递归至少使用一个前沿原子。输出为相对输入视图新增的去重四元组数组，顺序为图、主语、谓词、宾语，物理默认图写作 null。新常量使用请求内编号。执行不会改写 Pack 或替代 build 的持久化流程。
- 规则三元组只看物理默认图，SPARQL 默认图在所选视图上按 SPO 去重。GRAPH 保留具名图身份。可用 Closure、Asserted 和 Inferred 三种视图。

## 嵌入与并发

```rust
use ontokiln::engine::{OntologyEngine, governed::{self, Governor, Limits}};
use ontokiln_pack::v4::View;

fn run(engine: &OntologyEngine, pool: &Governor, text: &str) -> anyhow::Result<()> {
    let read = governed::query(engine, text, View::Closure)?;
    let limits = Limits { work: 200_000_000, bytes: 21_600_000 };
    eprintln!("{:?}", read.estimate());
    eprintln!("{:?}", read.envelope(limits));
    let answer = read.execute(pool, limits)?;
    eprintln!("{:?} {:?}", answer.choice(), answer.usage());
    governed::write_answer(&answer, std::io::stdout())
}
```

用 `Governor::new(total_bytes)` 创建跨请求共享的池。规则入口为 `governed::rules(engine, view, &rules)`。准备结果借用原快照，允许复用。查询以紧凑 ID 行保留答案。规则答案可经 `facts()` 读取，再由同一准备对象的 `term()` 解析。答复对象持有额度，释放对象后才归还。计数和布尔值无需保留解行。

## 估价、准入和上界

| 观测 | 含义 |
|---|---|
| `physical_width` | Pack v4 仅按常量定位的物理区间宽度。通过两个端点取得，包含稍后可能被视图或图过滤的行 |
| `steps` | 每个规则体的实际访问顺序、原子序号、索引、预期输入与匹配数、工作量及哈希键 |
| `work`、`estimated_rows`、`estimated_bytes` | 查询或整批规则首轮的估价。包含哈希初始化、访问和预期输出。图过滤、去重、分布偏斜、冲突和后续递归会产生误差 |
| `envelope` | 当前额度下选中计划的预留字节、含空轮的最大轮数、遍历到结束或拒绝前的保守工作上界。上界算术溢出时 work_upper 为 null，实际额度检查仍生效 |
| `usage` | 实际工作单位、预留与已使用峰值字节、区间次数、物理行、哈希候选、增量候选和轮数 |

[K15–K19](cost-model.md)约束以下决策。

1. 已知键走最长可用前缀 SPO、POS 或 OSP。根据 K1 的两次定位代价加候选量与扫描代价比较。逐步从剩余原子中选预计工作较少者，再按预计匹配量、区间宽度和原序号打破平局。新绑定键采用按词典规模均摊的扇出估计。切片可以减少预计访问量。
2. 第一个候选计划按绑定查找。第二个允许为有共享键且反复读取的内侧建紧凑哈希表，仅在预计更省工作时采用。每个物理候选预留 24 字节，含一个桶头、一个链接和四个 ID。表内仅存基础快照的候选，增量事实另行读取。碰撞必须重新统一整行。哈希表按语句共享，结果保留重数。
3. 第三个候选允许单列去重改用有序 SPO 全扫描，以更多读取换取更少暂存。过滤工作或字节估计超过额度的候选，按预计工作量取最小值，平局按绑定查找、哈希、有序扫描的顺序选择。实际准入使用原子比较交换，池余额变化时重选或返回 busy。贪心枚举未穷尽所有排列，估价可能过高而拒绝本可完成的工作。
4. 预留一块固定容量的 u32 数组。查询用常量区间宽度乘积与切片约束最大结果行数。预留量为该上界和工作区之和与可用字节的较小者，向下对齐到 4 字节。规则使用可用额度保存去重桶和前沿，每个新增四元组含链接占 20 字节。单次数组最多有 2³²−1 个槽。空轮前每轮至少追加一行，故剩余 B 字节最多允许 ⌊B/20⌋+1 轮。估价偏小时，数组仍不会扩容。
5. 每次定位预扣两倍 K1 探测界。每个物理候选、哈希查桶或碰撞、增量候选、终端绑定、OPTIONAL 组探测、类型检查、去重查找和碰撞链访问各计一个单位，初始化按槽计。授权后才执行相应工作。失败销毁工作区并返回已消耗的数值，超限那次尝试不扣费。工作单位不能换算为固定 CPU 时间。

严格字节额度覆盖执行期的可变堆工作区和紧凑结果，含暂存哈希表、增量事实和去重索引。共享 Pack、请求文本、解析和编译、只读计划、定长栈帧、分配器开销以及调用方的 JSON 序列化在额度之外。进程 RSS、墙钟、经典 API 和全量构建仍需独立控制。

## 可选连接、去重和内存不足时的替代计划

```sparql
PREFIX : <urn:scale:>
SELECT (COUNT(DISTINCT ?end) AS ?n)
WHERE { ?s :next ?mid OPTIONAL { ?mid :next ?end } }
```

第一组必须匹配。可以在其后连续写多个无条件 OPTIONAL，每组内部允许合取和 GRAPH。优化器仅在各组内重排。前一组未命中时，下一组看到的新增变量未绑定，不能用它们预先建立必有值的哈希键。仅在右侧全部完成且没有一条完整解时补回左行。右侧出错、耗尽预算或被 LIMIT 提前停止时不会触发补行。分组内部嵌套 OPTIONAL、组后再接必选条件，以及带过滤表达式的左连接暂不支持。

`usage.solutions` 记录去重和切片前的完整解数。去重按投影后的 RDF 词项编号比较，未绑定的列也参与整行相等判断。COUNT(DISTINCT ?v) 忽略未绑定值。OFFSET 只跳过不同的键，已跳过的键不能再次输出。查询计划中的 `reduction` 显示所选去重方法。

| 方法 | 条件 | 去重空间，另计输出行 |
|---|---|---|
| `runs` | 单列键为首个必选输入的首个可变索引列 | 栈上保留上一键。后续嵌套探测不会打散同一键 |
| `bitmap` | 单列键未成组，位图加输出的预计空间不超过链表 | 词典有 T 项时，使用 4 × ⌈(T+1)/32⌉ 字节，含一个未绑定位置 |
| `table` | 多列，或预计保留的键很少 | 桶头每个 4 字节，每键一个链接加全部投影 ID。键行同时作为答案，保留跳过的键 |
| `none` | 不需要去重或 LIMIT 0 | 无 |

将示例换成 `SELECT (COUNT(DISTINCT ?s) AS ?n) WHERE { ?s :next ?mid }`，并保留 PREFIX。按谓词定位的 POS 区间先按宾语排序，主语去重需要额外空间。有序扫描候选改按 SPO 读取整个快照，过滤谓词后只须比较相邻主语。用 `--estimate --max-memory-bytes 0` 可查看全扫描是否满足工作量额度。若连扫描工作量也不可行，请求会被拒绝。不同计划不保证无排序切片选到同一批解。

## 验证边界

[Lean 规格](../src/engine/Cost.lean)与[语法提取](../scripts/ast-edges/src/decisions/governed.rs)核对计价算术、收费序列和可行计划选择。依赖有效的区间上界、不可变输入、有效的原子操作、每笔额度只归还一次，以及实际调用完整上报。解析器、完整递归执行器、贪心枚举、堆分配器及并发实现未获端到端证明。[原生回归](../tests/v4_governed.rs)另核对偏斜输入、精确预算、同池并发、失败后恢复、三视图和规则闭包。[容量实测](../examples/v4_capacity.rs)与[独立核算](../examples/CheckCost.lean)约束真实计划的行数和费用。

### 独立核对实际分配

运行 `cargo test --locked --test v4_governed_memory`。[单进程回归](../tests/v4_governed_memory.rs)复用仓库的 [System 分配器计数](../examples/support/allocations.rs)，在准备完成后单独测量 `execute`。32 条左行和 32 条右行命中同一键。每组重复 16 次，对照最大单次分配、活跃分配峰值、答复持有量与释放后的余额。

| 请求 | 预期结果 | 新增分配峰值（字节） |
|---|---|---:|
| 索引 COUNT | 1,024 | 0 |
| 哈希 COUNT | 1,024 | 768 |
| SELECT，127 字节 | 准入拒绝 | 0 |
| SELECT，128 字节 | 运行中空间耗尽 | 128 |
| SELECT，4,864 字节，500 个工作单位 | 运行中工作量耗尽 | 4,864 |
| SELECT，4,864 字节，充足工作量 | 1,024 行 | 4,864 |
| 单步规则 | 32 条新增事实 | 768 |
| 单列去重计数，12 字节 | 位图，32 个主语 | 12 |
| 同一请求，11 字节 | 有序全扫描，32 个主语 | 0 |
| 同一请求，0 字节、127 个工作单位 | 扫描需 128 个单位，准入拒绝 | 0 |
| OPTIONAL 后对右列去重计数 | 哈希连接与位图，32 个值 | 780 |
| OPTIONAL 后双列去重 | 哈希连接与去重表，32 行 | 1,280 |

成功时保留的字节数等于预留量，失败或释放答复后回到基线。计数器观测 Rust 向分配器请求的大小，不含底层分配器的对齐、页和缓存开销。
