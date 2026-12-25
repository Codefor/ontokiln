# v0.3.0 成本模型

一次绑定查询只返回十行，仍可能检查十万条候选。K1 计算访问过的数据，K2 描述这些数据的存储布局，K3 约束受控请求中同时留存的条目。K4 约束文件交付的暂存空间，K5 约束构建中的复制与压实，K6 计算加载时的摘要工作量。K7 计算规则物化的候选访问和轮数上界。K8 计算规则索引中的行号写入量和有效载荷。K9 计算 Pack 二级索引的分桶开销并验证行号排列。K10 计算源文档解析期间的本地词典访问次数。K11 至 K13 将受控排序、请求计量和共享快照的成本联系起来。K14 计算取得指定输出前缀所需的哈希桶候选数。K15 至 K17 将区间估价、执行工作区和计划选择接到[预算执行入口](governed.md)。K18 和 K19 约束可选连接、去重空间和第三种有序扫描计划。K20 与 K21 约束 FILTER 判定、指令计量和索引分层采样。K22 与 K23 约束批量访问、部分哈希表的增减和候选选择。K24 约束回退的剩余预算、计费与峰值。K25 约束重复投影的存储上界及逐行还原。K26 约束工作量估价偏高时的受限准入。K27 约束最终序列化答案的字节额度和检查窗口。K28 约束受控 Pack 保存的准备窗口、输出字节和原子安装。前二十八项合同共享[独立规格](../src/engine/Cost.lean)与[边界样例](../src/engine/CostCases.lean)。K29 至 K32 的规格与源编译实现同目录，K33 与 Pack 校验实现同目录，K34 至 K36 的规格与 Pack 索引实现同目录。Engine 公开方法和 Pack v4 字节格式保持兼容。

| 合同 | 生产入口 | 已证明的量 | 另行验证 |
|---|---|---|---|
| [K1](../crates/pack/src/v4/matching_kernel/SearchCostProof.lean) | [partition、range、Matches::next](../crates/pack/src/v4/matching_kernel.rs) | 定位探测次数、任意访问前缀和重复绑定的访问上界 | 查询计划、缓存命中、解码与耗时 |
| [K2](../crates/pack/src/v4/SpaceCostProof.lean) | [正文长度](../crates/pack/src/v4/wire_layout.rs)、[Rows](../vendor/spareval/src/rows.rs)、[受控排序](../vendor/spareval/src/control.rs) | 正文字节数、按页计的行与两个索引数组的逻辑空间 | 词项堆、目录、容器预留、分配器和 RSS |
| [K3](../crates/reasoner/src/v4/MeterCostProof.lean) | [Execution](../crates/reasoner/src/v4/controlled.rs) 与 [Buffer](../vendor/spareval/src/control.rs) | 有限预算、存活量、峰值、停止后的释放和清理 | 实际事件是否完整、线程调度、回收与停止延迟 |
| [K4](../crates/pack/src/v4/StreamCostProof.lean) | [文件交付](../crates/pack/src/v4/stream.rs) | 分块的进度、字节顺序、暂存空间及二次准入 | 分配器、系统调用、RDF 校验与 RSS |
| [K5](../crates/compiler/src/v4/BuildCostProof.lean) | [种子选择](../crates/compiler/src/v4_materialize.rs)、[排序输入](../crates/compiler/src/v4.rs)、[压实和索引](../crates/pack/src/v4.rs) | 复制的四元组上界、消费顺序、请求保留的排序槽位、列有效载荷 | 饱和求值、排序内部工作区和实际分配量 |
| [K6](../crates/pack/src/v4/ReadCostProof.lean) | [流式加载](../crates/pack/src/v4/stream.rs) | 共同摘要范围、二次校验准入和摘要工作量 | 哈希库和文件系统 |
| [K7](../crates/compiler/src/v4_materialize/WorkCostProof.lean) | [连接](../crates/compiler/src/v4_materialize/join.rs)、[增量](../crates/compiler/src/v4_materialize/frontier.rs)和[不动点](../crates/compiler/src/v4_materialize/saturation.rs) | 空桶剪枝、给定宽度的候选及连接上界、新增事实数、轮数 | 实际桶宽和访问轨迹、哈希表代价、排序、时间和 RSS |
| [K8](../crates/compiler/src/v4_materialize/IndexProof.lean) | [索引计划](../crates/compiler/src/v4_materialize/index_plan.rs)和[关系表](../crates/compiler/src/v4_materialize/relation.rs) | 已绑定列、所需索引并集、未建索引的安全回退、给定行数下的行号成本 | 实际追加轨迹、哈希表开销、预留空间和 RSS |
| [K9](../crates/pack/src/v4/IndexCostProof.lean) | [二级索引](../crates/pack/src/v4/index_build.rs) | 分桶条件、计数和前缀和、写入位置、完整排列、图名顺序、逻辑空间与循环步数 | 语法投影、比较排序、内存访问、分配器与 RSS |
| [K10](../crates/compiler/src/v4/RecentCostProof.lean) | [本地词典](../crates/compiler/src/v4/recent.rs) | 主语和谓词编号复用、交错访问等价性、查表次数与槽位载荷 | RDF 解析、IRI 字节比较、哈希表内部开销、RSS |
| [K11](../crates/reasoner/src/v4/SortCostProof.lean) | [受控排序](../vendor/spareval/src/control.rs) | 相邻预扫、单次归并、每轮及任意停止前缀的比较上界 | 键计算、排序正确性、实际比较耗时 |
| [K12](../crates/reasoner/src/v4/StageCostProof.lean) | [执行与阶段报告](../crates/reasoner/src/v4/controlled.rs) | 额度边界、饱和、六类计数差值与跨阶段总量 | 事件来源、阶段是否重叠、计时 |
| [K13](../crates/reasoner/src/v4/RequestCostProof.lean) | [请求交付](../crates/reasoner/src/v4/controlled.rs)、K1–K3、K5、K11–K12 | 归还异常、工作量、多个排序缓冲与共享快照的组合界 | 算子选择、实际行宽、完整内存和自动准入 |
| [K14](../crates/reasoner/src/v4/HashJoinCostProof.lean) | [哈希连接](../vendor/spareval/src/eval.rs) | 游标、前缀等价、最少访问次数、无条件左连接回退 | 分桶和兼容性判断、表达式、算子选择 |
| [K15](../crates/compiler/src/v4_materialize/governed/ForecastProof.lean) | [预算执行器](../crates/compiler/src/v4_materialize/governed.rs) | 双端探测、重复访问、哈希字节和剩余容量对应的闭包轮数。规则头按词项域和已追加最大值跳过查找，保持成员关系 | 词项域依赖 Pack 验收。比较使用 Rust 四元组字典序，证明以该序的自然数排名为输入，等键进入同一个桶。扇出分布、估计误差和实际调度独立核验 |
| [K16](../crates/compiler/src/v4_materialize/governed/GovernorProof.lean) | [共享额度](../crates/compiler/src/v4_materialize/governed/budget.rs) | 任意请求收费序列、等额通过、超限拒绝、共享余额和归还 | 原子操作、分配器、全部事件埋点 |
| [K17](../crates/compiler/src/v4_materialize/governed/StrategyProof.lean) | [计划选择](../crates/compiler/src/v4_materialize/governed/plan.rs) | 扫描与定位的较低代价、两个候选中可行且预计工作较少者 | 贪心枚举、统计误差、全局最优性 |
| [K18](../crates/compiler/src/v4_materialize/governed/OptionalProof.lean) | [可选连接](../crates/compiler/src/v4_materialize/governed.rs) | 完整匹配、无匹配回退、重数和给定右侧宽度时的解数量上界 | 实际连接遍历、终端事件的完整性 |
| [K19](../crates/compiler/src/v4_materialize/governed/DistinctProof.lean) | [去重](../crates/compiler/src/v4_materialize/governed/reduction.rs)及计划组合 | 有序首键的相邻比较、未绑定处理、位图寻址与最少槽数、表行宽和三选一的最低可行报价 | 有序性来源、实际位操作、哈希碰撞和计划枚举 |
| [K20](../crates/compiler/src/v4_materialize/governed/PredicateProof.lean) | [过滤](../crates/compiler/src/v4_materialize/governed/predicate.rs) | 三值布尔逻辑、仅真值通过、可选分支回退、过滤操作数 | 原子语义、编译和固定栈接线、索引绑定 |
| [K21](../crates/compiler/src/v4_materialize/governed/SampleProof.lean) | [采样](../crates/compiler/src/v4_materialize/governed/sample.rs) | 区间内互异中点、均值与批量行数分别取整、估计边界、同宽时精确 | 输入区间、取样及命中分布，不能保证任意数据上的准确度 |
| [K22](../crates/compiler/src/v4_materialize/governed/BatchProof.lean) | [批量估价](../crates/compiler/src/v4_materialize/governed/plan.rs) | 区间列表的逐项求和、空探测、与原计价的差额、字宽和准入边界 | 输入区间估计、切片及可见性 |
| [K23](../crates/compiler/src/v4_materialize/governed/HybridProof.lean) | [混合计划](../crates/compiler/src/v4_materialize/governed/hybrid.rs)和[选择](../crates/compiler/src/v4_materialize/governed/plan.rs) | 同一顺序下替换单步的费用增量和字节减少量、任意有限候选在工作量和字节限制下的最小报价 | 费用增量按自然数计，溢出时 Rust 饱和。未证明生成、剪枝、地址布局、所有排列上的最优性或真实耗时 |
| [K24](../crates/compiler/src/v4_materialize/governed/RetryProof.lean) | [工作区](../crates/compiler/src/v4_materialize/governed/budget.rs)和[执行器](../crates/compiler/src/v4_materialize/governed.rs) | 给定首段已合法扣费，回退的报价必须在余额内。两段成功的充要条件是费用和不超过限额，复用空间的峰值为两次的最大值 | 条件只针对计量事件。候选正确性、重新求值、实际分配和交付见[按预算执行](governed.md) |
| [K25](../crates/compiler/src/v4_materialize/governed/BlockProof.lean) | [重复投影](../crates/compiler/src/v4_materialize/governed/blocks.rs)和[执行器](../crates/compiler/src/v4_materialize/governed.rs) | 只在稳定且更省空间时采用。给定每次首匹配的投影与保留行数，证明字节界、64 位重数的拆分与恢复、空段省略和展开顺序 | 首匹配的物理上界、绑定与回滚、过滤及切片接线、真实分配和序列化 |
| [K26](../crates/compiler/src/v4_materialize/governed/AdmissionProof.lean) | [计划准入](../crates/compiler/src/v4_materialize/governed/plan.rs) | 报价筛选无候选时，允许工作区上界装得下的重复投影绑定计划使用正工作额度。计量轨迹超过原工作额度时停止 | 工作区上界来自 K25。共享池预留、实际执行及完整答案由接线检查与原生回归验证 |
| [K27](../crates/reasoner/src/v4/OutputCostProof.lean) | [输出缓冲区](../crates/reasoner/src/v4/controlled.rs) | 任意分片的累计输出与精确上限等价，检查窗最多 4,096 字节 | JSON 序列化器、向量分配、实际停止延迟 |
| [K28](../crates/pack/src/v4/SaveControlProof.lean) | [Pack 保存](pack-v4-contract.md#保存期限和输出字节) | 准备窗口、完整文件的等额判断、安装与目录同步结果 | 请求时钟、宿主及文件系统单步动作 |

## 三类规格如何使用

| 问题 | 输入 | 可核验的结果 |
|---|---|---|
| 计算复杂度 | 物理行数、区间、绑定次数、规则桶宽与轮次、词项序列、排序行数 | K1、K6–K11、K13–K15、K17–K24 分别计探测与访问、摘要字节、候选、写入、词典查找和比较次数。各单位独立保留 |
| 空间复杂度 | 列长度、词项与来源、同步存活的各缓冲区、给定条目宽度 | K2–K5、K8–K10、K13、K15、K16、K18、K19、K23–K25 给出正文、列、窗口、索引、分页和占用上界。顺序阶段取同时存活量的最大值，同一快照只计一次 |
| 资源计量 | 每类实际到达的事件、请求级额度、按顺序且互不重叠的阶段 | K3、K12–K20、K22–K24、K26 与 AP11 核对第一个拒绝点、停止后清理、阶段增量、交付和峰值 |

同一请求可以有少量输出和大量中间工作。测量前先选单位。对给定轨迹的定理可以应用到任意规模。仅凭 RDF 总行数无法推出任意 SPARQL、递归规则或 SHACL 的总 CPU 时间与进程驻留内存。

## K1 · 一次查找的代价

设 N 为索引物理行数，K 为上下界选中的区间长度。一个单位表示一次二分探测或一次物理候选访问。主键前缀有绑定且 N 大于零时，定位需要两次二分查找，每次至多需要 ⌈log₂ N⌉ + 1 次探测。空表成本为零。首列未绑定时跳过定位，最多检查 N 行。

当 K 固定为 100 时，1,000 万行的上界为 150，1 亿行为 156。这个例子只计算索引访问。跨图重复、视图过滤和稀疏匹配均可能使 K 远大于输出行数。现有查询报告的扫描行数与该物理访问口径不同。

`halves` 证明实际缩小量保证进度，`exact_probes` 证明给定对数高度的递归燃料必定够用。`scan_bound` 在每步消耗一个候选时跨多次拉取累计。P1、P2 负责索引与区间语义。`lookup` 合并两项，`repeated` 对 M 次给定的绑定查找得到上界 `2 M × boundProbes(N) + Σ Kᵢ`。联接顺序和 M 由执行计划决定。

受控默认并集在原有匹配和去重游标上分批开放物理区间。`checked_union_window` 与 `checked_union_progress` 证明有剩余候选时每批推进且至多访问 256 个，饱和边界仍落在原区间内。`checked_union_resume` 证明携带上一去重键时，分批的可见行顺序和一次读取一致。提取器核对生产代码的批次常量、原游标复用及检查位置。时钟和调度由[原生对照](query-control.md#预算与停止边界)验证。

## K2 · 哪些字节能够预先计算

对 T 个词项、Q 条物理四元组、R 个来源引用、D 字节词典和 M 字节元数据，Pack v4 正文长度为

```text
56 + 8T + 36Q + ceil(Q / 8) + 4R + D + M
```

`wire_exact` 对齐 Rust 算式、[P4](../crates/pack/src/v4/wire_layout/Proof.lean) 使用的布局规格与上式。P4 另行核对生产 Rust 的整数提升和溢出。文件头、常驻堆和解码期间的副本单列。

受控 Rows 先使用一个平坦数组，追加第 513 项时才把首段移入目录。`rows` 与 `page_bound` 对任意次成功追加证明尾段占用与逻辑槽位。令 S(n) = 512 × ceil(n / 512)，则 n ≤ S(n) ≤ n + 511。空数组占零个槽位。两条排序索引各追加至多 n 项时，`sort_bound` 给出行头与索引的逻辑字节上界 S(n) × (行头宽度 + 2 × 机器字宽)。该式按段折算首个数组，不能用作 Vec 实际容量或进程内存上限。假定索引算术可表示，容器按 Rust 接口语义工作。

## K3 · 多个缓冲共享一份有限额度

给定小于 2⁶⁴ 的条目上限 B，请求从空账本开始。`no_wrap` 保证准入的加一不会饱和。`event`、`trace` 和 `bounded` 对每个合法前缀证明投影与独立账本一致，且存活量 ≤ 峰值 ≤ B。申请第 B+1 项会停止，已观察到停止后仍能释放，不能重新申请。`cleanup` 证明按任意顺序释放各缓冲剩余项后只留下其他持有者的份额。若释放全部份额，逻辑存活量为零，峰值和停止标记保持不变。

K3 对合法聚合事件证明精确扣减。K13 另行证明 Rust 适配器对非法归还的处理，单个算子仍须正确记录自己持有的条目。释放计量不代表操作系统已回收页面。`payload` 仅在另有每项负载宽度上界 W 时推出存活负载至多 B × W。原受控入口继续按条目计量。K16 的独立预算入口按工作区字节拒绝请求。无限预算、未计量的物理分配和不同请求间的全局准入不在此项保证内。

## 如何检查实现与规格的连接

K1 至 K7 的[提取器](../scripts/ast-edges/src/decisions/cost.rs)用 syn 匹配循环、调用、游标、分页与长度计算，复用 [AP11](ap11-controlled.md) 的准入、峰值和释放决策。受支持的表达式进入生成的 DecisionRust。超出语法范围或多出一次调用时，结构检查直接拒绝。Lean 检查的是这套投影的操作语义。投影器、固定语法块到计数步骤的对应、外部库和原生环境保留为信任边界。现有 Aeneas 语义证明继续独立运行。没有把整个编译器、SPARQL、推理闭包或 SHACL 的最坏执行成本纳入这些合同。

在仓库根目录执行以下检查。普通模型使用仓库固定的 Lean 4.35，生产证明使用 [CI](../.github/workflows/pack-source-lean.yml) 固定的 Lean 4.36。两版应分开构建，源码验证无需将 Lean 链入运行时。

```bash
lake build
python3 -B scripts/check-core-coverage.py
python3 -B scripts/check-api-audit.py --require-closed
python3 -B scripts/check-cost-native.py
cargo test --locked --test v4_controlled
PACK_LEAN_BIN=/path/to/lean-4.36.0/bin scripts/check-lean-decisions.sh
```

[规格反例](../scripts/core-cases.tsv)覆盖单边探测、位图取整、整页边界、等额拒绝和停止标记复活。[Rust 反例](../scripts/check-lean-source-mutants.py)分别缩小二分步长、翻倍页长、改写来源宽度、提前拒绝申请。每个变体必须先成功提取，再在指定的 Lean 见证处失败。原生探针仅在临时目录加入访问计数，独立检查答案、次数和布局。预算变体由 [SDK 回归](../scripts/check-api-regressions.py)验证。完整 CI 还核对每个登记命题及其依赖，保留原有承诺。

## K4 · 大文件交付的额外空间

[文件适配器](../crates/pack/src/v4/stream.rs)对不超过 65,536 字节的文件保留切片路径，超过时分块处理。两条路径共用 P8 的字段顺序和最终的 Pack 语义校验。格式、文件名与 Engine 方法没有变化。

令 T 为词项数、D 为词典字节、M 为原始元数据字节、Q 为物理四元组数。以下只计文件适配器暂存的变长有效负载。长度为 n 的向量按 n 个逻辑槽位计，排除既有列、目标列、容器预留、固定头和计数器、哈希内部状态、JSON 和 RDF 校验工作空间、文件系统缓存。系统峰值需另外实测。

| 阶段 | 逻辑暂存上界（字节） |
|---|---:|
| 写入正文 | 8(T+1) + D + M + 65,536 |
| 首次核对文件 | 65,536 |
| 解码正文 | 8(T+1) + D + M + ceil(Q/8) + 65,536 |

写入时保留词典、偏移表及元数据。每次追加只填满当前窗口，写出并更新摘要后才清空。首个写入错误后，当前列及后续列不再从迭代器取值。流式写入只在临时文件中预留摘要位置，回填后才同步并尝试无覆盖安装。任一步失败均传回调用者，安装后目录同步失败的语义与 P8 相同。

加载在同一打开的文件上顺序执行两遍，以额外读取换取分配前校验。第一遍校验文件头、长度、正文摘要和可选的清单库存。第二遍使用保留的文件头，逐项比对原来的五个计数，检查 ID 和精确布局，再按字段读入目标数组。解码时按 K6 选择与第一遍共同的摘要范围，检查准确结束位置。调用者提供 Manifest 时还要比较原始元数据，显式 null 和缺失字段不同。两个缓冲不同时存活。位图暂存后复制到目标列，词典仍按原始字节切分。词典或元数据占比大时仍可消耗可观空间。

[生产证明](../crates/pack/src/v4/StreamCostProof.lean)给出预检每步进展、成功追加的字节守恒和窗口不变量、两种暂存上界及最后一道准入判定。列访问次数由首次写入错误的位置决定，调用前已有错误时为零。[提取器](../scripts/ast-edges/src/decisions/stream.rs)固定缓冲位置、字段读写、摘要及安装调用，提取窗口、准入表达式和列迭代条件。固定语句到空间模型的对应、文件系统和库操作仍需信任。切片专用的 P8 帧和 P9 绑定 MIR 定理没有自动扩展到流式实现。

[原生对照](../tests/v4_artifact_contract.rs)用冻结文件独立构造跨阈值样本，检查字节、原始 JSON、错误清单和禁止覆盖。单元测试在两遍之间改变计数、内容及文件长度。用以下命令核对亿级样本。输出中的 predicted_pack_bytes 在写入前计算，实际长度取自保存后的清单。

```bash
cargo test --locked -p ontokiln-pack --lib stream::tests
cargo test --locked --test v4_artifact_contract
cargo run --release --locked --example v4_capacity -- --facts 100000000 --serial-reload --readers 4
```

### 保存遇到文件大小上限

冻结 2,250,000 个四元组，文件 81,310,028 字节，SHA-256 为 `a1ec71b54f0c250375711f7226bf841c8a86ac14aa0f7007df27edddc2039736`。用 `e437304` 加同一个示例作基线。Linux 同核交错 15 对 Release 进程，每版先预热一轮。只计已加载 Pack 的 `save`，包含临时文件处理及成功路径的同步。

| 场景 | 基线中位数 | 候选中位数 | 候选缩短的配对数 |
|---|---:|---:|---:|
| 64 KiB 文件大小上限 | 5.948 ms | 0.220 ms | 15 / 15 |
| 完整保存 | 296.002 ms | 274.898 ms | 8 / 15 |

失败样本的目标保留原 Pack，全部通过字节摘要和临时文件清理检查。完整保存的文件摘要逐次相同，配对耗时差的中位数为 −1.76 ms，存在文件同步波动。文件上限在 Linux 写调用中触发，范围为写入错误后的编码和清理，整个构建的取消期限由调用方另外管理。

```bash
cargo build --locked --release --example v4_pack_save
bin=${CARGO_TARGET_DIR:-target}/release/examples/v4_pack_save
d=$(mktemp -d)
"$bin" --build "$d/data.pack"
"$bin" "$d/data.pack"
python3 -B - "$bin" "$d/data.pack" <<'PY'
import resource
import signal
import subprocess
import sys

signal.signal(signal.SIGXFSZ, signal.SIG_IGN)
resource.setrlimit(resource.RLIMIT_FSIZE, (65536, 65536))
subprocess.run([sys.argv[1], "--file-limit", sys.argv[2]], check=True, restore_signals=False)
PY
```

## K5 · 从物化输入到三份索引

[种子证明](../crates/compiler/src/v4_materialize/SeedCostProof.lean)使用 AP01 提取的密度分支。固定谓词集合非空时，设 N 为输入行数、H 为规则头或规则体涉及的行数。先扫描 N 行。若 2H > N，直接借用输入。否则再扫描 N 行，复制 H 个四元组，最多占 8N 字节。恰好一半时复制，超过一半时借用。谓词可变时借用全部输入，无规则时使用空切片。这个上界只计被复制的四元组，未计谓词表、规则索引和不动点求值。

令 n 为进入排序的总出现次数（含推导和重复项），R 为原始来源引用数，O 为输入偏移表项数，q 和 r 分别为压实后的物理行和去重后的来源引用数。新解析的数据每条断言对应一个来源，O 为零。已有分组可携带偏移表。各阶段分别计量，不累加不同时存活的列。

| 对象 | 逻辑字节数或上界 |
|---|---:|
| 排序数组初始载荷 | 20n |
| 压实中排序数组请求保留的槽位、已写列与来源 | ≤ 33n + 8R + 8O + 8 |
| 三份索引和最终事实列 | 36q + ceil(q/8) + 4r + 8 |

原有排序完成后将数组翻转，依次从尾部弹出键和原出现位置。这样每步消费的次序与原迭代完全相同，包括同键条目。剩余行数到达 ⌊n/2⌋、⌊n/4⌋ 时分别请求一次缩容。对任意前缀 k，已发出的行数至多为 k，每行包括 16 字节四元组、1 字节标记和 8 字节偏移。输出来源连同待合并记录的来源至多 R 项。三份索引在排序输入和临时标记释放后构建。

[生产证明](../crates/compiler/src/v4/BuildCostProof.lean)按消费次数归纳，连接 Rust 的缩容决策与独立空间规格。[入口检查](../scripts/ast-edges/src/api.rs)固定排序、弹出、来源回读、压实和索引的调用顺序。以每个迭代边界的请求槽位和已写有效载荷计量，排除 Vec 未使用容量、重分配瞬间、词典、解析和排序工作区。Rust 的 shrink_to_fit 不保证归还全部内存。分配器与系统 RSS 需另行观测。

## K6 · 保留两遍校验，减少重复摘要计算

令 B 为正文长度，文件头为 52 字节。第一遍总会在按计数分配前校验正文。第二遍总会用保留的文件头和实际解码的正文计算完整文件摘要。两遍至少有一种相同的校验范围。

| 入口 | 第一遍 | 第二遍 | 摘要输入字节 |
|---|---|---|---:|
| 无清单，含生成清单 | 正文 | 正文及完整文件 | 3B + 52 |
| 带清单加载 | 正文及完整文件 | 完整文件 | 3B + 104 |

先前两遍都计算两种摘要，共 4B + 104 字节。这里计入成功路径提交给摘要库的字节，磁盘读取仍为两遍正文。带清单时即使清单与损坏文件匹配，第一遍的正文校验也必须拒绝。若两遍之间正文变化，即使长度和五个计数相同，也必须拒绝。

[生产证明](../crates/pack/src/v4/ReadCostProof.lean)将提取的选择谓词、可选校验结果和 K4 准入条件组合，覆盖清单有无以及两种校验结果的所有组合。将摘要一致视为对应内容一致是接口前提。固定语法检查保留两遍的更新位置，原生反例修改两遍间的内容、计数或长度。文件大小与返回摘要均绑定到被解码的快照，不承诺文件在读取后仍未变化。

## K7 · 规则物化每轮要检查多少候选

以 `reach(x,z) ← reach(x,y), next(y,z)` 为例。半朴素求值依次让每个条件使用本轮增量 Δ，其他条件使用完整关系。第二个条件使用 Δ 时，如果 Δ 没有任何 `next`，就可以在扫描 `reach` 之前跳过这个分支。谓词是变量时仍然求值。诊断字段 `executed_rule_evaluations` 沿用原有逻辑位置计数，成功处理一条规则仍按规则体长度累计。

**直接验证 Rust 控制流。** [JoinProof](../crates/compiler/src/v4_materialize/JoinProof.lean) 从完整绑定反推每个位置必须存在匹配行。对照谓词索引合同，空桶不可能到达规则头，也不可能触发规则头或过滤器错误。跳过时保留输出和绑定环境。[FrontierProof](../crates/compiler/src/v4_materialize/FrontierProof.lean) 验证已知集合为 K、去重输出为 O 时，完整关系和推导日志各增长 `|O ∖ K|`，当且仅当该值为零时没有下一批。[SaturationProof](../crates/compiler/src/v4_materialize/SaturationProof.lean) 验证空程序的轮数为零。有规则时每次继续至少新增一条事实，因此记录的轮数至多为推导日志长度加一，含最后的空轮或出错轮。计数器饱和时仍满足上界。沿用有效程序、索引与集合操作合同、可装入机器的有限封闭域等前提。

**有条件的工作量上界。** 对一个分支，令每层每个输入绑定最多取出 `wᵢ` 行候选。一次访问指从候选迭代器取得一行，包含随后绑定失败的行。只对成功绑定的前缀递归。

- 第 i 层的访问数至多为前 i 个宽度的乘积。所有层合计至多为 `w₁ + w₁w₂ + … + w₁…wₖ`。中间绑定产生总数不超过访问数，完整绑定数至多为 `w₁…wₖ`。这些数量不表示同时驻留的行数。
- [WorkCostProof](../crates/compiler/src/v4_materialize/WorkCostProof.lean) 从各层游标宽度及兼容绑定数的约束归纳出上述结论，再按本轮各规则的位置求和。剪枝分支从零个输入绑定开始，贡献零次候选访问。查桶本身仍有开销。
- [语法提取器](../scripts/ast-edges/src/decisions/cost.rs) 读取 Rust 分支判断并核对递归调用和候选循环。实际游标轨迹满足每层宽度假设仍需独立验证。这里没有从任意 Rust 执行自动推出完整访问轨迹，也没有给出毫秒或内存字节上界。

**复验。** [原生计数](../scripts/check-materialization-cost.py) 仅改临时副本。对十节点链，十轮分别新增 9 至 0 条事实。每条链原先有 375 次候选访问，其中 285 次扫描了无法完成连接的前缀。剪枝后剩 90 次，推导事实仍为 45 条。以下第一条命令只使用亿级基准筛选后的 90 万条边，另加一条重复输入。第二条命令用完整的一亿条显式事实执行发布构建。

```sh
COST_CHAINS=100000 python3 -B scripts/check-materialization-cost.py
RAYON_NUM_THREADS=4 cargo run --locked --release --example v4_capacity -- --facts 100000000 --readers 4 --resident-only
```

## K8 · 每条规则需要哪些索引

K7 的递归规则先用谓词 P 查找 `reach(x,y)`，再用已绑定的 y 与谓词组成 SP 查找 `next(y,z)`。这组规则用不到单独的主语 S 和谓词加宾语 PO。把两个条件对调，第二步就会用 PO。计划依据编译后的实际顺序构建，取所有规则和所有位置的需求并集。P 始终保留，供增量剪枝使用。

[计划证明](../crates/compiler/src/v4_materialize/IndexProof.lean)检查从生产 Rust 提取的循环。常量始终可用，变量仅在前面某个条件的四列之一出现过时才可用。同一条件中的重复变量不会提前绑定。[可达性证明](../crates/compiler/src/v4_materialize/RoundProof.lean)从任意成功前缀推导真实匹配模式，证明按这个计划查找时会保留原键。图名列可以绑定变量，但自身不参与索引键。

[关系表证明](../crates/compiler/src/v4_materialize/RelationProof.lean)检查每次写入后所需桶完整、停用的表未改动，可读标记取历次计划的交集。混合写入时，部分构建的桶会回退到完整行扫描，仍须经过原子绑定。[初始和增量表](../crates/compiler/src/v4_materialize/FrontierProof.lean)共用计划，[不动点证明](../crates/compiler/src/v4_materialize/SaturationProof.lean)继续验证最小闭包与失败合同。直接复用旧闭包的增量入口仍可使用全索引。

设去重后的种子有 S 条，成功闭包新增 I 条，所需索引数量为 k，含 P，故 `1 ≤ k ≤ 4`。

- 首轮增量借用完整表。每条新增事实各写入完整表和一次新增量表，按此计数，共追加 `k × (S + 2I)` 个行号。
- 完整表有 F 行、另存的增量表共 D 行时，行号有效载荷为 `sizeof(usize) × k × (F + D)`。交接期间若两个增量共存，应把两者都计入 D。各轮新增互斥，因而 D 不超过 I。该式不含行本身、哈希表、桶容量、分配器或其他常驻对象。
- 计划对每个变量最多回看全部前序条件。长度为 b 的规则规划时间上界为 O(b²)，每个程序只规划一次，计划本身为三个布尔值。该时间估计来自循环结构，未对机器指令计费。

Lean 验证计划宽度、给定行数的算式及逐次更新条件。真实运行中的追加次数由[临时副本计数](../scripts/check-materialization-cost.py)独立检查。上节的十节点链每条有 9 条种子和 45 条推导，P 和 SP 各写入 99 个行号，合计 198 个。全建四类索引需写入 396 个。若某组规则需要全部四类索引，写入量保持不变。

## K9 · 从 SPO 生成 OSP 与 POS

Pack 内部四元组按图、主语、谓词、宾语保存。单图时已有 SPO 顺序，多图时仍先按主语、谓词、宾语、图号排序。令 n 为压实去重后的行数，d 为已校验词典的词项数。

- 当 `0 < d ≤ n / 8`，从 SPO 中按宾语稳定分桶。相同宾语下已有主语、谓词、图号顺序，因而得到 OSP。再从 OSP 按谓词稳定分桶，同一谓词内已有宾语、主语、图号顺序，因而得到 POS。图号可以为默认图哨兵，从不用于下标。
- 每趟从头到尾统计各键的频数，按键求不含本桶的前缀和，再从头到尾放置行号。键 k 的写入位置等于所有键小于 k 的行数，加上已读前缀中键等于 k 的行数。只用第一项会覆盖同键的前一行。第二趟若误从 SPO 取行，同谓词内会先按主语排序，可能导致区间查找遗漏结果。
- 两趟共进行 `4n + 4d` 个计量步骤，包括每趟的计数、放置、清零和前缀和。时间复杂度 O(n + d)，启用条件使步骤数至多为 `4.5n`。两趟复用一个 u32 数组，有效载荷 `4d` 字节，至多为 `n / 2` 字节。该阈值是空间预算选择。词典稀疏或为空时保留原比较排序，分桶计数为零，比较排序仍有开销。
- 三个最终行号数组按 K5 另计。对 104,500,000 行和 1,000,003 个词项，游标表需要 4,000,012 字节。步骤数未计入原始四元组排序、行压实、SPO 准备、输出缓冲初始化、最终索引校验或硬件访存成本。

[语法提取](../scripts/ast-edges/src/decisions/index_build.rs)固定函数签名、两个有序遍历、前缀和、写入点、缓冲区传递和清零，提取 Rust 的分支、列号和计数表达式。[Lean](../crates/pack/src/v4/IndexCostProof.lean)从行号不重复、行数小于 2³²、谓词和宾语编号合法以及 SPO 严格有序出发，证明每次写入都在界内、计数不溢出、目标槽位完全覆盖、两种新索引均为严格有序的原行号排列。证明依赖这些语法片段与 Lean 操作模型的对应关系、切片读写和原有比较排序。P1 仍独立校验实际生成的三种索引。

## K10 · 源文档中的本地编号复用

一次解析尝试有两个独立槽位。主语和谓词各保存最近一个长度为 1 至 128 个 UTF-8 字节的 IRI 及其文档内编号。只有长度和内容全部相同才可复用。未命中时先让旧槽失效，查表成功后才发布新编号。空白节点和过长 IRI 直接查词典，保留原槽位。图名和宾语继续走原逻辑。作用域限于一次解析尝试，文件基址重试、并发文档和追加源都从空槽开始。

对一次成功解析，令 n 为去重前的行数，g 为非默认图的行数。对主语或谓词序列 X，记 b(X) 为不能复用的出现次数。剔除这部分后，记 r(X) 为剩余序列中相同 IRI 的连续段数。空序列的段数为零。

- 词典调用次数恰为 `n + g + b(S) + r(S) + b(P) + r(P)`，范围为 `[n + g, 3n + g]`。例如三行都使用相同主语和谓词且都在默认图时，调用次数从 9 降至 5。若不同主语依次为 A、B、A，三次主语都要查表。
- 每行至多两次有界比较和两次有界复制，因此额外判定工作为 O(n)。每次解析的槽位有效载荷为 `2 × (128 + 1 + 4) = 266` 字节，含键、长度和 u32 编号。a 个并发解析任务合计 266a 字节。另计结构体对齐、解析器、词典、行数组和分配器。这里没有给哈希表单次访问或解析整个 RDF 文档的运行时间设上界。
- [语法提取](../scripts/ast-edges/src/decisions/recent.rs)核对入口、两个独立槽位、四列接线、回退与更新顺序，提取长度和相等条件。[任意交错序列证明](../crates/compiler/src/v4/RecentCostProof.lean)使用 C3 的 [localId](../crates/compiler/src/v4/source_ids.lean)，从相同初始词典出发，得到相同的编号序列与最终词典，失败时都不产生部分结果。计量证明按成功访问的每列投影计算。仍依赖词典已有绑定不变、IRI 同长切片比较和字节复制语义、语法投影与操作模型的对应关系。C1 的摘要核验和 C2 的空白节点作用域保持原样。

## K11 · 排序比较次数

设 n 是一次受控排序的行数，h 是使 2ʰ ≥ n 的最小非负整数。n 为 0 或 1 时成本为零。相邻预扫最多比较 n−1 次。非降序或严格降序可以直接返回或反转，其他输入进入宽度从 1 开始倍增的归并。每次比较推进左、右游标之一，同一轮的不重叠区间总长至多 n。任意比较前缀都满足

```text
C(n) ≤ max(0, n − 1) + n × h
```

513 行有序输入至多比较 512 次，通用上界为 5,642 次。K2 的两个行号数组最多各占 1,024 个逻辑槽位。K11 核对的是行比较次数。表达式求值、变量宽度、复制和交换的成本另计。对已拒绝的最后一次比较，可把尝试点当成下一步的前缀上界。Rust 下标运算的充分条件为 3n ≤ usize::MAX。

[语法提取](../scripts/ast-edges/src/decisions/meter.rs)读取起始宽度、循环条件、跨度与增长因子，固定游标更新和计费位置。Lean 对符合该结构的任意轨迹归纳。[原生对照](../scripts/check-cost-native.py)运行生产排序，穷举 0 到 7 行的排列，另验跨页、重复键与提前停止。生产投影保留从语法块到轨迹的人工对应。

## K12 · 阶段费用如何加总

对实际到达某个计数器的尝试数 A，有限额度 L 允许前 L 次，第一次超额时停止，累计值为 min(A,L)。未配额度时只在报告中饱和到 2⁶⁴−1。六个字段包括扫描请求、扫描行、计划行、连接候选、路径步和排序比较。扫描请求只使用无限额情形。输出条数及显式截断由 [AP11](ap11-controlled.md) 单独处理。

[提取器](../scripts/ast-edges/src/decisions/analysis.rs)校验起始快照和结束读数的对应字段，并提取每个差值。对前面已有 P 次尝试、当前又有 A 次的单项计数，阶段贡献为 min(A, max(0,L−P))。未设额度时用报告上限替代 L。对同一请求内连续、不重叠的派生阶段，阶段贡献之和加上最后一段等于总量。例子中额度为 5，第一阶段使用 3，第二阶段尝试 4 次，只能增加 2，首次拒绝不扣费。早停、解析失败和超时后未送达的事件均不计入 A。

## K13 · 共享快照上的多个请求

- 先处理归还。超过全局余额的归还保持余额不变，停止新工作。结束时若仍有未归还条目，即便求值器返回成功也不发布答案。两条路径都保留已有的首次停止原因。该保护作用在请求总账，无法从余额判断每个算子是否只释放了自己的份额。
- 工作量保留两种单位。对 Q 行快照上的 M 次按键查找，访问上界为 2M × boundProbes(Q) + ΣKᵢ。对同一请求的各次受控排序，比较上界为 ΣC(nᵢ)。已收费的比较数还受 K12 的报告上限约束。此处输入是访问区间和排序轨迹，不能凭查询文本直接预测算子计划。
- 空间按同时存活的工作区计算。设每个排序条目由一个独立额度覆盖，K 个排序同时存活，行载荷宽度上界为 W，行号宽度为 D，请求行上限为 B。这些排序的逻辑载荷合计至多 (B + 511K) × (W + 2D)。同一快照的索引列只算一次，再加各并发请求的分页载荷。各时刻分别计算后取最大值。未覆盖的算子、词典、分配器开销及进程 RSS 仍需测量。

## K14 · 只取需要的哈希连接结果

内连接与无条件左连接按旧实现弹栈的顺序，从桶尾逐个尝试候选。每次组合前计一次 `join_candidates`，不兼容也计入。一次只交付一行，继续拉取时从剩余位置恢复。没有匹配的左连接在耗尽后恰好返回一次原探测行。带条件的左连接仍按原顺序求值，避免改变表达式或子查询的执行。

- 对每个探测行，把桶内各候选的兼容性固定为无匹配或一行绑定。独立规格先筛选再逆序，保留重复行。Lean 从 Rust 提取下标、继续条件和回退条件。`prefix_exact` 证明任意需求量下都得到原结果的对应前缀。这里的顺序只针对同一物理计划，不新增 SPARQL 排序保证。
- 设桶宽为 b，需求为 d。在计费均获准时，`minimal` 证明检查次数为满足下列条件的最小 k。已从桶尾取得 d 个兼容结果，或已检查全部 b 个候选。故最多 b 次。若桶尾兼容且只要一行，恰好一次。若首个候选不兼容，额度仅一次可能不足，K12 仍在下一次尝试处拒绝。
- 构建侧仍占用行额度。取消了每个探测行最多 b 条合并结果的暂存队列，迭代器只需保存一个探测行、键和游标。此处依据 Rust 结构和计费位置检查，未证明实际字节数。恢复时重新按键定位桶，完整读取可能多付查表开销。
- 证明依赖桶在遍历中稳定、组合结果确定、Rust 语法与扫描轨迹相符。提取器核对迭代器主体、计费和构造位置。[原生用例](../tests/v4_controlled.rs)另测冲突、重复、空绑定、条件过滤、预算边界和提前释放。

用 [Linux 对照脚本](../benchmarks/v4_hash_join.py)比较优化前后两个 Release CLI。共用 20 万条显式事实的 Pack，分别测一个键取首行、读完第一个桶和十万个不同键。每组预热一次后交替运行，核对首行或总数、扫描量、候选数与首行缓冲峰值。进程峰值取自 `wait4`，单独报告查询耗时。将参数换为 `--rows 1000000 --samples 5 --first-only` 可单独复验百万行桶的首行代价。

```bash
RAYON_NUM_THREADS=4 python3 -B benchmarks/v4_hash_join.py \
  --before /path/to/baseline --after /path/to/candidate --rows 100000 --samples 7
```

## 用实际生成的 Pack 复验

[Lean 检查器](../examples/CheckCost.lean)读取十节点链语料的完整串行交付日志，独立推导闭包规模、词项数、词典字节，复用 K2、K5、K6 重算各项费用并比较清单实测长度。元数据序列化长度取自 Rust。检查器校验保存、描述、重载、并发查询的成功记录，要求日志以唯一的成功结论结束。JSON 适配和语料构造由对照测试约束。该检查不验证摘要算法实现，也没有把内存采样当作数学证明。

```bash
set -euo pipefail
cargo build --release --locked --example v4_capacity
target/release/examples/v4_capacity --facts 100000 --serial-reload --readers 4 > target/capacity.jsonl
lake build ontokiln-check-cost
python3 -B scripts/check-capacity-cost.py 100000 target/capacity.jsonl
```

[亿级验收](../.github/workflows/v4-capacity.yml)使用 100,000,000 条显式事实。额外运行同一双跳查询的哈希与逐行查找计划、选择性锚点和定点规则。Lean 用链的长度重算行数、访问次数、工作量和哈希字节。检查器须拒绝 23 份错误报告，覆盖单字段改动、缺失结束标记和重复清单。Lean 只在验证环境运行。

## K29 冻结源准备的停止边界

受控准备每次最多读取并哈希 64 KiB，在开始解码及每推进 256 条四元组时检查请求状态。文档 ID 扫描每 256 项检查，交付完整冻结结果前再检查一次。两个解析尝试共用原切片及其摘要。一次解析推进可以跨任意长的词项、注释或不产出四元组的 RDF 语法。单次文件调用、向量扩容、释放和线程调度也会影响取消延迟。

## K30 全量构建的请求期限

规范化按 256 条词项或四元组检查停止。Pack 对每 256 条输入语句检查停止，已保留的部分列随错误释放。物化到 Pack、索引前后、Engine 构造前后也观察同一请求条件。词典排序、物化种子构造、前沿转换及单次索引排序由相邻检查点观察期限，二级索引内部的检查见 K34。

## K31 受控来源行排序

每段最多 8,192 条来源行，按四元组排序前检查请求。各段的堆头携带原出现位置或推导标记。每次归并交付最小四元组并仅推进其所在段，耗尽的段随即释放。归并接到压实的 256 行检查窗口。证明使用 Rust 分段排序与堆的顺序合同，原生对照核对跨段重复四元组和多文档来源。

## K32 受控规则饱和的候选检查

一轮中所有规则共用 256 次访问的窗口，每个 pivot 和每个候选四元组各占一次，候选在尝试绑定前检查额度。当前候选先由迭代器取出，失败时它不会进入绑定。递归返回时先还原本层绑定，再传播停止。完整一轮且请求仍存活后才进入前沿转换，返回完整闭包前再次检查。K32 核对控制决策、路由和回滚位置，候选、终端求值和前沿操作复用原物化器。种子构造、一次前沿转换、分配、释放和调度仍影响实际延迟。

## K33 Pack 最终校验的停止窗口

受控构建在最终校验阶段分别按 256 个词项对、物理四元组、文档、来源行、来源 ID 和索引行检查请求。来源 ID 的计数连续跨行。SPO、POS、OSP 各自保留其前一键，数组长度、行 ID 范围、严格顺序和三套检查顺序沿用原合同。原生反例覆盖跨窗口重复、无效行 ID、长度错误和单行长来源。Lean 验证按窗口推进和连续扫描对第一个错误的判断一致，依赖原索引键和比较器的规格。分配和析构、单次词项比较、索引构造及准备阶段可能延迟实际返回。


## K34 Pack 二级索引构造的停止窗口

受控密集分桶的计数、游标前缀和、重置、散射均在开始处理最多 4,096 项前检查请求。计数和输出位置跨窗口续接。K34 的窗尾覆盖剩余不足一窗和机器字饱和，计数及散射的窗口组合等于同一连续遍历。K9 继续约束合法行 ID、稳定次序与完成索引的排列。受控稀疏路径在 POS 比较排序后、OSP 比较排序前检查，各自的排序仍使用原库合同。停止随错误传出，部分索引随构建回收。实测见 [二级索引构造](ap01-program.md#pack-二级索引构造的取消检查)。


## K35 受控稀疏二级索引

受控构建的稀疏路径从 4,096 行起先扫描宾语编号范围，再对已有 SPO 行号做稳定散射得到 OSP。谓词阶段保留 OSP 中相同谓词的完整顺序，散射为 POS。紧凑跨度单趟处理，超出跨度时按最低有效字节到最高有效字节稳定分桶，跳过全体行同值的字节。K35 约束这两种排列与全键比较顺序一致，并核对活跃趟数确定的缓冲区落点。默认图和具名图继续作为末级比较键。

每次扫描、复制、计数、清零和散射在最多 4,096 项前检查请求。宾语排序复用尚未填充的 POS 行号数组。谓词跨度不超过 256 个编号时用 256 个栈上计数器。跨度大于 256 且不超过行数四分之一时，建立等跨度的计数向量，只做一趟稳定散射。K35 核对准入等价于计数向量的逻辑字节数不超过物理行数。超出此跨度且需要多趟时，额外行号向量的逻辑载荷为每行四字节。小表和普通稀疏构建保留比较排序。分配和释放、时钟与调度依靠运行时。

## K36 受控多图 SPO 排列

已压实的物理行按图、主语、谓词、宾语排序。图内顺序已经符合 SPO，图处于相同三元组的最后一个排序坐标。受控构建扫描最多 64 个图段，用堆归并每段首行。超过 64 图时，按宾语、谓词、主语依次稳定分桶，轮转已有的 SPO、POS 和 OSP 缓冲区。扫描、散射和归并输出均在工作段前检查期限。少于 4,096 行时保留单个有界比较排序。

生产语法投影固定图段末尾、SPO 堆键、首行移除和替换、窗口以及两个索引阶段的接线。Lean 验证图段准入、同图顺序、游标进度、最小首行、每次输出对行号的保全，以及三趟散射与完整 SPO 键的一致性。成功时仍运行 Pack 最终校验。标准库排序、堆和切片按各自合同工作，分配、释放与调度仍可能延迟返回。并行度未改变受控堆归并的顺序。
