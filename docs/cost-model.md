# v0.3.0 成本模型

一次绑定查询只返回十行，仍可能检查十万条候选。K1 计算访问过的数据，K2 描述这些数据的存储布局，K3 约束受控请求中同时留存的条目。K4 约束文件交付的暂存空间，K5 约束构建中的复制与压实，K6 计算加载时的摘要工作量。K7 计算规则物化的候选访问和轮数上界。K8 计算规则索引中的行号写入量和有效载荷。K9 计算 Pack 二级索引的分桶开销并验证行号排列。九项合同共享[独立规格](../src/engine/Cost.lean)与[边界样例](../src/engine/CostCases.lean)。Engine 公开方法和 Pack v4 字节格式保持兼容。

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

## K1 · 一次查找的代价

设 N 为索引物理行数，K 为上下界选中的区间长度。一个单位表示一次二分探测或一次物理候选访问。主键前缀有绑定且 N 大于零时，定位需要两次二分查找，每次至多需要 ⌈log₂ N⌉ + 1 次探测。空表成本为零。首列未绑定时跳过定位，最多检查 N 行。

当 K 固定为 100 时，1,000 万行的上界为 150，1 亿行为 156。这个例子只计算索引访问。跨图重复、视图过滤和稀疏匹配均可能使 K 远大于输出行数。现有查询报告的扫描行数与该物理访问口径不同。

`halves` 证明实际缩小量保证进度，`exact_probes` 证明给定对数高度的递归燃料必定够用。`scan_bound` 在每步消耗一个候选时跨多次拉取累计。P1、P2 负责索引与区间语义。`lookup` 合并两项，`repeated` 对 M 次给定的绑定查找得到上界 `2 M × boundProbes(N) + Σ Kᵢ`。联接顺序和 M 由执行计划决定。

## K2 · 哪些字节能够预先计算

对 T 个词项、Q 条物理四元组、R 个来源引用、D 字节词典和 M 字节元数据，Pack v4 正文长度为

```text
56 + 8T + 36Q + ceil(Q / 8) + 4R + D + M
```

`wire_exact` 对齐 Rust 算式、[P4](../crates/pack/src/v4/wire_layout/Proof.lean) 使用的布局规格与上式。P4 另行核对生产 Rust 的整数提升和溢出。文件头、常驻堆和解码期间的副本单列。

受控 Rows 先使用一个平坦数组，追加第 513 项时才把首段移入目录。`rows` 与 `page_bound` 对任意次成功追加证明尾段占用与逻辑槽位。令 S(n) = 512 × ceil(n / 512)，则 n ≤ S(n) ≤ n + 511。空数组占零个槽位。两条排序索引各追加至多 n 项时，`sort_bound` 给出行头与索引的逻辑字节上界 S(n) × (行头宽度 + 2 × 机器字宽)。该式按段折算首个数组，不能用作 Vec 实际容量或进程内存上限。假定索引算术可表示，容器按 Rust 接口语义工作。

## K3 · 多个缓冲共享一份有限额度

给定小于 2⁶⁴ 的条目上限 B，请求从空账本开始。`no_wrap` 保证准入的加一不会饱和。`event`、`trace` 和 `bounded` 对每个合法前缀证明投影与独立账本一致，且存活量 ≤ 峰值 ≤ B。申请第 B+1 项会停止，已观察到停止后仍能释放，不能重新申请。`cleanup` 证明按任意顺序释放各缓冲剩余项后只留下其他持有者的份额。若释放全部份额，逻辑存活量为零，峰值和停止标记保持不变。

规格拒绝超额释放。Rust 扣减依赖调用者持有相应额度，证明要求事件序列合法。释放计量不代表操作系统已回收页面。`payload` 仅在另有每项负载宽度上界 W 时推出存活负载至多 B × W。当前实现没有新增按字节拒绝请求的 API。无限预算、未计量的物理分配和不同请求间的全局准入不在此项保证内。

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

写入时保留词典、偏移表及元数据。每次追加只填满当前窗口，写出并更新摘要后才清空。流式写入只在临时文件中预留摘要位置，回填后才同步并尝试无覆盖安装。任一步失败均传回调用者，安装后目录同步失败的语义与 P8 相同。

加载在同一打开的文件上顺序执行两遍，以额外读取换取分配前校验。第一遍校验文件头、长度、正文摘要和可选的清单库存。第二遍使用保留的文件头，逐项比对原来的五个计数，检查 ID 和精确布局，再按字段读入目标数组。解码时按 K6 选择与第一遍共同的摘要范围，检查准确结束位置。调用者提供 Manifest 时还要比较原始元数据，显式 null 和缺失字段不同。两个缓冲不同时存活。位图暂存后复制到目标列，词典仍按原始字节切分。词典或元数据占比大时仍可消耗可观空间。

[生产证明](../crates/pack/src/v4/StreamCostProof.lean)给出预检每步进展、成功追加的字节守恒和窗口不变量、两种暂存上界及最后一道准入判定。[提取器](../scripts/ast-edges/src/decisions/stream.rs)固定缓冲位置、字段读写、摘要及安装调用，提取窗口与准入表达式。固定语句到空间模型的对应、文件系统和库操作仍需信任。切片专用的 P8 帧和 P9 绑定 MIR 定理没有自动扩展到流式实现。

[原生对照](../tests/v4_artifact_contract.rs)用冻结文件独立构造跨阈值样本，检查字节、原始 JSON、错误清单和禁止覆盖。单元测试在两遍之间改变计数、内容及文件长度。用以下命令核对亿级样本。输出中的 predicted_pack_bytes 在写入前计算，实际长度取自保存后的清单。

```bash
cargo test --locked -p ontokiln-pack --lib stream::tests
cargo test --locked --test v4_artifact_contract
cargo run --release --locked --example v4_capacity -- --facts 100000000 --serial-reload --readers 4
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
