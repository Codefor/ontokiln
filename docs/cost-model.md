# v0.3.0 成本模型

一次绑定查询只返回十行，仍可能检查十万条候选。K1 计算访问过的数据，K2 描述这些数据的存储布局，K3 约束受控请求中同时留存的条目。K4 另约束文件交付的暂存空间。四项合同共享[独立规格](../src/engine/Cost.lean)与[边界样例](../src/engine/CostCases.lean)。Engine 公开方法和 Pack v4 字节格式保持兼容。

| 合同 | 生产入口 | 已证明的量 | 另行验证 |
|---|---|---|---|
| [K1](../crates/pack/src/v4/matching_kernel/SearchCostProof.lean) | [partition、range、Matches::next](../crates/pack/src/v4/matching_kernel.rs) | 定位探测次数、任意访问前缀和重复绑定的访问上界 | 查询计划、缓存命中、解码与耗时 |
| [K2](../crates/pack/src/v4/SpaceCostProof.lean) | [正文长度](../crates/pack/src/v4/wire_layout.rs)、[Rows](../vendor/spareval/src/rows.rs)、[受控排序](../vendor/spareval/src/control.rs) | 正文字节数、按页计的行与两个索引数组的逻辑空间 | 词项堆、目录、容器预留、分配器和 RSS |
| [K3](../crates/reasoner/src/v4/MeterCostProof.lean) | [Execution](../crates/reasoner/src/v4/controlled.rs) 与 [Buffer](../vendor/spareval/src/control.rs) | 有限预算、存活量、峰值、停止后的释放和清理 | 实际事件是否完整、线程调度、回收与停止延迟 |
| [K4](../crates/pack/src/v4/StreamCostProof.lean) | [文件交付](../crates/pack/src/v4/stream.rs) | 分块的进度、字节顺序、暂存空间及二次准入 | 分配器、系统调用、RDF 校验与 RSS |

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

[提取器](../scripts/ast-edges/src/decisions/cost.rs)用 syn 匹配循环、调用、游标、分页与长度计算，复用 [AP11](ap11-controlled.md) 的准入、峰值和释放决策。受支持的表达式进入生成的 DecisionRust。超出语法范围或多出一次调用时，结构检查直接拒绝。Lean 检查的是这套投影的操作语义。投影器、固定语法块到计数步骤的对应、外部库和原生环境保留为信任边界。现有 Aeneas 语义证明继续独立运行。没有把整个编译器、SPARQL、推理闭包或 SHACL 的最坏执行成本纳入这三项合同。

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

加载在同一打开的文件上顺序执行两遍，以额外读取换取分配前校验。第一遍校验文件头、长度、正文摘要和可选的清单库存。第二遍使用保留的文件头，逐项比对原来的五个计数，检查 ID 和精确布局，再按字段读入目标数组。解码时重算正文和文件摘要，检查准确结束位置。调用者提供 Manifest 时还要比较原始元数据，显式 null 和缺失字段不同。两个缓冲不同时存活。位图暂存后复制到目标列，词典仍按原始字节切分。词典或元数据占比大时仍可消耗可观空间。

[生产证明](../crates/pack/src/v4/StreamCostProof.lean)给出预检每步进展、成功追加的字节守恒和窗口不变量、两种暂存上界及最后一道准入判定。[提取器](../scripts/ast-edges/src/decisions/stream.rs)固定缓冲位置、字段读写、摘要及安装调用，提取窗口与准入表达式。固定语句到空间模型的对应、文件系统和库操作仍需信任。切片专用的 P8 帧和 P9 绑定 MIR 定理没有自动扩展到流式实现。

[原生对照](../tests/v4_artifact_contract.rs)用冻结文件独立构造跨阈值样本，检查字节、原始 JSON、错误清单和禁止覆盖。单元测试在两遍之间改变计数、内容及文件长度。用以下命令核对亿级样本。输出中的 predicted_pack_bytes 在写入前计算，实际长度取自保存后的清单。

```bash
cargo test --locked -p ontokiln-pack --lib stream::tests
cargo test --locked --test v4_artifact_contract
cargo run --release --locked --example v4_capacity -- --facts 100000000 --serial-reload --readers 4
```
