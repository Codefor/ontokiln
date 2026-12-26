# Core v4 生产代码证据

[业务验收表](core-v4-audit.md)固定 7 项承诺和 16 项合同。每一行从产品调用出发，依次列出决策、上游证明、适用前提和独立反例。打开验收记录可查看完整的证明和测试标识。

| 合同 | 生产证明 | 边界与结论 | 验收记录 |
|---|---|---|---|
| AP01 | [ProfileSeedProof](../crates/compiler/src/v4_materialize/ProfileSeedProof.lean) | 四种 profile、规则模板、属性链、种子、拒绝与发布 | [规则展开、最小闭包与构建交付](ap01-program.md) |
| AP02 | [PrefixProof](../crates/compiler/src/v4/PrefixProof.lean) | 冻结和按顺序追加的等价性、重复文档与首个错误 | [冻结和按顺序追加的等价性、重复文档与首个错误](ap02-prepared.md) |
| AP03 | [ProjectionProof](../crates/compiler/src/v4/ProjectionProof.lean) | 跨文档类型、对象过滤、按文档去重、成员关系与条目上限 | [冻结源的选择性投影](ap03-projection.md) |
| AP04 | [InspectProof](../src/identity/InspectProof.lean) | 定宽读写、词典窗口、原子安装与同一字节映像 | [Pack 保存、读取与身份](ap04-wire.md) |
| AP05 | [InventoryProof](../src/artifact/InventoryProof.lean) | 清单字段、完成位与同一映像交付 | [清单字段、完成位与同一映像交付](ap05-manifest.md) |
| AP06 | [LocalProof](../src/query/LocalProof.lean) | 本地准入、整数分类与运算、供行、结果和失败 | [本地 SELECT 与 ASK](ap06-local.md) |
| AP07 | [TablesProof](../crates/reasoner/src/parameters/TablesProof.lean) | VALUES 形状、注入、LATERAL、OPTIONAL 和公开列 | [参数、VALUES 与相关子查询](ap07-bindings.md) |
| AP08 | [ReservationProof](../src/engine/ReservationProof.lean) | 保留谓词、阶段计数、空白节点与临时图隔离 | [请求内派生与隔离](ap08-overlay.md) |
| AP09 | [SiblingsProof](../src/shacl/SiblingsProof.lean) | 目标与依赖、反向路径、局部图、缓存分帧及按形状和焦点借用查键、逐值与失败 | [内置与外部 Shapes 的校验](ap09-validation.md) |
| AP10 | [EdgeProof](../src/engine/EdgeProof.lean) | 直接边与比较边、来源命名空间和原报告保持 | [直接边与比较边、来源命名空间和原报告保持](ap10-provenance.md) |
| AP11 | [StopProof](../crates/reasoner/src/v4/StopProof.lean) | 有界计费、排序归并、缓冲释放、首次停止和截断 | [受控执行、诊断和取消](ap11-controlled.md) |
| AP12 | [ReplayProof](../crates/compiler/src/v4_materialize/ReplayProof.lean) | 回执、后向引用、连通、目标可推导与交付前复核 | [单个目标的证据生成与复核](ap12-replay.md) |
| AP13 | [WorldProof](../src/scenario/WorldProof.lean) | 输入、合法补全、八项累计预算、次数、见证和整份报告 | [有限域推演与回放](ap13-worlds.md) |
| AP14 | [ReuseProof](../crates/compiler/src/v4_materialize/ReuseProof.lean) | 命中、恢复、首轮、分区重算和物理等价 | [六种增量路径与全量等价](ap14-incremental.md) |
| AP15 | [RebuildProof](../src/delivery/RebuildProof.lean) | 独立比较、核对失败与发布阻断 | [独立比较、核对失败与发布阻断](ap15-rebuild.md) |
| AP16 | [DeltaProof](../src/diff/DeltaProof.lean) | 双侧归并、三视图、重数、样例和不完整结果拒绝 | [版本差异与两侧完整性](ap16-diff.md) |

## 证据边界

[受限提取器](../scripts/ast-edges/src/decisions.rs)用 syn 读取实际函数。只接受明确列出的操作、字面值和输入。命中的条件表达式翻译为布尔运算、比较、自然数或整数运算。对固定语句块核对操作数、次序和周围调用，匹配失败时中止。CI 上传生成的 `DecisionRust.lean`。例如 AP14 的 `reuse` 读取旧文档及本次输入的 ID、格式、摘要和可选基址，字符串相等按值判断，None 与空字符串有区别。AP16 从两侧遍历提取符号，Lean 将每个键的差额和独立的逐次消除模型比较。

循环和回调没有通用的 Rust 翻译。固定结构用受限解释处理，库操作按其规格给出观测。字段选择、控制流中检查过的语句与未检查的调用要区分。比如 AP06 的整数定理只约束已识别整数的运算，不能推出所有表达式都能正确识别整数。AP14 的定理针对地面规则，要求新旧断言的差异都已标记并且保留集已重映射。在末轮传播集合大小不变时，由集合只增不减推出每条干净规则的前提也干净。再从 M7 的最小闭包定理推出部分重算正确。没有把已经得出正确结果当作前提。

AP04 修正了两次打开同一路径的竞争窗口。原子替换文件可能让旧包的元数据配上新包摘要。现在读取一次并把同一切片传给解码和摘要操作。原生测试验证替换前后与损坏输入。两次读取之间的竞争由提取器对整个读取函数及参数的检查排除。调用方仍需遵守不可变制品约定。

## 复验

1. 在[生产工作流](../.github/workflows/pack-source-lean.yml)的固定 Lean 环境中运行 `scripts/check-lean-decisions.sh`。15 份决策证明共 151 个必需定理，另有 AP15 的 6 个定理，归到已有源码合同。检查器核对编译后的命题、依赖和对捕获模块的引用。
2. [独立规格](../src/engine/ContractDecisions.lean)与[命名断言](../src/engine/DecisionCases.lean)由 Lake 构建。15 项共 21 个错误规格，AP15 另有 4 个。每个变体均需可编译，必须在指定断言失败。
3. [Rust 变体](../scripts/check-lean-source-mutants.py)的编号为 `decision-NN`，与表中 AP 的两位数字相同。含带后缀的变体共 26 个。AP15 使用 8 个 `rebuild-` 变体。每个变体都要成功提取，并在指定断言处得到确切反例。[原生检查](../scripts/check-api-regressions.py)再要求同一 Rust 修改可编译，对应测试修改前通过、修改后失败、恢复后通过。
4. 规格和变体覆盖的是明确的错误类型。AP12 另构造两条分别有效的断言，使单独删除连通检查就会错误放行。重复行、错误绑定或无效来源不能代替这个反例。
5. [逐项证据清单](../scripts/api-evidence.tsv)逐模块核对全部 157 条必需定理、25 个独立规格反例及配对 Rust 变体。即使两个 API 复用同一源码合同，也不允许用一个反例重复计数。
6. [结构回归](../scripts/test-lean-decisions.py)覆盖计量与交付、解释复核、场景补全与汇总、差异计数等 9 个变体。其中两项分别删除 `ORDER BY` 错误路径的轮询、保留轮询但反转停止判断。每次必须在对应的结构检查处拒绝，源码恢复后投影须逐字节一致。这些检查不计入 Lean 反例。

生产证明、规格控制和变体见 [production Lean proofs](../.github/workflows/pack-source-lean.yml)，原生回归见 [contracts](../.github/workflows/contracts.yml)，产品模型见 [Lean core models](../.github/workflows/lean-core.yml)。复核时只使用同一 head 的[检查记录](https://github.com/Codefor/ontokiln/pull/18/checks)。

手写语义与实际调用的对应还依赖对受限提取器及各适配器的审阅。AST 模板约束结构，不会自行证明未翻译的 Rust 循环、回调或第三方代码。每份记录把上游定理和此处的连接分开说明。若相关证据失效，先重开该项，再评估受影响的业务路径。
