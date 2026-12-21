# AP16 版本差异与两侧完整性

按旧版到新版的方向比较身份、文档、规则、三种事实视图和请求指定的读结果。计数与样例上限独立。未请求校验不等于零违规。

适用[公共前提和 B1、B2、B3、B4、B5](core-v4-audit.md#b-类可信边界)。[适配器检查](../scripts/ast-edges/src/decisions/comparison.rs)与[生产决策证明](../src/diff/DeltaProof.lean)分别核对调用和提取后的语义。

| 必验定理 | 结论 |
|---|---|
| `src/diff/DeltaProof#cursors`、`src/diff/DeltaProof#once_per_key`、`src/diff/DeltaProof#transition`、`src/diff/DeltaProof#loss_spec` | 按物理词项顺序归并，投影回任一侧得到原行序列。严格有序时每个键只处理一次。分别对出现、消失、显式和推导之间的变化判定各视图增删。 |
| `src/diff/DeltaProof#multiplicity`、`src/diff/DeltaProof#exact_stream`、`src/diff/DeltaProof#bag`、`src/diff/DeltaProof#frequency`、`src/diff/DeltaProof#per_key`、`src/diff/DeltaProof#samples`、`src/diff/DeltaProof#sample_append` | 每键按有符号差计算两个方向的重数。样例取有限前缀，即使上限为零也保留总量。 |
| `src/diff/DeltaProof#columns`、`src/diff/DeltaProof#modes`、`src/diff/DeltaProof#complete_only` | SELECT 列顺序必须匹配。外部 Shapes 要两侧都有并与内置模式互斥。任一受控查询失败或截断均拒绝比较。 |

## 前提如何成立

P2、P3、P6、P7 提供物理行及断言标志。按共同词项顺序比较 GSPO，不能跨包比较局部 ID。查询经 `crates/reasoner/src/v4/StopProof#outcome` 判定，两侧完整后 ASK 比布尔值，SELECT 分开对照多重集与返回次序。S4 的 `src/shacl/ValueReportProof#aggregate_values_exact` 提供违规值。文件入口从两份不可变制品读取身份和规则，按请求选择校验模式。

## 独立对照

显式晋升只改变断言与推导视图，闭包不变。对同一键的多次出现、相同截断前缀、零样例、规则改变和单侧校验分别复验。`compare_answers` 只接收 JSON，调用方须提供完整答案。两个执行入口自己检查状态。

## 验收标识

- [错误规格](../scripts/core-cases.tsv)对应 `lost_duplicate`、`promotion`。
- [单边 Rust 变体](../scripts/check-lean-source-mutants.py)包含 `decision-16`、`decision-16flip`、`decision-16side`。最后一项保持计数符号不变，只交换新增与删除的输出位置。
- [原生复验](../scripts/check-api-regressions.py)使用 `differences_bind_recipes_and_preserve_transitions`。

[同一提交的生产证明和反例检查](core-v4-decisions.md#复验)须同时通过。
