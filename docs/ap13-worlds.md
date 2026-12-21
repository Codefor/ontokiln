# AP13 有限域推演与回放

输入轴的有限域非空且无重复，已知值属于对应域。每个合法补全必须执行一次，得到完整答案后才可汇总。版本、要求、见证和请求启用的 trace 都参与回放，仅忽略 metrics。

适用[公共前提和 B2、B3、B5](core-v4-audit.md#b-类可信边界)。[适配器检查](../scripts/ast-edges/src/decisions/adapters.rs)与[生产决策证明](../src/scenario/WorldProof.lean)分别核对调用和提取后的语义。

| 必验定理 | 结论 |
|---|---|
| `src/scenario/WorldProof#admission`、`src/scenario/WorldProof#domain_spec`、`src/scenario/WorldProof#injection`、`src/scenario/WorldProof#budget`、`src/scenario/WorldProof#cumulative` | 检查轴数、值域、固定值和私有输入启用条件。按除法界限检查世界数乘积，最大 4096。 |
| `src/scenario/WorldProof#every_completion`、`src/scenario/WorldProof#enumerate`、`src/scenario/WorldProof#all_worlds`、`src/scenario/WorldProof#complete` | 逐轴展开等于独立的笛卡尔积且无重复。按实际剩余额度扣减等价于总和约束，空答案也占一个世界。 |
| `src/scenario/WorldProof#truth`、`src/scenario/WorldProof#bounds`、`src/scenario/WorldProof#missing_world`、`src/scenario/WorldProof#detects`、`src/scenario/WorldProof#witness_indices`、`src/scenario/WorldProof#witness_exists` | ASK 分类按全部世界判断。SELECT 最小和最大次数均可达到，缺席计零。仅改变一轴的分组里，相邻差异等价于存在差异，见证给出真实的两个索引。 |
| `src/scenario/WorldProof#report` | 将展开结果、八项累计费用、峰值和逐项完整性代入整份报告规格。通过恰好要求预算允许、全部合法补全的对应读取成功且报告正确。 |

## 前提如何成立

AP07、AP08 提供私有输入、保留谓词和阶段隔离，`src/engine/MixedChainProof#mixed_answers` 给出实际链的答案。AP11 的 `crates/reasoner/src/v4/StopProof#outcome` 决定哪些答复允许进入报告。六项查询计数加派生事实与中间行分别累计，缓冲取同时占用。真实 evaluate、verify 连接版本和 trace。独立核对采用 [报告检查器](../src/scenario/Check.lean)，不依赖相同 Rust 实现重放两次。

## 独立对照

使用一真一假、同一行出现零次与多次、重复轴值、第二世界耗尽余额、改写见证或 trace 的反例。存在外部非确定选择时须固定该选择后比较。

## 验收标识

- [错误规格](../scripts/core-cases.tsv)对应 `completions`、`duplicate_axis`。
- [单边 Rust 变体](../scripts/check-lean-source-mutants.py)包含 `decision-13`、`decision-13axis`。
- [原生复验](../scripts/check-api-regressions.py)使用 `multivalued_inputs_exact_branches_and_local_witnesses`。

[同一提交的生产证明和反例检查](core-v4-decisions.md#复验)须同时通过。
