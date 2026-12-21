# AP07 参数、VALUES 与相关子查询

输入参数是 RDF 数据，替换到查询后不得再次解释其文本。外部表按列顺序匹配，保留重复行和未绑定单元。内部列不出现在公开结果中。

适用[公共前提和 B2、B3](core-v4-audit.md#b-类可信边界)。[适配器检查](../scripts/ast-edges/src/decisions/answers.rs)与[生产决策证明](../crates/reasoner/src/parameters/TablesProof.lean)分别核对调用和提取后的语义。

| 必验定理 | 结论 |
|---|---|
| `crates/reasoner/src/parameters/TablesProof#table`、`crates/reasoner/src/parameters/TablesProof#columns`、`crates/reasoner/src/parameters/TablesProof#external_table` | 列名唯一、行宽匹配、列顺序一致才能注入。空表与含一个全未绑定行的表含义不同。 |
| `crates/reasoner/src/parameters/TablesProof#correlated_bag`、`crates/reasoner/src/parameters/TablesProof#public_only` | 每个左解单独求右侧，再按相容绑定组合和公开列投影。左解重数不能在相关求值前丢失。 |
| `crates/reasoner/src/parameters/TablesProof#optional_fallback` | 右侧没有通过连接与条件的解时保留原左解。 |

## 前提如何成立

`crates/reasoner/src/parameters/PolicyProof#table_correct`、`crates/reasoner/src/parameters/TraversalProof#visit_correct` 核对槽位和遍历。提取器检查 LATERAL 在优化和执行中的次序、外部行注入及变量恢复，`src/query/RequestProof#project_correct` 和 `src/engine/ApiProof#query_bound` 约束对外投影。查询供行、普通过滤和未修改的代数分别沿用 Q4 及 B3。

## 独立对照

外部 IRI 的拼写恰似参数槽位时仍只当数据。交换列顺序、重复列、行宽错误须拒绝。回归另覆盖嵌套相关子查询、OPTIONAL 无解和临时列隐藏。

## 验收标识

- [错误规格](../scripts/core-cases.tsv)对应 `wrong_width`。
- [单边 Rust 变体](../scripts/check-lean-source-mutants.py)包含 `decision-07`。
- [原生复验](../scripts/check-api-regressions.py)使用 `supplied_values_are_rdf_data_even_when_they_look_like_template_slots`。

[同一提交的生产证明和反例检查](core-v4-decisions.md#复验)须同时通过。
