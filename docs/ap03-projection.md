# AP03 冻结源的选择性投影

只使用显式源。跨文档类型可以使另一文档中的主语入选。同一文档的同一 SPO 只输出一次，跨文档出现保留各自文档号。投影不返回物理图列。

适用[公共前提和 B2](core-v4-audit.md#b-类可信边界)。[适配器检查](../scripts/ast-edges/src/decisions/projection.rs)与[生产决策证明](../crates/compiler/src/v4/ProjectionProof.lean)分别核对调用和提取后的语义。

| 必验定理 | 结论 |
|---|---|
| `crates/compiler/src/v4/ProjectionProof#selection`、`crates/compiler/src/v4/ProjectionProof#metadata`、`crates/compiler/src/v4/ProjectionProof#type_projection`、`crates/compiler/src/v4/ProjectionProof#one_per_document` | 将全部类型行按类汇合，再同时满足谓词、可选对象和类型条件。按文档和 SPO 去重，单类型情形与产品投影相同。 |
| `crates/compiler/src/v4/ProjectionProof#pair_spec`、`crates/compiler/src/v4/ProjectionProof#selected_relations`、`crates/compiler/src/v4/ProjectionProof#first_relation` | 入选主语保留所选关系。成员即使不是入选主语也要访问，回退关系按每一主谓对取有序文档中首个值。 |
| `crates/compiler/src/v4/ProjectionProof#budgets`、`crates/compiler/src/v4/ProjectionProof#no_partial` | 局部和合并阶段的六处限额均须通过。词典编号有上界，任一选中项无法转换时收集失败。 |

## 前提如何成立

`crates/compiler/src/v4/blank_scope/WalkProof#scoped_at_both_entries` 保证输入的空白节点作用域。`crates/compiler/src/v4/RdfDictionaryProof#allocated_dictionary` 约束词项编号。投影适配器单独核对字典构建和字面量的类型、语言与方向字段，错误通过 Result 传播。未选择的三元组词项不触发选中项转换。

## 独立对照

用先出现元数据、后出现类型声明的两个文档复验，兼查同名空白节点、无关主语、受限输出和不支持的词项。将对象与类型条件改成任选其一或跳过已选择主语都会改变输出。

## 验收标识

- [错误规格](../scripts/core-cases.tsv)对应 `cross_type`、`include_subject`。
- [单边 Rust 变体](../scripts/check-lean-source-mutants.py)包含 `decision-03`、`decision-03pair`。
- [原生复验](../scripts/check-api-regressions.py)使用 `v4::tests::subject_type_filters_use_late_types_and_keep_scoped_blank_nodes`。

[同一提交的生产证明和反例检查](core-v4-decisions.md#复验)须同时通过。
