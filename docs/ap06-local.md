# AP06 本地 SELECT 与 ASK

限定本地 SELECT 与 ASK、固定视图和确定性选择。SELECT 比较公开列、RDF 词项、未绑定和重数，ASK 比较存在性。只有稳定全序才比较返回顺序。

适用[公共前提和 B2、B3](core-v4-audit.md#b-类可信边界)。[适配器检查](../scripts/ast-edges/src/decisions/answers.rs)与[生产决策证明](../src/query/LocalProof.lean)分别核对调用和提取后的语义。

| 必验定理 | 结论 |
|---|---|
| `src/query/LocalProof#admission`、`src/query/LocalProof#operators` | 检查查询类别、数据集、原文本和需要复核的展开文本。限定名中的局部词段与远程操作符分开处理。 |
| `src/query/LocalProof#facets`、`src/query/LocalProof#integer_operations` | 识别出的整数按五种整数类型的符号限制准入。已识别整数的加、减、乘按数学整数计算，结果不受机器字长截断。 |
| `src/query/LocalProof#default_once`、`src/query/LocalProof#delivered`、`src/query/LocalProof#serialize` | 默认图各 SPO 仅一次，命名图保留图名。基本图模式在等价供行下保持 SELECT 多重集和 ASK。行迭代出错时不得交付成功前缀。 |

## 前提如何成立

`src/query/RequestProof#local_correct` 约束词元检查，词法扫描适配器固定注释、引用、IRI、转义与变量边界。P2、P3 和 `src/engine/IndexedDeliveryProof#routed_delivery` 提供视图与索引供行的置换条件。`EngineV4::execute_bound_overlay` 将实际变量和流交给结果序列化。对超出原生整数宽度的值，核对类型前缀、BigInt 解析、比较及按 xsd:integer 词法返回。通用代数以 B3 规定的未改动部分为界。

## 独立对照

多图共享一条 SPO、不同图名、未绑定、超宽整数、伪装为 SERVICE 的限定名和实际外部读取分别对照。外部读取必须被拒绝，不能将合法限定名一起拒绝。无稳定次序的分页不承诺同一子集。

## 验收标识

- [错误规格](../scripts/core-cases.tsv)对应 `external_io`。
- [单边 Rust 变体](../scripts/check-lean-source-mutants.py)包含 `decision-06`。
- [原生复验](../scripts/check-api-regressions.py)使用 `local_query_distinguishes_prefixed_names_from_remote_operators`。

[同一提交的生产证明和反例检查](core-v4-decisions.md#复验)须同时通过。

K1 的 `crates/pack/src/v4/matching_kernel/SearchCostProof#repeated` 约束给定绑定查找序列的索引工作量。详见[成本模型与前提](cost-model.md)。
