# AP01 规则展开、最小闭包与构建交付

四种 profile 只接受声明的组合。普通入口和计时入口对相同有序输入给出相同物理事实、断言位与来源，计时值不参与相等。未知 profile、无规则模式下附加用户规则、非法规则或可达的非法头必须拒绝。

适用[公共前提和 B1、B2、B5](core-v4-audit.md#b-类可信边界)。[适配器检查](../scripts/ast-edges/src/decisions/program.rs)与[生产决策证明](../crates/compiler/src/v4_materialize/ProfileSeedProof.lean)分别核对调用和提取后的语义。

| 必验定理 | 结论 |
|---|---|
| `crates/compiler/src/v4_materialize/ProfileSeedProof#profiles`、`crates/compiler/src/v4_materialize/ProfileSeedProof#user_rules`、`crates/compiler/src/v4_materialize/ProfileSeedProof#templates` | 逐项核对准入列表、两条构建路径的守卫、内置规则头、体顺序与过滤条件。以变量改名后的签名对照独立模板。 |
| `crates/compiler/src/v4_materialize/ProfileSeedProof#extensions`、`crates/compiler/src/v4_materialize/ProfileSeedProof#list_edges`、`crates/compiler/src/v4_materialize/ProfileSeedProof#step`、`crates/compiler/src/v4_materialize/ProfileSeedProof#list_guard`、`crates/compiler/src/v4_materialize/ProfileSeedProof#list_spec` | 列表从物理默认图读取，逐步检查空白节点、未访问、长度上限 16 和唯一 first/rest。空链拒绝，逆向成员交换端点并检查资源条件。 |
| `crates/compiler/src/v4_materialize/ProfileSeedProof#seed`、`crates/compiler/src/v4_materialize/ProfileSeedProof#variable_and_fixed` | 固定谓词的索引并集包含头与体。遇到变量谓词保留全部输入，稠密优化不删除所需断言。 |
| `crates/compiler/src/v4_materialize/ProfileSeedProof#no_invalid_head`、`crates/compiler/src/v4_materialize/ProfileSeedProof#published` | 非完成状态不得组装结果。成功仅追加不属于断言集的推导，仍为最小闭包。 |

## 前提如何成立

C1–C4 将冻结数据映射到统一词典与来源列。`crates/compiler/src/v4/RdfSourceProof#compact_sources` 给出分组来源。M1–M6 对正规化程序核对准入、绑定、过滤、实例化。M7 的 `crates/compiler/src/v4_materialize/RdfSaturationProof#checked_exact` 与 `src/engine/RdfKernelProof#pipeline` 提供上表最后一步所需的饱和结果。无规则路径直接组装断言。计时回调只接收阶段，`BuildMeter::finish` 将相同 Pack 送入 `src/engine/PublicationProof#publish_correct` 对应入口。

## 独立对照

对照含仅作规则头的显式谓词和跨文档递归链。将唯一边判断取反会拒绝合法链。将未知 profile 当作有效、遇到无效头仍发布也违反成功和失败两侧规格。

## 验收标识

- [错误规格](../scripts/core-cases.tsv)对应 `profiles_exact`、`list_branch`。
- [单边 Rust 变体](../scripts/check-lean-source-mutants.py)包含 `decision-01`、`decision-01list`。
- [原生复验](../scripts/check-api-regressions.py)使用 `public_build_and_compile_materialize_paths_keep_the_same_complete_pack`、`property_chain_lists_across_documents_retain_full_recursive_closure`。

[同一提交的生产证明和反例检查](core-v4-decisions.md#复验)须同时通过。
