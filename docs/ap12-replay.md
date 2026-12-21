# AP12 单个目标的证据生成与复核

以可信完整快照、独立给出的物理目标和同版有序规则为准。生成成功前用 SDK 复核，允许的步数相同时复核也须成功。搜索遇到预算错误不能据此判假。

适用[公共前提和 B1、B2、B5](core-v4-audit.md#b-类可信边界)。[适配器检查](../scripts/ast-edges/src/decisions/witness.rs)与[生产决策证明](../crates/compiler/src/v4_materialize/ReplayProof.lean)分别核对调用和提取后的语义。

| 必验定理 | 结论 |
|---|---|
| `crates/compiler/src/v4_materialize/ReplayProof#receipt`、`crates/compiler/src/v4_materialize/ReplayProof#recipe_spec`、`crates/compiler/src/v4_materialize/ReplayProof#arity` | 同时核对版本、profile、来源树和指纹，保留原始无规则快照的兼容分支。规则步不得替代断言，引用数必须等于规则体长度。 |
| `crates/compiler/src/v4_materialize/ReplayProof#replay_lines`、`crates/compiler/src/v4_materialize/ReplayProof#line_iff`、`crates/compiler/src/v4_materialize/ReplayProof#replay`、`crates/compiler/src/v4_materialize/ReplayProof#connected`、`crates/compiler/src/v4_materialize/ReplayProof#all_used`、`crates/compiler/src/v4_materialize/ReplayProof#acceptance` | 按已接受前缀重放。断言匹配文档和摘要，规则只能引用先前步骤，禁止重复事实。除末行外的每一行都被后续步骤使用，严格后向引用推出全部步骤与目标连通。 |
| `crates/compiler/src/v4_materialize/ReplayProof#generation`、`crates/compiler/src/v4_materialize/ReplayProof#sound` | 交付当且仅当候选存在并通过独立规格。对地面程序归纳，已接受的每个前提都有依据，末行推出调用方指定目标。 |

## 前提如何成立

`locate` 将图、主谓宾一起查回物理行，P2、P6、P7 区分断言与推导并提供来源。M1 给出规则编号和槽位，M5 的 `crates/compiler/src/v4_materialize/BindingProof#bind_atom_correct` 接到 `crates/compiler/src/v4_materialize/FilterProof#accepts_exactly` 和 `crates/compiler/src/v4_materialize/HeadProof#instantiate_correct`。`crates/compiler/src/v4_materialize/RdfGroundProof#readback` 约束有序实例。生成器只提供候选，新增的交付前检查不需要信任候选正确。

## 独立对照

向正确证明插入一条真实但无用的断言仍须被拒绝。过期规则、错图、伪造来源、未绑定、向前引用和预算耗尽分别复验。此处保证所交付证据的正确性，不能据一次搜索失败推断全图没有该事实，也不保证得出最短证明。

## 验收标识

- [错误规格](../scripts/core-cases.tsv)对应 `disconnected`、`reordered_recipe`。
- [单边 Rust 变体](../scripts/check-lean-source-mutants.py)包含 `decision-12`、`decision-12fp`。
- [原生复验](../scripts/check-api-regressions.py)使用 `replay_rejects_a_valid_but_unused_assertion`、`field_lineage_on_reloaded_pack_is_grounded_and_recipe_bound`。

[同一提交的生产证明和反例检查](core-v4-decisions.md#复验)须同时通过。
