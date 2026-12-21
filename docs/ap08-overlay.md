# AP08 请求内派生与隔离

按顺序执行最多 32 个派生阶段。每次访问消耗行额度，只有新事实消耗不同事实额度。临时 SPO 只叠入本请求默认图。

适用[公共前提和 B2、B3](core-v4-audit.md#b-类可信边界)。[适配器检查](../scripts/ast-edges/src/decisions/answers.rs)与[生产决策证明](../src/engine/ReservationProof.lean)分别核对调用和提取后的语义。

| 必验定理 | 结论 |
|---|---|
| `src/engine/ReservationProof#reservation`、`src/engine/ReservationProof#chain_length`、`src/engine/ReservationProof#valid_triple` | 限制资产数、主语和谓词类型。对保留谓词先拒绝后去重，防止用重复事实绕过。 |
| `src/engine/ReservationProof#stages`、`src/engine/ReservationProof#fresh_scope` | 连续阶段的增量之和等于首尾差。不同模板命名空间的空白节点不会合并。 |
| `src/engine/ReservationProof#matches_request`、`src/engine/ReservationProof#isolated` | 单步与链式共用请求语义，成功保持具名图不变。任一阶段错误中断整个请求。 |

## 前提如何成立

`src/engine/ChargeProof#batch_exact` 提供逐行扣费和首错，`src/engine/TemplateProof#fresh_answers` 保证模板按解实例化。`src/engine/MixedChainProof#mixed_answers` 与 `src/engine/IsolationProof#derive_correct` 将 SELECT、CONSTRUCT 的混合结果交到新的请求局部状态。引擎持有的基础快照只读。受控入口还须通过 [AP11](ap11-controlled.md)。

## 独立对照

重复行、不同模板间同名的空白节点、失败后再次查询及只在另一请求可见的事实分开对照。将保留谓词检查改到错误列时，写入必须被独立测试识别。

## 验收标识

- [错误规格](../scripts/core-cases.tsv)对应 `reserved_write`。
- [单边 Rust 变体](../scripts/check-lean-source-mutants.py)包含 `decision-08`。
- [原生复验](../scripts/check-api-regressions.py)使用 `scenario_rejects_reserved_writes_before_deduplication`。

[同一提交的生产证明和反例检查](core-v4-decisions.md#复验)须同时通过。
