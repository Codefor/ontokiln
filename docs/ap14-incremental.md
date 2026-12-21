# AP14 六种增量路径与全量等价

以可信且已经完成的旧包和完整新版有序输入为起点。旧包只提供可复用信息，不决定新版的语义。成功时比较新版物理事实、断言位与来源。无需启用 AP15 才能使用这里的推论。

适用[公共前提和 B1、B2、B5](core-v4-audit.md#b-类可信边界)。[适配器检查](../scripts/ast-edges/src/decisions/adapters.rs)与[生产决策证明](../crates/compiler/src/v4_materialize/ReuseProof.lean)分别核对调用和提取后的语义。

| 必验定理 | 结论 |
|---|---|
| `crates/compiler/src/v4_materialize/ReuseProof#hit`、`crates/compiler/src/v4_materialize/ReuseProof#documents`、`crates/compiler/src/v4_materialize/ReuseProof#assertions`、`crates/compiler/src/v4_materialize/ReuseProof#remap` | 按位置检查 ID、格式、预期摘要和基址并重读核验。命中只恢复显式来源，缺失具名图的编号不得当作默认图。 |
| `crates/compiler/src/v4_materialize/ReuseProof#unchanged_recipe`、`crates/compiler/src/v4_materialize/ReuseProof#mark_changes`、`crates/compiler/src/v4_materialize/ReuseProof#first_delta`、`crates/compiler/src/v4_materialize/ReuseProof#insertion` | 规则变化回退全量。规则不变时区分删除、显式晋升和真正新增。无删除时旧闭包已完成旧旧联接，首轮仅需新增的相关事实。 |
| `crates/compiler/src/v4_materialize/ReuseProof#fixed`、`crates/compiler/src/v4_materialize/ReuseProof#affected`、`crates/compiler/src/v4_materialize/ReuseProof#sweep_grows`、`crates/compiler/src/v4_materialize/ReuseProof#deletion`、`crates/compiler/src/v4_materialize/ReuseProof#rederive`、`crates/compiler/src/v4_materialize/ReuseProof#partition_result` | 删除时从变化谓词出发只增不减，变量体谓词保守激活。稳定一轮后干净头不会依赖脏前提。对任意地面实例，仅保留干净结果并重新饱和受影响规则，推出完整程序的最小闭包。 |
| `crates/compiler/src/v4_materialize/ReuseProof#physical` | 两个最小闭包互相包含。用同一份新版断言和文档出现表渲染每个事实时，显式性与来源也相同。 |

## 前提如何成立

`crates/compiler/src/v4/RdfRemapProof#encoded_rows` 和 `crates/compiler/src/v4/RdfSourceProof#compact_sources` 提供统一编号与新版来源。无规则直接输出断言。规则改变、变量头或全部规则受影响时用 AP01 全量构建，禁止复用旧推导。无变化、纯插入在同一恢复路径运行。部分重推用 M6 的正向规则和 `crates/compiler/src/v4_materialize/RdfSaturationProof#checked_exact`。旧图和新版用共同词项空间描述，变更后已不存在的编号不能恢复为物理行。非法输入不从命中路径跳过校验。

## 独立对照

[双文档全转移测试](../tests/v4_acceptance.rs)从 256 个状态独立计算最小闭包，核对 65,536 个有序版本对，覆盖闭包不变、插入、删除后全量和局部重推。[六模式回归](../tests/v4_incremental.rs)还核对仅断言、规则变更、循环自证、替代证明、基址变化与同名空白节点。

## 验收标识

- [错误规格](../scripts/core-cases.tsv)对应 `changed_base`。
- [单边 Rust 变体](../scripts/check-lean-source-mutants.py)包含 `decision-14`。
- [原生复验](../scripts/check-api-regressions.py)使用 `error_paths_and_relative_iris_do_not_trust_an_apparent_hit`。

[同一提交的生产证明和反例检查](core-v4-decisions.md#复验)须同时通过。
