# AP04 Pack 保存、读取与身份

给定可信构建的完整快照和兼容读者，写出后由同一不可变制品恢复相同物理行。inspect 的字节数、摘要和原始身份取自同一份内容。目标存在时不得覆盖。

适用[公共前提和 B1、B2、B5](core-v4-audit.md#b-类可信边界)。[适配器检查](../scripts/ast-edges/src/decisions/wire.rs)与[生产决策证明](../src/identity/InspectProof.lean)分别核对调用和提取后的语义。

| 必验定理 | 结论 |
|---|---|
| `src/identity/InspectProof#identifiers`、`src/identity/InspectProof#lengths` | 小端 4 字节编号、8 字节长度在可表示区间内解码回原值，读取后恰好留下后缀。 |
| `src/identity/InspectProof#bounds`、`src/identity/InspectProof#span`、`src/identity/InspectProof#dictionary` | 首尾偏移覆盖字节区。每一非空词项的右界在区内，按累积长度切片精确恢复序列并耗尽数据。 |
| `src/identity/InspectProof#same_image`、`src/identity/InspectProof#immutable`、`src/identity/InspectProof#publication` | 切片入口的读取、解码与摘要绑定同一切片。成功返回要求写入、原子安装和目录同步都成功。目录同步在安装之后若失败，完整文件可能已存在。 |
| `src/identity/InspectProof#stream_order`、`src/identity/InspectProof#stream_field_width`、`src/identity/InspectProof#stream_roundtrip` | 流式写出顺序与切片格式一致，读取按十五个区间完整还原字段字节。词项切分复用 K4 的偏移证明。底层小端原语、I/O 和解码适配器按合同使用。 |

## 前提如何成立

P4–P8 检查长度、词典、断言位、来源及帧，见 `crates/pack/src/v4/BodyProof#roundtrip`、`crates/pack/src/v4/FrameProof#verify_correct` 和 `crates/pack/src/v4/FrameProof#publish_correct`。`src/engine/RdfIdentityProof#finish_named`、`src/engine/RdfDeliveryProof#restore_fields` 连接原字段与解码。P1–P3 核对索引和读视图，`src/engine/ApiProof#rdf_save_load` 连接重载。完成位不过关不产生可读引擎。

## 独立对照

替换同一路径的制品不能拼接两个版本的身份。损坏、尾随内容、错误来源或未完成标记走拒绝分支。普通读取不判断未知生产者是否漏推，外部清单另见 [AP05](ap05-manifest.md)。

## 验收标识

- [错误规格](../scripts/core-cases.tsv)对应 `single_image`。
- [单边 Rust 变体](../scripts/check-lean-source-mutants.py)包含 `decision-04`。
- [原生复验](../scripts/check-api-regressions.py)使用 `inspect_reports_the_digest_and_raw_pack_from_one_image`。

[同一提交的生产证明和反例检查](core-v4-decisions.md#复验)须同时通过。

K2 的 `crates/pack/src/v4/SpaceCostProof#wire_exact` 另核对 Pack 正文字节数。详见[成本模型与前提](cost-model.md)。

受控保存先核对完整文件字节上限并检查取消和期限。K28 的 [Pack 保存证明](../crates/pack/src/v4/SaveControlProof.lean)覆盖等额边界、准备窗口和安装与同步结果。生产检查固定已加载 Pack 的适配器、各检查的位置及错误传递。原生回归在两条编码路径的每个检查处停下，确认临时文件清理、旧目标保留和正常字节，还独立触发安装后目录同步失败。定理使用文件系统动作的结果作为输入。
