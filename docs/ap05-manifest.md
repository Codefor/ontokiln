# AP05 可信 Manifest 下的交付

在原清单可信、文件读取成功且声明长度可以表示时，交付要求公开字段通过校验，实际长度、摘要和原始元数据均匹配，解码成功，且快照已完成。任意一项失败均无引擎交付。生产者身份由调用方提供，加载器不会替换成自己的版本，也不会认证签发者。

## 证明路径

[字段提取](../scripts/ast-edges/src/decisions/build.rs)和[适配检查](../scripts/ast-edges/src/decisions/manifest.rs)核对公开 JSON 字段投影、生产者和文档校验、描述与加载时的读取、原始元数据返回、失败分支和发布入口。它们要求校验、长度转换和读取错误用 `?` 传播，切片入口的绑定只收到同一切片及清单声明的数据。大文件复用同一文件句柄，K4 检查计数、摘要与结束条件，原始元数据另行比较。[K6](cost-model.md) 约束两遍读取的摘要范围。有清单时先验证完整文件与正文，解码时使用保留的文件头和实际读取的正文再次核对文件摘要。Rust 的整段匹配限定可翻译的控制流，数值与布尔运算从条件表达式提取。

| 登记定理 | 结论 |
|---|---|
| `src/artifact/InventoryProof#producer` | 检查版本 4、API 身份和生产者字段，能力列表存在时要求字符串数组 |
| `src/artifact/InventoryProof#inventory` | 长度大于零，摘要恰为 64 字节小写十六进制文本 |
| `src/artifact/InventoryProof#metadata` | 要求允许的字段、指定语义、非空 profile、完成标记和两个合法摘要 |
| `src/artifact/InventoryProof#document` | 对每一行核对非空且不重复的文档 ID、格式、文档摘要与键集合 |
| `src/artifact/BindingProof#bound_iff` | 切片路径的 P9 在 Aeneas 生成的绑定函数上给出原字节长度、摘要、解码结果与原始元数据同时相符的充要条件 |
| `src/artifact/InventoryProof#stream_bound` | 预检、计数和结束条件通过时，流式交付等价于对保留的文件头与实际解码正文作 P9 绑定。错误的二次读取摘要或原始元数据都拒绝交付 |
| `src/artifact/InventoryProof#deliver` | 适配器在任何给定的解码函数下交付指定 Pack，当且仅当上述同一份 `ManifestBinding.Binds` 成立且 Pack 已完成 |
| `src/engine/PublicationProof#publish_correct` | 发布拒绝错误和未完成快照，保留成功且已完成的 Pack |

B2 负责 JSON 的有类型转换、原始值相等和数组次序。键白名单、大小写、字符范围、可选能力数组的逐项类型和迭代器参数由语法提取器逐项固定。独立字段定理以相应原语的观测为输入。B5 负责文件观测和摘要计算。描述路径从观测取回长度、摘要和元数据，返回前执行相同的验证。未通过验证的原始 JSON、未知元数据字段或长度溢出不会进入成功分支。结构化清单允许的外围扩展不参与绑定。

此处只要求读取和比较同一份原始元数据，保留显式 null 与缺失键的区别。解码后的每个物理字段是否正确属于 AP04。不能从摘要相等推出字节相等，也不能从一份来源未知的清单推出闭包完整。

## 反例与复验

[制品测试](../tests/v4_artifact_contract.rs)覆盖冻结原包、显式 null、未知字段、合法长度与摘要配错元数据、文件替换及损坏。`empty_inventory` 拒绝允许零长度的规格。`decision-05` 改坏真实长度谓词，要求 `counter05` 和 `malformed_or_incompatible_public_fields_are_rejected` 同时失败。保留已有 P9 摘要及元数据变体。验收结果由[生产证明](../.github/workflows/pack-source-lean.yml)和[原生回归](../.github/workflows/contracts.yml)按提交重验。

## 验收标识

- [错误规格](../scripts/core-cases.tsv)对应 `empty_inventory`。
- [单边 Rust 变体](../scripts/check-lean-source-mutants.py)包含 `decision-05`。
- [原生复验](../scripts/check-api-regressions.py)使用 `malformed_or_incompatible_public_fields_are_rejected`。

[同一提交的生产证明和反例检查](core-v4-decisions.md#复验)须同时通过。
