# Core v4 生产代码证据

[业务验收表](core-v4-audit.md)保留 7 项承诺和 16 项合同。AP15 的[独立全量核对](ap15-rebuild.md)已有单独的生产证明。下表补充其余 15 项的本次证据。某一行的局部定理成立，仅支持该行第三列的结论。

| 合同 | 生产证明 | 本次可核对的决策 | 整项结论或尚需证明的部分 | 变体命中的原生测试 |
|---|---|---|---|---|
| AP01 | [ProfileSeedProof](../crates/compiler/src/v4_materialize/ProfileSeedProof.lean) | 四种 profile 的准入列表、无规则模式拒绝用户规则、相关谓词即使只在头部也不被稀疏过滤丢弃 | 全部规则模板、属性链展开、变量谓词和失败到发布的组合 | `public_build_and_compile_materialize_paths_keep_the_same_complete_pack` |
| AP02 | [PrefixProof](../crates/compiler/src/v4/PrefixProof.lean) | 按绝对文档位置并行解析，按输入顺序返回第一个错误。冻结和追加等价于合并处理 | [已证范围](ap02-prepared.md) | `invalid_sources_keep_first_source_error_and_existing_rule_admission` |
| AP03 | [ProjectionProof](../crates/compiler/src/v4/ProjectionProof.lean) | 跨文档合并类型表的位置、对象与类型条件的交集、六处局部与全局上限 | 词项转换、关系首条保留、最终文档去重与所有失败路径 | `v4::tests::subject_type_filters_use_late_types_and_keep_scoped_blank_nodes` |
| AP04 | [InspectProof](../src/identity/InspectProof.lean) | inspect 仅打开一次。解码和摘要取自相同字节，词项边界及尾部长度检查 | 全部物理字段解码、索引装配及不可覆盖保存 | `inspect_reports_the_digest_and_raw_pack_from_one_image` |
| AP05 | [InventoryProof](../src/artifact/InventoryProof.lean) | 公开清单经过验证，原始元数据绑定与完成标记共同决定交付 | [已证范围](ap05-manifest.md) | `malformed_or_incompatible_public_fields_are_rejected` |
| AP06 | [LocalProof](../src/query/LocalProof.lean) | 本地词元判定、数据集准入、识别为整数后本地补丁的加减乘 | 词元生成、求值分派、数值转换、三视图答案和结果序列化 | `local_query_distinguishes_prefixed_names_from_remote_operators` |
| AP07 | [TablesProof](../crates/reasoner/src/parameters/TablesProof.lean) | VALUES 宽度、列唯一性与有序列匹配。检查 LATERAL 重排使用左侧输出作用域 | 相关求值、可选联接、公开列和所有重数 | `supplied_values_are_rdf_data_even_when_they_look_like_template_slots` |
| AP08 | [ReservationProof](../src/engine/ReservationProof.lean) | 派生链长度和保留谓词保护，使用事实的谓词列判定 | 全链空白节点、覆盖层与累计预算的组合 | `scenario_rejects_reserved_writes_before_deduplication` |
| AP09 | [SiblingsProof](../src/shacl/SiblingsProof.lean) | 选中属性时兄弟依赖触发条件，核对父属性与兄弟 Shape 的遍历参数 | 递归依赖图、外部 Shape、路径、缓存和错误传播 | `selected_property_keeps_native_sibling_constraints` |
| AP10 | [EdgeProof](../src/engine/EdgeProof.lean) | 匹配全部三个词项并保持每条物理行。核对图、断言位和来源共用行号 | [已证范围](ap10-provenance.md) | `traced_reports_keep_definition_scopes_and_exact_physical_sources` |
| AP11 | [StopProof](../crates/reasoner/src/v4/StopProof.lean) | 预算等号边界、有限上限内计数不溢出、停止后结果不可见 | 探针调用是否完整、并发停止、缓冲释放及诊断透明性 | `inner_scans_cannot_publish_partial_aggregates_or_false_negatives` |
| AP12 | [ReplayProof](../crates/compiler/src/v4_materialize/ReplayProof.lean) | 文档与摘要、步数上限、使用标记。在引用严格后向时，每个非末尾步骤被使用可推出全部步骤连通 | 标记与引用关系的生成、所有绑定和规则、搜索及回执 | `replay_rejects_untrusted_sources_bindings_and_disconnected_or_circular_steps` |
| AP13 | [WorldProof](../src/scenario/WorldProof.lean) | 世界数上限、缺席补全的最小重数、任意多个世界共享单项预算。核对六个扣费字段和回放仅去掉 metrics | 注入、每个世界实际费用、见证和报告拼装 | `multivalued_inputs_exact_branches_and_local_witnesses` |
| AP14 | [ReuseProof](../crates/compiler/src/v4_materialize/ReuseProof.lean) | 四个命中字段和重读摘要、规则变化回退、删除分支。对已重映射的地面规则证明稳定传播后局部重算恢复最小闭包 | 词典重映射、变更集合完整性、地面规则与运行程序、插入首轮和来源 | `error_paths_and_relative_iris_do_not_trust_an_apparent_hit` |
| AP16 | [DeltaProof](../src/diff/DeltaProof.lean) | 按键统计有符号差额与独立逐次消除模型相等，样例依剩余额度截取，比较要求两侧完整 | 词项规范化、全表遍历、三视图归并、身份与可选校验报告 | `differences_bind_recipes_and_preserve_transitions` |

## 证据边界

[受限提取器](../scripts/ast-edges/src/decisions.rs)用 syn 读取实际函数。只接受明确列出的操作、字面值和输入。命中的条件表达式翻译为布尔运算、比较、自然数或整数运算。对少数固定语句块同时核对周围调用，匹配失败时中止。CI 上传生成的 `DecisionRust.lean`。例如 AP14 的 `reuse` 读取旧文档及本次输入的 ID、格式、摘要和可选基址，字符串相等按值判断，None 与空字符串有区别。AP16 从两侧遍历提取符号，Lean 将每个键的差额和独立的逐次消除模型比较。

循环和回调没有通用的 Rust 翻译。固定结构用受限解释处理，库操作按其规格给出观测。字段选择、控制流中检查过的语句与未检查的调用要区分。比如 AP06 的整数定理只约束已识别整数的运算，不能推出所有表达式都能正确识别整数。AP14 的定理针对地面规则，要求新旧断言的差异都已标记并且保留集已重映射。在末轮传播集合大小不变时，由集合只增不减推出每条干净规则的前提也干净。再从 M7 的最小闭包定理推出部分重算正确。没有把已经得出正确结果当作前提。

AP04 修正了两次打开同一路径的竞争窗口。原子替换文件可能让旧包的元数据配上新包摘要。现在读取一次并把同一切片传给解码和摘要操作。原生测试验证替换前后与损坏输入。两次读取之间的竞争由提取器对整个读取函数及参数的检查排除。调用方仍需遵守不可变制品约定。

## 复验

1. 在[生产工作流](../.github/workflows/pack-source-lean.yml)的固定 Lean 环境中运行 `scripts/check-lean-decisions.sh`。新增 57 个必需定理，归到已有源码合同。检查器核对编译后的命题、依赖和对捕获模块的引用。
2. [独立规格](../src/engine/ContractDecisions.lean)与[命名断言](../src/engine/DecisionCases.lean)由 Lake 构建。每个 AP 对应一个可以编译的错误规格，必须在指定断言失败。
3. [Rust 变体](../scripts/check-lean-source-mutants.py)的编号为 `decision-NN`，与表中 AP 的两位数字相同。AP10 另有 focus 和 tag 两个带后缀的变体。每个变体都要生成可编译的 Lean，并在对应 `counterNN` 处得到确切的反例。[原生检查](../scripts/check-api-regressions.py)再要求同一 Rust 修改可编译，对应测试修改前通过、修改后失败、恢复后通过。
4. 规格和变体覆盖的是明确的错误类型。AP12 另构造两条分别有效的断言，使单独删除连通检查就会错误放行。重复行、错误绑定或无效来源不能代替这个反例。
