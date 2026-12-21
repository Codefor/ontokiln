# AP10 违规报告的来源标注

给定同一份经验证的 Pack、已作用域化的 Shape 定义和 AP09 返回的违规行，来源标注保留原行及其顺序。直接边和比较边只能关联准确的物理行。拥有相同 SPO 的两张图仍各自保留图名、断言位和来源。定义文档可以来自多个文件。推导事实没有直接来源，不因此编造说明。

## 从真实入口到规格

[提取器](../scripts/ast-edges/src/decisions/trace.rs)检查 `validate`、`matches`、`definition_documents` 和 `reference` 的语句块。它读取来源字段、回退策略、匹配参数和两个文档编号前缀，固定校验失败向上传播、单次遍历、报告写回、定义查询视图及目录生成。外部图构建时，每个已定域的主语在三元组去重前登记文档。提取受限于这些控制流，不接受替换成另一种实现。

[登记证明](../src/engine/EdgeProof.lean)将已匹配的分支解释为对有类型的报告行、物理行和定义集合的操作。生成模块的关键参数与复核结果如下。

| 定理 | 核对的行为 |
|---|---|
| `src/engine/EdgeProof#select_terms` | 有明确主语时优先使用它。比较值缺失时复用原 RDF 词项 |
| `src/engine/EdgeProof#status` | 缺失值、非直接路径、无匹配与有匹配互斥，各有充要条件 |
| `src/engine/EdgeProof#closed_missing` | 明确主语无词典编号时，不回退到焦点，也不作为通配符 |
| `src/engine/EdgeProof#physical`、`src/engine/EdgeProof#exact_edge` | 对所有行逐一筛选，保持行的其余字段和重数 |
| `src/engine/EdgeProof#attribution`、`src/engine/EdgeProof#comparison` | 给定物理行属于直接边或比较边的返回集合，当且仅当主语、直接谓词和对象均解析到该行的编号 |
| `src/engine/EdgeProof#local_identity` | 外部 Shape 与 Pack 的同号文档不相等。同一命名空间中，编号相同才是同一引用 |
| `src/engine/EdgeProof#external_sources`、`src/engine/EdgeProof#embedded_sources` | 外部定义取同主语出现的每个文档，内置定义只取断言行实际来源。集合按成员比较 |
| `src/engine/EdgeProof#preserves` | 删除附加标注后得到原始违规列表，顺序和重复行均保留 |

来源表以 P2、P6、P7 的合法 Pack 查找、物理行断言位和有序文档索引为基础。匹配使用 Closure，内置定义只查 Asserted。根据物理行号读取来源，定义缓存按作用域化主语取值。集合去重依赖标准容器，目录键由提取的前缀和标准十进制下标组成，值为相应输入表的文档字段。B2、B4 分别约束词项和 JSON 编解码、校验库的上游输出。AP09 仍负责从原始图到违规行及输入作用域的正确性，AP04 负责重载到有效 Pack。这里的结论只覆盖在这些输入之上附加来源，不包含规则证明或错误的上游结果纠正。

## 反例和复验

[原生回归](../tests/v4_shacl.rs)用两个图中相同的 SPO、拼写相近的不同文字、两份外部 Shape 文件、闭合形状的值节点、计算结果和非直接路径对照。另有 `wrong_value` 独立断言及以下 Rust 单边变体。

| 变体 | 应拒绝的修改 |
|---|---|
| `decision-10` | 将对象匹配改成通配 |
| `decision-10focus` | 忽略明确主语，始终查焦点 |
| `decision-10tag` | 两类文档复用同一键前缀 |

[生产证明](../.github/workflows/pack-source-lean.yml)要求三个变体均通过提取和编译后在各自反例处失败。[原生回归任务](../.github/workflows/contracts.yml)检查对应测试在原版与恢复后均通过，变体执行时失败。

## 验收标识

- [错误规格](../scripts/core-cases.tsv)对应 `wrong_value`。
- [单边 Rust 变体](../scripts/check-lean-source-mutants.py)包含 `decision-10`、`decision-10focus`、`decision-10tag`。
- [原生复验](../scripts/check-api-regressions.py)使用 `traced_reports_keep_definition_scopes_and_exact_physical_sources`、`traced_closed_shapes_use_the_value_subject_and_paths_do_not_fake_edges`。

[同一提交的生产证明和反例检查](core-v4-decisions.md#复验)须同时通过。
