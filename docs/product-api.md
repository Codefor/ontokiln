# OntoKiln Core v4 的产品 API 语义

调用方给出一版本体和规则。构建、保存重载、增量重建走不同路径时，调用方应该看到哪些相同的答案？如果一次调用失败，哪些结果不能交付？

这里以 [`ontokiln-core/v4`](../src/identity.rs) 的可观察行为为单位。Release 标签、Cargo 实现版本和 Pack 格式分别记录。入口包括 [13 个 Engine 方法](../scripts/engine-api.txt)、28 个选定的适配与编译入口。14 个运行时能力标识全部映射到[产品清单](../scripts/product-api.tsv)。增量重建等能力即使未单列为能力标识，也有独立义务。

## 如何读覆盖率

- **产品模型和样例对照**。9 组产品能力共 16 项登记义务。每项都要求有 Lean 定理、一次真实 SDK 对照及能被拒绝的错误观察。计入条件是这三项检查均通过。每个编号的量化范围和前提见下表。
- **生产 Rust 源码证明**。[30 项核心合同](core-coverage.md)单独统计。它们证明提取出的代码段，包含对 13 个入口的调用检查。下表的模型定理不会增加这个计数。
- **完整生产路径**。尚不能给出端到端源码覆盖率。各模型从已解析的类型化数据或实际观测的事件出发。JSON 解码、样例与输入的对应、外部解析器、求值器及物理资源测量仍有信任边界。通过样例不能推断每个 Rust 分支都与模型等价。

## 从 API 到可验证的承诺

| 编号 | 调用 | Lean 验证的承诺 | 仍需依赖或仅做样例对照的部分 |
|---|---|---|---|
| AP01 | `build`、`delivery::build` | 成功时每个物理四元组恰好一次，完整对应正向规则的逻辑后果。显式性和来源精确对应输入。非法程序或可触发的非法规则头被拒绝 | 解析后、限定的 Datalog 规则。解析、profile 展开和计时另验 |
| AP02 | `prepare_sources`、`build_prepared` | 已按文档划分空白节点的冻结前缀与追加输入合并，成功与失败都和共同编译一致 | 文件冻结、摘要、命名和 I/O 由 C1、C2 及原生测试约束 |
| AP03 | `PreparedSources::project` | 指定谓词和显式类型的直接元数据有且仅有满足条件的来源。类型可在另一份文档中 | 参考模型保留图名，SDK 对照按文档投影 SPO。关系筛选、其他过滤组合和内存上限另验 |
| AP04 | `save_pack`、`load_pack`、`from_pack`、`pack`、`identity` | 字典和文档表可完整编码时，逻辑快照往返保留事实、来源及所有针对同一快照的纯观察。未完成标记阻断发布 | 可信生产者及原字节交付。文件系统、并发写入、版本字符串和摘要计算另验 |
| AP05 | `artifact`、`load_pack_with_manifest` | 在给定解码和摘要函数下，同一文件的长度、摘要、元数据及完成标记必须共同通过 | Manifest 来源可信。结构合法本身不能证明没有漏推 |
| AP06 | `query` | 三视图按四元组区分显式与推导，默认图为去重 SPO 并集。重排物理行保持基本图模式的 SELECT 多重集和 ASK 答案 | 支持的代数片段，不推及任意 SPARQL 文本和无稳定次序的分页 |
| AP07 | `query_bound`、LATERAL | 初始绑定参与匹配。VALUES 检查列唯一性和行宽，保留重复行，未绑定值不引入绑定。相关右侧按当前左解求值，结果只含公开投影。基本图模式保留解的重数 | 外部优化器的通用等价性、参数词法解析另验 |
| AP08 | `derived_query`、`query_with_derived` | 有序链要全部成功并满足阶段数、行数和不同事实预算。请求临时图不改变具名图读取 | 模型以不可变输入图和纯派生阶段为前提。真实临时状态隔离由 E2 和前后查询对照 |
| AP09 | `validate`、`validate_shape_sources` | 目标展开或任一焦点执行失败，整份报告失败。成功保留每个作业的覆盖项和所有去重违规 | 以选定的 Shapes 作业及逐项求值为输入。完整 Shapes 解析和第三方约束另验 |
| AP10 | `provenance::validate` | 直接边的来源必须同时匹配类型化 SPO、物理图和该四元组的来源文档 | 路径表达式、报告局部编号与 Shape 定义文档接线另验 |
| AP11 | `controlled` 三个入口 | 完整结果等于相同输入的普通答案。首个超限、超时或取消阻止交付。仅显式允许的 SELECT 可交付标记截断的前缀。分析只接收完整结果 | 以实际观察的需求序列为前提。累计计数、峰值采集、时钟、线程和停止延迟另验 |
| AP12 | `Recipe`、`Explainer` | 在可信新输入上复核通过的证据，目标及每个中间事实都在正确快照内。引用只能指向有效前提 | 证据复核不保证搜索完备，也不能证明其他事实没有漏推。真实证据接入限支持的词项和规则 |
| AP13 | `scenario::evaluate`、`verify` | [整份报告](analysis-v1.md#用-lean-独立核对条件推演)含所有补全、次数范围、确定性和有效见证。影响输入构成最小充分集合 | 有限笛卡尔积。独立答案表要忠实。原生重放还负责版本和 trace |
| AP14 | `rebuild`、`rebuild_observed` | 从新版完整输入重新饱和时，复用事实全部由新版蕴含，当且仅当所得闭包与全量相同。在此条件下发布或拒绝一致，重载保留来源、三视图的基础查询和直接属性最小计数 | 生产缓存筛选、依赖分区和调度尚未证明总能满足此条件 |
| AP15 | `verify_rebuild` | 对比元数据、词典和全部有序逻辑行，含断言位、来源，等价于该逻辑快照上所有纯观察一致 | 完整的解码输入、元数据映射及 Rust 比较循环另验。只核对总数不够 |
| AP16 | `diff::compare`、`compare_files`、`compare_answers` | 按方向计算多重集差。计数始终完整，样例上限只约束样例。增删均为零当且仅当多重集相等。另核对返回顺序。缺失任一侧完整结果则拒绝 | 以规范化的两侧观察为前提。按视图、文档、规则、查询和违规接线，以及 ASK 变化，用真实样例核对 |

## 贯穿两版的一个反例

旧版有 `a base x`、`a base y`、`b base x`。规则由 `base` 推出 `linked`。另一个来源重复声明了 `a base x`，还在具名图中保存一份。新版撤回两条旧断言，加入 `c base y`，并把 `a linked x` 直接声明为显式事实。

| 观察 | 旧版 | 新版 |
|---|---|---|
| 闭包查询 `SELECT ?s WHERE { ?s <urn:linked> ?o } ORDER BY ?s` | a、a、b | a、c |
| 仅推导视图同一查询 | a、a、b | c |
| a 的 linked 至少两个值 | 通过 | 一项违规 |
| 允许复用原来的 `a linked y` | 证据有效 | 前提已撤回，不能保留 |

因此推导视图删掉三行，闭包查询只删掉两行。即使每个方向只展示一个样例，两者的计数也不能相同。仅比较集合会漏掉 a 的一次变化。仅比较闭包则会漏掉另一条 a 的显式性变化。

[构建与复用](../src/engine/Product.lean)给出 `reuse_iff` 的充要条件。`replay_safe` 表明用新输入复核每一条复用证据足以满足条件。它是证明条件的一种方式，生产引擎无需为每次重建运行 Lean。`rebuild_delivery` 将该条件一直连接到重载后的读取。其他入口见[查询与校验](../src/engine/ReadContract.lean)、[受控交付](../src/engine/Control.lean)、[差异](../src/diff.lean)和[条件推演](../src/scenario/Contract.lean)。

## 在本地复核

```bash
lake build
lake build ontokiln-check-product ontokiln-check-scenario
cargo doc --locked --no-deps --lib
cargo build --locked --example product_api --bin ontokiln
python3 -B scripts/check-product-api.py --rust-mutants
python3 -B examples/scenarios/test_contract.py
```

[SDK 样例](../examples/product_api.rs)生成六条旧版路径和四条新版路径的观测。[独立预期](../src/engine/ProductCases.lean)从手写数据与规则求值，[离线对照](../examples/CheckProduct.lean)读取原始日志。该命令只处理此处的公开样例。普通 SDK 和 CLI 无需安装 Lean。

[CI 检查](../scripts/check-product-api.py)核对能力标识、Engine 清单、七个适配模块的公开自由函数和选定的关联入口。修改单个答案后，必须被同一检查器拒绝。另在临时目录逐一改坏 Rust 的差异计数、截断状态、增量规则传递和来源字段，要求成功构建并命中指定错误。独立的场景任务检查 ASK 错误确定性。

CI 还核对本页的编号，并与目标分支比较，禁止静默删除既有入口、能力和定理绑定。扩展产品时先写明哪一项可观察结果会变，保留正例和反例，再扩充清单、定理及真实调用。新模块、已有方法新增参数语义和外部回调的保证范围需要人工评审。生产路径的新增提取义务仍按[原有覆盖规则](core-coverage.md)登记。
