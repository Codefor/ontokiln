# OntoKiln 核心 Lean 覆盖口径

按核心行为合同计数，不按 Rust 行数、Lean 文件数、定理数或用例数。下表各项组成当前分母。CLI、日志、基准脚本及第三方库内部实现不计入。调用第三方库的行为仍在对应合同中保留，不能因为依赖是外部的就自动算作完成。

「源码」指该行所列合同已由当前生产 Rust 的提取结果与独立规格连上，经 CI 重验。只证明子步骤为「部分」，只有独立 Lean 数学模型为「模型」，仅有 Rust 测试或语料回归为「无」。只有「源码」项计入分子。一个合同只计一次，例如匹配里的索引选择不会另计。

以相同口径回看 `b9bc804`，源码合同为 **9/30（30.0%）**。M2、P5、M6 和 M7 加入后为 **13/30（43.3%）**。连上 C2 空白节点隔离、P6 断言位图与 P7 来源表验收后为 **16/30（53.3%）**。连上 P9 Manifest 与 Pack 字节绑定后为 **17/30（56.7%）**。连上 C1 冻结 RDF 读入后为 **18/30（60.0%）**。补齐 M1 的批量准入、词项规范化与规则编译，以及 M3 的哈希桶适配器后为 **20/30（66.7%）**。Q2 词项与请求合并、Q4 Dataset 供行加入后为 **22/30（73.3%）**。加入 S4 的 SHACL 报告汇总后为 **23/30（76.7%）**。连上 C3 的编译编号和来源合并后为 **24/30（80.0%）**。加入 E2 的缓存与请求隔离后为 **25/30（83.3%）**。加入 S2 目标和视图选择后为 **26/30（86.7%）**。加入 P8 的 Pack 文件头、正文往返和保存协议后为 **27/30（90.0%）**。补齐下列 Q3、E1、S3 的分段证明后为 **30/30（100%）**。E1 明确采用可信构建和原字节交付的前提。各合同等权，这个比例不代表 Rust 行覆盖，也不代表剩余工作量。跨整个内核的端到端源码证明尚未完成。

| 编号 | 核心行为合同 | 证据 |
|---|---|---|
| C1 | 冻结 RDF 源字节与摘要核验、解析输入构造 | [源码](../crates/compiler/src/v4/frozen_input/Proof.lean)，实际读取的一份不可变字节先校验摘要，再按选定格式和基址解析。只有无基址的 Turtle／TriG 语法错误才可用文件基址重试，重试不会重新读文件。依赖标准文件 I/O、SHA-256、RDF 解析器和 URL 适配器 |
| C2 | 多文档空白节点之间的隔离 | [源码](../crates/compiler/src/v4/blank_scope/Proof.lean)，实际文档序号及标签编码保持文档与节点序号，互不重叠的文档编号区间不会命名同一节点；解析、并行枚举和 ASCII 到 RDF 标签转换是依赖边界。[嵌套遍历](../crates/compiler/src/v4/blank_scope/WalkProof.lean)对普通 RDF 和外部 Shapes 的两处宾语入口及游标操作做语法投影。给定同一文档的稳定映射，任意深度的三元组主语和末端宾语按映射重命名，非空白部分保持不变。依赖解析、映射实现、语法投影与结果存储 |
| C3 | 词典与事实 ID、来源映射的构造 | [源码](../crates/compiler/src/v4/SourceIdsProof.lean)，本地 ID、跨文档词典、来源行与[重复事实合并](../crates/pack/src/v4/CompileRowsProof.lean)。已有本地 ID 保持不变，按规范拼写顺序给全局词项编号。每个合法的唯一文档槽位能读回原拼写。合并保留任一断言与各文档来源，构造四元组、标志、偏移及来源列。依赖下列排序与容器约定 |
| C4 | 对既定词典映射逐列重编号，保留默认图 ID | [源码](../crates/compiler/src/v4/TermRemapProof.lean)，四列各自为默认图保留值或有效下标时，每列输出恰好是保留值或对应词典项，且这是该列唯一合法的结果 |
| M1 | Rule IR 校验、标准化与变量槽分配 | [源码](../crates/compiler/src/v4_materialize/RuleAdmissionProof.lean)，[整批遍历](../crates/compiler/src/v4_materialize/RuleBatchProof.lean)按序保留状态，空或重复 ID、非法规则体和单条错误使整批失败。[常量规范化](../crates/compiler/src/v4_materialize/RuleTextProof.lean)核对变量语法、DEFAULT 与 RDF 列位及解析后输出。主语与非默认图名限 IRI 或空白节点，三元组词项只允许出现在宾语位置。[规则编译](../crates/compiler/src/v4_materialize/RulePlanProof.lean)核对槽位、未绑定头、过滤器、头与规则体逐列编码及变量数。分段证明的依赖见表后 |
| M2 | 桶键按正确坐标投影并选择已有绑定数最多的可用索引，无误排除 | [源码](../crates/compiler/src/v4_materialize/BucketKeyProof.lean) |
| M3 | 真实哈希桶构建、存取和所有候选的覆盖 | [源码](../crates/compiler/src/v4_materialize/BucketsProof.lean)，从标准 Map 操作推出桶内行号顺序、缺键为空与其他键不变，接到[全扫描等价定理](../crates/compiler/src/v4_materialize/AtomScanProof.lean) |
| M4 | 从既定合法桶或全关系读完整候选列表 | [源码](../crates/compiler/src/v4_materialize/CandidatesProof.lean) |
| M5 | 单原子全坐标绑定及回滚 | [源码](../crates/compiler/src/v4_materialize/BindingProof.lean) |
| M6 | 多原子联接、规则过滤与推导头构造 | [源码](../crates/compiler/src/v4_materialize/JoinProof.lean)，成功与按位置穷举联接等价，覆盖过滤、头构造、结果并集及槽位回滚。规则头变量绑定后也要满足 RDF 列位限制。标准容器适配器与外层轮次单列 |
| M7 | Rust 增量物化调度终止并得到最小闭包 | [源码](../crates/compiler/src/v4_materialize/SaturationProof.lean)，覆盖编码事实的装载与去重、整轮规则调度、delta 更新、终止与最小闭包。前提是合法槽位、容器契约和可容纳的有限闭合域；RDF／Rule IR 编译与 Pack 输出单列 |
| P1 | 真实索引验收推出三组索引完整、有序 | [源码](../crates/pack/src/v4/matching_kernel/IndexProof.lean) |
| P2 | 真实匹配等价全扫描，含视图、范围与游标 | [源码](../crates/pack/src/v4/matching_kernel/Proof.lean) |
| P3 | 真实默认图 SPO 并集，跨图去重 | [源码](../crates/pack/src/v4/matching_kernel/UnionProof.lean) |
| P4 | Pack 正文长度验收与溢出排除 | [源码](../crates/pack/src/v4/wire_layout/Proof.lean) |
| P5 | Pack 字典存储拼写与 RDF 编解码器生成的查找键逐字节一致 | [源码](../crates/pack/src/v4/dictionary/Proof.lean) |
| P6 | 断言位图构造与填充位校验 | [源码](../crates/pack/src/v4/matching_kernel/BitmapProof.lean)，按合并后的断言标志逐位编码、读回并验证字节长度和零填充 |
| P7 | 来源表区间与文档 ID 的合法性 | [源码](../crates/pack/src/v4/matching_kernel/ProvenanceProof.lean)，验收等价于合法区间、每行来源严格递增、文档序号在范围内且推导行不带来源 |
| P8 | 字节格式编解码、文件摘要和原子保存 | [源码](../crates/pack/src/v4/BodyProof.lean) · [文件头与发布](../crates/pack/src/v4/FrameProof.lean) · [读区间](../crates/pack/src/v4/wire_layout/Proof.lean)，按小端布局证明合法正文的十个字段往返、长度门槛拒绝、摘要范围和无覆盖发布顺序。依赖数值块读写、切片、SHA-256、文件系统单步语义和足够的容量，字典 UTF-8、metadata JSON 与系统崩溃恢复不在定理内 |
| P9 | Manifest 字段与同一 Pack 字节的绑定 | [源码](../src/artifact/BindingProof.lean)，生成描述观察同一字节切片，载入返回 Pack 当且仅当长度、摘要及同一切片解析出的元数据一致且解码成功。依赖 SHA-256、Pack 解码和字段相等的适配器；不验证 JSON Schema 或证明编译器身份真实性 |
| Q1 | Dataset 图作用域和来源路径的路由决策 | [源码](../crates/reasoner/src/v4/DatasetRouteProof.lean) |
| Q2 | 词项转换、请求 Overlay 合并与去重 | [源码](../crates/reasoner/src/v4/OverlayProof.lean)，已知词项查 ID 并回读，未知词项保留原值。请求集合由当前输入构建，按 SPO 约束匹配，默认图重合行只保留一份。依赖规范词典读写、相等、集合及迭代语义 |
| Q3 | SPARQL 请求准入、参数绑定与结果契约 | [源码](../src/query/RequestProof.lean) · [参数与表格](../crates/reasoner/src/parameters/PolicyProof.lean) · [AST 遍历](../crates/reasoner/src/parameters/TraversalProof.lean)。检查词元、查询类型和数据集准入、变量位置、表格校验与替换、访问器入口和逐分支参数访问顺序。派生 SELECT 的原始投影须包含 s、p、o。验证绑定项传递给内部查询，只有带绑定的 SELECT 扩展投影，返回结果按原列逐行过滤，错误中止 |
| Q4 | Dataset 构造及向外部 SPARQL 求值器提供正确的行 | [源码](../crates/reasoner/src/v4/DeliveryProof.lean)，按视图登记、选择和查询图名，区分未绑定、已存储和外部词项，转交正确的 SPO、视图和图约束。具名行排除物理默认图并保留图 ID。依赖下方迭代器合同 |
| E1 | 可信构建和原字节交付下，构建及加载后只发布完整闭包的 Engine | [源码](../src/engine/LifecycleProof.lean) · [发布检查](../src/engine/PublicationProof.lean)。从 M7 的最小闭包经 C3 合并、P8 正文编解码及 Engine 发布推出原始和加载的十个字段一致，加载后事实集仍为最小闭包。上游失败或标记未完成均拒绝。外部替换文件的[反例](../src/engine/publication.lean)仍成立 |
| E2 | 并发缓存正确性和跨请求状态隔离 | [源码](../src/engine/IsolationProof.lean)，配置变化时整表清空，缓存命中等价于本次编译，错误不写入，任意串行化的请求次序保持这一条件。每次校验使用空的运行器表、结果表、活跃集合和零计数。派生查询从空 Overlay 开始，按序只看到之前完成的结果，失败不返回部分 Overlay。依赖锁、配置指纹和单次求值的约定 |
| S1 | 组合 SHACL 的深度与访问次数预算决策 | [源码](../src/shacl/BudgetProof.lean) |
| S2 | SHACL target/focus 和数据视图的选择 | [源码](../src/shacl/TargetsProof.lean)，自动候选集合为两类显式 Shape 及五种目标声明的主语的并集。逐个已选 Shape 检查可用性，显式 focus 覆盖自动目标，否则取指定节点、指定和隐式类的实例、谓词两端及自定义目标的并集。Pack 数据统一选择 Closure，任何目标错误都中止。依赖图查询、子类遍历、集合操作及 S3 单个自定义目标的求值 |
| S3 | SHACL 属性路径、Core 约束和 SPARQL 扩展求值 | [源码](../src/shacl/PathProof.lean) · [约束判断](../src/shacl/ConstraintsProof.lean) · [求值与报告](../src/shacl/EvaluationProof.lean)。从 RDF 谓词决定路径并递归渲染，核对逻辑计数、兄弟排除与限定边界。验证调用原生 Core 的条件和焦点，直接 SELECT 的逐行报告、参数笛卡尔积、预绑定以及 ASK/SELECT 每值判定、错误与违规装配 |
| S4 | SHACL 结果与报告聚合 | [源码](../src/shacl/ReportProof.lean)，按所选 Shape 和各自的焦点列表顺序调用求值器，保留空组，累计目标对，违规排序去重，输出一致的数量和 conforms。任一次求值或最终数据检查失败均不发布报告。前提是目标总数和各成功前缀累计的违规行数可表示，单次求值符合 S3 约定，Vec 追加、按 JSON 字符串稳定排序及相邻去重符合标准语义。JSON 字段序列化另由原生测试核对 |

P5 的第三方边界是 RDF 词项解析与序列化，Lean 证明比较门槛，并不验证该 codec。
这里的「源码」按每项行为所对应的生产函数计。M1 使用分段证明，整批遍历定理的单条转换前提与各阶段证明之间，仍依赖 Rust 字段投影、回调装配和标准集合操作按约定工作。没有把 `normalize_rules` 到 `compile_rules` 的所有 Rust 闭包合成一条端到端定理。M3 从标准库的空表、取值和可变条目语义推出按键追加与查桶合同，再接到完整候选扫描。哈希函数、冲突处理与分配器不在证明范围内。

Q1 证明路由决策。Q2 和 Q4 的源码定理以 P2、P3 所述行流为输入，按标准迭代语义解释过滤、映射和拼接。`StreamLaw` 明列 Pack 读取器、请求行、拼接和具名行输出的约定。不同提取模块间的类型转换、Rust 闭包与外部 `InternalQuad` 字段装配由原生回归核对。Spareval 对交付行的求值及 Q3 请求、绑定、结果合同另计。


C3 的输入前提包括词项按规范拼写排序、语句按四元组排序、每个文档内局部槽位唯一有效、来源和行数可表示。依赖标准映射、迭代、向量、排序去重、并行枚举保持对应关系，以及生产适配器正确投影字段。Lean 核对了从已有批次和 document ID 构造来源列、合并重复语句及来源偏移。解析器与完整文档枚举、C4 重映射循环的外层装配和跨 crate 的 Statement 转接另由原生测试覆盖。

E2 的并发结论以标准 Mutex 的互斥性和 OnceLock 的一次初始化语义为前提。相同配置键和 Shape 对应同一份不可变编译结果，依赖摘要无碰撞、配置键覆盖所有影响编译的输入以及 Arc 共享只读对象。证明覆盖锁内操作和任意锁获取顺序，不验证线程调度、活性或锁实现。单次求值、请求对象的字段装配、共享图初始化由独立合同或 Rust 并发回归核对。

## 最后三项的成立条件

- Q3 的树遍历由 [syn 提取器](../scripts/ast-edges/src/main.rs)从生产访问器投影到字段与动作序列。覆盖 bind_tables 与 VALUES 模板进入访问器的调用，以及递归访问器的受限 Rust 语法。入口的表格校验、Slots 创建及参数消费检查内部不由此投影展开。Lean 对照独立的构造器表，并证明任意有限子树按槽位顺序执行，包含状态变化与首次错误。依赖提取器、模式匹配、字段和列表投影、词项读写、Spargebra 解析、初始绑定解析、投影变量增补、JSON 读写和外部求值器的单步语义。请求执行和策略判断使用 Aeneas。树访问证明没有验证整个 Rust 编译器。
- E1 的 `trusted_build` 适用于合法程序成功达到不动点的路径。假设排序和 Statement 转接给出原始与推导事实的排列，四元组列按原样进入正文，标记完成，P8 的容量、长度与读写前提成立，字段和 Engine 适配器保留可观察值。交付前提仅是读取原始构建字节，不预设读回的事实闭合。SCM 版本用于定位构建。凭版本号、事实数量或完成位无法验证任意外来文件。普通 Loader 无需 Lean 或重复物化。
- S3 使用图索引首个对象、RDF 列表解码和字符串连接的约定。单个约束调用以实际选定的 Shape、焦点、参数和查询为输入。依赖参数名与 RDF 词项解析、映射插入、图和子形状枚举、原生验证器及 SPARQL 求值器、回调与 JSON 单行构造。外层图遍历、缓存与这些原语之间的具体接线由 Rust 回归补充。

## 如何读验证结果

| 指标 | 数量 | 登记范围与限制 |
|---|---:|---|
| 行为合同 | 30 | 每项的必需定理全部通过才计入。未登记需求和完整调用路径仍须单独评审 |
| 证明模块 | 55 | 同一合同可能涉及多个模块 |
| 必需定理 | 101 | 逐条检查编译后的命题和公理依赖 |
| 其中入口语法检查 | 6 | 属于必需定理，检查调用位置 |
| 规格依赖声明 | 924 | 从命题追溯的本地声明去重计数，含辅助定义、构造器等。只检查已审阅的表达式有没有变 |
| 错误规格 | 41 | 每项合同都有独立断言。未构造的语义错误仍可能遗漏 |
| Rust 变体 | 157 | 在隔离的检出目录中更改生产代码，要求对应检查拒绝 |
| 其中 API 接线变体 | 17 | 同一组变体还在原生测试中复验，计数一次 |

CI 从登记清单计算上表的每个数字，再核对编译证据和反例结果。这几项没有共同的分母。比如 C2 的 `label_correct` 约束标签编码，`scoped_at_both_entries` 约束两条解析路径的宾语遍历。二者都通过，也仍依赖文档映射确实对同一节点返回同一标签。跨文档原生回归继续检查实际解析结果。

## 六个公开入口如何连接

[入口检查](../scripts/ast-edges/src/api.rs)按模块、实现类型和方法名定位唯一的语法树，核对六个公开方法的函数体。下层适配器只核对列出的调用点，`..;` 明确允许跳过一段语句，匹配表达式的输入检查不覆盖分支内部。两个查询执行入口共享参数转交检查，序列化及逐行消费回调各自保留为边界。提取器生成的布尔值由 [RoutesProof](../src/engine/RoutesProof.lean) 逐条检查。六个语法断言计入登记义务，不能把它们当成六个完整 MIR 证明。

| API | 组合结论 | 依赖和未覆盖部分 |
|---|---|---|
| `build` | 成功发布的 Engine 和统计来自同一标记完成的候选。E1 将经过检查的最小闭包传给正文往返证明 | 冻结输入、规则和词项的适配、排序与字段装配 |
| `save_pack` | 编码器输出的字节原样交给发布协议，保留同步和安装的顺序及错误 | 实际文件系统、目录同步、摘要和元数据序列化 |
| `load_pack` | 帧校验对应给定字节。对通过校验的正文，发布成功当且仅当解码成功且标记完成 | 解码适配器、可信生产者和原字节交付，完成标记本身不足以证明闭包 |
| `query` | 经过本地性检查后，只允许无显式数据集的 SELECT 或 ASK，按调用方视图返回求值结果 | 解析器、词元分类、外部 SPARQL 求值与 JSON 序列化 |
| `query_with_derived` | 由空列表开始按次序传递临时事实，失败直接传播，成功才把最终列表交给绑定请求 | 单次查询回调、集合去重、限额计数、内存容量与外部求值 |
| `validate` | 使用闭包视图。枚举忠实且容量足够时，逐 Shape 连接目标选择与报告，保留顺序、数量和错误，合规等价于没有原始违规行 | 选中集合、图索引、可用焦点的枚举、缓存及原生约束求值 |

[读写与查询证明](../src/engine/ApiProof.lean)的 `save_load_answers` 使用 `Lifecycle.trusted_build` 给出的 `Saved` 后置条件。若请求、视图和外部回调对同一逻辑快照给出同样结果，原 Engine 与重载 Engine 的普通查询、派生查询及校验结果相同，包括失败。时间、随机值、空白节点分配等外部选择需要一致。证明依赖十个逻辑字段相等，未断言任意两次执行的 JSON 字节都相同。[校验证明](../src/engine/ValidateProof.lean)在 SHACL 的提取环境单独检查，两个环境共享报告规格。

[原生回归](../tests/v4_api_composition.rs)以两条倒序自定义规则驱动完整调用。已付款推导出已结算和已关闭，临时收据只在一次查询内可见，校验仍应报告缺少收据。它同时检查两项预算、三种视图、加载截断、失败重试和重存字节。多文档用例检查三份相同输入合并为一条事实后的来源区间，以及断言、推导视图各自可见的具名图。[制品回归](../tests/v4_artifact_contract.rs)分别拒绝不支持的语义版本和未完成的候选。各用例有独立预期，防止保存前后以相同方式出错。

Linux 合同任务还用 `python3 scripts/check-api-regressions.py` 在临时副本重放同一批 17 个入口变体。改动前后原测试均须通过，每次改动必须编译成功，并使[指定的 Rust 测试](../scripts/check-api-regressions.py)明确失败。编译错误、没有执行测试和其他测试报错均不算通过。两条检查共用 17 个变体，只计一次。

## 自动核对

[合同清单](../scripts/core-contracts.txt)为每项登记生产模块、提取组和必需的定理。同一合同涉及多份证明时只计一次。`python3 scripts/check-core-coverage.py` 核对表格和登记。生产验证分片运行 `--compiled`，检查各证明的编译产物及其相对已登记 Rust 文件、本地 Lean 直接与间接导入的时间戳。登记按合同、模块和定理名核对，同名定理不能相互替代。时间戳只辅助发现过期输出，CI 仍从头提取。CI 还要求所有反向对照通过。源码所有者列用于定位改动，不表示覆盖对应文件所有函数。CLI、单独的源数据投影导出接口、外部库内部实现及尚未证明的适配器不进入这 30 项。新增独立核心行为需要增加编号和分母，不能静默塞入已有合同。

[Lean 审计](../scripts/InspectObligations.lean)逐组加载本轮编译产物，按实际定义模块查找唯一公开定理，递归检查公理仅来自 propext、Classical.choice 和 Quot.sound。将完整名称及展开隐式参数后的命题结构与[类型清单](../scripts/core-types.lock)核对。类型摘要保留常量、参数、宇宙和绑定结构，忽略源位置和局部变量名。

[规格依赖清单](../scripts/core-specs.lock)另从命题中的常量开始递归核对本地声明。按定义模块和完整名称记录类型及定义内容，覆盖私有辅助函数、结构体的构造器字段和 `opaque` 的值。跨提取组的相同声明必须一致。定理的证明步骤和无关定义不参与此项检查。范围限于证明所在模块及 `src`、`crates` 下的依赖。生成的 Rust 翻译由生产任务重新提取，外部库依赖固定的工具链。初始规格有无遗漏仍需独立预期和人工评审。即使两种定义数学上等价，表达式结构改变也可能触发检查。

以 C4 为例，词典 `[7, 8]` 中的下标 `1` 对应 `8`。给有效下标额外放行 `0` 后，正确实现返回的 `8` 仍满足放宽的关系，旧定理的类型也不变。现在依赖检查会指出 `TermRemap.At` 发生了变化。[独立断言](../crates/compiler/src/v4/RemapCases.lean)要求任意两个合法结果相等，生产定理 `remap_quad_exact` 还直接把四列输出分别与查表结果对齐。

[独立断言清单](../scripts/core-cases.tsv)每行给出合同、实际模型、相邻 Lean 文件、断言名、截断位置和替换前后的 JSON 字符串。部分规格与后续精化证明在同一文件内。测试正反两次均取同一段定义，单独编译后再导入断言，避免把下游证明失败当成独立预期生效。每个变体必须在指定断言所在行段失败。清单覆盖所有 ID，同一改动不能重复计数。M7 单独对照轮次不足、允许漏推和允许多推。

PR 和已有主线的推送通过 `--base` 核对原登记、生产绑定、命题和规格依赖记录、规格反例与 Rust 变体名称和归属。新增定理先完成源码提取，再分别运行 `python3 scripts/check-core-coverage.py --print-types` 和 `python3 scripts/check-core-coverage.py --print-specs` 查看候选记录。两个命令都不会改写清单。审阅后加入新增项，保留原义务。若确需修改已审阅的合同或升级工具链，单独评审并迁移基准。普通 `--compiled` 会从 Lean 环境核对两份清单，拒绝缺项、多项或内容变化，并运行审计反例和错误规格对照。
