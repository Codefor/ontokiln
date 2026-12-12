# OntoKiln 核心 Lean 覆盖口径

按核心行为合同计数，不按 Rust 行数、Lean 文件数、定理数或用例数。以下 30 项是本仓库当前内核范围的固定分母。CLI、日志、基准脚本及第三方库内部实现不计入。调用第三方库的行为仍在对应合同中保留，不能因为依赖是外部的就自动算作完成。

「源码」指该行所列合同已由当前生产 Rust 的提取结果与独立规格连上，经 CI 重验。只证明子步骤为「部分」，只有独立 Lean 数学模型为「模型」，仅有 Rust 测试或语料回归为「无」。只有「源码」项计入分子。一个合同只计一次，例如匹配里的索引选择不会另计。

以相同口径回看 `b9bc804`，源码合同为 **9/30（30.0%）**。M2、P5、M6 和 M7 加入后为 **13/30（43.3%）**。连上 C2 空白节点隔离、P6 断言位图与 P7 来源表验收后为 **16/30（53.3%）**。连上 P9 Manifest 与 Pack 字节绑定后为 **17/30（56.7%）**。连上 C1 冻结 RDF 读入后为 **18/30（60.0%）**。补齐 M1 的批量准入、词项规范化与规则编译，以及 M3 的哈希桶适配器后为 **20/30（66.7%）**。Q2 词项与请求合并、Q4 Dataset 供行加入后为 **22/30（73.3%）**。加入 S4 的 SHACL 报告汇总后为 **23/30（76.7%）**。连上 C3 的编译编号和来源合并后为 **24/30（80.0%）**。加入 E2 的缓存与请求隔离后为 **25/30（83.3%）**。加入 S2 目标和视图选择后为 **26/30（86.7%）**。加入 P8 的 Pack 文件头、正文往返和保存协议后为 **27/30（90.0%）**。其余 **3 项部分覆盖**，每项均已有生产源码定理。各合同等权，这个比例不代表 Rust 行覆盖，也不代表剩余工作量。跨整个内核的端到端源码证明尚未完成。

| 编号 | 核心行为合同 | 证据 |
|---|---|---|
| C1 | 冻结 RDF 源字节与摘要核验、解析输入构造 | [源码](../crates/compiler/src/v4/frozen_input/Proof.lean)，实际读取的一份不可变字节先校验摘要，再按选定格式和基址解析。只有无基址的 Turtle／TriG 语法错误才可用文件基址重试，重试不会重新读文件。依赖标准文件 I/O、SHA-256、RDF 解析器和 URL 适配器 |
| C2 | 多文档空白节点之间的隔离 | [源码](../crates/compiler/src/v4/blank_scope/Proof.lean)，实际文档序号及标签编码保持文档与节点序号，互不重叠的文档编号区间不会命名同一节点；解析、并行枚举和 ASCII 到 RDF 标签转换是依赖边界 |
| C3 | 词典与事实 ID、来源映射的构造 | [源码](../crates/compiler/src/v4/SourceIdsProof.lean)，本地 ID、跨文档词典、来源行与[重复事实合并](../crates/pack/src/v4/CompileRowsProof.lean)。已有本地 ID 保持不变，按规范拼写顺序给全局词项编号。每个合法的唯一文档槽位能读回原拼写。合并保留任一断言与各文档来源，构造四元组、标志、偏移及来源列。依赖下列排序与容器约定 |
| C4 | 对既定词典映射逐列重编号，保留默认图 ID | [源码](../crates/compiler/src/v4/TermRemapProof.lean) |
| M1 | Rule IR 校验、标准化与变量槽分配 | [源码](../crates/compiler/src/v4_materialize/RuleAdmissionProof.lean)，[整批遍历](../crates/compiler/src/v4_materialize/RuleBatchProof.lean)按序保留状态，空或重复 ID、非法规则体和单条错误使整批失败。[常量规范化](../crates/compiler/src/v4_materialize/RuleTextProof.lean)核对变量语法、DEFAULT 与 RDF 列位及解析后输出。[规则编译](../crates/compiler/src/v4_materialize/RulePlanProof.lean)核对槽位、未绑定头、过滤器、头与规则体逐列编码及变量数。分段证明的依赖见表后 |
| M2 | 桶键按正确坐标投影并选择已有绑定数最多的可用索引，无误排除 | [源码](../crates/compiler/src/v4_materialize/BucketKeyProof.lean) |
| M3 | 真实哈希桶构建、存取和所有候选的覆盖 | [源码](../crates/compiler/src/v4_materialize/BucketsProof.lean)，从标准 Map 操作推出桶内行号顺序、缺键为空与其他键不变，接到[全扫描等价定理](../crates/compiler/src/v4_materialize/AtomScanProof.lean) |
| M4 | 从既定合法桶或全关系读完整候选列表 | [源码](../crates/compiler/src/v4_materialize/CandidatesProof.lean) |
| M5 | 单原子全坐标绑定及回滚 | [源码](../crates/compiler/src/v4_materialize/BindingProof.lean) |
| M6 | 多原子联接、规则过滤与推导头构造 | [源码](../crates/compiler/src/v4_materialize/JoinProof.lean)，成功与按位置穷举联接等价，覆盖过滤、头构造、结果并集及槽位回滚。标准容器适配器与外层轮次单列 |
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
| Q3 | SPARQL 请求准入、参数绑定与结果契约 | [部分](../src/query/RequestProof.lean) · [参数与表格](../crates/reasoner/src/parameters/PolicyProof.lean)，已证本地词元遍历、请求类型、数据集限制、参数位置、表格校验与替换、逐行投影。尚缺完整语法树遍历、初始绑定传递与求值结果接线 |
| Q4 | Dataset 构造及向外部 SPARQL 求值器提供正确的行 | [源码](../crates/reasoner/src/v4/DeliveryProof.lean)，按视图登记、选择和查询图名，区分未绑定、已存储和外部词项，转交正确的 SPO、视图和图约束。具名行排除物理默认图并保留图 ID。依赖下方迭代器合同 |
| E1 | 构建和加载后只发布完整闭包的 Engine | [部分](../src/engine/PublicationProof.lean)，构建和加载共用发布检查，拒绝上游错误和未完成标记，成功保留原 Pack 及构建统计。另证 Manifest 绑定后成功发布只能得到原 Pack 和对应 Engine，或存在同长度的摘要碰撞。完整闭包还需要可信生产者。已有[反例](../src/engine/publication.lean)，外部 Pack 自报完成不蕴含语义闭合 |
| E2 | 并发缓存正确性和跨请求状态隔离 | [源码](../src/engine/IsolationProof.lean)，配置变化时整表清空，缓存命中等价于本次编译，错误不写入，任意串行化的请求次序保持这一条件。每次校验使用空的运行器表、结果表、活跃集合和零计数。派生查询从空 Overlay 开始，按序只看到之前完成的结果，失败不返回部分 Overlay。依赖锁、配置指纹和单次求值的约定 |
| S1 | 组合 SHACL 的深度与访问次数预算决策 | [源码](../src/shacl/BudgetProof.lean) |
| S2 | SHACL target/focus 和数据视图的选择 | [源码](../src/shacl/TargetsProof.lean)，逐个已选 Shape 检查可用性，显式 focus 覆盖自动目标，否则取指定节点、指定和隐式类的实例、谓词两端及自定义目标的并集。Pack 数据统一选择 Closure，任何目标错误都中止。依赖图查询、子类遍历、集合操作及 S3 单个自定义目标的求值 |
| S3 | SHACL 属性路径、Core 约束和 SPARQL 扩展求值 | [部分](../src/shacl/PathProof.lean) · [约束判断](../src/shacl/ConstraintsProof.lean)，证明六种运算的递归路径生成与深度限制、逻辑子形状计数、兄弟排除、限定计数边界与 ASK/SELECT 校验器的准入和结果判定。仍需连接 RDF 路径读取、原生 Core 引擎调用及扩展查询参数与结果装配 |
| S4 | SHACL 结果与报告聚合 | [源码](../src/shacl/ReportProof.lean)，按所选 Shape 和各自的焦点列表顺序调用求值器，保留空组，累计目标对，违规排序去重，输出一致的数量和 conforms。任一次求值或最终数据检查失败均不发布报告。前提是目标总数和各成功前缀累计的违规行数可表示，单次求值符合 S3 约定，Vec 追加、按 JSON 字符串稳定排序及相邻去重符合标准语义。JSON 字段序列化另由原生测试核对 |

P5 的第三方边界是 RDF 词项解析与序列化，Lean 证明比较门槛，并不验证该 codec。
这里的「源码」按每项行为所对应的生产函数计。M1 使用分段证明，整批遍历定理的单条转换前提与各阶段证明之间，仍依赖 Rust 字段投影、回调装配和标准集合操作按约定工作。没有把 `normalize_rules` 到 `compile_rules` 的所有 Rust 闭包合成一条端到端定理。M3 从标准库的空表、取值和可变条目语义推出按键追加与查桶合同，再接到完整候选扫描。哈希函数、冲突处理与分配器不在证明范围内。

Q1 证明路由决策。Q2 和 Q4 的源码定理以 P2、P3 所述行流为输入，按标准迭代语义解释过滤、映射和拼接。`StreamLaw` 明列 Pack 读取器、请求行、拼接和具名行输出的约定。不同提取模块间的类型转换、Rust 闭包与外部 `InternalQuad` 字段装配由原生回归核对。Spareval 对交付行的求值及 Q3 请求、绑定、结果合同另计。


C3 的输入前提包括词项按规范拼写排序、语句按四元组排序、每个文档内局部槽位唯一有效、来源和行数可表示。依赖标准映射、迭代、向量、排序去重、并行枚举保持对应关系，以及生产适配器正确投影字段。Lean 核对了从已有批次和 document ID 构造来源列、合并重复语句及来源偏移。解析器与完整文档枚举、C4 重映射循环的外层装配和跨 crate 的 Statement 转接另由原生测试覆盖。

E2 的并发结论以标准 Mutex 的互斥性和 OnceLock 的一次初始化语义为前提。相同配置键和 Shape 对应同一份不可变编译结果，依赖摘要无碰撞、配置键覆盖所有影响编译的输入以及 Arc 共享只读对象。证明覆盖锁内操作和任意锁获取顺序，不验证线程调度、活性或锁实现。单次求值、请求对象的字段装配、共享图初始化由独立合同或 Rust 并发回归核对。
