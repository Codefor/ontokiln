# OntoKiln 核心 Lean 覆盖口径

按核心行为合同计数，不按 Rust 行数、Lean 文件数、定理数或用例数。下表各项组成当前分母。CLI、日志、基准脚本及第三方库内部实现不计入。调用第三方库的行为仍在对应合同中保留，不能因为依赖是外部的就自动算作完成。

[按需解释](verifiable-reasoning.md)和[可重放分析](analysis-v1.md)采用独立的接入适配器。[条件推演](analysis-v1.md#用-lean-独立核对条件推演)已有整份报告的独立规格、Lean 检查器和最小充分输入证明，覆盖补全、逐项答案、次数、确定性和逐行见证。这些定理约束检查通过的结果，生产端的[枚举、计量和报告组合](ap13-worlds.md)单独列示，不增加源码合同计数。[产品 API 语义](product-api.md)另行列出九组能力的模型与 SDK 对照，包含增量重建、版本对比和受控查询。构建计时和物理资源测量仍依赖原生实现。[AP12](ap12-replay.md)在解释交付前按相同目标复核，并证明已接受证据能推出目标。IRI 子集检查器和 SDK 的准入不同，均不保证搜索完备。

「源码」指该行所列合同已由当前生产 Rust 的提取结果与独立规格连上，经 CI 重验。只证明子步骤为「部分」，只有独立 Lean 数学模型为「模型」，仅有 Rust 测试或语料回归为「无」。只有「源码」项计入分子。一个合同只计一次，例如匹配里的索引选择不会另计。

以下历史记录使用当时的 30 项分母。以相同口径回看 `b9bc804`，源码合同为 **9/30（30.0%）**。M2、P5、M6 和 M7 加入后为 **13/30（43.3%）**。连上 C2 空白节点隔离、P6 断言位图与 P7 来源表验收后为 **16/30（53.3%）**。连上 P9 Manifest 与 Pack 字节绑定后为 **17/30（56.7%）**。连上 C1 冻结 RDF 读入后为 **18/30（60.0%）**。补齐 M1 的批量准入、词项规范化与规则编译，以及 M3 的哈希桶适配器后为 **20/30（66.7%）**。Q2 词项与请求合并、Q4 Dataset 供行加入后为 **22/30（73.3%）**。加入 S4 的 SHACL 报告汇总后为 **23/30（76.7%）**。连上 C3 的编译编号和来源合并后为 **24/30（80.0%）**。加入 E2 的缓存与请求隔离后为 **25/30（83.3%）**。加入 S2 目标和视图选择后为 **26/30（86.7%）**。加入 P8 的 Pack 文件头、正文往返和保存协议后为 **27/30（90.0%）**。补齐下列 Q3、E1、S3 的分段证明后为 **30/30（100%）**。E1 明确采用可信构建和原字节交付的前提。各合同等权，这个比例不代表 Rust 行覆盖，也不代表剩余工作量。跨整个内核的端到端源码证明尚未完成。

| 编号 | 核心行为合同 | 证据 |
|---|---|---|
| C1 | 冻结 RDF 源字节与摘要核验、解析输入构造 | [源码](../crates/compiler/src/v4/frozen_input/Proof.lean)，实际读取的一份不可变字节先校验摘要，再按选定格式和基址解析。只有无基址的 Turtle／TriG 语法错误才可用文件基址重试，重试不会重新读文件。依赖标准文件 I/O、SHA-256、RDF 解析器和 URL 适配器 |
| C2 | 多文档空白节点之间的隔离 | [源码](../crates/compiler/src/v4/blank_scope/Proof.lean)，实际文档序号及标签编码保持文档与节点序号，互不重叠的文档编号区间不会命名同一节点；解析、并行枚举和 ASCII 到 RDF 标签转换是依赖边界。[嵌套遍历](../crates/compiler/src/v4/blank_scope/WalkProof.lean)对普通 RDF 和外部 Shapes 的两处宾语入口及游标操作做语法投影。给定同一文档的稳定映射，任意深度的三元组主语和末端宾语按映射重命名，非空白部分保持不变。依赖解析、映射实现、语法投影与结果存储 |
| C3 | 词典与事实 ID、来源映射的构造 | [源码](../crates/compiler/src/v4/SourceIdsProof.lean)核对本地 ID 与来源行。[本地词典适配](../crates/compiler/src/v4/SourceSpellingProof.lean)核对分表的总词项数与按类型查到的 ID。[全局词典](../crates/compiler/src/v4/RdfDictionaryProof.lean)按不同拼写编号。[新文档](../crates/compiler/src/v4/RdfSourceProof.lean)保留空文档槽位。[已有 Pack](../crates/compiler/src/v4/RdfGroupedProof.lean)从对齐的纯断言输入还原全部来源区间。两条路径通过[整行排序](../crates/pack/src/v4/SortProof.lean)均能推出[压实行](../crates/pack/src/v4/RdfCompactProof.lean)所需的来源关系 |
| C4 | 词典扩展与四列重编号，保留默认图 ID | [源码](../crates/compiler/src/v4/TermRemapProof.lean)逐列查表，证明每个合法位置的输出唯一。[常量收集](../crates/compiler/src/v4_materialize/RdfConstantsProof.lean)精确覆盖新增拼写。[扩表循环](../crates/compiler/src/v4_materialize/ExpansionProof.lean)写入每个旧词项在新词典中的位置。[RDF 词典](../crates/compiler/src/v4_materialize/RdfExpansionProof.lean)由这些写入推出[重映射](../crates/compiler/src/v4/RdfRemapProof.lean)的查表条件，结果等价于直接按目标词典编码 |
| M1 | Rule IR 校验、标准化与变量槽分配 | [源码](../crates/compiler/src/v4_materialize/RuleAdmissionProof.lean)，[整批遍历](../crates/compiler/src/v4_materialize/RuleBatchProof.lean)按序保留状态，空或重复 ID、非法规则体和单条错误使整批失败。[常量规范化](../crates/compiler/src/v4_materialize/RuleTextProof.lean)核对变量语法、DEFAULT 与 RDF 列位及解析后输出。主语与非默认图名限 IRI 或空白节点，三元组词项只允许出现在宾语位置。[规则编译](../crates/compiler/src/v4_materialize/RulePlanProof.lean)核对槽位、未绑定头、过滤器、头与规则体逐列编码及变量数。[具名规则编译](../crates/compiler/src/v4_materialize/RdfPlanProof.lean)从合法规则和词典适配器推出槽位、逐列布局和整批程序对应。分段证明的依赖见表后 |
| M2 | 桶键按正确坐标投影并选择已有绑定数最多的可用索引，无误排除 | [源码](../crates/compiler/src/v4_materialize/BucketKeyProof.lean) |
| M3 | 真实哈希桶构建、存取和所有候选的覆盖 | [源码](../crates/compiler/src/v4_materialize/BucketsProof.lean)，从标准 Map 操作推出桶内行号顺序、缺键为空与其他键不变，接到[全扫描等价定理](../crates/compiler/src/v4_materialize/AtomScanProof.lean) |
| M4 | 从既定合法桶或全关系读完整候选列表 | [源码](../crates/compiler/src/v4_materialize/CandidatesProof.lean) |
| M5 | 单原子全坐标绑定及回滚 | [源码](../crates/compiler/src/v4_materialize/BindingProof.lean) |
| M6 | 多原子联接、规则过滤与推导头构造 | [源码](../crates/compiler/src/v4_materialize/JoinProof.lean)，成功与按位置穷举联接等价，覆盖过滤、头构造、结果并集及槽位回滚。规则头变量绑定后也要满足 RDF 列位限制。[具名赋值](../crates/compiler/src/v4_materialize/RdfGroundProof.lean)与成功联接双向对应，[过滤和头](../crates/compiler/src/v4_materialize/RdfTerminalProof.lean)区分跳过、产生事实和错误 |
| M7 | Rust 增量物化调度终止并得到最小闭包 | [源码](../crates/compiler/src/v4_materialize/SaturationProof.lean)，覆盖编码事实的装载与去重、整轮规则调度、delta 更新、终止与最小闭包。同一规则和词项解释下，最小闭包按成员唯一，增加初始事实不会丢失已有结论。[checked_exact](../crates/compiler/src/v4_materialize/RdfSaturationProof.lean) 证明成功时精确新增且无重，存在可触发的非法头时必定拒绝。要求合法规则、词典与规则编码相符、存储合同及可表示的闭包长度。[具体实例](../crates/compiler/src/v4_materialize/RdfWitnessProof.lean)同时满足这些前提。[词典构造](../crates/compiler/src/v4_materialize/RdfCodecProof.lean)从覆盖活动域的词项表导出编码和过滤条件。编译接线和 Pack 输出单列 |
| P1 | 索引检查通过当且仅当三组索引各自等长、行号有效且按键严格有序 | [源码](../crates/pack/src/v4/matching_kernel/IndexProof.lean) |
| P2 | 真实匹配等价全扫描，含视图、范围与游标 | [源码](../crates/pack/src/v4/matching_kernel/Proof.lean) |
| P3 | 真实默认图 SPO 并集，跨图去重 | [源码](../crates/pack/src/v4/matching_kernel/UnionProof.lean)，在索引验收、词典对已用 SPO 的解码不合并不同三元组、相同四元组断言状态一致的前提下，无绑定扫描解码后与[独立 RDF 默认图](rdf-reference.md)完全一致，无重复。[交付后的观察](../crates/pack/src/v4/matching_kernel/RdfQueryProof.lean)从物理列与快照一致推出上述语义前提，核对默认图参考联接、投影、去重、路径和基数。已有 ID 层定理仍覆盖带绑定的扫描 |
| P4 | Pack 正文长度验收与溢出排除 | [源码](../crates/pack/src/v4/wire_layout/Proof.lean) |
| P5 | Pack 字典存储拼写与 RDF 编解码器生成的查找键逐字节一致 | [源码](../crates/pack/src/v4/dictionary/Proof.lean) |
| P6 | 断言位图构造与填充位校验 | [源码](../crates/pack/src/v4/matching_kernel/BitmapProof.lean)，按合并后的断言标志逐位编码、读回并验证字节长度和零填充。[位图交付](../crates/pack/src/v4/matching_kernel/StoredProof.lean)将读回的断言与同一行的四列、来源和查询观察对应起来 |
| P7 | 来源表区间与文档 ID 的合法性 | [源码](../crates/pack/src/v4/matching_kernel/ProvenanceProof.lean)，验收等价于合法区间、每行来源严格递增、文档序号在范围内且推导行不带来源 |
| P8 | 字节格式编解码、文件摘要和原子保存 | [源码](../crates/pack/src/v4/BodyProof.lean) · [文件头与发布](../crates/pack/src/v4/FrameProof.lean) · [读区间](../crates/pack/src/v4/wire_layout/Proof.lean)。切片定理核对十个正文字段和文件帧。流式[字段证明](../src/identity/InspectProof.lean)把实际写入、读取、装配顺序接到同一正文布局，核对五个计数、十个数据区间及精确读完。K4 另验字典切分和窗口。拒绝错误长度，核对摘要范围和无覆盖发布顺序。依赖数值块读写、切片、SHA-256、文件系统单步语义和足够的容量，字典 UTF-8、metadata JSON 与系统崩溃恢复不在定理内 |
| P9 | Manifest 字段与同一 Pack 字节的绑定 | [源码](../src/artifact/BindingProof.lean)覆盖切片入口。[流式绑定](../src/artifact/InventoryProof.lean)核对放行条件与同一字节绑定规格等价。预检通过、计数前缀一致且精确读完时，载入还要求 Manifest 长度和摘要匹配原头加上实际解码的正文，原始 metadata 由这份正文读取。依赖 SHA-256、Pack 解码和字段相等的适配器；不验证 JSON Schema 或证明编译器身份真实性 |
| Q1 | Dataset 图作用域和来源路径的路由决策 | [源码](../crates/reasoner/src/v4/DatasetRouteProof.lean) |
| Q2 | 词项转换、请求 Overlay 合并与去重 | [源码](../crates/reasoner/src/v4/OverlayProof.lean)，已知词项查 ID 并回读，未知词项保留原值。请求集合由当前输入构建，按 SPO 约束匹配，默认图重合行只保留一份。[按行回读](../crates/reasoner/src/v4/RequestOverlayProof.lean)把实际 Pack 坐标和词典外的请求词项带入筛选，比较合并后的 RDF 三元组。[集合构建](../crates/reasoner/src/v4/InputProof.lean)从三列 RDF 词项调用 Rust 构建器，证明枚举结果恰为去重后的输入事实，允许任意顺序。[派生预算](../src/engine/ChargeProof.lean)按每次访问消耗一行，只有新三元组消耗一条事实，拒绝单行时集合不变。[逐批读取](../src/engine/DerivedReadProof.lean)核对当前可见事实上的投影与结果转换。[模板空白节点](../src/engine/TemplateProof.lean)允许在同一已接受前缀后追加一次带新节点的构造。给定独立作用域，重命名保持两项预算和后续基本图查询的解重数。模板展开由 Lean 提供。依赖规范词典读写、相等、集合及迭代语义 |
| Q3 | SPARQL 请求准入、参数绑定与结果契约 | [源码](../src/query/RequestProof.lean) · [参数与表格](../crates/reasoner/src/parameters/PolicyProof.lean) · [AST 遍历](../crates/reasoner/src/parameters/TraversalProof.lean)。检查 IRI 候选终点、注释行尾、词元、查询类型和数据集准入、变量位置、表格校验与替换、访问器入口和逐分支参数访问顺序。派生 SELECT 的原始投影须包含 s、p、o。验证绑定项传递给内部查询，只有带绑定的 SELECT 扩展投影，返回结果按原列逐行过滤，错误中止 |
| Q4 | Dataset 构造及向外部 SPARQL 求值器提供正确的行 | [源码](../crates/reasoner/src/v4/DeliveryProof.lean)，按视图登记、选择和查询图名，区分未绑定、已存储和外部词项，转交正确的 SPO、视图和图约束。具名行排除物理默认图并保留图 ID。[混合查询](../crates/reasoner/src/v4/GraphProof.lean)核对无绑定的两个行流。[带常量的扫描](../crates/reasoner/src/v4/IndexedProof.lean)在变量匹配前逐项核对候选行和重数。[调度](../crates/reasoner/src/v4/DispatchProof.lean)记录视图、图名和三列约束，[动态联接](../crates/reasoner/src/v4/DynamicProof.lean)按每条左侧解执行相应扫描。[惰性读取](../crates/reasoner/src/v4/CursorProof.lean)逐行连接 Pack 和 Dataset 的生产游标，核对任意暂停点的剩余结果。[实际分派](../crates/reasoner/src/v4/RoutedProof.lean)对每条左侧解把视图、图限制、三列约束、接收对象和临时行迭代器交给正确的分支 |
| E1 | 可信构建和原字节交付下，构建及加载后只发布完整闭包的 Engine | [源码](../src/engine/LifecycleProof.lean) · [发布检查](../src/engine/PublicationProof.lean)。从 M7 的最小闭包经 C3 合并、P8 正文编解码及 Engine 发布推出原始和加载的十个字段一致，加载后事实集仍为最小闭包。[saved_columns](../src/engine/ApiProof.lean) 将构建时的四元组、位图和来源两列原样交给加载端。[内核组合](../src/engine/RdfKernelProof.lean)把规则常量、排序、物化和[装配与重载](../src/engine/RdfDeliveryProof.lean)连到同一次解码和发布。[词典与来源名](../src/engine/RdfIdentityProof.lean)从解码后的字段重建 Pack，按物理行核对来源名。[索引查询](../src/engine/IndexedDeliveryProof.lean)由原 Pack 的索引验收推出重载端验收，两端的基本图模式答案各自与同一参考解按重数相等。`dynamic_delivery` 允许两端请求事实的次序和重复次数不同，要求事实集合相等。`cursor_delivery` 还给出每条左侧解对应的游标读取过程。`routed_delivery` 还连接了临时集合的构建、实际分派和读取。上游失败或标记未完成均拒绝。外部替换文件的[反例](../src/engine/publication.lean)仍成立 |
| E2 | 并发缓存正确性和跨请求状态隔离 | [源码](../src/engine/IsolationProof.lean)，配置变化时替换槽位目录，已取得的槽位各自发布，只保存成功且未停止的编译结果。缓存命中等价于本次编译。每次校验使用空的运行器表、结果表、活跃集合和零计数。派生查询从空 Overlay 开始，按序只看到之前完成的结果，失败不返回部分 Overlay。[逐条查询](../src/engine/DerivedChainProof.lean)连接已提取的循环、索引查询和计费。[连续构造](../src/engine/ConstructChainProof.lean)允许每一步引用旧节点并创建新节点，比较整条链是否超限及最终解的重数。[混合执行](../src/engine/MixedChainProof.lean)允许 SELECT 在任意两次构造间传递节点，错误行使请求失败。依赖锁、配置指纹与外部执行器约定 |
| S1 | 组合 SHACL 的深度、工作量与请求内缓存 | [源码](../src/shacl/BudgetProof.lean) · [访问控制](../src/shacl/VisitProof.lean)，检查命中、递归、预算、失败清理与成功发布。[批量调用](../src/shacl/VisitReportProof.lean)把同一份状态传给后续形状和焦点 |
| S2 | SHACL target/focus 和数据视图的选择 | [源码](../src/shacl/TargetsProof.lean)，自动候选集合为两类显式 Shape 及五种目标声明的主语的并集。逐个已选 Shape 检查可用性，显式 focus 覆盖自动目标，否则取指定节点、指定和隐式类的实例、谓词两端及自定义目标的并集。Pack 数据统一选择 Closure，任何目标错误都中止。依赖图查询、子类遍历、集合操作及 S3 单个自定义目标的求值 |
| S3 | SHACL 属性路径、Core 约束和 SPARQL 扩展求值 | [源码](../src/shacl/PathProof.lean) · [约束判断](../src/shacl/ConstraintsProof.lean) · [求值与报告](../src/shacl/EvaluationProof.lean)。从 RDF 谓词决定路径并递归渲染，核对逻辑计数、兄弟排除与限定边界。[逻辑列表](../src/shacl/LogicalProof.lean)与[嵌套调用](../src/shacl/NestedProof.lean)检查逐项求值、重复引用、错误传播和请求状态。验证调用原生 Core 的条件和焦点，直接 SELECT 的固定报告及按解映射（任一解失败则整体失败）、参数笛卡尔积、预绑定以及 ASK/SELECT 每值判定、错误与违规装配 |
| S4 | SHACL 结果与报告聚合 | [源码](../src/shacl/ReportProof.lean)，按所选 Shape 和各自的焦点列表顺序调用求值器，保留空组，累计目标对，违规排序去重，输出一致的数量和 conforms。任一次求值或最终数据检查失败均不发布报告。前提是目标总数和各成功前缀累计的违规行数可表示，单次求值符合 S3 约定，Vec 追加、按 JSON 字符串稳定排序及相邻去重符合标准语义。[报告组合](../src/shacl/BatchProof.lean)从逐焦点结果推导出整份 RDF 报告的一致性。[带缓存的直接约束](../src/shacl/CachedDirectProof.lean)从已求值的绑定连接 Rust 的 solutions、budget::evaluate 和 aggregate。[逐值报告](../src/shacl/ValueReportProof.lean)组合子形状访问、逻辑列表和报告聚合，按输入值数证明每个前缀的容量上界。[父子共享报告](../src/shacl/ComposedProof.lean)把根形状计费、属性行转发、混合约束与跨目标缓存接入整批聚合，假定有序检查已展开且各成功前缀的行数可表示。中间循环由类型化适配器描述，实际 JSON 和调用位置由语法检查与原生回归核对。[受控报告](../src/shacl/WireReportProof.lean)从生产 Rust 核对紧凑行的转义与累计额度、混合行的排序和结构去重。前提是 JSON 序列化及读回保持已选的无数值子集，且保留后的首字段字节与整行前缀一致。读取借用 RDF 列表时核对每步成员上限和 first/rest 接线，精确边界由原生回归重验 |
| K1 | 索引定位与候选访问成本 | [源码](../crates/pack/src/v4/matching_kernel/SearchCostProof.lean) 从二分区间的缩小量与游标推进量证明空表、全扫、单次与多次绑定探测的工作量。受控默认并集和具名图在每批至多 256 个物理候选后回到取消检查，并集保留前一去重键。依赖 P2/P3 的游标语义，端到端停止行为由原生回归验证 |
| K2 | Pack 正文与受控排序的逻辑空间 | [源码](../crates/pack/src/v4/SpaceCostProof.lean) 以 P4 的正文长度合同核对线性字节公式。按分段追加证明逻辑槽位及两个排序索引的上界，不含分配器、指向的数据与目录 |
| K3 | 有限请求预算及清理 | [源码](../crates/reasoner/src/v4/MeterCostProof.lean) 从 AP11 的计量决策推导合法事件流的峰值、停止与批量释放。前提包括正确发出事件、释放量合法，字节推论另需每项宽度上界 |
| K4 | 分块交付的额外空间与准入 | [源码](../crates/pack/src/v4/StreamCostProof.lean) 核对文件窗口、追加迭代、词典偏移往返、流式暂存上界、二次读取准入和列写入首次错误后的访问次数。第二遍读取的预读与批量读缓冲共用一个窗口上界。I/O、摘要、缓冲分配和字段到逻辑空间的映射见[成本模型](cost-model.md)。 |
| K5 | 物化输入筛选和压实建索引的空间 | [源码](../crates/compiler/src/v4/BuildCostProof.lean) · [种子选择](../crates/compiler/src/v4_materialize/SeedCostProof.lean) 核对固定谓词扫描与复制、排序项出栈顺序、缩容请求和已写列上界。分配器是否缩容、闭包求值和排序内部空间另计 |
| K6 | 两遍读取的摘要工作量与准入 | [源码](../crates/pack/src/v4/ReadCostProof.lean) 核对有无清单时的共同摘要范围、二次校验、摘要输入总字节数，以及流式读取归还 Pack 前的清单校验。信任摘要、读写与原始元数据解析接口 |
| K7 | 规则物化的候选、连接和收敛 | [源码](../crates/compiler/src/v4_materialize/WorkCostProof.lean) · [分支语义](../crates/compiler/src/v4_materialize/JoinProof.lean) · [每轮新增](../crates/compiler/src/v4_materialize/FrontierProof.lean) · [轮数](../crates/compiler/src/v4_materialize/SaturationProof.lean) 候选上界以每层桶宽为前提。原生计数另测 |
| K8 | 规则索引的选择和行号成本 | [源码](../crates/compiler/src/v4_materialize/IndexProof.lean) · [可达绑定](../crates/compiler/src/v4_materialize/RoundProof.lean) · [写入和回退](../crates/compiler/src/v4_materialize/RelationProof.lean) 按实际规则顺序计算可用键。表内行号与容器开销分开计量 |
| K9 | Pack 二级索引的稳定分桶 | [源码](../crates/pack/src/v4/IndexCostProof.lean) 校验已排序 SPO 输入下的两趟写入、行号排列、图名顺序、计数范围和临时空间。比较排序和分配器另验 |
| K10 | 文档内 IRI 复用及词典调用次数 | [源码](../crates/compiler/src/v4/RecentCostProof.lean) 校验任意交错请求的编号与错误、每列的精确查表次数和两个槽位的逻辑载荷。词法解析和切片操作另验 |
| K11 | 受控排序的比较次数与循环进度 | [源码](../crates/reasoner/src/v4/SortCostProof.lean) 检查前缀、双游标、归并跨度和宽度增长，给出分段上界 |
| K12 | 工作额度和阶段增量 | [源码](../crates/reasoner/src/v4/StageCostProof.lean) 核对有限额度、饱和计数、六类阶段差值、无下溢与总量守恒 |
| K13 | 请求成本组合和计量异常处置 | [源码](../crates/reasoner/src/v4/RequestCostProof.lean) 任意聚合事件轨迹、交付、索引和排序工作量、并发分页与共享列 |
| K14 | 哈希连接按需访问 | [源码](../crates/reasoner/src/v4/HashJoinCostProof.lean) 逆序游标、任意输出前缀、重复行、无条件左连接回退与最少候选数 |
| K15 | 区间工作量、哈希表和闭包轮次 | [源码](../crates/compiler/src/v4_materialize/governed/ForecastProof.lean) 给定宽度时的批次成本、布局与定长工作区的轮数上界。给定 Pack 词项域和请求内最大四元组，规则头剪枝保留成员关系。[单桶两段查找](../crates/compiler/src/v4_materialize/governed/HeadRunsProof.lean)证明有序段成员关系、可跳过条件和替代查找的计费上界。固定坐标冲突排除不可能的增量来源。给定运行区间包含于准备区间，空基础区间的剪枝保留增量结果。对相邻的只追加前沿区间证明总行数受工作区约束，可分别按轮和按前沿行核算 pivot 前后开销，依赖每次绑定的候选宽度上界。单变量前沿键的物理查找范围互不重叠。固定规则头的词项域剪枝保持查找上界。给定规则头尝试数和工作区容量，累计既有行访问上界涵盖停止前缀并保证中间值位宽。规则头固定坐标的索引区间包含每个可能触发的完整 SPO 物理区间，图和视图过滤的行仍计入价格。[单桶索引](../crates/compiler/src/v4_materialize/governed/HeadBlocksProof.lean)核对块内行号排序、任意起点的二分、安装费用、探测报价与紧预算回退界。[多桶位图](../crates/compiler/src/v4_materialize/governed/HeadBitmapProof.lean)核对固定头前缀、词项域与槽位边界、清位和迁移成员关系、预扣及未付费回退的上界。[分段桶容量](../crates/compiler/src/v4_materialize/governed/HeadBucketProof.lean)核对固定谓词区间的宾语次序、生产桶乘数的模逆、二次幂碰撞、闭区间与分段覆盖、探测和未付迁移的上界 |
| K16 | 字节及工作量额度 | [源码](../crates/compiler/src/v4_materialize/governed/GovernorProof.lean) 任意收费序列、边界拒绝、加法安全和归还 |
| K17 | 成本驱动的执行策略 | [源码](../crates/compiler/src/v4_materialize/governed/StrategyProof.lean) 比较索引与扫描、按可行性及工作量选择两个候选之一 |
| K18 | OPTIONAL 的回退和解数量 | [源码](../crates/compiler/src/v4_materialize/governed/OptionalProof.lean) 按完整匹配决定是否保留左行，限定右侧宽度时保留重数并约束总行数。已观察的单键末尾 OPTIONAL 按匹配行和无匹配左行之和估价 |
| K19 | DISTINCT 工作区与预算选路 | [源码](../crates/compiler/src/v4_materialize/governed/DistinctProof.lean) 检查未绑定值、位图和链接空间、有序去重及三个候选的可行最低报价 |
| K20 | FILTER 三值判定与计量 | [源码](../crates/compiler/src/v4_materialize/governed/PredicateProof.lean) 核对合取、析取、否定、右分支过滤后的左行回退以及表达式费用。依赖原子比较、后缀指令生成与作用域 |
| K21 | 连接分布采样 | [源码](../crates/compiler/src/v4_materialize/governed/SampleProof.lean) 核对 32 个分层位置、取整、批量匹配数、字宽及估价上下界。相关前缀跟随中间区间前核对单行判断，至多 128 行逐条探测，129 至 512 行使用 32 个中点。固定谓词和对象的同主语连接可合并两个物理区间，证明核对 4,096 行总上限和严格有序主语序列的交集。若首个输入完整供行，两个区间还可按执行使用的桶编号计数，证明报价包含每次读取桶头和访问该桶的所有链项。短区间比长区间更省时可反向累计桶权重，碰撞对总数保持相同。门槛限制反向路径至多读取 8,192 个物理位置，桶数不超过 4,096。复用归并游标时，已推进的前缀与未读尾部合起来恰为原序列。具名重复项和不可见尾部的回退由原生回归核验 |
| K22 | 批量定位费用 | [源码](../crates/compiler/src/v4_materialize/governed/BatchProof.lean) 核对每次定位两端的探测、整批读取数、节省量与 128 位中间值。依赖输入行数及区间宽度 |
| K23 | 混合连接与预算选择 | [源码](../crates/compiler/src/v4_materialize/governed/HybridProof.lean) 核对换回绑定查找的价差、释放单表空间、任意有限候选中的可行最小估价。依赖候选生成、查找键和哈希布局 |
| K24 | 结果空间不足时的回退 | [源码](../crates/compiler/src/v4_materialize/governed/RetryProof.lean) 在同一预留内复用空间，两次扣费合并，峰值取较大者。重置执行状态及失败不交付另由结构检查和原生用例核对 |
| K25 | 按首匹配保存重复投影 | [源码](../crates/compiler/src/v4_materialize/governed/BlockProof.lean) 核对行数增量、双字计数、切片与首区间的联合空间上界。给定各段投影不变，等序还原每次出现。实际绑定、枚举与切片由源码检查及原生回归另验 |
| K26 | 工作量报价偏高时受限准入 | [源码](../crates/compiler/src/v4_materialize/governed/AdmissionProof.lean) 核对重复投影、最大工作区和正工作额度的判断，复用 K16 对计量序列的上限。候选优先级、共享池和拒绝后的行为由源码检查及原生回归核对 |
| K27 | 序列化结果字节与停止检查 | [源码](../crates/reasoner/src/v4/OutputCostProof.lean) 归纳任意写出分片的总字节上限，等额成功，超限拒绝。写出窗口最多 4,096 字节。受控 SELECT 源码接线固定一次槽位计划和每行线性槽位访问，证明公开投影保持原行顺序、重数及未绑定位置。依赖 JSON 库、结果槽位、集合、向量与时钟语义 |
| K28 | Pack 保存准备、输出额度和安装边界 | [源码](../crates/pack/src/v4/SaveControlProof.lean) 核对准备窗口、完整文件的等额字节判断、安装和目录同步的结果，依赖时钟、操作系统及文件系统动作。 |
| K29 | 冻结源准备的读取与解析停止边界 | [源码](../crates/compiler/src/v4/frozen_input/PrepareProof.lean) 核对相同分片进入摘要和快照、64 KiB 读窗口、256 行解析观察间隔与冻结结果交付前的停止检查。依赖文件 I/O、哈希、单次解析推进和分配。 |
| K30 | 全量构建的请求停止边界 | [源码](../crates/compiler/src/v4/BuildBudgetProof.lean) 核对规范化和压实的行窗口、文档检查后的单文档拼写预留条件、完成物化后进入 Pack 的条件，以及 Engine 返回前的停止检查。物化种子、时钟和分配器是依赖边界。 |
| K31 | 受控来源行排序 | [源码](../crates/compiler/src/v4/BuildSortProof.lean) 核对每段行数、开始排序前的检查和按最小堆头归并。每段的排序及堆行为沿用 Rust 标准库合同。 |
| K32 | 受控规则饱和的候选检查 | [源码](../crates/compiler/src/v4_materialize/SaturationControlProof.lean) 核对 pivot 和候选共用窗口、回滚后传播停止、完成一轮且请求存活才更新前沿。复用 M7 的索引、绑定及终端求值。 |
| K33 | Pack 最终校验的停止窗口 | [源码](../crates/pack/src/v4/ValidationBudgetProof.lean) 核对词项、事实、文档、来源和索引的检查位置，保留索引窗口间的前一个键，校验通过且请求存活才交付。每个解析词项的一字节类型保持 RDF 主语、图名和谓词的位置限制，解析和规范拼写检查沿用 P5 的合同。 |
| K34 | Pack 二级索引构造的停止窗口 | [源码](../crates/pack/src/v4/IndexBudgetProof.lean) 核对密集计数、前缀和、重置和散射的检查位置及跨窗口状态。稀疏小表在两次排序之间检查。单次比较排序、分配和调度属于依赖边界。 |
| K35 | 受控稀疏二级索引的稳定排列 | [源码](../crates/pack/src/v4/IndexRadixProof.lean) 核对紧凑编号跨度的计数暂存上界与稳定散射、跳过常量字节、逐趟稳定排序和缓冲区轮换。保持相同图键次序，限制检查间的处理项数。分配与调度另验。 |
| K36 | 受控多图 SPO 排列 | [源码](../crates/pack/src/v4/IndexPrimaryProof.lean) 核对同图连续行的 SPO 次序、64 图准入、堆首消费、跨窗口行号保全和多图的三趟稳定排序，含共享计数的上界与行号排列下的等价。标准堆与容器供应对应原语。 |
| K37 | 受控规则种子和前沿 | [源码](../crates/compiler/src/v4_materialize/CheckedFrontierProof.lean) 核对种子索引、去重和写入的停止窗口、去重表追加及分窗重哈希、段内排序、最小堆头和游标推进。下一前沿从全量关系的追加前行数开始，索引桶按行号下界切分并保留边界行及原顺序。依赖 M3 的追加行号及索引合同，以及哈希表、切片搜索、排序和堆的库合同。 |
| K38 | 全量规则编译的词项查找 | [源码](../crates/compiler/src/v4_materialize/RuleVocabularyProof.lean) 核对有序词项的 ID 与独立按词项查找一致，无基底快照时没有词项转换表。依赖字典有序、唯一及 Rust 切片查找合同。 |
| K39 | 受控词典排序与词项编号 | [源码](../crates/compiler/src/v4/WordOrderProof.lean) 核对分段上界、前缀键排序、归并读取、原地写入游标与行保全，以及停止时拒绝部分词典。切片、整数转换和段内比较排序依赖 Rust 标准库。 |
| K40 | 规则绑定计划的字节准入 | [源码](../crates/compiler/src/v4_materialize/governed/RuleByteAdmissionProof.lean) 核对无常规候选时允许的计划、整字预留与首轮工作报价，以及新增行的空间边界。共享池、逐步扣费和拒绝后的清理由 K16、源码接线与原生回归核对。 |
| K41 | 常驻请求的累计工作、聚合字节及原生 SHACL 工作额度 | [源码](../crates/reasoner/src/v4/RuntimeBudgetProof.lean) 核对任意批次序列的累计工作与总和上限等价、追加前的溢出与等额边界、分隔符成本和释放。源码接线核对聚合追加、释放、首次停止和校验各阶段的扣费位置。[原生组件](../src/shacl/NativeMeterProof.lean)核对按焦点值数计量、递归路由及原生路径的检查。局部类邻域的源码证明区分切换至完整图与额度拒绝，并核对按物理类型和子类记录区间在读取前扣费。运行时分配、Rudof 单次调用及实际返回延迟另验。 |

[四十一项成本合同](cost-model.md)中，K1 至 K7、K9 至 K41 共用 DecisionRust 的受限语法提取，单独作为 cost 组核对。K7 还在 M6、M7 中直接检查提取的 Rust 控制流。K8 在 rule 组从 MIR 提取计划和写入逻辑。运行时间、RSS、实际分配量和容量须独立测量。

P5 的第三方边界是 RDF 词项解析与序列化，Lean 证明比较门槛，并不验证该 codec。
这里的「源码」按每项行为所对应的生产函数计。M1 使用分段证明，整批遍历定理的单条转换前提与各阶段证明之间，仍依赖 Rust 字段投影、回调装配和标准集合操作按约定工作。没有把 `normalize_rules` 到 `compile_rules` 的所有 Rust 闭包合成一条端到端定理。M3 从标准库的空表、取值和可变条目语义推出按键追加与查桶合同，再接到完整候选扫描。哈希函数、冲突处理与分配器不在证明范围内。

Q1 证明路由决策。`deliver_correct` 仍以 `StreamLaw` 为前提检查抽象分派。[逐次读取证明](../crates/reasoner/src/v4/PullProof.lean)另从实际 Rust 循环推导过滤与拼接的行序列，接到 P2、P3 的迭代器。它要求请求集合按成员恰好枚举一次，不要求 Pack 在首次耗尽后继续返回空。详见[暂停示例](rdf-reference.md#在结果中间暂停读取)。[Q4 与 E1 的组合](../src/engine/GraphDeliveryProof.lean)将通过索引验收的 Pack 全扫描与实际具名投影连在一起，证明两端都能观察到[相同图名和解的重数](rdf-reference.md#同一条事实落在两个具名图时)。另由入口语法及原生回归核对 Rust 闭包和外部 `InternalQuad` 字段装配。Spareval 对交付行的求值及 Q3 请求、绑定、结果合同另计。


C3 要求规范拼写已排序且可往返，局部槽位唯一有效，文档名唯一且与元数据顺序一致。新编译从空列开始，来源 ID 与四元组等长。已有 Pack 须满足 `Aligned` 且每一行均为断言。重建时逐行追加原来源列表、从零记录累计长度，Lean 验证[生产区间函数](../crates/compiler/src/v4/IntervalProof.lean)选出的切片逐项相等。行数和偏移必须可表示。给定 Rayon 按键排列输入位置，Lean 从实际排序键推出任意同键顺序都保留完整的记录及其来源。

C3 在编译词典时复用具名节点拥有的原始 IRI 字符串。源码抽取核对两个边界字符、原字节和词项类型，Lean 验证规范拼写及 UTF-8 字节数。其他词项继续由 OxRDF 格式化。字符串所有权、格式化及分配器依赖 Rust 与 OxRDF 的合同。[拼写提取证明](../crates/compiler/src/v4/SourceSpellingProof.lean)

C4 从按规范拼写严格排序的旧词典出发。生产收集器逐列识别常量，已知项不插入。使用集合的插入和枚举语义，得到有序、无重且与旧词典互斥的输入。总长度小于默认图保留值，旧标签正确，新拼写可解析，逐项比较与拉取满足约定时，生产扩表循环给出有序并集、对应标签和完整的旧到新编号。头部与全部体原子的枚举、字符串与 RDF 词项的往返、集合与迭代器实现仍是边界。

E2 的并发结论以标准 Mutex 的互斥性和 OnceLock 的一次初始化语义为前提。相同配置键和 Shape 对应同一份不可变编译结果，依赖摘要无碰撞、配置键覆盖所有影响编译的输入以及 Arc 共享只读对象。证明覆盖锁内操作和任意锁获取顺序，不验证线程调度、活性或锁实现。单次求值、请求对象的字段装配、共享图初始化由独立合同或 Rust 并发回归核对。

## 最后三项的成立条件

- Q3 的树遍历由 [syn 提取器](../scripts/ast-edges/src/main.rs)从生产访问器投影到字段与动作序列。覆盖 bind_tables 与 VALUES 模板进入访问器的调用，以及递归访问器的受限 Rust 语法。入口的表格校验、Slots 创建及参数消费检查内部不由此投影展开。Lean 对照独立的构造器表，并证明任意有限子树按槽位顺序执行，包含状态变化与首次错误。依赖提取器、模式匹配、字段和列表投影、词项读写、Spargebra 解析、初始绑定解析、投影变量增补、JSON 读写和外部求值器的单步语义。请求执行和策略判断使用 Aeneas。对任意字节序列，证明从左尖括号后开始扫描的终点符合 [iriEnd](../src/query/request.lean)，并证明 CR 和 LF 均会结束注释。区分比较运算和相对 IRI 仍依赖解析器，完整词法扫描、变量提取、路径替换和查询缓存由[原生测试](../tests/v4_shacl.rs)补查。树访问证明没有验证整个 Rust 编译器。
- E1 的 `pipeline` 由规范化规则和初始词典进入编译与物化，合法规则可能因绑定产生非法头，此时拒绝。成功时使用来源准备、按位置排序、正文读写与可信发布合同。生产构造器和借用函数确定四列的传递。`finish_named` 以生产者词典、文档顺序、规范拼写解析和元数据 JSON 往返为前提，证明按字节偏移读回词典并重新装配的 Pack 与原值相等。索引验收后，两端可应用默认图观察结论。SCM 版本用于定位构建。凭版本号、事实数量或完成位无法验证任意外来文件。普通 Loader 无需 Lean 或重复物化。
- [第一层参考语义](rdf-reference.md)单列任意输入上的命题、有限对照和外部依赖。参考模块、样本和反例不增加生产合同数。
- S3 的 `qualifies_correct` 对照独立参考语义，即使已有兄弟匹配或当前子形状不匹配，也传播后续兄弟的求值失败。入口检查增加了限定值形状排除、零步回退语句、零步判定函数和反向路径变换函数的语法树检查。第三方模式重建、逆向函数与原生执行器的接线和 SELECT 结果仍由原生对照检查。
- S3 使用图索引首个对象、RDF 列表解码和字符串连接的约定。单个约束调用以实际选定的 Shape、焦点、参数和查询为输入。无结果字段的直接 SELECT 用 direct_correct 验证报告数。有结果字段时，solutions_correct 验证对任意解序列按原序逐行渲染或遇错返回失败。投影识别、布尔词项解码和报告字段赋值由[原生对照](../tests/v4_shacl.rs)覆盖。依赖参数名与 RDF 词项解析、映射插入、图和子形状枚举、原生验证器及 SPARQL 求值器、回调与 JSON 单行构造。外层图遍历、缓存与这些原语之间的具体接线由 Rust 回归补充。

## 如何读验证结果

| 指标 | 数量 | 登记范围与限制 |
|---|---:|---|
| 行为合同 | 71 | 每项的必需定理全部通过才计入。未登记需求和完整调用路径仍须单独评审 |
| 证明模块 | 170 | 同一合同可能涉及多个模块 |
| Engine 公开方法 | 13 | 默认构建的固有公开方法，每项绑定合同和入口检查组 |
| 必需定理 | 857 | 逐条检查编译后的命题和公理依赖 |
| 其中入口语法检查 | 6 | 属于必需定理，检查调用位置 |
| 规格依赖声明 | 3160 | 从命题追溯的本地声明去重计数，含辅助定义、构造器等。只检查已审阅的表达式有没有变 |
| 错误规格 | 373 | 每项合同都有独立断言。未构造的语义错误仍可能遗漏 |
| Rust 变体 | 490 | 在隔离的检出目录中更改生产代码，要求对应检查拒绝 |
| 其中 API 接线变体 | 149 | 同一组变体还在原生测试中复验，计数一次 |

其中 15 个 `decisions` 模块对应 AP15 以外的 15 项产品合同。它们共含 160 条必需定理、22 组独立错误规格和 30 个有原生复验的 Rust 变体。每组的提取范围和组合依据见[逐项证据](core-v4-decisions.md)。CI 单独编译生成的 `DecisionRust.lean`，核对每个变体命中的反例定理。提取器出错、Rust 编译错误、测试被过滤或其他证明失败均不能冒充反例通过。

CI 从登记清单计算上表的每个数字，再核对编译证据和反例结果。这几项没有共同的分母。比如 C2 的 `label_correct` 约束标签编码，`scoped_at_both_entries` 约束两条解析路径的宾语遍历。二者都通过，也仍依赖文档映射确实对同一节点返回同一标签。跨文档原生回归继续检查实际解析结果。

S3 的 `siblings_exact` 规定互斥计数时如何从完整候选集排除自身。单选属性时从父形状找回兄弟值形状的生产接线由语法树检查和 `selected_property_keeps_native_sibling_constraints` 核对，尚未证明图索引枚举和原生约束执行的完备性。

S3 的 `qualifies_state` 把兄弟判断和扫描状态放在一起核对。S4 的 `qualified_step_exact` 与 `qualified_count_exact` 将它接到有缓存的递归求值器，覆盖给定值序列的累计和错误传播。[证明边界](core-verification.md#限定计数的状态与失败)包括外部提供的访问顺序和 Lean 编写的逐值循环。S4 的 `bounds_exact`、`qualified_root_exact` 和 `qualified_batch_exact` 进一步核对上下界违规行、递归请求和整批报告。S3 的 `graphSiblings_exact` 核对独立图模型的成员。S4 的 `ordered_block_exact` 证明当索引交付相同成员、无重复且按可区分兄弟的相同键排序时，限定计数的行、错误及缓存与按图枚举后排序一致。实际索引和词项编码仍是前提。

[前提检查](core-verification.md#前提能否成立)逐条读取编译后的定理。CI 把合同、模块、定理全名和外层证明参数个数写入 `core-premises.tsv`。参数为零的定理仍可能依赖回调约定，或只在结果满足某个条件时给出保证。

[固定谓词投影模型](../crates/compiler/src/v4_materialize/RdfLeast.lean)的 `projected_novel` 以固定的正向地面规则集为前提。保留每个规则头和规则体可能匹配的事实后，新推导集合不变。该结论不覆盖从变量规则到地面实例的转换、错误头传播、实际位表和排序适配器。入口语法检查覆盖谓词选择、变量回退、压缩排序键和来源回读、逐行校验及其错误传播。四个原生对照分别丢弃头谓词、跳过变量谓词、错配来源序号和跳过推导行校验。物化与压缩的原有源码定理仍依赖各自的输入迭代器前提。

编译入口检查词项与局部编号、词典写入、文档顺序、串行和并行重映射、来源重复次数及返回列。四项原生对照分别改坏局部编号、元数据顺序、写入的文档编号和来源列顺序。物化入口还核对规则常量的收集与扩表调用、已有 Pack 的逐行复制和累计偏移、`source_statements` 的切片、`PackV4` 的构造字段、`is_asserted` 和 `sources` 的读取位置。原生对照还会改坏扩表顺序、词项映射、位图输入顺序、切片上界和多来源复制。另有反例跳过规则头、漏读后续体原子、忽略宾语常量、用 SPO 优先排序或错接来源列。语法检查无法证明被跳过的 Rust 语句保持字段不变。

[编号一致性对照](rdf-reference.md#编号不变时事实也可能改变)完整匹配 `PackV4::from_statements` 、`PackV4::decode` 和共享的 `PackV4::finish` 的语句，另核对带元数据的加载入口及词项、编号、文档和四元组的读取。五项变体分别在装配前或加载后反转文档，保存时用字符数作为字节长度，加载时转小写，或按相邻编号取词。每项都须同时触发入口检查和指定的原生测试。语法匹配只约束调用位置与表达式，外部解析器和库函数仍依赖各自约定。

绑定 SELECT 的[公开列模型](../crates/reasoner/src/v4/PublicOutput.lean)保留解的顺序和重数。普通入口在写出前一次选定列位置，未绑定值保持其内部位置且在写出时省略。Q3 核对准备计划和位置掩码的接线，原生用例核对实际求值和 JSON。受控入口由 K27 核对实际写出和字节扣减。[规则依赖模型](../crates/compiler/src/v4_materialize/governed/Dependencies.lean)证明固定谓词缩小候选集合时，变量规则头与四坐标检查仍给出同一动态标记。

[词典流模型](../crates/pack/src/v4/DictionaryStream.lean)证明非空词项序列经字节拼接与长度切分可逐项恢复。K4 检查两遍校验、字典节顺序和缓冲窗口。[具名图目录模型](../crates/reasoner/src/v4/GraphCatalog.lean)证明按图段查询标记与逐行枚举等价，并证明有序目录二分时可以舍弃的半区。[查询准入模型](../src/query/Admission.lean)证明在解析确定的前提下，复用已通过准入的 AST 保持接受、拒绝和返回的代数。JSON 编码、UTF-8/RDF 解析与标准库二分各自遵循库接口合同。

## Engine 公开方法如何连接

[AP15](ap15-rebuild.md) 在 E1 下增加独立全量核对的六项定理。使用受限语法投影读取比较字段、行范围和 CLI 错误传播。检查在合法快照上作出决策，不依赖增量候选正确。CLI 只核对保存前的相关调用路径。

[Core v4 审计](core-v4-audit.md)从七项业务承诺反查以下依据。一个入口可能同时使用多项源码合同。入口检查、分段定理、最终交付保证分开记录。

[接口清单](../scripts/engine-api.txt)给出每个方法的合同和检查组。生产任务用固定版本的 rustdoc 从当前默认构建枚举 `OntologyEngine` 的公开固有方法，包括分散在其他 impl 中的方法。新增、遗漏、重复或未登记的方法都会失败。trait 方法、其他类型、非默认特性和不同目标平台的条件分支不在此项统计内。

[逐项检查](../scripts/engine_api.py)从提取器内存中的语法树依次移除每个方法，要求登记组的布尔值变为假，且对应 Lean 证明失败。解析错误或提取失败不能算通过。这些移除检查与 Rust 源码变体分开计数。

[入口检查](../scripts/ast-edges/src/api.rs)按模块、实现类型和方法名定位唯一的语法树，核对每个登记入口的调用方式。下层适配器只核对列出的调用点，`..;` 明确允许跳过一段语句，匹配表达式的输入检查不覆盖分支内部。普通查询检查参数转交，跳过序列化回调。派生查询检查 `visit_bound_overlay` 的签名和整个函数体，包括 SELECT 按列名取值、CONSTRUCT 的三列顺序及两处写入错误的传播。另检查接收可见切片的闭包调用及成功结果的追加。提取器生成的布尔值由 [RoutesProof](../src/engine/RoutesProof.lean) 逐条检查。六个语法断言计入登记义务，不能把它们当成六个完整 MIR 证明。

校验入口检查把当前 Pack 交给默认并集适配器，选择闭包视图、空 Overlay、禁止具名图，并沿用报告收集。底层并集去重仍由 Q4 和 P3 核对。原生反例将闭包改为显式视图，或重新开放具名图。两项变体均应使入口证明和原生校验失败。第三方求值器执行图限制和 SHACL 预绑定的具体语义由原生对照覆盖。

受控校验的入口检查将同一执行作用域传入目标和约束求值，检查完整报告的生成与发布调用。复用原先的报告聚合和求值定理。故意绕过 SPARQL 计量必须触发校验路由和原生预算反例。Rudof 及 JSON 的内部执行仍由各自库实现。

| API | 组合结论 | 依赖和未覆盖部分 |
|---|---|---|
| `build` | 成功发布的 Engine 和统计来自同一标记完成的候选。E1 将经过检查的最小闭包传给正文往返证明 | 冻结输入、规则和词项的适配、排序与字段装配 |
| `build_prepared` | 检查冻结输入、附加源、模式及规则的转交和发布 | 冻结对象的创建及字段装配 |
| `save_pack` | 编码器输出的字节原样交给发布协议，保留同步和安装的顺序及错误 | 实际文件系统、目录同步、摘要和元数据序列化 |
| `load_pack` | 帧校验对应给定字节。对通过校验的正文，发布成功当且仅当解码成功且标记完成 | 解码适配器、可信生产者和原字节交付，完成标记本身不足以证明闭包 |
| `load_pack_with_manifest` | 检查清单和路径的转交，再经过发布检查 | 清单的信任来源和解码适配器 |
| `from_pack` | 已有 Pack 交给发布检查 | 调用方提供可信构建产物 |
| `pack` | 只读访问当前推理器的 Pack | 底层所有权和存储实现 |
| `query` | 经过本地性检查后，只允许无显式数据集的 SELECT 或 ASK，按调用方视图返回求值结果 | 解析器、词元分类、外部 SPARQL 求值与 JSON 序列化 |
| `query_bound` | 视图、参数、RDF 绑定及 VALUES 原样传递，初始临时事实为空。在适配器满足约定时，执行结果与请求计划相同 | 调用位置由语法树核对，执行定理依赖解析、绑定和外部求值适配器 |
| `derived_query` | 检查本地准入、解析和视图转交 | 单个派生查询的求值及结果编码 |
| `query_with_derived` | 由空列表开始按次序传递临时事实，失败直接传播，成功才把最终列表交给绑定请求。[预算与交付](../src/engine/BudgetDeliveryProof.lean)在构建及重载两端使用通过预算的去重集合，比较最终基本图模式查询的答案重数。[逐条执行](core-verification.md#逐条执行派生查询)从当前可见集合计算每条基本图模式的结果。[连续构造](core-verification.md#连续构造和跨步联接)比较多次分配后的查询结果。[混合链](core-verification.md#混合派生查询)分别处理无效 SELECT 和无效模板语句 | 集合操作、回调逐行调用、32 条查询的入口判断、内存容量及外部求值。见[乱序投影与预算用例](rdf-reference.md#从派生查询到实际扫描) |
| `validate_shape_sources` | 检查共享加载函数的调用及向校验器转交外部图、选择集、焦点和深度。C2 另检查图的初始化、作用域内主语的传递及宾语入口 | 跳过文件读取、RDF 解析实现和可选诊断的文档关联 |
| `validate` | 校验器报告保留焦点和自定义值的 RDF 拼写。使用闭包视图。枚举忠实且容量足够时，逐 Shape 连接目标选择与报告，保留顺序、数量和错误，合规等价于没有原始违规行 | 选中集合、图索引、可用焦点的枚举、缓存及原生约束求值 |

[读写与查询证明](../src/engine/ApiProof.lean)的 `save_load_answers` 使用 `Lifecycle.trusted_build` 给出的 `Saved` 后置条件。若请求、视图和外部回调对同一逻辑快照给出同样结果，原 Engine 与重载 Engine 的普通查询、派生查询及校验结果相同，包括失败。时间、随机值、空白节点分配等外部选择需要一致。`rdf_build` 和 `rdf_save_load` 将同一次编译、物化、压实与原字节交付连接到 RDF 逻辑后果。四元组成员关系不能单独推出断言位、来源和行重数，详见[两层复核结论](rdf-reference.md#两层复核结论)。证明依赖十个逻辑字段相等，未断言任意两次执行的 JSON 字节都相同。[校验证明](../src/engine/ValidateProof.lean)在 SHACL 的提取环境单独检查，两个环境共享报告规格。

[原生回归](../tests/v4_api_composition.rs)以两条倒序自定义规则驱动完整调用。已付款推导出已结算和已关闭，临时收据只在一次查询内可见，校验仍应报告缺少收据。它同时检查两项预算、三种视图、加载截断、失败重试和重存字节。多文档用例检查三份相同输入合并为一条事实后的来源区间，以及断言、推导视图各自可见的具名图。[制品回归](../tests/v4_artifact_contract.rs)分别拒绝不支持的语义版本和未完成的候选。各用例有独立预期，防止保存前后以相同方式出错。

另用独立的广度优先遍历计算谓词复制规则的可达集合。样例包含逆序规则、两条到达同一结论的路径、环和不可达分量。构建后及重载后，对三种视图分别检查绑定 ASK 和独立 CONSTRUCT。仅查询推导事实时，已关闭应可见，原始已付款应不可见。只检查前一项会漏掉误用全部事实视图的情况。此对照只覆盖该规则子集。

Dataset 检查覆盖图目录登记和选取、词项读写、图名枚举及存在性、模式分派、默认图与具名图迭代器。流方法与默认图行构造函数检查签名与完整函数体，包括空结果、只取临时事实、外部词项的相等和复制及集合的初始化、插入和成员判断。即使只把形参解构从 `[s,p,o]` 调成 `[o,p,s]` 也会失败。六项原生反例分别修改视图、具名输入列、指定图编号、输出列、断言位、默认图输入列。最终答案可能掩盖扫描范围过宽，因此单独核对传入 `matching` 的图限制。

校验入口检查外部 Shapes 到 Pack 的连接、嵌入式 Shapes 的取图位置、按需取图的来源及首次执行 SPARQL 时数据集的创建与交付。两项变体分别改成提前构图、把查询数据集换成空集。[原生测试](../src/engine.rs)先通过 Pack 验证推导类型，再让同一类型触发 SPARQL 违规，检查首次使用前后的缓存状态。Rudof 入口检查两种 Shapes 从 Pack 读取去重闭包、SPO 列的位置、物理窗口及构建交付前的停止检查。嵌入式路由使用稀疏词项表。[跨接口测试](../tests/v4_shacl.rs)与缓存测试拦截只读显式事实、交换主谓词、退回先建字符串图、移除物理窗口或移除交付前检查。入口语法检查固定这些调用位置。第三方 RDF 解析、Rudof 执行及其实际代价由独立运行证据核对。

类约束的局部图入口还检查两层关系的谓词、闭包视图、累计物理区间、游标与回退。[类成员证明](../src/engine/ValidateProof.lean)用完整图上的类型和一跳子类见证核对局部图，并容许直接属性路径添加同一闭包中的三元组。原生回归核对字面量、推导类型、一跳子类、两跳关系的物化差别和重复行内取消。锁定的 Rudof 类约束行为由实际报告对照核对。

复合属性路径的焦点查询复用已准入的解析计划，命中时仍检查 SELECT 类型，执行时复制代数并重新绑定当前焦点。[类型规格](../src/query/request.lean)与[槽位规格](../src/engine/isolation.lean)分别约束缓存命中和发布。Schema 目录锁只保护配置切换及槽位取得，单个槽位锁保护编译与发布。切换前取得的槽位只能接收自己的结果。语法接线检查编译前释放目录锁以及焦点查询使用同一份计划。原生并发回归检查异槽位可进展、同槽位等待可超时、切换往返后旧结果与当前槽位隔离。实际互斥、公平性和第三方解析、编译行为由各自运行时与库决定。

同一次校验的 Shapes 图保持不变。路径在首次访问对应 Shape 时准备，并复用展开后的路径和 SELECT 文本，包括该 Shape 无路径的情况。[路径缓存规格](../src/shacl/path.lean)要求命中与重新准备一致，首次准备的错误照常返回。生产接线检查按 Shape 查找、成功且未停止后存储，以及每个请求从空表开始。异 Shape 串用路径的原生反例核对焦点、路径和违规。展开使用路径递归的 32 层额度。求值结果为空时，零步判断使用原路径键。

校验接线还检查单根、根无路径、属性 Shape 无嵌套引用及焦点去重的条件，并检查这些条件如何控制已完成结果的存储。[访问证明](../src/engine/ValidateProof.lean)说明对每个不同焦点访问不同 Shape 时，当前访问键从未出现在其前缀中。重复逻辑成员的原生反例令多个焦点共享子结果，删去属性 Shape 的嵌套检查后，原来恰好成功的五次访问额度会耗尽。通用访问顺序、计费、循环和深度检查沿用已提取的访问合同。

原生 Shape 的接线按原词法规则选出标签，把索引与产生它的不可变 schema 一起存入请求，并从同一 schema 取回 Shape。[索引证明](../src/engine/ValidateProof.lean)在 Rudof 的枚举项和索引表一致的前提下，证明两种查找返回相同的 Shape。反转标签选择的变体由接线和命名逻辑成员的原生回归检出，后者覆盖 IRI、空白节点及重载后的报告。

局部图接线还核对单焦点传递、准入后调用新建求值器、采用原生值集、依次求值每个组件和传播出错。已准入的组件按锁定 Rudof 版本执行，依赖其值集与组件语义。[行顺序证明](../src/engine/ValidateProof.lean)核对分块追加与按顺序收集后展开等价。跳过首个组件的变体由接线检查和局部图与全图的原生对照拒绝。

直接属性路径按原生 RDF 词项去重。合法主语的空值集仍交给 `minCount`，无法转换的主语沿用 Rudof 的跳过行为。Class 邻域与路径谓词重叠时，从含路径边的局部图取值。[值集证明](../src/engine/ValidateProof.lean)核对允许复用时邻域无法增加路径值，并区分空值集与缺失的焦点项。新增变体遗漏路径对象或把无效主语传成空值集。原有交换路径边主谓词的变体用重叠路径复验，仍会遗漏应返回的值。

原生违规行复用同一调用的焦点和形状显示值。按组件、诊断、数据类型和原生字面量识别重复结果，仅首次遇到时按原拼写逐条生成报告行。[字面量桶证明](../src/engine/ValidateProof.lean)核对给定查找结果时的追加顺序、重复与查找失败。生产接线检查核对组内循环、查找键与行构造。锁定 Rudof 的字面量规范化和报告字段由原生回归复验，截去桶尾拼写的变体必须被两条检查拒绝。

原生报告按阶段每 256 个候选或已生成行检查请求停止，交付前再次检查。[窗口证明](../src/engine/ValidateProof.lean)从生产接线核对各阶段的位置、周期和最终错误传播。行数独立于 Rudof 原生结果数，因此一个含 257 种原拼写的字面量桶也会在桶内观察停止。原生反例分别删除词项索引和组内发射的窗口检查。

原生结果和路径值各至多 10 项时，共用处理前和交付前的检查。空原生结果只检查交付点。[小报告上界](../src/engine/ValidateProof.lean)把分类、索引、结果遍历、原拼写展开及语言诊断中的词项计入同一个窗口，上界为 250 项。测试覆盖两个计数的各自边界、入口与交付取消，以及遗漏路径值上限或入口检查的反例。

原拼写的正则和长度检查跨组件共用 256 值窗口。处理过词项时，返回报告前再检查停止，即使最后一项恰好填满窗口。[原拼写窗口证明](../src/engine/ValidateProof.lean)核对偏移推进与错误交付。报告复用已求出的显示值，并保留原始 RDF 拼写。三项变体分别移除窗口检查、移除返回检查和把显示值换成原始拼写。

`languageIn` 的生产接线核对 RDF 列表上限、值窗口计算、基本语言匹配和返回前的停止检查。[范围窗口证明](../src/engine/ValidateProof.lean)表明，在成功读取的 0 至 256 个范围内，每个窗口至少有一个值，范围比较上限为 256，返回检查失败时不交付已生成的行。原生回归覆盖范围宽度、空列表、精确与连字符子标签匹配、通配符和 RDF 词项。标签小写由锁定的 OxRDF 解析器提供。

Linux 合同任务还用 [check-api-regressions.py](../scripts/check-api-regressions.py) 在临时副本重放 `EXPECTED` 登记的变体。该集合包含上表的 API 接线变体和选定的下层变体。脚本检查登记与来源清单一致，CI 为每个通过的反例输出一条 `Native rejection of` 记录。除了公开接口回归，还直接检查校验缓存、Dataset 供行及逐次拉取的游标推进、切换和耗尽行为，防止上层求值器过滤多读的行后掩盖错误。改动前后原测试均须通过，每次改动必须编译成功，并使[指定的 Rust 测试](../scripts/check-api-regressions.py)明确失败。编译错误、没有执行测试和其他测试报错均不算通过。两条检查共用同一批变体，只计一次。六项游标、四项计费及两项查询循环变体还要求指定定理内出现无法证明的目标。若错误改动使提取器不再生成循环方程，单凭标识符缺失不能通过检查。

## 自动核对

[合同清单](../scripts/core-contracts.txt)为每项登记生产模块、提取组和必需的定理。同一合同涉及多份证明时只计一次。`python3 scripts/check-core-coverage.py` 核对表格和登记。生产验证分片运行 `--compiled`，检查各证明的编译产物及其相对已登记 Rust 文件、本地 Lean 直接与间接导入的时间戳。登记按合同、模块和定理名核对，同名定理不能相互替代。时间戳只辅助发现过期输出，CI 仍从头提取。CI 还要求所有反向对照通过。源码所有者列用于定位改动，不表示覆盖对应文件所有函数。CLI、单独的源数据投影导出接口、外部库内部实现及尚未证明的适配器不进入这 30 项。新增独立核心行为需要增加编号和分母，不能静默塞入已有合同。

[Lean 审计](../scripts/InspectObligations.lean)逐组加载本轮编译产物，按实际定义模块查找唯一公开定理，递归检查公理仅来自 propext、Classical.choice 和 Quot.sound。将完整名称及展开隐式参数后的命题结构与[类型清单](../scripts/core-types.lock)核对。类型摘要保留常量、参数、宇宙和绑定结构，忽略源位置和局部变量名。

[规格依赖清单](../scripts/core-specs.lock)另从命题中的常量开始递归核对本地声明。按定义模块和完整名称记录类型及定义内容，覆盖私有辅助函数、结构体的构造器字段和 `opaque` 的值。跨提取组的相同声明必须一致。定理的证明步骤和无关定义不参与此项检查。本地声明按实际定义模块识别，覆盖 `src`、`crates` 之外的辅助定义。提取模块按完整模块名匹配，库模块按已登记的根名匹配。其他模块默认追踪。初始规格有无遗漏仍需独立预期和人工评审。即使两种定义数学上等价，表达式结构改变也可能触发检查。

`core-boundaries.tsv` 按提取组、类别、模块、声明列出命题及其本地定义遇到的首个 Rust 翻译或库依赖。每组去重，遇到边界即停止，不分析证明步骤或第三方库内部。CI 要求 `dataset` 组引用视图选择、扫描计划和分派，`lifecycle` 组也须引用这三个函数，以及目录登记、词项编码、临时集合构建、默认图并集、四元组匹配、词项绑定、具名投影、两项 Overlay 回调、两种 Pack 游标的 `next` 和 Dataset 的四个读取函数。两组命题都必须引用[相同的请求与目录定义](../crates/reasoner/src/v4/ScanRequest.lean)，逐组检查可达性，再核对定义指纹。另比较两次编译的 `DatasetRust` 中 `ontokiln_reasoner` 命名空间下所有非定理声明的名称和声明指纹，任一侧缺失或不同均拒绝。此项单独检查，不计入规格依赖。翻译由生产任务重新提取，库版本由工具链固定。这张表帮助定位仍需复核的依赖，条目数量不计入覆盖率。

以 C4 为例，词典 `[7, 8]` 中的下标 `1` 对应 `8`。给有效下标额外放行 `0` 后，正确实现返回的 `8` 仍满足放宽的关系，旧定理的类型也不变。现在依赖检查会指出 `TermRemap.At` 发生了变化。[独立断言](../crates/compiler/src/v4/RemapCases.lean)要求任意两个合法结果相等，生产定理 `remap_quad_exact` 还直接把四列输出分别与查表结果对齐。

[独立断言清单](../scripts/core-cases.tsv)每行给出合同、实际模型、相邻 Lean 文件、断言名、截断位置和替换前后的 JSON 字符串。部分规格与后续精化证明在同一文件内。测试正反两次均取同一段定义，单独编译后再导入断言，避免把下游证明失败当成独立预期生效。每个变体必须在指定断言所在行段失败。同一轮只编译一次各项共用的干净前置模块。每个正、反例在各自的临时目录单独编译，仅链接声明的前置模块，最多并行四组。清单覆盖所有 ID，同一改动不能重复计数。M7 单独对照轮次不足、允许漏推和允许多推。

PR 和已有主线的推送通过 `--base` 核对原登记、生产绑定、命题和规格依赖记录、入口绑定、规格反例和 Rust 变体的文件、替换前后内容。对同一目标文件按变更后的完整内容计算 SHA-256 去重。两处不同的替换描述若生成相同文件也会失败。数学等价但文本不同的实现仍须评审。每个 Rust 分片只在证明按预期拒绝改动并恢复源码后输出名称和实际文件摘要。汇总任务在干净检出中独立重建各分片预期，核对漏跑、重复、归属与文件内容。新增定理先完成源码提取，再分别运行 `python3 scripts/check-core-coverage.py --print-types` 和 `python3 scripts/check-core-coverage.py --print-specs` 查看候选记录。两个命令都不会改写清单。审阅后加入新增项，保留原义务。若确需修改已审阅的合同或升级工具链，单独评审并迁移基准。普通 `--compiled` 会从 Lean 环境核对两份清单，拒绝缺项、多项或内容变化，并运行审计反例和错误规格对照。


直连谓词上仅依赖当前值的计数、词项种类、数据类型等约束仍经 S3 的原生执行器验证。入口语法检查覆盖焦点局部图的选择和构造。交换主体和谓词、错误纳入 class 或遗漏 nodeKind 的变体均须被拒绝。Rudof 在局部图与完整图上的报告等价性由原生差分用例检验。实验性受控查询的计时、停止和缓冲统计及校验后附加的文档来源诊断均不计入已有源码证明。

## 跨版本复用的证明边界

[可选增量构建](incremental-build.md)保持 C3、M7 和 E1 的产物语义。常规构建的语法树检查固定传入空基线，保留规则验收、完整求值、错误传播和发布检查。新增的 `resume_returns_least_closure` 和 `partition_rebuild` 属于已实例化规则的算法模型。它们分别要求旧闭包完整且断言单调增加，或所有未受影响的头只依赖未受影响的前提且对应断言未变。非空实例和删除反例见[模型](../crates/compiler/src/v4_materialize.lean)和[原生对照](../tests/v4_incremental.rs)。文档恢复、词项跨版本重映射、选择重算范围和首次增量调度由 Rust 测试核对，未计入生产源码证明。
