# Lean 核心验证

[Lean 验证路线图](lean-roadmap.md)说明先补哪些调用路径、如何使用下方的证明，以及怎样验收新的保证。

OntoKiln 先用独立规格说明结果应是什么，再验证查询与物化等核心实现或算法模型。没有证明 Rust 与模型等价的部分，明确标为模型证明。[独立 RDF 参考语义](rdf-reference.md)从已解析的 RDF、变量规则和图视图，延伸到查询、SHACL 与交付后的观察。它列出外部依据、已接到 Rust 的性质和待补的证明。按固定行为合同计数见 [核心覆盖口径](core-coverage.md)。

| 对象 | 已验证的性质 | 边界 |
|---|---|---|
| [Pack 匹配模型](../crates/pack/src/v4/matching.lean) | 在索引合法的前提下，查索引直到迭代结束和全表扫描返回相同的物理行，不重、不漏 | 模型，不是 `PackV4::matching` 和 `Matches::next` 的 Rust 精化证明 |
| [Pack 索引验收源码证明](../crates/pack/src/v4/matching_kernel/IndexProof.lean) | 实际验收器接受后，SPO、POS、OSP 各自全覆盖、无重复、ID 在范围内且排序正确 | 构建与解码的共同验收子程序。字节编解码、校验和及来源表另列 |
| [Pack 生产匹配源码证明](pack-matching-verification.md#生产匹配的组合定理) | 索引验收通过后，公开 `PackV4::matching` 加反复 `Matches::next` 成功结束，结果与逐行扫描互为排列 | 保留物理行身份与重数，不承诺 SPARQL 结果顺序 |
| [默认图并集源码证明](../crates/pack/src/v4/matching_kernel/UnionProof.lean) | 索引验收通过后，实际 `PackV4::union_triples` 发出视图中的不同 SPO，每个恰好一次 | 无绑定扫描在词典与断言状态前提下还证明了解码结果等于参考图。词典实现、SPARQL 或 SHACL 求值器另行核对 |
| [默认图观察](../crates/pack/src/v4/matching_kernel/RdfQueryProof.lean) | 索引验收后，物理扫描与参考默认图一致，保留基本图模式解的重复次数、路径值和基数判断 | 词典覆盖，GSPO 和断言位与逻辑快照按行置换一致。代数结果仅适用于参考求值器 |
| [正向规则闭包模型](../crates/compiler/src/v4_materialize.lean) | 增量求值和朴素单轮在相同前提下产出同一事实集合。有限输入上终止，并返回最小闭包 | 已实例化的有限正向规则，不验证 RDF 解析、Rule IR 实例化、联接、过滤或 Rust 循环 |
| [规则原子绑定与回滚](../crates/compiler/src/v4_materialize/BindingProof.lean) | 当且仅当四列约束存在共同解时接受。成功产生唯一的最小环境扩展。无论拒绝或接受，撤销实际记录的赋值后都恢复原环境 | 变量槽位在环境范围内。验的是生产 `bind_atom` 和 `undo`，不是递归联接、过滤或外层闭包循环 |
| [规则桶键](../crates/compiler/src/v4_materialize/BucketKeyProof.lean) | 生产建桶键和选桶键的坐标一致，命中原有绑定的行一定满足选中键。选择允许使用的最多绑定列 | 坐标合同不依赖标准 `HashMap` 的内部实现。桶维护另见索引与扫描的组合证明 |
| [Pack 词典拼写](../crates/pack/src/v4/dictionary/Proof.lean) | 真实验收器当且仅当存储拼写与 codec 输出逐字节相同才接受。解析出相同 RDF 词项时，验收通过的拼写就是查询查找键 | Lean 证明源码比较，不验证 RDF parser/formatter。构建与加载共用该门槛，SPARQL 回归覆盖接线 |
| [实际建桶、取桶与单原子扫描组合](../crates/compiler/src/v4_materialize/AtomScanProof.lean) | 从空关系反复调用真实插入建立四个桶的精确行号不变量。实际绑定转查询条件、查桶、游标和绑定的组合与全扫描等价 | 容器的空表、按键追加、查询三条显式契约。[桶适配器证明](../crates/compiler/src/v4_materialize/BucketsProof.lean)已从标准库建表、get 和可变 entry 语义推出这三条合同。本定理止于单原子 |
| [规则终端过滤](../crates/compiler/src/v4_materialize/FilterProof.lean) | 实际过滤循环在首个不满足项停止，区分变量未绑定和 RDF 类型不满足。全通过当且仅当每条过滤都成立 | 假设编译出的过滤变量槽合法。不涵盖推导头或结果集插入 |
| [推导头构造](../crates/compiler/src/v4_materialize/HeadProof.lean) | 过滤成功后才用绑定环境逐列生成推导头。区分未绑定、默认图放错位置、RDF 位置类型无效；合法时输出恰好这四个坐标 | 与当前 Rust 词项标签表的判定一致。不证明词项 ID 或标签表如何构造 |
| [生产多原子联接](../crates/compiler/src/v4_materialize/JoinProof.lean) | 只在 pivot 原子用本轮新增关系。成功时输出等于初始输出并上穷举联接的所有合法推导，并且没有可达的无效叶子。失败时有对应错误的绑定见证，已插入结果仍来自合法推导；两种返回均恢复环境 | 假设所有变量槽位合法、索引维护不变量成立、容器符合查桶和集合插入合同。不承诺多个错误的报告顺序，不覆盖外层增量轮次 |
| [生产规则 pivot 循环](../crates/compiler/src/v4_materialize/PivotProof.lean) | 对一条规则遍历所有原子位置，输出恰好覆盖至少有一个原子取自 delta 的合法推导。即使多个 pivot 得到同一个头，也用集合语义处理 | 假设 delta 是全关系的子集。不证明外层如何选 delta、去除已知事实及何时停止 |
| [编码规则验收](../crates/compiler/src/v4_materialize/RuleContractProof.lean) · [变量槽分配](../crates/compiler/src/v4_materialize/SlotPlanProof.lean) | 源码验证变量名的 ASCII 语法、按照首次出现分配槽位、规则体行数与所有变量绑定。实际物化入口先验收，只有满足范围和绑定要求的编码规则才交给闭包循环 | 字符串相等提供显式契约。不覆盖完整 Rule IR 校验、RDF codec 或词项字典构造 |
| [Rule IR Atom 源码](../crates/compiler/src/v4_materialize/RuleIRProof.lean) | 三元组左补物理默认图，四元组保留 GSPO 原序。证明 DEFAULT 与 RDF 常量的列位准入，并证明实际编码逐列用首个变量槽、给定词典 ID 或默认图哨兵。缺值时整条 Atom 不产出 | 文本分类及批量遍历见下两项。RDF codec、HashMap 内部是依赖边界 |
| [规则 ID 与过滤名称](../crates/compiler/src/v4_materialize/RuleNamesProof.lean) | 空名称不写入集合，新名称只接受一次；三个公开过滤名称分别映射到自己的枚举，其他名称不产出过滤器 | 字符串相等和 HashSet 插入使用显式适配器合同 |
| [批量准入](../crates/compiler/src/v4_materialize/RuleAdmissionProof.lean) · [顺序遍历](../crates/compiler/src/v4_materialize/RuleBatchProof.lean) | 在空集合上开始，逐条验收 ID 和 1 至 16 个规则体原子。实际遍历把回调状态传给下一条。成功的输出按输入顺序一一对应，失败只交付首个错误 | ID、长度访问器和单条转换有显式前提。定理没有假设整批成功或预先去重 |
| [规则词项规范化](../crates/compiler/src/v4_materialize/RuleTextProof.lean) · [规则体与程序构造](../crates/compiler/src/v4_materialize/RulePlanProof.lean) | 词项先区分默认图、变量和非法变量。其余项按 RDF parser 的解析结果检查列位并取同一项的规范拼写。槽表只含规则体变量。检查未绑定头和过滤器，按原序保留每个原子，任一行无法编码时不产出程序 | 分段证明。依赖 UTF-8、RDF parser、类型标签和 formatter、字符串相等、词典、标准切片投影和回调组装。Serde 与语义指纹用字节回归核对 |
| [具名规则到闭包](../crates/compiler/src/v4_materialize/RdfPlanProof.lean) | 提取的槽位、过滤器解析、原子编码与实际物化组合后满足独立 RDF 成功和拒绝条件 | 已解析合法规则、词项覆盖与查表合同、容量和存储合同。调用编排由 Lean 定义 |
| [冻结 RDF 读入](../crates/compiler/src/v4/frozen_input/Proof.lean) | 生产编排对同一不可变字节切片校验 SHA-256、按选定格式和基址解码。只有无基址的 Turtle／TriG 语法失败才可用文件基址重试 | 文件读入、SHA-256、实际 RDF 语法解析与路径转 URL 是边界。不保证文件系统身份、安全锁定或摘要无碰撞 |
| [Manifest 字节绑定](../src/artifact/BindingProof.lean) | 生成描述和验收读取同一数据快照；载入的 Pack、描述长度、摘要与原始 JSON 元数据必须来自同一字节切片 | SHA-256 算法、Pack 格式解码及原生相等适配器是边界。不验证生产者声明、签名或防碰撞；Schema 准入和原子保存另列 |
| [生产最小闭包](../crates/compiler/src/v4_materialize/SaturationProof.lean) | 真实 Rust 从编码四元组装载初始事实、遍历全部规则、剔除已知事实并更新 delta。只要继续，每轮至少新增一条不同事实。成功时结果是规则最小闭包；错误必须对应一个从种子可达的非法推导。满足合法推导前提时证明必定成功 | 输入为编码事实和带合法槽位的规则，有限闭合域能用机器整数表示。标准容器通过显式契约接入；不验证堆分配、RDF 编解码、规则编译或最终 Pack 写入 |
| [构建与交付](../src/engine/LifecycleProof.lean) | 同一物化结果满足 RDF 后果语义和成功交付条件。[重载](../src/engine/ApiProof.lean)后的行恰为逻辑后果的编码 | 依赖压实输入、字段装配、原字节交付和读写发布合同。[两层复核](rdf-reference.md#两层复核结论)列明未连接的部分 |
| [规则候选迭代与单原子扫描](../crates/compiler/src/v4_materialize/AtomScanProof.lean) | 真实候选游标按顺序读完返回的桶，保留重数。与真实原子绑定组合后，若桶包含所有可匹配行，则单原子结果和扫描整个关系一致 | 桶内 ID 必须有效。哈希索引建桶与选桶正确性仍是前提，该单原子定理不含多原子调用 |
| [嵌套空白节点遍历](../crates/compiler/src/v4/blank_scope/WalkProof.lean) | 以结构归纳证明两条宾语路径在任意嵌套深度按文档映射处理每个空白节点，保留其余结构。删除任一入口、嵌套主语或末端宾语动作会使证明失败 | [受限语法提取器](../scripts/ast-edges/src/blank_scope.rs)识别指定循环、游标和写入位置。假定解析和存储符合接口、每个文档内的映射稳定。没有验证整个解析函数的控制流 |
| [跨文档空白节点命名](../crates/compiler/src/v4/blank_scope/Proof.lean) | 实际 Rust 把文档位置加到基准序号，再按既有 `f<document>n<ordinal>` 格式构造 ASCII 标签。从标签可唯一恢复文档号和节点号，同一批和不重叠的增量批之间不会串名 | 文件枚举及 RDF parser 保留各文档的局部作用域，标准 UTF-8 和 RDF 标签构造器保留 ASCII 字节，不证明 parser 或集合内部 |
| [编译词项与来源编号](../crates/compiler/src/v4/SourceIdsProof.lean) | 核对本地词项的复用与分配、全局词典构建和上限、文档槽位查回原词项、事实与来源 ID 按批次对齐 | 依赖已排序词项、唯一有效的文档槽位、映射和向量原语，文档枚举和适配器接线由原生测试核对 |
| [Pack 重复事实合并](../crates/pack/src/v4/CompileRowsProof.lean) | 同一四元组的任一断言均保留，各文档来源取并，最后一行保留。输出行、断言位和来源偏移与合并顺序一致 | 四元组有序，行数和来源总量可表示，依赖迭代器、数组相等、数值排序、相邻去重与向量追加 |
| [全局词典编号](../crates/compiler/src/v4/RdfDictionaryProof.lean) | 提取的分配器成功当且仅当不同拼写数小于默认图保留值。每项局部写入都等于该词在唯一的有序词典中的位置 | 空词表起步，规范拼写已排序且可往返，局部槽位唯一有效，流与表满足读取和写入约定 |
| [编译词项重映射](../crates/compiler/src/v4/TermRemapProof.lean) · [RDF 编码](../crates/compiler/src/v4/RdfRemapProof.lean) | 生产四列重映射等价于直接使用目标词典编码。逐行调用保留行序、重复和默认图，适用于文档合并和规则扩表 | 局部词表包含输入词项，映射切片反映已分配的槽位。规则扩表的对应关系由下一项给出 |
| [规则常量](../crates/compiler/src/v4_materialize/ConstantProof.lean) · [活动域](../crates/compiler/src/v4_materialize/RdfConstantsProof.lean) | 扫描每个原子的四列，恰好加入头和体中的缺失常量。复用或扩展词典后均覆盖参考活动域 | 已规范化的词元流，旧词典覆盖种子，规范拼写可往返，二分查找与有序集合操作正确 |
| [整行排序](../crates/pack/src/v4/SortProof.lean) | 提取的排序键使用 GSPO。任意满足键顺序的输入位置排列都保留各行及其断言和文档列表 | Rayon 按指定键重排输入位置，无需稳定排序 |
| [内核组合](../src/engine/RdfKernelProof.lean) · [交付](../src/engine/RdfDeliveryProof.lean) | 同一运行给出物化结果或拒绝。成功时从压实列经位图、[Rust 装配](../crates/pack/src/v4/matching_kernel/ColumnsProof.lean)、借用、正文及重装配推出物理 Pack 相等，结合索引验收得到两端查询观察 | 来源准备、容器、容量、字典和元数据还原、相同字节、读写和发布合同。完整边界见[第二层](rdf-reference.md#第二层如何消除中间假设) |
| [词典重建与来源名](../src/engine/RdfIdentityProof.lean) | `finish_named` 从同一次压实接到交付。按 UTF-8 字节偏移恢复全部拼写，用同一份解码结果调用 Rust 构造器。对每行将实际来源编号查回完整文档名，与该事实的所有断言来源按重数相等 | 输入词典和文档表对应编译结果，非空拼写可解析且容量足够，JSON 往返。Rust 分段循环经语法和原生测试核对，分段证明针对[独立模型](../crates/pack/src/v4/RdfIdentity.lean) |
| [规则词典扩展](../crates/compiler/src/v4_materialize/ExpansionProof.lean) · [RDF 词项编号](../crates/compiler/src/v4_materialize/RdfExpansionProof.lean) | 生产 `expand_terms` 输出严格有序的两路并集，词项与类型标签对齐，旧编号对应的写入等于该词项在新词典中的下标。由此推出实际映射切片满足 `Corresponds` | 两路输入严格有序且互斥，容量足够。依赖按序拉取、字符串比较、旧类型标签正确、新常量解析成功与规范拼写往返 |
| [文档到来源列](../crates/compiler/src/v4/RdfSourceProof.lean) | 从逐文档重映射和生产展开得到两列。每条断言出现都有且只有一个对应的来源编号，空文档照常占位。可直接推出初次压实的来源条件 | 文档名唯一，容器和枚举保持元数据顺序，初始列为空，行数和编号可表示。外层串行和并行遍历由 Lean 顺序组装 |
| [来源区间](../crates/compiler/src/v4/IntervalProof.lean) · [分组来源重建](../crates/compiler/src/v4/RdfGroupedProof.lean) | 生产 `interval` 在无偏移表时取单个编号，有偏移表时精确取两端。按物理行重建累计长度后读回完整来源，规则扩表与再次压实保持原始来源关系 | 已有 Pack 的列满足 `Aligned`，全部是断言。依赖原列按行传递、容器按序追加与切片、偏移可表示 |
| [RDF 物理列](../crates/pack/src/v4/RdfCompactProof.lean) | 由成功的物化结果和提取的行合并推出词典覆盖、四元组唯一、断言和来源逐行一致。新编译路径的 `compact_sources` 和已有 Pack 的 `compact_again` 同时给出 `rdf_build` 所需的行排列 | 四列排序保留整行，词表覆盖活动域，容量足够 |
| [位图到读取](../crates/pack/src/v4/matching_kernel/StoredProof.lean) | 从标志构造位图，推出三个视图使用的物理列与参考快照一致，每行来源对应同一排列。通过索引验收即可应用默认图观察定理 | [共用列定义](../crates/pack/src/v4/RdfColumns.lean)连接分别提取的生产函数。组合定理已从同一批压实列和装配函数推出这组条件 |
| [Pack 断言位图](../crates/pack/src/v4/matching_kernel/BitmapProof.lean) | 实际编码后读回的每一位与输入标志相同，超出行数的位为零。实际验收当且仅当长度和剩余位合法 | 输入为相同物理行顺序下的合并后断言标志 |
| [Pack 来源表](../crates/pack/src/v4/matching_kernel/ProvenanceProof.lean) | 实际验收当且仅当来源偏移量覆盖事实行，区间顺序、边界和文档序号合法，每行来源严格递增，推导行没有来源 | 证明构建和加载共同使用的数值表验收，不证明 metadata 文档字符串或原始 RDF 的来源语义 |
| [Pack 正文长度验收](../crates/pack/src/v4/wire_layout/Proof.lean) | 读入的正文长度当且仅当等于规范中各段长度之和时通过。加宽后的中间运算不会溢出 | 解码在分配向量前调用。未覆盖摘要、各段内容与 IO |
| [Pack 节读取边界](../crates/pack/src/v4/wire_layout/Proof.lean) | 真实读取器的端点计算仅接受恰好落在正文内的区间，接受合法空节，不会发生无符号回绕 | 底层切片和整数解码作为原语 |
| [Pack 正文往返](../crates/pack/src/v4/BodyProof.lean) | 生产写入器按 5 个计数和 10 个字段写入。对长度关系合法、容量足够且通过 P4 门槛的输入，读回原字段并恰好用尽正文。门槛返回错误时，错误原样传播，尚未读取任何数据段 | 字节序为小端，假设单个数值块、四元组块和字节段的读写符合规格。词项 UTF-8 和 JSON 作为原始字节。错误门槛定理同样要求可编码的字段形状，不声称已验证任意畸形输入 |
| [文件头与不可覆盖发布](../crates/pack/src/v4/FrameProof.lean) | 按 52 字节布局核对 magic、版本、正文长度、摘要的范围和拒绝顺序。写入后同步临时文件、不覆盖安装、同步目录，首个错误时停止 | 假设切片、整数、SHA-256 及单次文件操作语义。安装后目录同步失败仍可能看到新文件，不保证崩溃恢复。原生测试向 8 个操作分别注入失败 |
| [Dataset 路由](../crates/reasoner/src/v4/DatasetRouteProof.lean) | 默认图才含请求 Overlay。具名图请求只查询指定的已知图或全部具名图，且保留其图 ID。Pack 未知词项排除所有基础行路径 | 后两项连接路由输入与输出。SPARQL 求值库内部另列 |
| [请求词项与 Overlay](../crates/reasoner/src/v4/OverlayProof.lean) | 规范词典下，词项转成内部值再读回得到原词项。缺失词项保留原值。实际集合构造只收当前请求，过滤检查三列，Pack 默认图与请求的交集仅从请求中返回，结果无重复 | 前提为词典成功查找可回读、词项相等、集合及标准迭代语义。默认图输入需满足 P3 的匹配和去重合同 |
| [Dataset 供行](../crates/reasoner/src/v4/DeliveryProof.lean) | 逐行建立断言与推导图目录，闭包目录取并集。实际视图选择、词项绑定、路由和分派共同决定供行，具名图保留图 ID 并排除物理默认图 | 读入行和断言位符合 P2、P6。抽象分派定理依赖 `StreamLaw`。实际逐行处理另见下方的游标证明 |
| [默认图和具名图](../crates/reasoner/src/v4/GraphProof.lean) · [交付前后](../src/engine/GraphDeliveryProof.lean) | 同一份规则结果经压实、装配和原制品重载，默认图去重，具名图保留图 ID，参考 BGP 的解、投影与 DISTINCT 按多重集相等 | 词项和元数据往返、索引验收、全扫描、无请求 Overlay。图名绑定从行推导，外部优化与求值另验 |
| [带常量的扫描](../crates/reasoner/src/v4/IndexedProof.lean) · [重载前后](../src/engine/IndexedDeliveryProof.lean) | 提取的 Rust 绑定函数区分通配符、已存词项与外部词项。按图和 SPO 常量读取的候选行与独立筛选一致。只需原 Pack 通过索引验收，原制品重载后继承该结论 | 沿用上述交付前提。词典查找按首次出现建模。Lean 组合器只下推模式常量，初始绑定经联接处理。图目录、实际迭代器接线和外部求值另验，无请求 Overlay |
| [视图和调度](../crates/reasoner/src/v4/DispatchProof.lean) · [动态联接](../crates/reasoner/src/v4/DynamicProof.lean) | 记录 Rust 分派出的扫描请求，以同一请求定义执行 Pack 扫描。动态绑定可限制图和三列。图名未列出时证明没有匹配。原制品重载后仍与独立 BGP、投影和 DISTINCT 按重数相等 | 两个提取组以相同的物理行及编号为输入。依赖目录枚举、集合和参数传递。Lean 负责遍历左侧解，外部优化器的选择及执行顺序另验 |
| [临时事实与默认图](../crates/reasoner/src/v4/RequestOverlayProof.lean) | 从 Pack 实际列号调用 `overlay::base`，从本请求编码调用 `overlay::matches`，逐词回读，证明合并去重后的候选行与参考图相等。词典外的值仍能参与下一次联接 | 以已经生成的 RDF 三元组为输入，词典按首次出现编号。相等与集合成员关系用数学定义，迭代顺序不影响解的重数。资产生成和预算另验 |
| [实际分派](../crates/reasoner/src/v4/RoutedProof.lean) · [构建与重载](../src/engine/IndexedDeliveryProof.lean) | `routed_delivery` 从请求三元组构建临时集合，由同一个集合提供成员判断与行枚举。逐个绑定的扫描请求匹配真实分派，按实际枚举次序执行的基本图模式答案与参考结果按重数一致 | 成功物化、可信原字节交付及原索引验收。依赖词典、目录及集合适配合同。请求三元组的生成、外部 SPARQL 优化与执行另验 |
| [逐次读取](../crates/reasoner/src/v4/PullProof.lean) · [游标与变量匹配](../crates/reasoner/src/v4/CursorProof.lean) | 从两种 Pack 游标的实际下一步出发，证明 Dataset 逐行跳过默认图或重复事实、筛选临时行、切换来源。每个输出前缀均可从对应状态继续读到完整后缀。构建与重载两端的动态扫描都满足该条件 | 词典与索引前提同上。请求集合枚举完整且无重复，借用和克隆保值，外部行装配按标准库语义。逐行保证针对一次实际枚举，未规定查询结果排序 |
| [派生预算](../src/engine/ChargeProof.lean) · [交付后查询](../src/engine/BudgetDeliveryProof.lean) | `charge_exact` 验证提取的 Rust 计费决定、错误类别和集合更新。`stream_exact` 证明逐行决定与全部行数、唯一事实数的最终比较一致。`budgeted_answers` 连接到构建和重载后的查询 | 计费从空集合与零开始。要求集合适配器满足读写约定，成功求值的行与参考资产产生的行按重数相同，输出容量足够。访问器遍历由 Lean 驱动 |
| [请求隔离](../src/engine/IsolationProof.lean) · [任意请求次序](../src/engine/isolation.lean) | 从有效缓存出发，任意锁内请求序列与独立编译逐项相符，拒绝复用上一配置。每次校验新建请求状态，派生事实由本次有序调用累积 | 假设标准互斥、不可变共享、配置和 Shape 唯一决定编译结果、容器容量可表示，单次求值遵守接口。线程与外层字段接线另有并发回归 |
| [Engine 发布](../src/engine/PublicationProof.lean) · [反例](../src/engine/publication.lean) | 成功的候选且标记完成时才初始化，拒绝失败及未完成候选，构建统计原样传递 | 依赖读取完成位、初始化和错误构造。语义闭合的推论另要求可信生产者。见[加载边界](core-v4.md#加载的信任边界) |
| [构建、保存和加载](../src/engine/LifecycleProof.lean) | 从生产物化成功结果证明合并后的事实集保持最小闭包，读回原构建正文并发布后十个字段和闭包保持一致 | [E1 前提](core-coverage.md#最后三项的成立条件)包含排序、原字节交付与字段适配器，不验证外来 Pack 的生成历史 |
| [SHACL 预算](../src/shacl/BudgetProof.lean) | 未命中缓存的一次组合求值只在深度和工作量都未超预算时通过，并准确递增访问次数，不发生溢出 | [请求内访问](../src/shacl/VisitProof.lean)另验命中、递归、失败清理和发布，依赖集合操作与内层调用语义 |
| [查询准入与投影](../src/query/RequestProof.lean) | 对全部词元核对外部查询关键字和前缀例外，按请求种类和数据集判断准入，逐行隐藏绑定列，保留顺序和重复行，首个错误中止 | 依赖词法拆分、关键字判断、Spargebra 分类和单行 JSON 列过滤，未证明词法检查覆盖全部 SPARQL 文法 |
| [参数访问器](../crates/reasoner/src/parameters/TraversalProof.lean) · [请求执行](../src/query/RequestProof.lean) | 核对 bind_tables 和 VALUES 模板进入访问器的调用，按具体 AST 字段顺序访问参数，保留左右操作数、可选分支和全部列表元素。请求传递解析后的初始绑定，按内部查询执行，恢复公开列。派生 SELECT 按原始投影判断 s、p、o 是否齐全。任一步错误阻断返回 | 字段投影由受限的 syn 提取器生成。依赖解析、词项转换、单步调用和 JSON 适配器 |
| [参数和 VALUES](../crates/reasoner/src/parameters/PolicyProof.lean) | IRI 位置及主语拒绝字面量，语言和类型不能并用。检查已使用参数计数、变量列与表的唯一性、每行宽度。外部表仅能写空槽，不再作为模板访问，不改变已用参数集合 | 依赖声明集计数、表名匹配、词项转换和模板访问器。原生测试覆盖同名 IRI 分别作为数据和模板、重复行及 UNDEF |
| [Manifest 绑定与发布的组合](../src/engine/PublicationProof.lean) | `original_or_collision` 串联 P9 和 E1 两个生产函数。给定原始字节与其对应的 Manifest，若接收的字节通过绑定且发布成功，要么原 Pack 标记完成且得到的就是该 Pack 与对应的 Engine，要么两份不同的等长字节有相同摘要 | 未假设 SHA-256 是单射。外部 Manifest 的真实性、原始构建的闭包正确性、文件读取及两个函数之间的接线仍是边界 |
| [SHACL 属性路径](../src/shacl/PathProof.lean) | 按剩余深度对 IRI、反向、零次以上、一次以上、可选、备选与顺序路径递归生成 SPARQL 表达式。子路径共用相同的剩余层数，按列表顺序读取，首个错误中止 | 已核对读取的路径谓词与优先级。依赖首个对象查询、RDF 列表解析及字符串拼接。根调用给 32 层额度，不验证下游 SPARQL 求值器 |
| [SHACL 组合约束](../src/shacl/ConstraintsProof.lean) | 对任意有状态的子形状求值器，核对全部子项的成功计数或首次命中即止及错误传播。证明 or、and、xone、排除兄弟和限定计数的边界，ASK 必须为真、SELECT 必须为空才通过，类型混用拒绝 | 单次子形状求值依赖图与回调。参数、Core 和查询调用见下一项 |
| [Core 与扩展约束](../src/shacl/EvaluationProof.lean) | 核对何时向 Core 提交当前焦点、参数组合及上限、this/currentShape/value 绑定、直接 SELECT 每行报告和自定义校验每值至多一份违规，拒绝错误结果类型 | 依赖图枚举、键值操作、查询、原生 Core 和单条报告构造。原生测试同时检查多值的最后一组参数和错误的 ASK/SELECT 声明 |
| [SHACL 目标与视图](../src/shacl/TargetsProof.lean) | 核对闭包视图、按类型或目标声明自动发现 Shape、所选 Shape 的准入与焦点覆盖，按实际目标列表逐项组合，成功时集合成员精确，单个求值错误使整体失败 | 依赖图索引和子类查询、标准集合语义、RDF 谓词映射与每个 SPARQL target 的求值。图查询实际接线由原生回归核对 |
| [SHACL 汇总](../src/shacl/ReportProof.lean) · [模型](../src/shacl/report.lean) | 按 Shape 和焦点逐次传递求值状态，错误中止，不丢失延迟错误。每组只计自身目标，重复违规只输出一次，conforms 当且仅当原始违规为空 | 依赖单次求值、可表示的目标总数和每个成功前缀的累计违规数，以及标准 Vec 操作。按规范 JSON 字符串排序使相同违规相邻，最终 JSON 字段装配由原生回归核对 |
| [Pack 上界源码证明](pack-matching-verification.md#生产上界的源码证明) | 当前缀等于上界，实际调用的图坐标比较包含相等项，覆盖全部 `u32 × u32` 输入 | 不覆盖三列前缀比较、边界二分或迭代器 |
| [索引选择源码证明](pack-matching-verification.md#anneal--lean-4-证明) | Anneal 捕获 Rust `select_index`，用 Lean 验证选中最长绑定前缀，平局顺序确定 | 单函数凭据，不覆盖二分边界和结果迭代 |

## 仍未覆盖的生产路径

下表是核心入口的验证缺口，不把单测、黄金语料或对依赖的信任计为 Lean 源码覆盖。

| 模块 | 尚未连接到 Lean 的生产行为 |
|---|---|
| [编译](../crates/compiler/src/v4.rs) | 文档枚举、空白节点映射表、并行排序、外层重映射与 Statement 适配器接线。已证明源字节绑定摘要与解析、空白节点的数字命名隔离，RDF 外部解析边界另列 |
| [物化](../crates/compiler/src/v4_materialize.rs) | Rule IR 分段证明之间的闭包和字段投影、规范化词元枚举、标准集合原语以及最终 Pack 调用点。常量收集与词典合并已提取，仍要求规范拼写和外部解析提供正确标签 |
| [Pack](../crates/pack/src/v4.rs) | 数值与切片原语、字典字符串边界、UTF-8、JSON 和文件操作适配器接线。位图与来源表的数值校验、Manifest 绑定另验 |
| [查询适配](../crates/reasoner/src/v4.rs) | 词法拆分及歧义词元的解析与前缀展开、AST 单个槽位转换、初始绑定词项解析、投影变量增补、CONSTRUCT 模板与已绑定空白节点的区分、结果序列化与外部求值契约。Q2、Q4 的词典、集合及流接口依赖由原生测试核对 |
| [引擎](../src/engine.rs) | 排序和 Statement 转接、字段装配、外部生产者可信性、共享图初始化、配置键生成和请求回调装配 |
| [校验](../src/shacl.rs) · [数据图](../src/rdf_graph.rs) | 候选 Shape 与索引的接线、图索引和子类遍历、RDF 列表解码、实际集合与访问状态的表示、报告 JSON 装配，以及 SHACL 外部求值契约。Pack 提供的默认图投影已单独证明 |

## 物化规则覆盖的假设

`LeastClosure` 是独立规格。结果包含全部种子事实，对给定规则封闭，并且包含在任何满足这两条的集合中。模型的前提和 Rust 接口对应如下。

- 有限事实域包含全部种子和所有规则头。输入是变量已经绑定、静态过滤已经通过的规则实例。
- 每条规则有非空的正向前提。第一次以全部种子作为 delta，此后以本轮新增加的事实作为下一轮的 delta。每个规则实例只需有一个前提来自 delta 即可触发。
- Lean 证明每个未停机的轮次都会增加事实，因此有限事实域上不会提前截断，也不会无限循环。空种子不能凭循环规则推出新事实。

源码定理 `RuleJoin.evaluate_correct` 在这些数学模型与实际单规则求值之间建立了一段连接。规格定义一条合法联接见证如何逐原子选行，要求四坐标与同一绑定相容，不引用 Rust 的索引选择、递归控制或回滚。源码定理从真实候选游标和绑定推出等价于穷举行选择，接上真实过滤和推导头。只要容器遵守显式接口合同，成功时集合成员当且仅当原来存在或有合法推导见证。失败时不声称输出集合完整。Lean 的公理审计不依赖未实现的容器公理，实际标准容器适配器由 Rust 回归核对。

生产入口 `saturation::run` 的证明由三层组成。`RuleFrontier` 验证输入去重、事实差集和全量关系、推导日志及下一轮 delta 的同步更新。`RuleRound` 把实际规则循环接到单规则 pivot 证明。`RuleSaturation` 用「继续就有新事实」证明有限闭合域上的终止，用闭合性和最小性定义结果；这个域是证明前提，不是运行时预算。报告失败时证明存在来自可达事实状态的非法推导。成功时证明最终闭包不含可触发的非法推导头，新增日志无重且与初始输入不相交。生产的 `saturation::checked` 用实际验收器建立求值前提，槽号合法、头和过滤器引用有绑定的槽、规则体非空。M1 的准入、规范化和编码由表中独立的源码定理检查。M3 的桶适配器从可变条目的读写定律推出具体行号追加，不再直接假设按键追加符合预期。

[RdfRefinement.checked_exact](../crates/compiler/src/v4_materialize/RdfSaturationProof.lean) 进一步把生产入口接到 [Datalog](../crates/compiler/src/v4_materialize/Datalog.lean) 的全部具名赋值。在规则合法、初始行与词典及程序布局相符、存储实现遵守接口且参考闭包长度可表示时，证明完整成功与拒绝条件。证明直接由参考后果构造有限闭合域。详见[前提和第二轮反例](rdf-reference.md#带变量的规则如何对应生产物化)。

## 已确认的生产缺陷

`b9bc804` 的真实 Rust 构建器接受 `"\u0061"` 作为字典键。对只含这一对象的
物理四元组，`ASK { <urn:s> <urn:p> "a" }` 返回 `false`，因为查询按解析后的
规范拼写 `"a"` 查找。用未修改的生产实现先跑出这个反例，再增加验收证明和构建、
加载、查询回归。Pack v4 原产物格式不变，旧版误接纳的非规范字典现在会明确拒绝。
这是真实缺陷，不计为故意改坏 Rust 的负对照。

## 源码旁维护

`matching.rs` 与 `matching.lean` 同目录。实际索引验收、搜索、迭代和默认图去重的精化证明分别在 `matching_kernel/` 内，紧邻 `matching_kernel.rs`。默认图并集的独立规格在 `v4/dataset_union.lean`。物化模型与 `v4_materialize.rs` 并排，生产递归联接和推导头的源码证明分别贴着 `join.rs` 和 `head.rs`。Anneal 请求、规格和证明放在对应 Rust 文件的同名子目录。根目录 `CoreProofs.lean` 只负责汇总与公理审计。

## 入口组合

[Engine 公开方法的证据与前提](core-coverage.md#engine-公开方法如何连接)把 Rust 语法调用检查、Aeneas 源码定理、外部回调约定和原生往返测试分开列出。CI 先编译各模块的正向提取，然后由 `scripts/check-lean-lifecycle.sh` 检查入口和组合定理。普通应用的构建和加载均无需 Lean。

两份翻译中的视图类型各有自己的命名空间。分别编译后一起导入时，Lean 为它们派生的同名实例 `instDiscriminantViewIsize` 会冲突。组合任务通过 [Lean 模块设置](../scripts/dataset-imports.json) 在编译 Dataset 时先导入 FullPack，由 Lean 为实例分配不同名称。两次编译读取同一份未经修改的 `DatasetRust.lean`。CI 比较两边 `ontokiln_reasoner` 命名空间内非定理声明的类型和定义，检查方式与[规格依赖](core-coverage.md#自动核对)相同。同时核对编译器生成的辅助证明的命题。

CI 保留 `scripts/check-lean-source.sh pulls` 的独立提取。投影、索引、临时集合、逐行联接、迭代和游标这六个模块在两个环境中分别编译。两次编译首次用到 `3#usize` 的位置不同，Lean 会复用第一次生成的上界证明。独立编译的 `project._proof_2` 和组合编译的 `Scan._proof_1` 必须都是定理且命题相同。审计从独立编译的表达式预测组合结果，仅允许这一处闭合证明引用换名，逐项比较定理名称、命题和依赖声明。原有两份清单仍按独立编译的原始指纹核对。

[调用记录](../crates/reasoner/src/v4/DispatchProof.lean)的 `at_view` 先用空参数记录四种扫描请求。`replay` 进一步证明对任意接收对象、临时行迭代器和回调，直接执行分派与用同一请求调用相应回调的返回值一致，包含失败的情况。[组合定理](../crates/reasoner/src/v4/RoutedProof.lean)把 `overlay::internalize`、`names_for`、`plan` 和 `dispatch` 与 Pack 游标放进同一个 Lean 环境，证明每条左侧解使用的参数和行。图目录须完整枚举相应集合。若输入的图编号与断言位来自所有物理行的一个排列，`registered` 从实际登记函数推出目录成员条件。

[临时集合](../crates/reasoner/src/v4/InputProof.lean)从长度可由机器字表示的 RDF 三元组列表构建。`term_law`、`set_law`、`visit_witness` 和 `directories` 分别为词典、集合、枚举和图目录提供实例。具体实现仍须满足相应的读取、相等、插入及枚举约定。详见[从派生查询到实际扫描](rdf-reference.md#从派生查询到实际扫描)和[读取中途暂停](rdf-reference.md#在结果中间暂停读取)。

### 派生查询的两个计数器

[逐行函数](../src/engine.rs)由 Aeneas 随 `ManifestRust` 提取。CI 要求单独的计费证明和与 Pack 组合后的命题都可追溯到 `charge_derived`。函数先检查行数能否加一，再比较行数上限。集合有空位时以插入结果判断是否输出新事实。额度已满时只检查成员，重复行仍可通过，新事实直接拒绝。`list_law` 给出列表实现作为集合接口的见证。具体 HashSet 的相等性、容量、克隆及插入结果仍需满足这些条件。

`stop` 不依赖后续行或集合定律。任意前缀已经触发拒绝时，给它追加任意行仍返回拒绝。`request_result` 的前提更强，需要至多 32 条资产且参考资产求值成功，才能比较完整的潜在行流与最终基数。遍历顺序不改变成功条件。不同顺序下首先耗尽的是哪种预算可能不同。

[原生测试](../tests/v4_api_composition.rs)给同一个请求连续提供两条相同事实和一条新事实，末尾再放一条非法查询。测试检查先出现的错误、空请求、32 和 33 条资产、前后两次查询隔离，以及保存和重载后的行为。语法检查核对计数器回写、两项上限传参、错误转发和集合适配器。外部执行器会产生什么行、何时调用访问器、收到错误后是否停止，仍靠适配约定与测试。

### 逐条执行派生查询

[独立规格](../src/query/Derived.lean)把每个基本图模式连同初始解、投影和结果模板解释为 `Asset`。参考端保留之前访问过的每一行，读取图时对事实去重，在整条链结束时核对两个计数。参见[四步用例](rdf-reference.md#后一条查询能看到什么)。

1. [read_both](../src/engine/DerivedReadProof.lean) 在两个 Pack 上分别运行索引读取。只要当前可见集合与已完成查询产生的事实相同，投影结果就与参考端按重数相同。若 SELECT 的任一行缺列或词项非法，两端都拒绝。CONSTRUCT 略去无法实例化的语句。
2. [batch_exact](../src/engine/ChargeProof.lean) 逐行调用提取的 `charge_derived`。每批开始时保留前面的计数和集合，只清空本批的输出缓冲。成功时，先前集合追加本批输出后恰好列出所有已接受的不同事实。
3. [chain_answers](../src/engine/DerivedChainProof.lean) 把上述两步装入从 Rust 提取的 `isolation::derive` 循环。循环从空切片开始，只有成功的批次能推进到下一条查询。前缀超限时，之后追加任意结果都无法满足最终预算。若请求成功，原 Engine 和重载 Engine 各自把输出传给最终集合构建器。

适用前提是 `routed_delivery` 给出的原制品交付条件、原索引通过验收、空的请求集合满足集合操作约定、事实上限可由机器字表示，且请求已通过 32 条查询的准入。该结论不要求事先给出整条链的结果行，也不假设参考求值成功。用 Lean 提供回调，基本图模式求值和输出转换在 Lean 中完成。外部求值器的逐行行为、首个错误的具体类别及内存分配仍有依赖。模板新建空白节点、排序和切片等未纳入此片段。

CI 单独读取 `chain_answers` 的编译命题，检查能否沿定义追溯到查询循环、逐行决策、临时集合构建和参考请求。其他定理中出现同名函数不能替代这次检查。`core-boundaries.tsv` 的 `chain_answers` 行是该定理引用的 Rust 声明，和组合组的记录有重叠。语法检查还覆盖 `Pass::run` 向闭包传递的切片和 `Pass::extend` 对更新的追加。

### 构造新节点后再查询

[模板模型](../src/query/Construct.lean)用调用作用域、解的出现位置和模板标签表示新节点。即使两个解的内容相同，也能通过位置区分。对解列表的任意排列，`construct_perm` 构造一对互逆的位置映射。它们只改动指定作用域内的规范标签，递归处理嵌套三元组。主语、谓词或宾语无法实例化时，两边略去同一条语句。[后续读取模型](../src/query/ConstructRead.lean)证明同一映射保持变量绑定、联接、投影和 DISTINCT。

[组合证明](../src/engine/TemplateProof.lean)在一个已接受的派生前缀后执行一次带新节点的 CONSTRUCT。两端的前缀行和计数相同，集合状态和枚举顺序可以不同。

1. `process_exact` 将实例化结果逐行送给提取的计费决策。重命名保持出现次数和去重后的基数。超限时拒绝，成功时已见集合和累计输出都与参考端一致。
2. `fresh_answers` 从原 Pack 和重载 Pack 各自读取解。两端分别找到与同一参考结果的对应关系。后续集合构建器收到的是各自实际生成的词项。
3. `observe_answers` 在成功后固定一次对应关系。对构建器的每种完整枚举，任意后续基本图查询的解在该对应下与参考答案按重数相同。查询常量和初始绑定若引用新节点，比较时也要一起改名。未引用新节点时可原样使用。

调用方必须分配未占用的作用域。计费比较要求前缀、模板常量和解中的绑定不占用它，后续查询比较还要求所选视图的默认图、具名图和图名不占用它。依赖索引验收、制品交付、词典与集合操作约定及可表示的输入长度。模板展开和 BGP 求值在 Lean 中完成，生产端的解析、外部求值器及新节点分配器由[公开接口回归](rdf-reference.md#同一个标签何时表示同一个节点)检查。多步结果见[连续构造和跨步联接](#连续构造和跨步联接)。

CI 分别从 `fresh_answers`、`observe_answers` 出发追踪编译命题的依赖。前者必须到达模板展开、索引匹配、计费和集合构建，后者必须从已交付状态到达集合构建、索引匹配及变量与查询的重命名。两组记录单独列在 `core-boundaries.tsv` 中。

### 连续构造和跨步联接

假设第一步为每个订单生成一张收据，第二步又为每张收据生成一个签收记录。第二步在同一条边上同时引用旧收据和新记录。即便两次执行中的名字和行序都不同，每张收据仍须接到自己的记录上。

[输入条件](../src/query/ConstructScope.lean)只检查调用作用域互异，且与输入图、图名、前缀、查询常量、初始绑定及模板常量中的空白节点作用域分离。后续查询通过变量读取旧节点。`available` 逐步证明基本图匹配和投影不会引入当前作用域的名字。`later` 证明追加本次结果后，余下调用的作用域仍然可用。[非空示例](../src/query/ConstructScopeCases.lean)给出两个合法调用，以及重复作用域、图名冲突和初始绑定冲突三种反例。

[第一层](../src/query/ConstructChain.lean)的 `advance` 每次给已有的对应关系追加一个可逆映射。它先沿用前面确定的映射处理旧节点，再为当前解的每一次出现选择位置。归纳定理 `chain` 适用于任意有限长度的构造链。`counts` 同时保留原始行数和去重后的事实数，`read_aligned` 将同一套映射用于全部后续基本图查询。`as_steps` 将该解释器与既有派生请求定义相连。

[第二层](../src/engine/ConstructChainProof.lean)把归纳步骤放入提取的 Rust 查询循环。回调只从当前切片和 Pack 计算解，用实际生成的名字调用逐行计费。若一个前缀已超限，继续追加也不能让它满足最终预算，因此可立即拒绝。成功时，`construct_answers` 对原 Pack 和重载 Pack 分别给出与同一参考请求匹配的结果。节点映射在最终集合枚举及查询之前确定。CI 从该定理单独检查循环、计费、索引匹配、集合构建、参考请求和节点映射的依赖。

适用范围为通过入口准入的至多 32 条已解析 CONSTRUCT，每步可使用基本图模式、初始解、投影和 DISTINCT。混合 SELECT 的情形见下节。保留可信交付、索引验收、词典和集合操作、容量前提。模板实例化和基本图求值由 Lean 驱动，生产解析、优化、分配器及外部迭代由原生测试补充。参见[32 步用例](rdf-reference.md#连续创建并引用新节点)。

### 混合派生查询

[参考定义](../src/query/Mixed.lean)把 SELECT s/p/o 视为内核规定的派生输入。缺少列、遇到未绑定的值或 RDF 列位错误时，整个资产失败。CONSTRUCT 模板中不能生成三元组的语句被略过。只有构造调用分配新作用域，但两种查询的输入都须避开已预留的作用域。

[参考定理](../src/query/MixedChain.lean)对任意有限长度、每步求解结果可任意排列的请求归纳。`select_exact` 证明重命名和乱序不会改变整批成功或失败。成功时，SELECT 沿用已有对应关系，CONSTRUCT 追加一套双向映射。`as_steps` 把这套定义接回既有请求解释器。

[生产定理](../src/engine/MixedChainProof.lean)使用提取的 Rust 循环，覆盖准入的最多 32 步。预算拒绝、无效 SELECT 和成功交付都与同一参考请求对应。只有成功分支交付完整去重结果。拒绝分支比较是否失败，未要求不同枚举顺序首先报告同一错误。原制品交付、索引、集合、容量及外部解析和求值的边界与连续构造相同。CI 单独检查 `mixed_answers` 是否依赖两种输出语义、Rust 循环、计费、索引匹配及临时集合构建。

## 前提能否成立

如果验收器总是拒绝，那么“通过验收的索引一定可以正确查询”依然成立。为避免这样的遗漏，[P1](../crates/pack/src/v4/matching_kernel/IndexProof.lean) 同时证明合法索引一定通过，并为任意四元组构造能通过索引检查的单行布局。这个例子只验证索引，不检查词典、来源和元数据。[Rust 对照](../crates/pack/src/v4/matching_verification.rs)直接排序四条物理行，逐个改变 SPO、POS、OSP，枚举长度 0 到 5、行号来自 0 到 4 及 u32 最大值的 27,993 种输入。

[编译产物检查](../scripts/InspectObligations.lean)打开最外层量词，拒绝直接写成 True、两侧相同的等式或等价式、原样复述前提的结论。它在外层假设中搜索直接矛盾，沿结构体的证明字段和合取最多展开四层。它不会把析取的两边同时当成已知，也无法判定任意前提是否相容。复杂算术、隐藏在定义或后置条件中的矛盾仍可能遗漏。

构造证明可以进一步说明特定前提有解。

- [C4](../crates/compiler/src/v4/TermRemapProof.lean) 为任意三个词典值构造含默认图和三个有效下标的四元组。
- [M7](../crates/compiler/src/v4_materialize/SaturationProof.lean) 用列表和按键存储的切片分别实现事实集与索引桶的约定。追加仍需有剩余空间。
- [请求](../src/engine/ApiProof.lean)、[发布](../src/engine/PublicationProof.lean)与[缓存](../src/engine/IsolationProof.lean)分别构造满足适配约定的操作，包括允许失败的请求计划和只改变指定键的缓存写入。

每个构造只说明相应约定可以实现。它们没有证明生产哈希表和全部回调同时满足所有前提。[原生对照](../tests/v4_api_composition.rs)对三个谓词之间的 64 种无自环有向图和 7 种非空初始集运行 448 次构建，用 Warshall 算法独立计算可达集，核对闭包、断言标记、去重和增加初始事实时的单调性。这里仅枚举保持主宾语的单体规则。

## SHACL 查询中的实际反例

同一焦点 `<urn:a>` 下，`ASK { FILTER(1 < 2 && $this = <urn:a>) }` 应与去掉运算符两侧空格后的结果相同。原扫描器把 `<2&&$this=<urn:a>` 整段当成 IRI，遗漏了焦点绑定。更隐蔽的情况是 `FILTER(1<2&&EXISTS{$this$PATH<urn:bad>})`，未替换的 `$PATH` 成了任意谓词。只有 `<urn:other>` 指向坏值时，检查 `<urn:p>` 也会误报。

[Q3 源码证明](../src/query/RequestProof.lean)约束候选 IRI 的扫描和注释行尾。形如 `1<2&&$x>0` 的片段仍可能看起来像相对 IRI。SHACL 从解析器输出的规范拼写提取变量名，只缓存查询计划和变量名，每次重新绑定焦点和参数，执行时使用原查询语法树。[回归用例](../tests/v4_shacl.rs)分别检查焦点变化、正确与错误谓词、转义字符、注释、字符串和变量前缀。

### 不能只数 SELECT 返回了几行

同一焦点对应三组不同的 `(?path, ?value)`。如果只复制三次相同的报告，最终去重后只剩一条。原来的定理只保证按行数复制，无法区分这些结果。现在，仅当查询未投影结果字段时才沿用这条路径。其他直接约束在去重前按解生成报告。

[规格](../src/shacl/constraints.lean)用列表映射和全表失败判断描述结果。[源码证明](../src/shacl/EvaluationProof.lean)对任意长度可表示的输入切片证明循环与该规格一致，包括末行失败时不返回任何成功前缀。构造定理给出满足单行判定与渲染约定的适配器。原生对照另行验证实际的 RDF 解码、查询投影、当前 Shape 绑定、值的词项身份及保存加载前后的一致性。

### 从单行到完整 SHACL 报告

[参考模型](../src/shacl/RdfBatch.lean)分别给出限定计数、组合约束和报告失败的充要条件。形状不匹配、兄弟形状匹配或此前已有违规，都不能吞掉一次求值失败。`report_trace` 证明选定目标后的扁平访问序列与按形状分组的独立报告等价。前提是每组形状、目标的枚举顺序和每次访问的语义与参考任务一致。目标发现失败另由 `report_failure` 描述。

[生产证明](../src/shacl/BatchProof.lean)的 `aggregate_exact` 允许访问更新状态、返回重复结果或出错。每次访问只要求错误一致或返回相同的违规集合。若最终数据检查失败，报告也必须被拒绝。成功时，覆盖列表、形状数、目标对数、去重后的违规集合及数量、合规判断都与 RDF 模型一致。

`direct_exact` 用已给定的 SELECT 绑定调用提取的 Rust `evaluation::solutions`，把它的输出交给提取的 `report::aggregate`，免除单独假定直接约束的一次访问正确。适用范围为每次访问一个直接约束，末尾数据检查成功。仍依赖分组与目标、向量操作、可表示的长度、外部查询求值及 RDF 与 JSON 编解码。原生递归、缓存和模板展开没有在此被整体证明。CI 对该定理单独查验两段生产调用，另用语法检查和[公开 API 测试](../tests/v4_shacl.rs)防止报告丢失词项身份。

### 请求内缓存与递归访问

[独立规格](../src/shacl/budget.lean)以形状和焦点为键。命中已完成结果不计费，重复进入活动键报递归错误。未命中先验深度再验工作量，准入后先计费再执行内层。失败时保留成功的子调用，撤销自己的活动标记，禁止发布失败键。[手写用例](../src/shacl/BudgetCases.lean)覆盖预算边界、嵌套失败和再次访问。

[访问证明](../src/shacl/VisitProof.lean)的 `evaluate_exact` 对照提取的 `budget::evaluate`，同时比较返回值和缓存、活动键、深度与工作量。要求访问次数准确、下一层深度可表示，按接口解释集合操作和内层调用。`session_witness` 给出这些操作的共同实现。若内层能恢复栈、保护已有缓存和调用者的活动键、保持工作量单调且不超限，`evaluate_restores` 证明外层也满足这些条件。模型的 `compose` 和 `run_framed` 支持顺序组合和逐层嵌套。

[报告组合](../src/shacl/VisitReportProof.lean)的 `report_exact` 从空请求出发，把状态逐次交给后续形状和焦点，最后保留延迟数据检查。由保持性证明保证每次顶层访问归来时栈为空。仍要求调度长度和每个成功前缀的报告长度可表示。

[直接约束](../src/shacl/CachedDirectProof.lean)进一步实例化访问体，连接提取的 `evaluation::solutions`、`budget::evaluate` 与 `report::aggregate`。每次访问一个直接约束，每个键的 SELECT 绑定已给定且稳定。深度为正、工作额度至少为调度长度时，`transparent` 证明命中缓存仍保留逐行结果的顺序和重数，或传播同一次失败。末尾数据检查成功时，`cached_direct_exact` 还将最终结果接回独立 RDF 报告。保留目标分组、向量操作与容量前提，允许不同键产生相同违规。

CI 分别查验各段定理的规格和 Rust 依赖。具体的键、回调签名和方法体由语法检查核对，[公开接口回归](../tests/v4_shacl.rs)覆盖共享子形状和循环引用。真实有序集合的实现、任意递归形状的内部求值、外部查询和报告编码仍是验证边界。共享的不可变 Schema 缓存与请求内的结果缓存分开处理。

### 嵌套逻辑列表

[独立模型](../src/shacl/RdfNested.lean)把解析后的形状表示为叶子测试，或一个有序的与、或、恰一列表。每一项使用同一焦点，按形状和焦点查缓存。模型先收集每项的布尔结果，再按逻辑定义判断。任何子调用报错都终止整组，保留出错时的请求状态。工作量和深度各有上限。即使额度已用尽，命中缓存仍然合法。

[扫描证明](../src/shacl/ConstraintsProof.lean)的 `scan_correct` 同时比较提取循环的计数或错误，以及最后的状态。[判断证明](../src/shacl/LogicalProof.lean)的 `combine_exact` 将这个逐项计数的实现对照完整布尔列表。额外满足子结果只取决于图和焦点时，`combine_semantics` 把结果接到已有的独立 `RDF.Validation.logical`。有预算和缓存的嵌套证明不要求这个额外前提。

[递归证明](../src/shacl/NestedProof.lean)的 `handler_correct` 对递归层数作归纳，交替调用提取的 `budget::evaluate` 和 `constraints::combine`，用逻辑请求状态实现缓存与活动集合。`nested_exact` 从空状态比较根的完整返回值和状态，证明栈恢复、工作量不超限，模型专用的递归耗尽与状态越界错误不可达。允许有环的形状图。每个列表的长度须能表示为 `usize`，深度上限须小于 `usize::MAX`。实际解码限制为每个列表最多 256 项。

[入口语法检查](../scripts/ast-edges/src/api.rs)核对选中集合的依赖遍历循环、逻辑列表到运算符的映射、子形状和焦点传参及违规分支。[公开用例](rdf-reference.md#逻辑列表里的命名形状)检查命名引用、匿名子形状、普通取值、命名尾节点、内嵌及外部 Shapes 和保存重载。列表解码、依赖遍历的完整性、原生叶子测试、单个形状同时含多组约束时的组合、实际缓存容器与 JSON 报告仍在该递归证明之外。这里缓存的是合规布尔值。

### 从子形状到逐值报告

[独立规格](../src/shacl/RdfNested.lean)的 `valueRows` 先收集同一焦点下每个取值的合规结果，再与输入逐项配对。子调用失败时保留已经消耗的工作量，整组不产生可发布的行。焦点属于父形状，违规值属于被检查的词项，二者可不同。

[组合证明](../src/shacl/ValueReportProof.lean)的 `emit_exact` 证明逐值构造行与先收集再配对具有相同的结果和退出状态。`aggregate_values_exact` 从空的子形状缓存出发，组合提取的 `budget::evaluate`、`constraints::combine` 和 `report::aggregate`，比较完整的带类型报告，包括覆盖、排序去重、计数、合规标志和末尾数据检查。每个已调度形状选择一个节点、否定或逻辑列表约束。子形状可以继续嵌套逻辑列表。缓存与计费跨取值和调度项传递。

`prefix_capacity` 用输入取值的总数约束任意成功前缀的行数，无需预知会有多少违规。`vector_witness` 为任意排序键构造满足向量合同的实现。它证明这些前提可以同时成立。实际 JSON 排序和相邻去重仍要求相同的行排在一起。

前提包括给定的目标分组、路径取值、报告元数据、叶子结果、向量合同、可表示的列表长度、调度项数和取值总数，以及小于 `usize::MAX` 的子调用深度上限。证明中的预算只计子求值器，外层父形状的入栈和计费、同时启用多个约束、真实缓存容器和 JSON 编解码尚未端到端证明。逐值循环由 Lean 适配器连接，实际 Rust 分支与字段另由[语法检查](../scripts/ast-edges/src/api.rs)和[公开接口回归](rdf-reference.md#同一属性下的多个违规值)核对。

### 父子形状共享完整报告

同一个子形状可以先用于逻辑判断，再被另一个父形状作为属性引用。第一次只需要知道有没有违规，第二次需要原始行。如果缓存只保留合规标志，第二次就无法恢复子形状、焦点、路径和违规值。[两个目标的例子](rdf-reference.md#先判断再取明细)检查这种顺序。

[独立规格](../src/shacl/RdfComposed.lean)以形状和焦点为键。每个键对应一次失败，或一组初始违规行和有序检查。每项检查带已解析的值。属性引用原样追加子报告，节点、否定和逻辑列表只观察子报告是否为空，失败时构造父行。编码再读回必须保留整个列表，包括重复行和顺序。缓存命中不再消耗工作量，最终聚合才排序去重。循环、深度、工作量、子调用或单次报告行数检查失败时，不缓存失败的父结果，也不发布部分报告。

[生产组合证明](../src/shacl/ComposedProof.lean)有三处连接。

- `action_exact` 与 `loop_exact` 把逐次追加的结果和退出状态同递归拼接的规格比较，覆盖空序列、混合约束及中途报错。
- `handler_exact` 按剩余层数归纳，将提取的 `budget::evaluate` 和 `constraints::combine` 接回同一个请求。根和子调用都经过缓存、活动栈及预算检查。`root_exact` 证明从空请求出发，状态与返回值一致，栈恢复，工作量不越界，规格额外引入的层数耗尽和状态越界错误不可达。
- `batch_exact` 将同一求值器接到提取的 `report::aggregate`。各组共享请求状态，最终比较带类型的完整报告或错误。前置条件包括逻辑列表、目标总数及去重前每个成功前缀的行数可表示，深度上限小于 `usize::MAX`，向量操作满足合同。属性引用可能转发多行，不能直接套用逐值版本的一值一行上界。

形状选择、路径和列表解码、初始行及元数据、检查次序和末尾数据检查由外部给定。当前公开入口将工作量上限设为 `usize::MAX`，[独立用例](../src/shacl/ComposedCases.lean)另测小额度的精确边界。多约束循环由 Lean 适配器连接。实际 Rust 循环、缓存容器和 JSON 映射另用语法检查与原生测试核对。限定计数使用下文的扩展证明，保留原有的 `batch_exact`。

### 限定计数的状态与失败

[独立定义](../src/shacl/RdfNested.lean)先逐次收集判断结果，再数其中的真值。[生产侧证明](../src/shacl/ComposedProof.lean)逐个更新累计值。以两个值为例，第一个合格，第二个已被兄弟形状排除，但另一个兄弟执行失败。返回 1 会把失败误报为成功。正确结果是保留失败时的状态并返回错误，上层拿不到部分计数。

| 定理 | 输入与结论 |
|---|---|
| [`qualifies_state`](../src/shacl/LogicalProof.lean) | 只要求每一步回调符合带状态的规格。同一形状在不同缓存和预算下可以有不同结果。对给定兄弟序列，核对判断或原始错误以及扫描结束时的状态。 |
| `qualified_step_exact` | 给定满足 `Session` 的回调和小于 `usize::MAX` 的深度上限，先求当前子形状，再从其返回状态检查兄弟。即使当前值已不可能计入，仍传播后续兄弟的错误。 |
| `qualified_count_exact` | 给定满足 `Fits` 的程序、上述深度条件、初始缓存和已排列的值及兄弟，用递归求值器的完整报告缓存跨值传递状态。逐值累加与独立定义的计数或首个错误一致，结束状态也相同。 |

Rust 的 `qualifies` 按值接收回调，只返回判定。Lean 从同一初态分别观察提取的 `qualifies` 结果和内部 `scan` 的状态。两者共享输入，预算只计算一次。这里依赖真实回调按约定写回状态。逐值循环 `countVisits` 是 Lean 适配器，使用自然数。新增的组合证明沿用这些前提。

- `bounds_exact` 对照提取的 `constraints::outside` 和独立的严格不等式，证明等于边界时不违规。数量不足和超限分别产生对应组件的行，保留形状、焦点、路径和消息，不指定某个违规值。
- `qualified_root_exact` 在每一层先执行原有动作，再顺序处理限定计数。递归求值共享完整报告缓存。成功时核对所有行与状态，错误时丢弃已有行。离开根时恢复栈并保持工作量上界。
- `qualified_batch_exact` 将上述处理器接入提取的 `report::aggregate`。多个根共用一次请求，按既有报告规格排序、去重、统计并判断合规。后续目标失败或最终检查失败时，前面的行不会成为一份部分报告。

要求值列表长度和已解析的界限可用 `u64` 表示，兄弟和逻辑列表能放入切片，另有原有的深度、目标数、行数和向量前提。由收集结果的长度证明成功计数不超过值数。Rust 的整数递增、实际外层循环、图索引、字面量解析、报告排序键和 JSON 映射仍依赖适配器或原生测试。

[图枚举定理](../src/shacl/RdfValidation.lean) `graphSiblings_exact` 单独证明解析后的形状图中，开启互斥时要沿所有父形状查找同父属性的限定值形状，排除当前子形状并去重。关闭时结果为空。`orderedSiblings_unique` 再要求交付的列表无重复、成员一致、按同一键排序，且键在兄弟集合上单射。满足这些条件时，`ordered_block_exact` 将列表相等接到一个限定计数块的完整状态与结果。它不验证生产索引或词项字符串编码。

[原生回归](../tests/v4_shacl.rs)在直接构建和重载后覆盖零个、一个、两个合格值，两个根转发同一行，以及前一个目标已违规、后一个目标执行失败。五个 Rust 变体分别提前退出、颠倒上下界、写错组件、漏查父形状和反转兄弟顺序，入口检查和原生断言都必须拒绝。[独立案例](../src/shacl/ComposedCases.lean)另测预算、缓存和失败传播。

## 规格与反例

先检查规格会不会同时接受正确和错误的答案。例如词典 `[7, 8]` 的下标 `1` 应只接受 `8`。C4 的[独立断言](../crates/compiler/src/v4/RemapCases.lean)覆盖任意词典和下标的结果唯一性，[源码证明](../crates/compiler/src/v4/TermRemapProof.lean)在输入有效的前提下将四列与精确的查表结果联系起来。即使定理签名保持原样，放宽被引用的关系也会触发[规格依赖检查](core-coverage.md#自动核对)。

[完整清单](../scripts/core-cases.tsv)为每项核心合同指定独立预期。以下是三组较大的矩阵。

- [规则](../crates/compiler/src/v4_materialize/RuleCases.lean)独立列举 4 类词项与 4 个 RDF 位置的 16 种组合，并检查批次状态、输出顺序和首个错误。
- [查询](../src/query/RequestCases.lean)按调用模式列举 24 种查询类型与数据集组合，独立要求原始投影同时包含 s、p、o。
- [目标发现](../src/shacl/TargetCases.lean)要求两类 Shape 和五种目标谓词的并集，排除无关谓词。

模型任务运行纯 Lean 正例。M4、P6、P7 的断言依赖 Aeneas 类型，随生产任务检查。生产任务中的[规格对照](../scripts/check-spec-controls.py)在临时目录单独改动规格，要求改错的模型自身仍能编译，而且独立预期在指定定理处失败。另用真正的编译产物检查同名弱化、额外公理、注释伪声明、错误声明种类与仅改变证明写法的情况。清单、语法提取器和这些预期本身都需要代码审查。

## 运行

安装 `elan` 后，从仓库根目录运行下列命令。Lean 工具链已固定，不依赖 Mathlib。

```bash
lake build
```

`Lean core models` 在所有 PR 和 `main` 推送上运行，编译时把警告当错误，并审计核心定理没有引入 Lean 标准基础之外的公理。`Anneal Pack source proofs` 在相关源码和规格变更时重跑，单独产出两份源码凭据，并验证只改坏 Rust 上界谓词时证明失败。`OntoKiln production Lean proofs` 从实际 Rust 重新提取，验证表中的源码精化定理。CI 要求故意改坏索引、匹配、并集、断言位图、来源表、规则槽分配与验收、空白节点文档命名、规则候选游标、绑定、回滚、建桶、查桶、终端过滤、规则 Atom 列位/编码、Manifest 摘要/元数据匹配、RDF 源摘要/基址回退、规则 ID 与过滤名称、批次起点和错误传播、常量规范化、列位、变量分类、规则体遍历和槽数、桶追加与已有键读取、推导头类型、递归联接的 delta 选择与回滚、pivot 循环、种子去重、事实差集、规则调度、delta 推进、本地编号与全局槽位、文档来源、重复行合并与末行、断言合并、来源偏移、分组区间终点、词典合并次序、旧编号写入、词项重映射、正文长度、段序与计数、文件头、摘要范围、安装与同步顺序、查询模式与词元、参数位置、VALUES 列数和替换来源、结果投影、查询路由、请求行合并、词项回读、图目录、视图选择、图约束、行投影、流分派、Engine 发布条件、构建结果、缓存键或失效、查询顺序与可见性、SHACL 限制、目标类别与视图、焦点覆盖与遍历、路径分隔符与深度、约束计数与短路、校验器结果类型、报告计数、延迟错误、去重或合规标志时在 Lean 阶段失败。不要把其中一个检查的绿灯解读成另一个范围的证明。


生产源码工作流把包括五个 Pack 对照在内的 Rust 变体按序号分到六个独立工作区。正向证明、错误规格和公开方法移除检查在另一工作区运行，汇总检查要求全部通过。仍可用 `python3 scripts/check-lean-source-mutants.py` 串行复现全部 Python 对照。Aeneas 对照须先通过 Rust 编译与提取。语法投影对照须先通过 syn 提取。两者都要求生成的 Lean 模块先编译成功，再在证明阶段失败。
