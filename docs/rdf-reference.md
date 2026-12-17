# RDF 参考语义与实现对照

## 一条事实该算几次

假设默认图和具名图 `<urn:g>` 都有 `<urn:s> <urn:q> <urn:a>`，默认图还多一条 `<urn:s> <urn:q> <urn:b>`。

| 观察方式 | 期望 | 原因 |
|---|---|---|
| 物理四元组 | 3 条 | 图名参与事实身份 |
| `GRAPH <urn:g> { ?s <urn:q> ?o }` | 1 行 | 只在指定图内匹配 |
| 默认图查询 `SELECT ?s WHERE { ?s <urn:q> ?o }` | 2 行，都是 `<urn:s>` | 先按 SPO 合并跨图重复，再保留不同宾语产生的两次绑定 |
| 上一条查询加 `DISTINCT` | 1 行 | 投影后才去重 |
| 对 `<urn:s>` 检查 `<urn:q>` 的 `sh:minCount 2` | 通过 | 有两个不同的值节点 |

移除最后一条事实，`minCount` 就会失败。另一个独立问题是来源。两个文档各断言一次相同四元组，物理表仍只存一条，但应保留两个文档名。

## 规则从哪里来

RDF 部分以 [W3C RDF 1.2 Concepts 候选推荐草案，2026-11-16](https://www.w3.org/TR/2026/CRD-rdf12-concepts-20261116/) 为准。图视图、按文档隔离节点和三元组规则的范围遵循 [OntoKiln 约定](core-v4.md)。下表列出实际建模边界。每行都可以继续拆分，不能据此计算整个标准的覆盖百分比。

| 依据 | 参考答案与证明 | 与生产实现的联系和缺口 |
|---|---|---|
| RDF §§3.1–3.6，词项与位置 | [Rdf.lean](../crates/pack/src/v4/Rdf.lean) 用构造器区分 IRI、空白节点、字面量和嵌套三元组。`check_exact` 双向刻画合法列位。`language_identity` 保留词法、大小写折叠后的语言和方向 | Rust 原生对照词项身份、合法与非法位置。假设 IRI 已解析、标签合法、带语言的词项经 `tagged` 构造、普通文本使用 xsd:string。没有验证通用解析器、BCP 47 或数值比较 |
| RDF §4 和文档来源 | 同一文档的空白节点在各图共享身份。跨文档由文档与局部标识区分。`sources_exact` 给出每个四元组的无重复来源集合 | C2、C3 分段证明及原生用例。未证明解析到节点身份的完整映射、空具名图存在性或一般图同构 |
| 三种视图和默认图并集 | `views_partition` 先在四元组上区分断言与新增推导。`union_exact` 对任意有限输入证明投影到三元组后恰好一次 | P3 的[生产证明](../crates/pack/src/v4/matching_kernel/UnionProof.lean)通过 [RdfRows.lean](../crates/pack/src/v4/RdfRows.lean) 接到 `defaultGraph`，详细条件见下文 |
| 带变量的正向规则 | [Datalog.lean](../crates/compiler/src/v4_materialize/Datalog.lean) 将事实与规则常量、物理默认图组成有限取值域。变量按名字绑定。所有满足输入和规则的模型共有的事实才算后果。`build_exact` 说明成功结果无重，且恰好包含所有后果。`rejection_exact` 刻画准入失败和可触发的非法推导头 | [RdfRules.lean](../crates/compiler/src/v4_materialize/RdfRules.lean) 对已代入变量的规则证明最小闭包。[RdfLeast.lean](../crates/compiler/src/v4_materialize/RdfLeast.lean) 对非空规则体连接半朴素模型。[M6 和 M7](../crates/compiler/src/v4_materialize/RdfSaturationProof.lean) 从生产求值入口证明与这些名字赋值等价，要求输入词典、过滤标签和规则布局满足下述条件 |
| 规则配置 | [Profiles.lean](../crates/compiler/src/v4_materialize/Profiles.lean) 定义关闭推理、自定义规则、六条 RDFS 模板和扩展配置。扩展包括反向、对称及物理默认图中的属性链。列表成员可逆向，长度为 1 至 16 | 采用内核的正向规则子集。输入已解析，生成的内部规则名视为独立命名空间，不模拟摘要、碰撞或错误优先级。用四种真实配置对照同一组输入 |
| [SPARQL 1.1 §§15、18](https://www.w3.org/TR/sparql11-query/) | [Algebra.lean](../crates/reasoner/src/v4/Algebra.lean) 表示部分绑定和可重复的解。定义物理具名图和默认图、BGP、JOIN、UNION、MINUS、OPTIONAL、FILTER、EXISTS、VALUES、BIND、相关子查询、分组计数、投影、去重、排序、截取和 ASK。证明兼容性、联接成员及重数、MINUS、左行保留、投影与去重等性质 | 每行每个变量至多绑定一次，缺项表示未绑定。比较器、标量表达式和相关右子查询由调用方给出。LATERAL 是内核扩展。未证明一般语法翻译、优化器、所有聚合与第三方 SPARQL 求值器 |
| 请求级派生 | [Derived.lean](../src/query/Derived.lean) 定义逐行 CONSTRUCT、SELECT 三列、按序叠加以及原始行和唯一事实两种上限。`request_exact` 给出成功条件，`isolation` 证明具名图不受影响 | 输入已解析、参数已替换。构造模板的空白节点作用域须新鲜。仅比较最终结果或失败，未规定外部执行器产生中间结果的时间与空间 |
| [SHACL 属性路径](https://www.w3.org/TR/shacl/#property-paths) | [RdfPath.lean](../src/shacl/RdfPath.lean) 独立定义谓词、逆向、顺序、备选及三种重复。`edges_exact` 对任意有限图把可执行结果接到二元关系和有限行走。`orient_values` 证明下推逆向操作保留全部值节点 | 只看可达节点集合，不用路径条数作为基数。固定焦点按 [SPARQL §18.5](https://www.w3.org/TR/sparql11-query/#defn_evalPP_ZeroOrOnePath) 的 term 起点解释。没有改动一般 SPARQL 查询的第三方实现 |
| [SHACL Core 与 SPARQL](https://www.w3.org/TR/shacl/) | [RdfValidation.lean](../src/shacl/RdfValidation.lean) 从目标或外部指定焦点取得值集合。组合类别、词项种类、类型、语言、长度、比较、基数、枚举、闭合、逻辑、限定数量、ASK/SELECT 校验及去重报告。证明焦点覆盖、限定兄弟集合、基数区间、停用和失败传播 | 假设已解析且无递归的形状。词法合法性、正则、比较、扩展目标和报告访问器为显式输入。未证明第三方组件、全部错误消息和报告 JSON。S1–S4 另检查预算及部分执行步骤 |
| Pack v4 编号约定 | [RdfIdentity.lean](../crates/pack/src/v4/RdfIdentity.lean) 分开给出写入表和读取表。按 UTF-8 字节边界读回每个词，核对两张有序表的全部位置 | [反例](../crates/pack/src/v4/IdentityCases.lean)覆盖同长度词项替换、文档交换、空文档和未使用词项。表一致性用于检验同一份制品，普通加载器无需另存原表 |
| 逻辑交付与 Pack 字节 | [RdfImage.lean](../crates/pack/src/v4/RdfImage.lean) 从四元组构造词典和来源表并证明编号往返。[RdfWire.lean](../crates/pack/src/v4/RdfWire.lean) 独立生成正文、位图、三套索引及文件框架，证明小端字宽内往返和拆帧条件 | 词典排序、RDF 拼写、JSON 及摘要函数为边界输入。正文按满足 v4 字宽的有效输入生成。用实际文件逐字节对照有限样本。尚缺任意 Rust 文件解码到逻辑快照的组合证明 |
| 构建至使用 | [Reference.lean](../src/engine/Reference.lean) 从文档中的四元组与变量规则构建快照。`delivered_quads`、`delivered_views`、`delivered_sources` 给出交付后的物理事实、默认图和文档来源。`delivered_answers` 保证同一请求和校验条件得到相同答案 | 假设成功构建，词项数小于保留编号，使用完整表和同一制品。证明对象是参考语义。P3 的实际生产桥接如下，P8、E1 另有各自前提。运行时无需 Lean 或重推理 |

### 第一层的完成条件

给定有限、已解析的输入，可以直接从词项、文档和规则算出结果，再问生产引擎相同的问题。参考侧不使用 Rust 的词典编号、槽位分配、查桶顺序或查询计划决定期望答案。穷举所有变量赋值会随变量数指数增长，适合小图复核。生产引擎继续使用索引和增量算法。

以 `a p b`、`b p c` 为例，规则先把每条 `p` 边变为 `r` 边，再由 `x r y`、`y p z` 推出 `x r z`。闭包应包含 `a r c`，不应包含 `c r a`。如果再加上 `c p a`，三个节点都可回到自身。递归产生多条到达路径，物理事实仍各一条。查询投影若只选起点，重复绑定则必须保留。

这层回答结果应当是什么、哪些前提和原语需要调用方提供、哪些错误有独立反例。生产等价性要逐个连接提取后的 Rust 函数。这里只对表内列明的命题给出一般证明。冻结样本是有限对照，不能推导出任意输入上的实现等价性，也没有把外部标准的条文数当作覆盖率分母。

### 对照发现的四个 SHACL 问题

1. 两个属性共用同一个限定值形状时，不能将它自己当成竞争形状。[SHACL §4.7.3](https://www.w3.org/TR/shacl/#QualifiedValueShapeConstraintComponent) 要按形状身份排除当前值形状。两个不同形状恰好条件相同仍可互相排斥。
2. 空图上显式指定 `a`，对 `p?` 要求含有 `a`。若预绑定查询返回空，允许走零步的路径仍须包含焦点。组合路径也用这一规则，普通 `p+` 不能凭空增加焦点。
3. 对 `a p b`、`b q c` 从 `c` 反向走 `(p/q)`，应只到达 `a`。原生库直接反转复合表达式会崩溃。编译校验模式时将它转为依次逆向走 `q`、`p`，缓存该等价形式。覆盖空图与非空图、双重反转、备选和重复路径的[原生回归](../tests/v4_shacl.rs)也检查错误顺序会被拒绝。
4. 限定计数开启互斥检查时，已知一个值不能计入总数，也必须传播其余兄弟形状的求值失败。原先参考模型和 Rust 都会提前结束，两边相等仍会漏报。[SHACL §4.7.3](https://www.w3.org/TR/shacl/#QualifiedValueShapeConstraintComponent) 要求传播失败。[最小复现](../tests/v4_shacl.rs)只有一条数据 `<urn:s> <urn:p> <urn:a> .`。父形状的三个属性各有一个限定形状，当前属性要求至少一个值。一个兄弟能匹配 `urn:a`，另一个通过 SELECT 返回 `?failure=true`。修复前先匹配会得到普通 `QualifiedMinCount` 违规，修复后两种顺序都返回错误。即使当前形状本身不匹配，也必须返回错误。关闭互斥检查时不访问兄弟形状。

### 带变量的规则如何对应生产物化

以默认图里的 `a p "text"` 为例。第一条规则把 `a p ?x` 复制成 `a q ?x`。第二条规则由 `a q ?x` 生成 `?x r ?x`。按内核约定，字符串可以作宾语，不能作主语。

| 运行方式 | 当第二轮读到新事实时 | 构建结果 |
|---|---|---|
| 不加过滤 | 试图把字符串放在主语位置 | 整次构建失败 |
| 第二条规则要求 `isResource(?x)` | 过滤先于推导头检查，跳过这个绑定 | 仅新增 `a q "text"` |

[独立断言](../crates/compiler/src/v4_materialize/DatalogCases.lean)和[公开 API 回归](../tests/reference/kernel.rs)分别检查这两种结果。若把规格改成只在种子上检查非法头，`bad_after_closure` 会失败。若让 Rust 把 `InvalidKind` 改报为成功，`rule-silent-error` 对照要求生产证明失败。

[checked_exact](../crates/compiler/src/v4_materialize/RdfSaturationProof.lean) 对任意满足前提的输入证明以下性质。

- 合法规则经过 `saturation::checked` 的结构验收。Rust 求值失败当且仅当独立语义的最小闭包中存在满足全部前提和过滤条件、却产生非法 RDF 头的赋值。失败时不保证部分日志，也不指定多个错误的优先级。
- 成功时，新增行恰好等于参考闭包减去种子，既无重复也不含旧事实。对活动域内的每条四元组，Rust 结果包含它当且仅当所有满足输入和规则的模型都包含它。没有约束输出排列、诊断计数和时间开销。

证明先在[绑定](../crates/compiler/src/v4_materialize/RdfBindingProof.lean)和[赋值](../crates/compiler/src/v4_materialize/RdfGroundProof.lean)之间双向转换，再比较[过滤、默认图和头部列位](../crates/compiler/src/v4_materialize/RdfTerminalProof.lean)。一条可能触发错误的推导要么全用旧事实，要么至少使用一条新增事实。前者已在上一轮检查，后者本轮由增量遍历检查。最小性给出不多推，反向构造满足规则的模型给出不漏推。

**单独使用 `checked_exact` 时，需要给出编码对应关系。** 同一活动域内不同 RDF 值必须有不同编号，默认图使用保留编号，类型标签与 RDF 过滤结果一致。输入行集合等于种子的编码。每条具名规则与程序中相应的规则双向对应，变量槽不冲突且在范围内，头、规则体和过滤逐项编码一致。事实集与桶存储满足接口合同，参考闭包大小能用 `usize` 表示。无需假设程序不会报错或 Rust 结果已闭合。[具体实例](../crates/compiler/src/v4_materialize/RdfWitnessProof.lean)用重复变量、类型过滤、两个 IRI 和列表存储同时满足这些条件，推出唯一新增行。

### 编号不变时，事实也可能改变

假设图中有 `<urn:g> { <urn:aA> <urn:p> <urn:甲> }`，来源编号是 0。下表中的两种改动都可以保留行数、编号范围和词典排序。

| 只改读取端 | 可观察的错误 | 哪一项会失败 |
|---|---|---|
| 把 `<urn:aA>` 读成 `<urn:aa>` | 原来的 ASK 变为假，大小写不同的 ASK 变为真 | 词项表逐项相等及两个查询的独立答案 |
| 把文档表从 `[乙, empty, 甲]` 反转 | 来源编号仍是 0，名字从乙变成甲 | 文档表顺序及物理行对应的来源名 |

第一层的 `Image.roundtrip` 证明在同一张表上编号可逆。`tablesFor` 从已有行构造一组足够的表，无法恢复无事实的输入文档或未触发规则引入的常量。`Identity.replay` 改用独立的读取表解释同一批编号。`agrees` 比较完整有序表，连未被行引用的位置也必须保留。`wire_offsets` 对齐独立正文写入器的小端偏移，`unpack_exact` 从连续字节重建非空词项，支持空词典。

第二层的 [finish_named](../src/engine/RdfIdentityProof.lean) 使用成功物化的 `Finish`，对同一次压实得到的列应用 `ship_named`。生产者传入编译词典的规范拼写和输入文档顺序。读取端 `readPack` 只接收元数据解码器和解码后的十个字段，从偏移与字符串段还原实际词项，再调用提取的 Rust 构造器。`reassemble` 证明在原字节和元数据往返条件下得到原 Pack。`Named` 用这一份 Pack 的词项解释查询，并按同一批物理行逐个查回文档名。用 `Option` 保留失败查找，再与所有预期来源比较，允许每行内部重新排序。

[原生测试](../tests/v4_api_composition.rs)在构建及重载后核对词典、文档、每行来源和两个 ASK。它还使用多字节字符、空文档和不触发的规则。实际 Rust 字符串循环由语法检查和原生反例覆盖。Lean 验证的是独立的 UTF-8 分段算法与提取的正文及装配函数的组合。单个 RDF 拼写的解析、元数据 JSON、底层字节操作和发布适配器仍有外部前提。

## 第二层如何消除中间假设

第二层的内核入口是 [Lifecycle.pipeline](../src/engine/RdfKernelProof.lean)。起点是规范化后的合法规则、覆盖初始事实的旧词典和对应的来源记录。终点是同一份制品交付前后的物理 Pack 及其查询观察。规则头可能在绑定后产生非法 RDF，这种情况下必须拒绝，交付结论只适用于成功分支。

例如，一条规则把新谓词写进头部，但规则体中的第二个原子需要图 `<urn:b>`，数据中没有该图。这条规则没有推导结果。编译仍需给新谓词和图名分配编号，已有谓词不重复收录，变量和 `DEFAULT` 不占词典槽位。[原生测试](../tests/v4_api_composition.rs)预期词典有九项，保存前后都只有一条断言。

| 连接点 | 从源码和已有结论推出 | 仍依赖的输入 |
|---|---|---|
| [常量扫描](../crates/compiler/src/v4_materialize/ConstantProof.lean)与[活动域](../crates/compiler/src/v4_materialize/RdfConstantsProof.lean) | 每个原子的四列都被检查。收集结果精确等于规则所需拼写减去旧词典。没有新增项时直接复用旧表，有新增项时合并、得到标签和实际映射，再重编码初始事实 | 规范拼写可往返，头和全部体原子以相同词元供给，二分查找、集合插入与有序枚举满足合同 |
| [排序](../crates/pack/src/v4/SortProof.lean)与来源 | 提取的键为完整 GSPO。从输入位置上的有序排列推出四元组、断言位、全部来源共同移动，任意同键顺序均能接到压实证明 | Rayon 按给定键重排输入位置，迭代器逐项提供所得记录。未验证 Rayon 的并行算法。位置列表只存在于证明中 |
| [装配](../crates/pack/src/v4/matching_kernel/ColumnsProof.lean)与[交付](../src/engine/RdfDeliveryProof.lean) | 从同一次压实得到四列和断言位图。用 Rust 构造器装配，借出列写入正文，再把同一次解码的结果送入构造器和发布检查。重建的 Pack 与原值相等，两端有相同的来源及视图 | P8 读写、容量和布局条件，E1 完成标记与原字节交付。基础证明沿用原来的两张表，[加强证明](#编号不变时事实也可能改变)从解码结果重建。索引验收后才应用扫描定理 |

`Start` 串联词典的两条分支。`Kernel` 把实际编译和物化的成功或拒绝接到参考语义。`Finish` 使用同一批新增行及来源，`Ships` 和 `Handoff` 使用同一组物理列。`Observed` 逐一刻画三个视图下的默认图并集，并比较参考 BGP 投影、去重、路径和值节点基数。`collector_witness` 和 `records_witness` 分别为词典操作和整行排序给出可满足的构造。

这些是对提取函数的组合证明。外层 Rust 调用的参数、迭代顺序及构造表达式另由[入口语法检查](../scripts/ast-edges/src/api.rs)和原生反例约束。外部解析器、SPARQL 优化与求值、完整 SHACL 执行及任意外来文件的真实性都不在这个命题内。

#### 文档与词典

文档编号、来源和词典容量属于内核约定。对新编译的文档，以下两步给出后续证明使用的词典和来源。

- [词典分配](../crates/compiler/src/v4/RdfDictionaryProof.lean)从已排序的规范拼写和唯一的局部槽位出发。生产 `allocate` 成功恰好要求不同拼写数小于 `4294967295`。例如 A、B、B 只占两个编号，三个槽位依次写入 0、1、1。拼写可往返且切片按文档读出这些写入时，所有文档共用一个无重复的 RDF 词典。
- [重映射](../crates/compiler/src/v4/RdfRemapProof.lean)把生产 `remap_quad` 的输出对齐到目标词典的直接编码。[来源展开](../crates/compiler/src/v4/RdfSourceProof.lean)从保留空文档的枚举和生产 `flatten` 推出每次出现的行及其来源编号，两列等长。插入规则常量后再重映射仍保持对应。对无偏移表的初次构建，`compact_sources` 只要求排序保留每条完整记录，无需另行假设每行应当来自哪些文档。

已有 Pack 重新物化和规则引入新常量时，分别复用以下结论。

- [恢复分组来源](../crates/compiler/src/v4/RdfGroupedProof.lean)。已有 Pack 必须与原始断言快照满足 `Aligned`，而且物理断言标志全为真。`regroup` 按物理行读取原区间，恢复每条四元组与所有断言文档的对应关系。`rebuild_layout` 证明重建的 ID 列是所有列表的拼接，偏移列从 0 开始逐行累加长度。`statement_at` 将[生产区间计算](../crates/compiler/src/v4/IntervalProof.lean)与排序前的完整记录对齐。`compact_again` 由这批记录、成功物化和有序排列推出新快照的 `Aligned`，沿用原始文档来源。
- [合并词典](../crates/compiler/src/v4_materialize/ExpansionProof.lean)。旧词典与新增常量均按规范拼写严格升序，彼此不相交。两路迭代器按序取值、比较和类型标签正确且容量足够时，生产 `expand_terms` 逐个取出较小的词，保留所有词及其类型标签，每个旧编号都指向原词的新位置。[RDF 映射证明](../crates/compiler/src/v4_materialize/RdfExpansionProof.lean)在规范拼写可往返时把这些写入转成 `Corresponds`。同一张表可重映射新文档和已有 Pack 的事实，无需预先给出每个旧编号的目标值。

#### 从编号到默认图观察

1. [词典](../crates/compiler/src/v4_materialize/RdfCodecProof.lean)按词项在给定表中首次出现的位置编号，物理默认图单独使用保留值。只要求词项表覆盖活动域、长度小于保留编号。`read_code` 给出左逆，`codec` 推出单射和过滤标签一致性，`image_coordinates` 对齐逻辑快照的四列。规则头独有的常量也必须收录。`active_codec` 在容量足够时直接给出满足条件的表。
2. [规则编译](../crates/compiler/src/v4_materialize/RdfPlanProof.lean)调用提取出的 `slots`、`resolve` 和 `lower`。先由变量在规则体中的出现位置得到唯一槽位，再以同一套槽位解释每一个原子和过滤器。`compile_program` 对整批双向证明 `Compiled`，`compile_checked` 进一步从种子构造初始行，得到 `Exact`。两者都无需调用方再提供槽位表或成品程序。`adapter_witness` 从词项拼写在词表上可还原构造字符串相等和查表回调。
3. [物化到交付](../src/engine/LifecycleProof.lean)的 `rdf_build` 用参考闭包的编码作为有限上界，证明包含全部种子且对规则封闭。同一次求值既给出成功或拒绝，也在成功且压实输入恰为原行加新增行的重排、字段正确装配时给出 `Saved`。[重载](../src/engine/ApiProof.lean)的 `rdf_save_load` 消费这次构建的 `Compiled` 和 `Saved`。交付原字节并满足读写、发布适配器合同后，加载出的行恰好是 RDF 逻辑后果的编码。对同一逻辑快照行为相同的请求计划，答案和失败在交付前后保持一致。
4. [压实行](../crates/pack/src/v4/RdfCompactProof.lean)的 `prepared_order` 由原始断言和新增行的排序条件给出 `rdf_build` 要求的排列。`compact_image` 消费同一次物化成功的 `Exact`，从生产 `compact` 推出 [Aligned](../crates/pack/src/v4/RdfColumns.lean)。物理行按完整四元组去重，四列、断言位和每行来源共用同一份参考快照排列。来源与输入中实际断言这条四元组的文档编号按排列相等，既不重复也不遗漏。纯推导行有成功的空区间，越界行没有区间。
5. [位图和读回](../crates/pack/src/v4/matching_kernel/StoredProof.lean)的 `bitmap_delivery` 由 `Aligned` 和生产位图构造推出 `Stored` 与每行来源。位图输入必须是压实后的标志。四元组、位图、来源偏移和来源 ID 按原值装配为 `Attached` 后，[saved_columns](../src/engine/ApiProof.lean) 证明可信交付前后均满足同一个 `Attached`。索引验收通过时，两端的无绑定扫描都可以使用下面的默认图结论。组合定理从提取的装配和借用函数推出所需字段关系。

这些定理仍要求已解析、合法的规则，文档名唯一，规范拼写查表正确，事实集、桶和容器满足存储合同，各列表及闭包能由机器整数表示。外层迭代器、文档并行枚举、来源列表的追加和切片仍有适配前提。通过 Pack 格式校验本身不能证明输入与原始文档对应。普通加载不重做物化。

### 一条事实如何保留自己的来源

[排序回归](../tests/v4_api_composition.rs)把 25,000 条记录正序、逆序各构建一次。具名图 0 的宾语 2 同时有断言和推导，合并后保留来源 `[0, 1, 3]`。默认图的宾语 1 只有来源 `[2]`，宾语 2 为无来源的纯推导。按 GSPO 排序，具名图的 2 在默认图的 1 前面。误用 SPO 优先会让它们换位，即使三行都在也会被测试发现。

[空文档回归](../tests/v4_api_composition.rs)按 `z、empty、a、last` 的顺序输入四份文档，其中第二份和第四份为空。默认图中的同一条事实在 z 出现两次、在 a 出现一次，压实后只有一行，来源是 `[0, 2]`。具名图中的同一主谓宾只出现在 a，来源是 `[2]`。规则引入排在所有旧词之前的 `<urn:0new>`，所有普通词项编号随之移动。测试对直接构建、分批准备后构建和重载逐行核对，纯推导行的来源均为空。

[原生对照](../tests/v4_api_composition.rs)用文档顺序 `z, a, m` 和规则 `p → q`。以下三行只改变图名或谓词，主语和宾语相同。

| 图 | 谓词 | 输入文档 | 断言位 | 来源 ID |
|---|---|---|---|---|
| 默认 | p | z 中两次，m 中一次 | 1 | 0, 2 |
| 默认 | q | a 中一次，也可由规则推出 | 1 | 1 |
| g | p | a 中一次 | 1 | 1 |

另一个主语 `s1` 只有默认图的 p。规则推出的 q 断言位为 0，来源为空。测试检查全部 11 行，覆盖第二个位图字节、从文件直接构建、从已合并来源的 Pack 重新物化，以及直接构建后的保存和重载。将每行来源截为首项时，文件路径单条输入只有一个来源，重新物化路径会丢掉 m。倒排位图输入、把区间终点读成起点也会使同一测试失败。

### 插入新词后，来源怎样跟着原事实走

[交错扩表回归](../tests/v4_api_composition.rs)使用 `urn:` 下的 IRI。为便于阅读，表中仅写局部名称。规则按逆序给出，实际推导从 d 经 a、c 到 z。

| 项目 | 原值 | 扩表后 |
|---|---|---|
| 词典顺序 | b、d、f、s、t | a、b、c、d、f、s、t、z |
| 旧词对应的编号 | 0、1、2、3、4 | 1、3、4、5、6 |
| 具名图 f 中的 s d b | 来源 [1] | 来源 [1] |
| 默认图中的 s d b | 来源 [0, 2] | 来源 [0, 2] |
| 默认图中的 t d b | 来源 [0, 2, 3] | 来源 [0, 2, 3] |

按上述原始物理行顺序，来源 ID 为 `[1, 0, 2, 0, 2, 3]`，偏移为 `[0, 1, 3, 6]`。最后一个区间读取下标 3 到 5 的三个编号。新增的六条推导事实均无来源。测试用固定编号核对直接构建、已有 Pack 重新物化及直接构建后重载的九条结果，避免通过被测词典反查生成预期。

### P3 的生产证明具体保证了什么

`rdf_union_after_acceptance` 适用于三个视图的无绑定扫描。给定通过索引验收的 Pack，假设实际使用的不同 SPO 编号组合解码后仍可区分，且同一解码四元组具有一致的断言状态。则提取自 Rust 的 `union_triples` 和迭代器输出经该词典解释后，每条参考图中的三元组出现且只出现一次，图外三元组不会出现。`rdf_union_witness` 展示这两个条件与索引验收可同时成立。按常量筛选的 RDF 层证明见[带常量的索引扫描](#带常量的索引扫描)。

词典解释是证明参数。这里没有从 Rust 解析器或序列化器推出其正确性。索引验收本身也不检查所有 RDF 语义。例如同一四元组同时被标为显式和仅推导就会违反上述前提。不同图的同一 SPO 分别被断言和推导则合法，在两种视图都应该看得见。

[物理列对照](../crates/pack/src/v4/RdfDelivery.lean)将前提提前到查询之前。要求词表覆盖快照，物理 GSPO 四列和断言位与快照编码按行置换相等，即 `Stored`。由此导出解码区分性、断言一致性和三种视图的成员关系。[rdf_observations](../crates/pack/src/v4/matching_kernel/RdfQueryProof.lean)再从真实的无绑定扫描输出，证明默认图上以下参考结果不受物理行顺序影响。

- 任意基本图模式、初始解、投影列和 DISTINCT 选项的结果按多重集相等。这条基础定理令具名图集合为空。下节保留两个图集合。
- 任意焦点和路径的可达值按集合相同，最小及最大基数的判断相同。没有断言报告的输出顺序。

### 同一条事实落在两个具名图时

按内核约定，默认图是选中视图的 SPO 去重并集。Pack 只保存事实，图目录只列有可见事实的具名图，不能单独记录空图。按 SPARQL 的解序列语义，投影掉图名仍应保留两次匹配，除非使用 DISTINCT。这里比较解的多重集，不要求没有 ORDER BY 的结果按固定顺序排列。

[独立用例](../crates/reasoner/src/v4/AlgebraCases.lean)在物理默认图和图 a 都断言 `s p o`，在 a 另有 `s q o`。规则在 a 重复推出 `s p o`，并在 b 首次推出它。重复推导不改变 a 中的断言身份。

| 观察 | 断言 | 仅推导 | 闭包 |
|---|---|---|---|
| 默认图中 `s p o` 的出现次数 | 1 | 1 | 1 |
| `GRAPH ?g {}` 给出的图名 | a | b | a、b |
| `GRAPH ?g { ?s p o }` 只投影 s | s | s | s、s |
| 上一行加 DISTINCT | s | s | s |
| `GRAPH ?g { ?s p ?o . ?s q ?o }` 给出的图名 | a | 空 | a |

[参考代数](../crates/reasoner/src/v4/Algebra.lean)的 `named_exact` 和 `names_exact` 给出具名事实、图名的成员条件及唯一性。`answers_perm` 允许模式混用默认图和具名图，也允许同一变量出现在图名和三元组中。初始解、投影列、DISTINCT 选择任意。

[扫描证明](../crates/reasoner/src/v4/GraphProof.lean)把同一 Pack、同一视图的 `union_triples` 与 `matching` 接到参考代数。后者的实际 GSPO 行交给单独提取的 Rust `delivery::project`，去掉物理默认图。索引验收、词典覆盖及 `Stored` 成立时，两个无绑定全扫描的行、从行得出的图名绑定和混合基本图模式的投影结果都与参考值按重数相等。这个证明没有使用预先算好的查询结果，也不需要生产查询收集整张图。

[交付证明](../src/engine/GraphDeliveryProof.lean)的 `graph_delivery` 从成功物化的 `Finish`、排序和来源前提出发，使用同一次压实、同一份词典和同一批事实。构建和原制品重载两端各自按 Pack 解释词项，验收索引后均有上述保证。仍依赖规范拼写可往返、元数据 JSON 解码、读写和发布适配器。实际图目录由 [DeliveryProof](../crates/reasoner/src/v4/DeliveryProof.lean) 分段检查。惰性迭代器装配、带绑定的扫描计划和外部求值器不在这个组合定理内。[公开接口回归](../tests/v4_api_composition.rs)另加一条仅物理默认图可见的干扰事实，在构建和重载后核对三种视图。

`all_two_graph_views_match_independent_joins` 再穷举两个图名、两个主语和两个谓词组成的 8 条具名事实的全部 256 个子集。固定宾语及两条物理默认图事实，两个图名也用作主语。按两个方向分别复制 p 和 q，直接按集合差算出仅推导视图。在每个视图分别计算同图联接、跨图联接和默认图联接等 8 个查询的预期。构建与重载后共核对 12,288 次公开查询。该对照只穷举上述有限输入域。

### 带常量的索引扫描

以 `GRAPH <urn:a> { ?x <urn:p> ?x }` 为例。索引可以先限制图名与谓词。如果图 a 中有 `s p s` 和 `s p o` 两条事实，两条都是候选，只有第一条满足两处 `?x` 相等。图 b 中的 `s p s` 连候选都不应进入。若只看最后的解，上层匹配可能掩盖多读的行。

[参考代数](../crates/reasoner/src/v4/Algebra.lean)按 RDF 词项直接比较每个常量。变量在这一步都放行。`default_filter` 和 `named_filter` 证明先筛选再做变量匹配与直接匹配相同。默认图沿用内核对可见 SPO 去重的约定。具名图按图名区分。

| 输入槽位 | Rust 绑定结果 | 只访问 Pack 时的含义 |
|---|---|---|
| 变量 | `Some(None)` | 不限制该列 |
| 已存常量 | `Some(Some(id))` | 只允许该编号 |
| 外部常量 | `None` | 无候选行 |

[索引证明](../crates/reasoner/src/v4/IndexedProof.lean)以词典首次出现的位置表示编号。[坐标证明](../crates/pack/src/v4/RdfDelivery.lean)由词典覆盖和已存行推出实际使用的列与这个编号一致。`bind_slot` 检查提取的 Rust 绑定逻辑。索引通过验收后，`default_candidates` 和 `named_candidates` 分别比较默认图并集与具名图扫描的候选行，连同重数一起核对。`answers_exact` 把这个结论用于任意多个基本图模式的联接、投影和 DISTINCT，不保证无排序要求的行序。

[交付证明](../src/engine/IndexedDeliveryProof.lean)的 `indexed_delivery` 沿用上述交付前提。由原制品重载的 Pack 与原值相等，原索引验收成立就能推出重载端验收成立。三个视图中，两端的答案都与同一个参考闭包算出的结果按重数相等。生产加载器仍执行自己的验收。

### 动态联接与临时事实

[SPARQL 1.1 §18](https://www.w3.org/TR/sparql11-query/#sparqlAlgebra)定义兼容解的联接。把左侧已绑定的值传给下一次索引扫描是一种执行策略。临时事实只加入本次请求的默认图、按 SPO 去重，这是内核的约定。

假设具名图 a 中有 `s p o`。请求临时加入 `o next fresh`、`fresh target a`，以及重复的 `s p o`。其中 `fresh` 不在 Pack 词典里。

```sparql
SELECT ?g WHERE {
  VALUES ?g { <urn:a> <urn:a> UNDEF }
  GRAPH ?g { ?s <urn:p> ?o }
  ?s <urn:p> ?o .
  ?o <urn:next> ?fresh .
  ?fresh <urn:target> ?g
}
```

只有 a 这一个具名图时，应得到三行 a。前两行来自两条相同的输入解，第三行由未绑定的 `?g` 匹配图 a。Pack 和请求都含有的 `s p o` 在默认图里只计一次。最后一次扫描的主语 `fresh` 只能命中临时事实。去掉请求数据，或要求从具名图中查找这条临时事实，都得不到解。

| 验证点 | 可检查的承诺 |
|---|---|
| [独立代数](../crates/reasoner/src/v4/Probes.lean) | `probe_exact` 和 `nested_exact` 证明对每条左侧解代入已知值、缩小扫描范围、按原模式做变量匹配，与全图扫描后联接相同。重复变量仍需相等。空解集和含一行空绑定的解集有不同结果 |
| [Dataset 调度](../crates/reasoner/src/v4/DispatchProof.lean) | 断言和推导图目录按物理行建立，闭包取两者的并集。在目录如实枚举的前提下，实际 `names_for`、`plan` 和 `dispatch` 产生[扫描请求](../crates/reasoner/src/v4/ScanRequest.lean)。例如仅有一条图 a 的断言和一条图 b 的推导，三个目录分别为 {a}、{b} 和 {a,b}，物理默认图不登记 |
| [请求筛选](../crates/reasoner/src/v4/RequestOverlayProof.lean) | 以当前请求的 RDF 三元组为输入，使用实际 Pack 编号及 Rust 回调。若绑定值不在词典中，默认图仍可读取临时事实，具名图为空。默认图重复事实只保留一份 |
| [逐行执行](../crates/reasoner/src/v4/DynamicProof.lean) | `directory` 证明目录与物理行的图可见性一致。`evaluate_exact` 对任意一串混合基本图模式、初始解、临时事实、投影列和 DISTINCT 选择，与参考代数逐项核对解的重数 |
| [交付](../src/engine/IndexedDeliveryProof.lean) | `dynamic_delivery` 沿用上文的交付和索引验收前提。重载前后分别使用各自的词典。两次请求的临时事实集合相等即可，列表的次序和重复次数可以不同 |

独立的调度证明和 Pack 组合证明使用同一个扫描请求定义。组合证明直接使用 Dataset 和 Pack 的翻译。词典查找、集合成员关系、三列到外部迭代器的装配仍依赖适配约定。这里由 Lean 实现逐行联接，没有证明第三方 SPARQL 求值器会选择该计划，也没有证明任意临时事实生成程序满足其业务意图。

[原生回归](../crates/reasoner/src/v4.rs)在求值前直接读取 `internal_quads_for_pattern`。用 7 条 Pack 事实及空、非空两组请求，穷举三个视图、六种图范围和 SPO 各四种选择，共 2,304 组。预期由原始事实直接筛选。[公开接口](../tests/v4_api_composition.rs)另在构建和重载后检查重复 VALUES、UNDEF、跨临时事实的联接、具名图隔离和下一次请求不残留数据。

### 从派生查询到实际扫描

下面是内核请求级临时事实的约定。[公开接口用例](../tests/v4_api_composition.rs)在构建后和重载后分别执行。Pack 中已有 `<urn:invoice> <urn:paid> <urn:bank>`。第一条派生 SELECT 故意让 VALUES 列、投影列和三元组列的次序各不相同。

```sparql
SELECT ?o ?s ?p WHERE {
  VALUES (?p ?o ?s) {
    (<urn:stage> <urn:fresh> <urn:invoice>)
    (<urn:stage> <urn:fresh> <urn:invoice>)
  }
}
```

按变量名取出的两行都表示 `invoice stage fresh`，消耗两行中间结果预算，只增加一条事实。下一条查询把它与已有的付款事实联接。

```sparql
CONSTRUCT { ?v <urn:destination> ?bank }
WHERE { ?s <urn:stage> ?v . ?s <urn:paid> ?bank }
```

最终查询 `SELECT ?v WHERE { <urn:invoice> <urn:stage> ?v . ?v <urn:destination> <urn:bank> }` 恰好得到一次 `urn:fresh`。两条派生查询总共需要三行中间结果和两条唯一事实。将任一限额减一应返回预算错误。只运行第一条且限一行也应失败。之后普通查询得到空集。

| 位置 | 检查的行为 |
|---|---|
| [独立规格](../crates/reasoner/src/v4/Probes.lean) | `Enumeration` 要求输入与枚举的成员相同，枚举不重复。允许任意次序。用例覆盖两种顺序，并拒绝遗漏、捏造及重复 |
| [构建](../crates/reasoner/src/v4/InputProof.lean) | `build` 从三列词项调用 Rust 集合构建函数。若集合迭代器恰好访问每个成员一次，`enumeration` 给出对应的 RDF 顺序 |
| [分派与读取](../crates/reasoner/src/v4/RoutedProof.lean) | `route` 把每条左侧解特化后的模式传入词项编码、视图选择、计划及分派。`step` 使用同一请求确定游标输出，仍按原模式匹配变量。遇到词典外的绑定值时，默认图只读临时行，具名图不返回临时行 |
| [交付](../src/engine/IndexedDeliveryProof.lean) | `routed_delivery` 保留 `cursor_delivery` 的结论。在可信构建、原制品交付与原索引验收等前提下，两端均从请求三元组重新构建集合，以各自的枚举顺序计算，比较解的重数 |

### 重复结果怎么计费

这是内核的请求约定。用 A、B 表示两个不同的三元组。即使两次 A 分属不同派生查询，也要共用同一组计数器。

| 访问次序 | 行上限 | 事实上限 | 第三次访问 |
|---|---:|---:|---|
| A、A、B | 3 | 2 | 成功，交给最终查询的集合只有 A、B |
| A、A、A | 3 | 1 | 成功，不重复写入 A |
| A、A、B | 3 | 1 | 拒绝，新事实 B 超限 |
| A、A、B | 2 | 1 | 拒绝，行数先超限，集合仍只有 A |

[参考语义](../src/query/Derived.lean)的 `request` 直接比较全部结果的行数和去重后的事实数。`charge` 另行规定单步错误顺序，先检查 64 位计数器溢出，再检查行数，最后检查事实数。[源码证明](../src/engine/ChargeProof.lean)逐行调用提取的 Rust 函数，用成功行的前缀证明两种算法对完整行流的接受或拒绝一致。

[交付证明](../src/engine/BudgetDeliveryProof.lean)把成功输出的临时事实直接交给构建与重载两端的集合构建器。若视图、原制品、索引和适配条件成立，每种合法枚举下，最终基本图模式查询都保留应有的答案重数。这里要求外部访问器和参考资产产生的行按重数相同，不要求顺序相同。外部 SELECT、CONSTRUCT 求值和回调装配仍由[调用位置检查](../scripts/ast-edges/src/api.rs)与原生回归补充。

### 后一条查询能看到什么

下面这组[手写预期](../src/query/DerivedCases.lean)使用内核的请求级约定。初始数据里没有三元组 A、B、C。第一条 SELECT 以 `?o ?s ?p` 的顺序投影两条相同结果。第二、三条 CONSTRUCT 从 A 取得主语所需的值，模板中另一条含有未绑定变量的语句不生成事实。第四条 SELECT 从 B 生成 C。

| 步骤 | 访问的三元组 | 当前查询结束后的可见临时事实 | 累计行数 |
|---|---|---|---:|
| SELECT | A、A | A | 2 |
| CONSTRUCT | B | A、B | 3 |
| 再执行一次 CONSTRUCT | B | A、B | 4 |
| SELECT | C | A、B、C | 5 |

这里 A 是 `<urn:s> <urn:p> <urn:o>`，B 是 `<urn:o> <urn:next> <urn:end>`，C 是 `<urn:o> <urn:link> <urn:end>`。最终查询联接 A、B、C，并给两个不同的初始解投影同一个变量，结果中 `urn:o` 应出现两次。若只把 CONSTRUCT 执行一次且移到最前面，它看不到 A，最终查询无解。把行上限调到 4 或把事实上限调到 2，都应拒绝原请求。

[逐条读取](../src/engine/DerivedReadProof.lean)从当前 Pack 和已接受的事实计算投影结果。[查询循环](../src/engine/DerivedChainProof.lean)使用当前查询的输出更新两项预算，成功才把本批新事实追加到可见集合。构建和重载两端各自运行同一请求，允许各批次的访问顺序不同。证明比较是否接受和成功时的结果重数，具体错误文本由[公开接口测试](../tests/v4_api_composition.rs)核对。

这一结论覆盖已解析的基本图模式、初始解、投影和可选的 DISTINCT。SELECT 的三列必须按名绑定成合法三元组。CONSTRUCT 的模板可引用常量或变量，生成新空白节点的模板另需处理节点重命名。Lean 驱动基本图模式求值及回调，外部解析器、优化器、实际迭代器仍须单独验证。

### 同一个标签何时表示同一个节点

原始图只有 `_:source <urn:p> <urn:o> .`。[公开接口用例](../tests/v4_api_composition.rs)在同一次请求中连续执行两次下列查询。

```sparql
CONSTRUCT {
  ?s <urn:via> _:k .
  _:k <urn:next> _:y .
  _:y <urn:to> ?o
}
WHERE { ?s <urn:p> ?o . VALUES ?n { 1 1 } }
```

每次查询都有两行完全相同的解。单行模板的两处 `_:k` 必须接到同一个节点，下一行的 `_:k` 必须新建。再次执行同一查询也要重新分配。四条链都从原来的 `?s` 出发，总共新增八个节点。

| 本次操作 | 新增行 | 累计不同事实 | 完整链 |
|---|---:|---:|---:|
| 首次构造 | 6 | 6 | 2 |
| 再次构造 | 6 | 12 | 4 |
| 沿 next 和 to 联接，为每个 k 追加一条 copy | 4 | 16 | 4 |

最后投影 `?s ?k ?y`，每条链都要同时满足原始事实、三条构造事实及复制事实。断言视图和闭包视图各有四行，任一预算从 16 降到 15 都会失败。没有规则时，纯推导视图返回空结果，零预算即可。原 Engine 和重载 Engine 都要满足这些条件，之后的普通查询看不到临时事实。

[参考语义](../src/query/Construct.lean)允许两次运行选择不同的名字。比较时先固定每个节点的对应关系，再用它检查全部三元组和[后续查询](../src/query/ConstructRead.lean)。[单步证明](core-verification.md#构造新节点后再查询)允许任意已接受前缀。[多步证明](core-verification.md#连续构造和跨步联接)从空前缀开始，允许反复创建和引用新节点。

### 连续创建并引用新节点

[原生测试](../tests/v4_api_composition.rs)从 invoice 到 bank 的一条事实开始。第一步用两行相同的 VALUES 为同一个起点分别创建节点。之后每一步都从上一步的两个节点出发，各接一个新节点。模板使用同一标签，每步写一条 hop 边，再将指向 bank 的当步标记写两遍。

| 已执行步数 | 不同新节点 | 累计行数 | 不同事实 |
|---:|---:|---:|---:|
| 1 | 2 | 6 | 4 |
| 2 | 4 | 12 | 8 |
| 32 | 64 | 192 | 128 |

最后一条查询一次联接全部 32 步。构建和重载两端都应得到两行，每行有 32 个新节点，跨行也不能共享。将行预算减至 191 或事实预算减至 127 时分别拒绝。之后的独立请求不能看到 hop 边。若回调只传递最早 16 条事实，短链仍可能成功，这条长链会断开。

[两步参考用例](../src/query/ConstructScopeCases.lean)手写全部 12 行及重数。交换两个调用的次序，依赖前一步的查询先读到空图，最终只生成 6 行。[跨步映射用例](../src/query/ConstructChainCases.lean)在一条边的两端分别应用两次构造的映射，同时保持源文档节点不变。

### SELECT 传递新节点

[三步例子](../src/query/MixedCases.lean)先构造两个节点，再通过乱序排列的 SELECT 列复制两次各自的标记，最后沿标记构造子节点。手写预期保留 12 个原始行、10 条不同事实，作用域仅为 A 和 B。缺失模板变量只丢弃单条语句。缺列的 SELECT 即使没有解也拒绝，未绑定的 SELECT 行会使已成功的前缀一起失效。

[原生用例](../tests/v4_api_composition.rs)将构造和复制交替 16 轮。构造按颜色升序，复制按颜色降序，要求 left 始终连到 red，right 连到 blue。每轮两条链共发出 8 行，产生 6 条不同事实。最终得到 32 个不同节点，预算恰为 128 行和 96 条事实。构建和重载两端的三种视图都要保留两条完整路径。少一行、少一条事实、最后一次 SELECT 返回空白节点谓词或未绑定谓词、添加第 33 步，都必须拒绝。新请求看不到这些临时连接。

### 报告里的 RDF 身份

输入只需一条 Turtle 语句。

```turtle
<urn:a> <urn:p> <urn:x>, "urn:x", "urn:x"@fr .
```

以 p 的三个宾语为焦点，让直接 SELECT 对每个焦点返回两行相同违规。另一次只对 a 做属性校验，让自定义 ASK 拒绝 p 的所有值。[两项检查](../tests/v4_shacl.rs)共用输入。原实现的焦点和自定义取值都只留显示文字，两个报告各得到一条。修复后各有三条，重复的 SELECT 结果仍合并。新增字段只补充 RDF 身份，原显示值保持不变。[独立样例](../src/shacl/BatchCases.lean)也检查重复焦点、目标失败及后续访问失败。[交叉样例](../src/shacl/ResultCases.lean)要求两个焦点乘两个值保留四条。

### 同一子形状被访问两次

按内核约定，深度限制同时活跃的未完成求值。[公开接口用例](../tests/v4_shacl.rs)给定深度上限 2，先访问 A，再访问 B。

```turtle
@prefix sh: <http://www.w3.org/ns/shacl#> .
<urn:R> a sh:NodeShape; sh:targetNode <urn:a>, <urn:b>; sh:node <urn:A>, <urn:B> .
<urn:A> a sh:NodeShape; sh:hasValue <urn:a> .
<urn:B> a sh:NodeShape; sh:node <urn:A> .
```

- R 在 a 上先求出 A 的结果。B 再请求 A 时命中，最大深度是 2。换到 b 必须重新求值，最终只报告 b 的违规。
- 新请求删除 R 直接指向 A 的边。此时 R、B、A 都需进入求值，第三层超限，整份校验失败。
- 若 B 改为引用正在求值的 R，应报告递归错误，即使深度恰好耗尽也不能改报超深。校验失败后发起独立请求，结果不受影响。

[独立模型与生产证明](core-verification.md#请求内缓存与递归访问)分别说明访问协议和直接 SELECT 约束的适用范围。这里的嵌套形状通过原生回归核验。

### 逻辑列表里的命名形状

按 SHACL 的逻辑约束语义，列表中的每一项都引用一个形状。给定数据 `<urn:f> <urn:p> <urn:y> .`，使用以下独立的 Shapes 图，只选择 `<urn:R>`。

```turtle
@prefix sh: <http://www.w3.org/ns/shacl#> .
<urn:R> a sh:NodeShape; sh:targetNode <urn:f>; sh:and (<urn:L>) .
<urn:L> sh:nodeKind sh:Literal .
```

焦点是 IRI，子形状要求字面量。根形状应有一条 `AndConstraintComponent` 违规。在 `4784c24` 上得到 `conforms=true`、零条违规。把子形状写成匿名节点，或者改为直接引用 `sh:node <urn:L>`，都能检出违规。旧的依赖收集只保留了列表头和匿名节点，漏掉了 `rdf:first` 指向的命名形状，原生约束编译时看不到它的声明。

[修复](../src/shacl.rs)对 `sh:and`、`sh:or` 和 `sh:xone` 读取列表成员，沿命名尾节点继续查找。依赖集合可以去重，实际求值要保留列表中的每一次出现。给上例加一条 `<urn:Y> sh:nodeKind sh:IRI .` 后，把根约束替换为下表各项。

| 约束 | 预期 | 原因 |
|---|---|---|
| `sh:or (<urn:L> <urn:Y>)` | 通过 | 第二项通过 |
| `sh:xone (<urn:L> <urn:Y>)` | 通过 | 恰好一项通过 |
| `sh:xone (<urn:Y> <urn:Y>)` | 违规 | 同一缓存结果贡献两次 |
| `sh:in (<urn:f>)` | 通过 | 列表项是允许的值 |

内核约定活动中的同一形状和焦点再次进入时报告递归错误。因此 `sh:or (<urn:Y> <urn:R>)` 仍须返回错误。见[手写断言](../src/shacl/NestedCases.lean)、[外部和内嵌 Shapes 回归](../tests/v4_shacl.rs)及[证明边界](core-verification.md#嵌套逻辑列表)。

### 同一属性下的多个违规值

按 [SHACL §4.6 和 §4.7.1](https://www.w3.org/TR/shacl/#core-components-logical)，逻辑约束和节点约束逐值报告违规。下面的焦点只有一个，属性有四个值。

```turtle
@prefix sh: <http://www.w3.org/ns/shacl#> .
<urn:a> <urn:p> <urn:x>, "urn:x", "urn:x"@fr, <urn:ok> .
<urn:S> a sh:PropertyShape; sh:targetNode <urn:a>; sh:path <urn:p>;
  sh:node <urn:pass>; sh:not <urn:other>;
  sh:or (<urn:pass>); sh:and (<urn:pass>); sh:xone (<urn:pass>) .
<urn:pass> sh:hasValue <urn:ok> .
<urn:other> sh:not <urn:pass> .
```

只有 `<urn:ok>` 满足这五个约束。其余三个值都显示为 `urn:x`，但 RDF 身份不同。每个组件应各有三条违规，共 15 条。原先行中只有焦点、路径和组件等信息，去重后只剩 5 条。现在 `focus_term` 始终是 `<urn:a>`，每条违规的 `value_term` 标识相应的 IRI、字符串或语言字面量。完全相同的报告行仍按内核约定去重。

[公开接口回归](../tests/v4_shacl.rs)在内嵌和外部 Shapes、构建和重载四种组合下检查全部 15 对组件与词项。[独立断言](../src/shacl/NestedCases.lean)另检查空值列表、全部合规和中途求值失败，失败时不能发布前面的违规行。

### 先判断再取明细

同一个 `Q` 在焦点 `x` 上先被 `A` 用于逻辑判断，再被 `B` 用于报告属性违规。

```turtle
@prefix sh: <http://www.w3.org/ns/shacl#> .
<urn:x> <urn:p> <urn:y> .
<urn:A> a sh:NodeShape; sh:targetNode <urn:x>; sh:or (<urn:Q>) .
<urn:B> a sh:NodeShape; sh:targetNode <urn:x>; sh:property <urn:Q> .
<urn:Q> a sh:PropertyShape; sh:path <urn:p>; sh:node <urn:L> .
<urn:L> sh:hasValue <urn:ok> .
```

`y` 不等于 `ok`，所以 `Q` 有一条违规。两个目标合计应有两条不同的报告行。

| 来源形状 | 约束 | 焦点 | 路径 | 违规值 |
|---|---|---|---|---|
| A | Or | x | 无 | x |
| Q | Node | x | p | y |

[公开接口用例](../tests/v4_shacl.rs)在构建和重载后核对这两行。另一组输入同时启用属性、节点、否定和逻辑约束，深度 3 时得到三行，深度 2 时报错，再用深度 3 重试结果不变。后续调用遇到递归时，前面的违规不会作为成功报告返回。[独立用例](../src/shacl/ComposedCases.lean)将子形状简化为直接返回一行的叶子，另检查第二个目标刚好用尽工作量时仍能复用子报告。

### 在结果中间暂停读取

这是内核向查询器供行的约定。调用一次 `next()` 可以跳过若干不符合条件的行，遇到第一条可见行就返回。下一次调用从余下的行继续。一次成功的完整读取必须在最后一行之后得到 `None`，读取失败不能充当正常结束。这项约定只涉及同一次迭代，不给没有 `ORDER BY` 的 SPARQL 结果规定顺序。

设 Pack 的默认图扫描依次产生 A、B、C，临时集合包含 A、C，本次恰好以 C、A 的顺序枚举。三行都符合查询。Pack 与临时集合重叠时保留临时副本。

| 调用 | 读取过程 | 返回 | 暂停后还应读到 |
|---|---|---|---|
| 第一次 | 跳过重合的 A，读到 B 后立即停下 | B | C、A |
| 第二次 | 跳过重合的 C，Pack 读完，转向临时集合 | C | A |
| 第三次 | 只读取临时集合 | A | 空 |
| 第四次 | 临时集合读完 | `None` | 已结束 |

如果在第一步提前取走临时集合的一行，第二次调用就会丢掉 C。如果在重合的 A 之后多推进一次 Pack，就会跳过 B。[原生测试](../crates/reasoner/src/v4.rs)另用一个在结束后再次被访问便报错的迭代器，检查切换后没有回头读取 Pack。

[独立规格](../crates/pack/src/v4/Iteration.lean)用 `Emits` 描述完整的读取过程，用 `Pause` 描述读完前缀后的状态。`resume` 证明可从这个状态继续读完余下的行。手写[反例](../crates/pack/src/v4/IterationCases.lean)包含少读一行、重复、乱序、失败和未读取就推进。

[生产循环](../crates/reasoner/src/v4/delivery.rs)由 Aeneas 提取。[通用证明](../crates/reasoner/src/v4/PullProof.lean)验证过滤、具名投影和从 Pack 切换到临时集合。[游标证明](../crates/reasoner/src/v4/CursorProof.lean)使用真实的 `Matches::next` 和 `UnionTriples::next`，以及由索引验收推出的扫描结果。具名图输出逐行核对图名和三列，默认图输出逐行核对编码后的三列。`traced` 进一步要求这些行恰好是按左侧绑定执行 `stepRow` 时参与变量匹配的行。[交付证明](../src/engine/IndexedDeliveryProof.lean)的 `cursor_delivery` 在同一构建和原制品重载两端同时给出这一保证和动态联接答案。

临时集合须无遗漏、无重复地枚举本次请求的事实，顺序任意。`request_trace` 给出了每种有限枚举都能满足条件的实例。标准库的集合、借用、克隆以及 `from_fn` 和 `map` 按接口语义解释。组装 `InternalQuad` 的字段与调用位置由语法树检查和原生回归核对。完整的第三方查询计划、实际拉取次数和提前停止策略仍由求值器决定。

### 两层复核结论

| 风险 | 核对方式 | 仍须信任或单独验证 |
|---|---|---|
| 命名子形状漏编译，或逻辑列表丢掉后续失败 | 用匿名与命名形状作对照，分别变更依赖收集、运算符、扫描方式与返回值。[嵌套证明](../src/shacl/NestedProof.lean)逐层组合访问与扫描 | RDF 列表解码、依赖收集的完备性和原生叶子约束 |
| 两层同时误读关联形状的失败规则 | 用规范、手写成功与失败预期、交换兄弟顺序和关闭互斥作对照。`qualifies_failure` 与 [qualifies_correct](../src/shacl/ConstraintsProof.lean) 分别约束规格和生产函数 | 子形状枚举完整，回调和缓存对同一输入给出一致的成功、违规或失败。证明不区分多次失败的错误文本 |
| 新常量改变旧编号，过滤器取错槽 | [head_only_term](../crates/compiler/src/v4_materialize/DatalogCases.lean) 检查常量域。新谓词排在已有词项前，跨默认图和具名图，重复变量排除干扰事实，三种过滤器分别检查重载前后结果 | 规范化、跨模块字段投影和集合适配器 |
| 错误数据被原样保存 | 从逻辑后果独立解释加载行，再比较同一请求的答案。检查错误视图中不应出现的行 | `Saved` 本身不推出 `Stored`。前者保留十个字段并给出四元组成员关系，后者还要求物理行的重数和断言位正确。组合证明使用同一次物化、压实和位图构建，同时给出两个结论。任意来源的外部 Pack 仍不具备这项保证 |
| 图正确但外部求值器返回错误答案 | 区分无绑定扫描、参考代数和公开 API 的有限对照 | 外部 SPARQL 优化器、完整 SHACL 递归执行、任意文件字节到逻辑词项的解析不在上述等价证明内 |
| 派生查询丢掉前面已接受的事实或在失败后返回部分结果 | `chain_answers` 从两个 Pack 各自计算每一步。原生回归覆盖传空切片、覆盖旧集合和吞掉后续错误 | 标准集合和向量的操作、外部回调及错误转发。完整查询语言仍超出基本图模式的范围 |

## 如何独立复核

[参考输入和答案](../tests/RdfVectors.lean)只导入参考模块。编译时 [CoreProofs.lean](../CoreProofs.lean) 检查实际依赖方向、关键定理的公理和[冻结结果](../tests/fixtures/rdf-reference.tsv)。[Rust 对照](../tests/v4_rdf_reference.rs)读取同一组冻结文件，在没有 Lean 的环境也能运行。

- `roles` 穷举 5 种图位置（含默认图）和 4 种主语、谓词、宾语类别，共 320 种。检查 `PackV4::from_statements` 对已解析词项的接受和拒绝。
- `pair` 记录是否跨文档、两种 Turtle 拼写和预期是否合并。包括语言、方向、整数词法、IRI、空白节点和嵌套三元组。
- `graph` 以 6 条候选事实的全部 64 个子集为种子。位从低到高依次为 Dpa、Dpb、Gpa、Gpb、Dqa、Gqa。D 是物理默认图，G 是具名图，后两字母表示谓词和宾语。文档 A 内重复，宾语 a 同时来自文档 B。五条规则包含跨图联接、循环和多轮推导。每行依次记录编号、来源、三个视图各自的四元组、默认图、投影行数、去重行数，最后一列是闭包上的 minCount 结论。空集合写作 `-`。结果排序仅用于忽略未承诺的顺序，保留重复次数。
- [递归图](../tests/fixtures/kernel-reference.tsv)由 [KernelVectors.lean](../tests/KernelVectors.lean) 生成。六条候选边依次为 ab、ba、ac、bc、cc、ca。全部 64 张图分别核对可达对、自环、二跳联接、OPTIONAL、MINUS、LATERAL、UNION 后去重、派生图、分组计数、七个路径判断。`_` 表示未绑定，空结果写作 `-`。[原生测试](../tests/reference/kernel.rs)在构建和重载后各执行一次，并检查派生事实不泄漏。
- [配置](../tests/fixtures/profile-reference.tsv)核对相同输入在四种配置下的全部新增三元组。另以手写正反例检查循环 RDF 列表、图范围、错误头部、未绑定变量、拒绝整批以及 SHACL 失败和报告合并。
- [字节](../tests/fixtures/rdf-wire.tsv)的六个样本覆盖空表、单条及混合事实。先检查文件头、实际正文长度、SHA-256、元数据长度和 JSON，再把元数据部分还原为参考端的空输入，比较其余全部正文。JSON 由实际元数据重新序列化，这一步只检查写出一致性。

修改规格前先核对上表的依据和[手写正反例](../crates/pack/src/v4/RdfCases.lean)。独立评审预期变动后再更新冻结结果，禁止用 Rust 输出刷新预期。

```sh
lake build tests.RdfVectors
mkdir -p target
lake env lean --run tests/RdfVectors.lean > target/rdf-candidate.tsv
diff -u tests/fixtures/rdf-reference.tsv target/rdf-candidate.tsv
lake env lean --run tests/RdfVectors.lean kernel > target/kernel.tsv
diff -u tests/fixtures/kernel-reference.tsv target/kernel.tsv
lake env lean --run tests/RdfVectors.lean wire > target/wire.tsv
diff -u tests/fixtures/rdf-wire.tsv target/wire.tsv
lake env lean --run tests/RdfVectors.lean profiles > target/profiles.tsv
diff -u tests/fixtures/profile-reference.tsv target/profiles.tsv
lake build
cargo test --locked --test v4_rdf_reference
```

生产任务还会分别改坏规格和 Rust，例如把“与显式事实相同”错写成仅比较 SPO，或去重时漏掉宾语。前者必须被独立断言拒绝，后者必须同时被源码证明和指定的原生对照拒绝。现有合同数保持不变。所有参考计算都发生在开发和 CI 阶段。
