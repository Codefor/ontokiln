# OntoKiln 核心 Lean 覆盖口径

按核心行为合同计数，不按 Rust 行数、Lean 文件数、定理数或用例数。以下 30 项是本仓库当前内核范围的固定分母。CLI、日志、基准脚本及第三方库内部实现不计入。调用第三方库的行为仍在对应合同中保留，不能因为依赖是外部的就自动算作完成。

「源码」指该行所列合同已由当前生产 Rust 的提取结果与独立规格连上，经 CI 重验。只证明子步骤为「部分」，只有独立 Lean 数学模型为「模型」，仅有 Rust 测试或语料回归为「无」。只有「源码」项计入分子。一个合同只计一次，例如匹配里的索引选择不会另计。

以相同口径回看 `b9bc804`，源码合同为 **9/30（30.0%）**。M2、P5、M6 和 M7 加入后为 **13/30（43.3%）**。连上 C2 空白节点隔离、P6 断言位图与 P7 来源表验收后为 **16/30（53.3%）**。连上 P9 Manifest 与 Pack 字节绑定后为 **17/30（56.7%）**。本轮连上 C1 冻结 RDF 读入，达到 **18/30（60.0%）**。M1 已新增规则名准入和过滤映射证明，仍是部分覆盖。另有 7 项部分覆盖、5 项未覆盖。各合同等权，这个比例不代表 Rust 行覆盖，也不代表剩余工作量。跨整个内核的端到端源码证明尚未完成。

| 编号 | 核心行为合同 | 证据 |
|---|---|---|
| C1 | 冻结 RDF 源字节与摘要核验、解析输入构造 | [源码](../crates/compiler/src/v4/frozen_input/Proof.lean)，实际读取的一份不可变字节先校验摘要，再按选定格式和基址解析。只有无基址的 Turtle／TriG 语法错误才可用文件基址重试，重试不会重新读文件。依赖标准文件 I/O、SHA-256、RDF 解析器和 URL 适配器 |
| C2 | 多文档空白节点之间的隔离 | [源码](../crates/compiler/src/v4/blank_scope/Proof.lean)，实际文档序号及标签编码保持文档与节点序号，互不重叠的文档编号区间不会命名同一节点；解析、并行枚举和 ASCII 到 RDF 标签转换是依赖边界 |
| C3 | 词典与事实 ID、来源映射的构造 | 部分 |
| C4 | 对既定词典映射逐列重编号，保留默认图 ID | [源码](../crates/compiler/src/v4/TermRemapProof.lean) |
| M1 | Rule IR 校验、标准化与变量槽分配 | [部分](../crates/compiler/src/v4_materialize/RuleContractProof.lean)，已验证变量词法及槽位、[三／四列格式、常量位置和逐列编码](../crates/compiler/src/v4_materialize/RuleIRProof.lean)，以及编码规则到物化前提的连接；[规则 ID 准入与过滤映射](../crates/compiler/src/v4_materialize/RuleNamesProof.lean)也已验证；仍未验证整个外层遍历和常量文本分类／RDF 规范化接线 |
| M2 | 桶键按正确坐标投影并选择已有绑定数最多的可用索引，无误排除 | [源码](../crates/compiler/src/v4_materialize/BucketKeyProof.lean) |
| M3 | 真实哈希桶构建、存取和所有候选的覆盖 | [部分](../crates/compiler/src/v4_materialize/AtomScanProof.lean)，证明生产索引编排和单原子扫描，依赖标准 `HashMap` 适配器的形式契约 |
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
| P8 | 字节格式编解码、文件摘要和原子保存 | [部分](../crates/pack/src/v4/wire_layout/Proof.lean) |
| P9 | Manifest 字段与同一 Pack 字节的绑定 | [源码](../src/artifact/BindingProof.lean)，生成描述观察同一字节切片，载入返回 Pack 当且仅当长度、摘要及同一切片解析出的元数据一致且解码成功。依赖 SHA-256、Pack 解码和字段相等的适配器；不验证 JSON Schema 或证明编译器身份真实性 |
| Q1 | Dataset 图作用域和来源路径的路由决策 | [源码](../crates/reasoner/src/v4/DatasetRouteProof.lean) |
| Q2 | 词项转换、请求 Overlay 合并与去重 | 部分 |
| Q3 | SPARQL 请求准入、参数绑定与结果契约 | 无 |
| Q4 | Dataset 构造及向外部 SPARQL 求值器提供正确的行 | 部分 |
| E1 | 构建和加载后只发布完整闭包的 Engine | 无 |
| E2 | 并发缓存正确性和跨请求状态隔离 | 无 |
| S1 | 组合 SHACL 的深度与访问次数预算决策 | [源码](../src/shacl/BudgetProof.lean) |
| S2 | SHACL target/focus 和数据视图的选择 | 部分 |
| S3 | SHACL 属性路径、Core 约束和 SPARQL 扩展求值 | 无 |
| S4 | SHACL 结果与报告聚合 | 无 |

P5 的第三方边界是 RDF 词项解析与序列化，Lean 证明比较门槛，并不验证该 codec。
M3 证明 `IndexedRelation` 的实际调用路径使用正确的键和桶，但标准 `HashMap` 适配器的行为作为显式前提，并非 Lean 已经证明的实现。Q1 证明路由决策，不证明完整 SPARQL 求值链。
