# OntoKiln 核心 Lean 覆盖口径

按核心行为合同计数，不按 Rust 行数、Lean 文件数、定理数或用例数。以下 30 项是本仓库当前内核范围的固定分母。CLI、日志、基准脚本及第三方库内部实现不计入。调用第三方库的行为仍在对应合同中保留，不能因为依赖是外部的就自动算作完成。

「源码」指该行所列合同已由当前生产 Rust 的提取结果与独立规格连上，经 CI 重验。只证明子步骤为「部分」，只有独立 Lean 数学模型为「模型」，仅有 Rust 测试或语料回归为「无」。只有「源码」项计入分子。一个合同只计一次，例如匹配里的索引选择不会另计。

以相同口径回看 `b9bc804`，源码合同为 **9/30（30.0%）**。M2 和 P5 加入后为 **11/30（36.7%）**。本轮证明生产递归联接、终端过滤与推导头构造，M6 计入，源码合同达到 **12/30（40.0%）**。M7 已证明实际遍历各 pivot 的循环，外层仍未连上。另有 7 项部分覆盖、11 项未覆盖。各合同等权，这个比例不代表 Rust 行覆盖，也不代表剩余工作量。跨整个内核的端到端源码证明尚未完成。

| 编号 | 核心行为合同 | 证据 |
|---|---|---|
| C1 | 冻结 RDF 源字节与摘要核验、解析输入构造 | 无 |
| C2 | 多文档空白节点之间的隔离 | 无 |
| C3 | 词典与事实 ID、来源映射的构造 | 部分 |
| C4 | 对既定词典映射逐列重编号，保留默认图 ID | [源码](../crates/compiler/src/v4/TermRemapProof.lean) |
| M1 | Rule IR 校验、标准化与变量槽分配 | 无 |
| M2 | 桶键按正确坐标投影并选择已有绑定数最多的可用索引，无误排除 | [源码](../crates/compiler/src/v4_materialize/BucketKeyProof.lean) |
| M3 | 真实哈希桶构建、存取和所有候选的覆盖 | [部分](../crates/compiler/src/v4_materialize/AtomScanProof.lean)，证明生产索引编排和单原子扫描，依赖标准 `HashMap` 适配器的形式契约 |
| M4 | 从既定合法桶或全关系读完整候选列表 | [源码](../crates/compiler/src/v4_materialize/CandidatesProof.lean) |
| M5 | 单原子全坐标绑定及回滚 | [源码](../crates/compiler/src/v4_materialize/BindingProof.lean) |
| M6 | 多原子联接、规则过滤与推导头构造 | [源码](../crates/compiler/src/v4_materialize/JoinProof.lean)，成功与按位置穷举联接等价，覆盖过滤、头构造、结果并集及槽位回滚。标准容器适配器与外层轮次单列 |
| M7 | Rust 增量物化调度终止并得到最小闭包 | [部分](../crates/compiler/src/v4_materialize/PivotProof.lean)，已证明实际遍历所有 pivot 无漏推，外层轮次仍只有[最小闭包模型](../crates/compiler/src/v4_materialize.lean) |
| P1 | 真实索引验收推出三组索引完整、有序 | [源码](../crates/pack/src/v4/matching_kernel/IndexProof.lean) |
| P2 | 真实匹配等价全扫描，含视图、范围与游标 | [源码](../crates/pack/src/v4/matching_kernel/Proof.lean) |
| P3 | 真实默认图 SPO 并集，跨图去重 | [源码](../crates/pack/src/v4/matching_kernel/UnionProof.lean) |
| P4 | Pack 正文长度验收与溢出排除 | [源码](../crates/pack/src/v4/wire_layout/Proof.lean) |
| P5 | Pack 字典存储拼写与 RDF 编解码器生成的查找键逐字节一致 | [源码](../crates/pack/src/v4/dictionary/Proof.lean) |
| P6 | 断言位图构造与填充位校验 | 无 |
| P7 | 来源表区间与文档 ID 的合法性 | 无 |
| P8 | 字节格式编解码、文件摘要和原子保存 | [部分](../crates/pack/src/v4/wire_layout/Proof.lean) |
| P9 | Manifest 字段与同一 Pack 字节的绑定 | 无 |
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
