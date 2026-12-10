# Lean 核心验证

OntoKiln 先用独立规格说明结果应是什么，再验证查询与物化等核心实现或算法模型。没有证明 Rust 与模型等价的部分，明确标为模型证明。按固定行为合同计数见 [核心覆盖口径](core-coverage.md)。

| 对象 | 已验证的性质 | 边界 |
|---|---|---|
| [Pack 匹配模型](../crates/pack/src/v4/matching.lean) | 在索引合法的前提下，查索引直到迭代结束和全表扫描返回相同的物理行，不重、不漏 | 模型，不是 `PackV4::matching` 和 `Matches::next` 的 Rust 精化证明 |
| [Pack 索引验收源码证明](../crates/pack/src/v4/matching_kernel/IndexProof.lean) | 实际验收器接受后，SPO、POS、OSP 各自全覆盖、无重复、ID 在范围内且排序正确 | 构建与解码的共同验收子程序。字节编解码、校验和、来源表和其他校验仍由独立测试覆盖 |
| [Pack 生产匹配源码证明](pack-matching-verification.md#生产匹配的组合定理) | 索引验收通过后，公开 `PackV4::matching` 加反复 `Matches::next` 成功结束，结果与逐行扫描互为排列 | 保留物理行身份与重数，不承诺 SPARQL 结果顺序 |
| [默认图并集源码证明](../crates/pack/src/v4/matching_kernel/UnionProof.lean) | 索引验收通过后，实际 `PackV4::union_triples` 发出视图中的不同 SPO，每个恰好一次 | 覆盖 Pack 投影和去重，不覆盖 RDF 值转换、SPARQL 或 SHACL 求值器 |
| [正向规则闭包模型](../crates/compiler/src/v4_materialize.lean) | 增量求值和朴素单轮在相同前提下产出同一事实集合。有限输入上终止，并返回最小闭包 | 已实例化的有限正向规则，不验证 RDF 解析、Rule IR 实例化、联接、过滤或 Rust 循环 |
| [规则原子绑定与回滚](../crates/compiler/src/v4_materialize/BindingProof.lean) | 当且仅当四列约束存在共同解时接受。成功产生唯一的最小环境扩展。无论拒绝或接受，撤销实际记录的赋值后都恢复原环境 | 变量槽位在环境范围内。验的是生产 `bind_atom` 和 `undo`，不是递归联接、过滤或外层闭包循环 |
| [规则桶键](../crates/compiler/src/v4_materialize/BucketKeyProof.lean) | 生产建桶键和选桶键的坐标一致，命中原有绑定的行一定满足选中键。选择允许使用的最多绑定列 | 真实哈希桶存取和完整性仍未证明，原生测试覆盖实际建桶、选桶和全扫描对照 |
| [Pack 词典拼写](../crates/pack/src/v4/dictionary/Proof.lean) | 真实验收器当且仅当存储拼写与 codec 输出逐字节相同才接受。解析出相同 RDF 词项时，验收通过的拼写就是查询查找键 | Lean 证明源码比较，不验证 RDF parser/formatter。构建与加载共用该门槛，SPARQL 回归覆盖接线 |
| [实际建桶、取桶与单原子扫描组合](../crates/compiler/src/v4_materialize/AtomScanProof.lean) | 从空关系反复调用真实插入建立四个桶的精确行号不变量。实际绑定转查询条件、查桶、游标和绑定的组合与全扫描等价 | 容器的空表、按键追加、查询三条显式契约。标准 `HashMap` 适配器仍由 Rust 测试核对。覆盖不含真实递归联接 |
| [规则终端过滤](../crates/compiler/src/v4_materialize/FilterProof.lean) | 实际过滤循环在首个不满足项停止，区分变量未绑定和 RDF 类型不满足。全通过当且仅当每条过滤都成立 | 假设编译出的过滤变量槽合法。不涵盖推导头或结果集插入 |
| [规则候选迭代与单原子扫描](../crates/compiler/src/v4_materialize/AtomScanProof.lean) | 真实候选游标按顺序读完返回的桶，保留重数。与真实原子绑定组合后，若桶包含所有可匹配行，则单原子结果和扫描整个关系一致 | 桶内 ID 必须有效。哈希索引建桶与选桶正确性仍是前提，证明驱动未捕获真实多原子联接 |
| [编译词项重映射](../crates/compiler/src/v4/TermRemapProof.lean) | 四个位置逐列按同一映射表重编号，默认图哨兵保持不变 | 编译与规则词典扩展共用。非哨兵词项 ID 必须落在映射表内。不验映射表构造 |
| [Pack 正文长度验收](../crates/pack/src/v4/wire_layout/Proof.lean) | 读入的正文长度当且仅当等于规范中各段长度之和时通过。加宽后的中间运算不会溢出 | 解码在分配向量前调用。未覆盖摘要、各段内容与 IO |
| [Pack 节读取边界](../crates/pack/src/v4/wire_layout/Proof.lean) | 真实读取器的端点计算仅接受恰好落在正文内的区间，接受合法空节，不会发生无符号回绕 | 不证明实际字节切片、整数解码和持久化，这一项归入 P8 的部分覆盖 |
| [Dataset 路由](../crates/reasoner/src/v4/DatasetRouteProof.lean) | 默认图才含请求 Overlay。具名图请求只查询指定的已知图或全部具名图，且保留其图 ID。Pack 未知词项排除所有基础行路径 | 词项编码、已知图集合、Overlay 合并和 SPARQL 求值仍需单独证明 |
| [SHACL 预算](../src/shacl/BudgetProof.lean) | 未命中缓存的一次组合求值只在深度和工作量都未超预算时通过，并准确递增访问次数，不发生溢出 | 只验预算决策。活跃节点集合的维护、缓存、内层求值和报告另验 |
| [Pack 上界源码证明](pack-matching-verification.md#生产上界的源码证明) | 当前缀等于上界，实际调用的图坐标比较包含相等项，覆盖全部 `u32 × u32` 输入 | 不覆盖三列前缀比较、边界二分或迭代器 |
| [索引选择源码证明](pack-matching-verification.md#anneal--lean-4-证明) | Anneal 捕获 Rust `select_index`，用 Lean 验证选中最长绑定前缀，平局顺序确定 | 单函数凭据，不覆盖二分边界和结果迭代 |

## 仍未覆盖的生产路径

下表是核心入口的验证缺口，不把单测、黄金语料或对依赖的信任计为 Lean 源码覆盖。

| 模块 | 尚未连接到 Lean 的生产行为 |
|---|---|
| [编译](../crates/compiler/src/v4.rs) | `prepare_sources`、词项映射表构造、空白节点规范化、来源合并。RDF 外部解析边界需独立声明 |
| [物化](../crates/compiler/src/v4_materialize.rs) | `compile_rules`、标准 `HashMap` 适配器对契约的实现、`evaluate` 的递归联接和推导头构造，以及 `materialize_compiled` 循环与最小闭包的精化 |
| [Pack](../crates/pack/src/v4.rs) | 保存、字节转换与解码组装、位图和来源表校验、Manifest 与文件完整性 |
| [查询适配](../crates/reasoner/src/v4.rs) | `Dataset::internal_quads_for_pattern` 的路由参数构造与迭代拼接、词项转换、请求级 Overlay 集合与 SPARQL 外部求值契约 |
| [引擎](../src/engine.rs) | 构建/加载后发布完整闭包、派生状态隔离、只读缓存 |
| [校验](../src/shacl.rs) · [数据图](../src/rdf_graph.rs) | 目标节点选择、属性路径、预算调用与请求级状态、报告，以及 SHACL 外部求值契约。Pack 提供的默认图投影已单独证明 |

## 物化规则覆盖的假设

`LeastClosure` 是独立规格。结果包含全部种子事实，对给定规则封闭，并且包含在任何满足这两条的集合中。模型的前提和 Rust 接口对应如下。

- 有限事实域包含全部种子和所有规则头。输入是变量已经绑定、静态过滤已经通过的规则实例。
- 每条规则有非空的正向前提。第一次以全部种子作为 delta，此后以本轮新增加的事实作为下一轮的 delta。每个规则实例只需有一个前提来自 delta 即可触发。
- Lean 证明每个未停机的轮次都会增加事实，因此有限事实域上不会提前截断，也不会无限循环。空种子不能凭循环规则推出新事实。

生成 ground rule instances 需要候选读取、递归联接和过滤器共同正确。当前 `build_and_match_refines_scan` 调用生产构建、插入、绑定转查询条件、查桶、游标及单原子绑定，在通用容器契约下推出与全关系扫描等价，不再由调用方假设桶完整。Lean 不需要 `HashMap` 的未实现公理。生产适配器对这些容器契约的实现、递归联接、推导头、轮次精化和 Rule IR 编译仍不属于该定理。

`RuleBinding.exact_split` 说明多原子模型的组合边界。一个完整绑定可以在任意前缀处拆开，前缀环境只含原来已绑定或被该前缀使用的变量。实际 Rust 终端过滤也已独立证明。两者仍未与完整递归联接的 Rust 循环连上。

## 已确认的生产缺陷

`b9bc804` 的真实 Rust 构建器接受 `"\u0061"` 作为字典键。对只含这一对象的
物理四元组，`ASK { <urn:s> <urn:p> "a" }` 返回 `false`，因为查询按解析后的
规范拼写 `"a"` 查找。用未修改的生产实现先跑出这个反例，再增加验收证明和构建、
加载、查询回归。Pack v4 原产物格式不变，旧版误接纳的非规范字典现在会明确拒绝。
这是真实缺陷，不计为故意改坏 Rust 的负对照。

## 源码旁维护

`matching.rs` 与 `matching.lean` 同目录。实际索引验收、搜索、迭代和默认图去重的精化证明分别在 `matching_kernel/` 内，紧邻 `matching_kernel.rs`。默认图并集的独立规格在 `v4/dataset_union.lean`。物化模型与 `v4_materialize.rs` 并排。Anneal 请求、规格和证明放在对应 Rust 文件的同名子目录。根目录 `CoreProofs.lean` 只负责汇总与公理审计。

## 运行

安装 `elan` 后，从仓库根目录运行下列命令。Lean 工具链已固定，不依赖 Mathlib。

```bash
lake build
```

`Lean core models` 在所有 PR 和 `main` 推送上运行，编译时把警告当错误，并审计核心定理没有引入 Lean 标准基础之外的公理。`Anneal Pack source proofs` 在相关源码和规格变更时重跑，单独产出两份源码凭据，并验证只改坏 Rust 上界谓词时证明失败。`OntoKiln production Lean proofs` 从实际 Rust 重新提取，验证表中的源码精化定理。CI 要求故意改坏索引、匹配、并集、规则候选游标、绑定、回滚、建桶、查桶、终端过滤、词项重映射、正文长度、查询路由或 SHACL 限制时在 Lean 阶段失败。不要把其中一个检查的绿灯解读成另一个范围的证明。
