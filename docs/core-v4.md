# OntoKiln · 单一 Pack v4 内存内核

OntoKiln 只提供 **RDF → 内存编译/规则物化 → Pack v4 + 常驻内存推理引擎**。应用自己维护 `OntologyEngine` 对象、Pack 的持久化位置和 FaaS 生命周期。仓库不提供独立的 SQLite Full、Pack v3、HTTP 服务、进程 Worker 或跨 Pod 路由。

[实验性受控查询和局部校验参数](query-control.md) · [按需解释与复核](verifiable-reasoning.md#解释已交付-pack-中的一条事实) · [请求级条件推演样例](../examples/scenarios/README.md) · [扩容测试](../benchmarks/README.md#按显式事实数扩容)

## 核心 Rust API

```rust
use ontokiln::engine::OntologyEngine;
use ontokiln_compiler::v4::Source;
use ontokiln_compiler::v4_materialize::Rule;
use ontokiln_pack::v4::View;

// Source: path / document_id / format / expected_sha256 / base_iri
let sources: Vec<Source> = get_sources();
let rules: Vec<Rule> = get_rules();
let (engine, stats) = OntologyEngine::build(&sources, "rdfs-supported-v1", &rules)?;

// 编译完成即持有可查询的推理引擎；保存 Pack 不会清除/重新加载引擎。
engine.save_pack(std::path::Path::new("/data/ontology.pack"))?;
let answers = engine.query("SELECT ?s WHERE { ?s a <urn:Item> }", View::Closure)?;
let report = engine.validate(None, None, None, 64)?;

// 后续新进程恢复相同的 Pack 状态
let loaded = OntologyEngine::load_pack(std::path::Path::new("/data/ontology.pack"))?;
```

`build` 完成所有受支持的正向规则物化，只有到达不动点才返回成功，不会把部分闭包发布为完整 Pack。`Source.expected_sha256` 在编译前后校验；`save_pack` 原子发布新文件且不覆盖已有文件；`load_pack` 校验版本、SHA-256、结构、词项和索引。

## Pack 数据与推理语义

- Pack v4 由 RDF 词典、四元组（graph, subject, predicate, object）、SPO/POS/OSP 索引、显式/推导位图、来源映射和完整性元数据构成。词项 ID 只在当前 Pack 内有意义。
- RDF 具名图与来源文档独立管理：原始 `GRAPH` 查询保留图名；SPARQL 默认图是可见四元组的去重三元组并集。
- `View::Asserted` 仅断言；`View::Inferred` 仅新增推导；`View::Closure` 是两者并集。
- RDF 1.2 三元组词项只能作为宾语。普通文档和外部 Shapes 都按文档隔离空白节点，包括嵌套三元组内部。Pack v4 字节格式不变。旧构建若曾合并不同文档的同名嵌套空白节点，需要从原 RDF 重新构建才能恢复身份。
- SHACL 校验的 Data Graph 是所有已存储四元组的 SPO 去重并集（显式 + 推导，跨具名图），不依赖查询视图。可以使用 Pack 内的 Shapes，也可以按摘要核验加载外部 Shapes。自动发现包括声明 NodeShape 或 PropertyShape 的节点，以及含 targetNode、targetClass、targetSubjectsOf、targetObjectsOf 或 target 的节点。显式选择仍限制校验范围。可选的[违规来源](query-control.md#追溯-shacl-违规来源)按定义文档和精确匹配的物理四元组提供追溯信息。
- 可用规则 profile：`no-rules-v1`、`datalog-v1`、`rdfs-supported-v1`、`rdfs-property-chain-v1`。规则的三元组 Atom 固定作用于物理默认图，四元组 Atom 可显式指定图；SPARQL 默认图并集不会改变规则求值范围。
- 本地 SPARQL 支持 SELECT/ASK、显式参数、初始 RDF 变量绑定、VALUES 与 SEP-0006 `LATERAL`。`sparql-lateral/v1` 能力表示参数绑定入口也支持该节点；`LATERAL { OPTIONAL { ... } }` 按左侧已绑定词项局部求值，不预先构建全局右侧哈希表。CONSTRUCT/SELECT 派生查询仅产生本次请求的 Overlay，不写回 Pack，也不加入具名图。
- 派生 SELECT 必须公开投影 `?s ?p ?o`，隐藏的初始绑定不能补齐缺列。CONSTRUCT 复用变量绑定的空白节点，仅模板自身的空白节点按解重新创建。因此后续派生查询仍可按原节点联接。
- 原始查询中以 `urn:ontokiln:param:` 开头的 IRI 可声明参数槽。外部 `ValuesTable` 里的 RDF 项始终按数据绑定，即使 IRI 恰好有同样的前缀也保持原值，不做二次模板替换。
- `query_bound` 和 `query_with_derived` 的初始变量会在规划前提供给逻辑优化器，绑定值仍由原求值器按 RDF 词项处理。优化器保守地保留输入变量，不将其跨投影替换为常量；子查询仅接收其投影允许的输入。现有参数、VALUES 槽、公开列、重复行和绑定准入规则保持不变；仅在 ASK/CONSTRUCT 的 FILTER 中出现、未进入内部投影的绑定仍按既有规则拒绝。
- 按 [SHACL §4.7.3](https://www.w3.org/TR/shacl/#QualifiedValueShapeConstraintComponent)，单选属性形状且开启互斥限定计数时，仍须编译经父形状到达的兄弟值形状。仅补齐这些依赖，不增加校验目标。例如一个 IRI 满足当前值形状，兄弟要求字面量时应计入，兄弟要求 IRI 时应排除。旧版在单选时可能丢失兄弟的原生约束，导致误报少计或漏报超限。见[单选回归](../tests/v4_shacl.rs)。
- 选择根 Shape 时，`sh:and`、`sh:or` 和 `sh:xone` 会纳入列表引用的命名和匿名子形状，保持每个列表位置和失败传播。旧版本可能漏报命名子形状的原生约束。修复后同一 Pack 可能报告更多违规，或暴露原先漏检的错误声明。普通 `sh:in` 列表中的 IRI 是取值。见[最小示例](rdf-reference.md#逻辑列表里的命名形状)。
- SHACL 支持内核已实现的 Core、Property Path 与本地 SHACL-SPARQL/自定义目标；不承诺 SHACL JS、任意 OWL 推理或外部 I/O。
- 直接 `sh:sparql` 约束绑定 `$this`、`$currentShape`。报告新增 `source_constraint` 标识约束。投影的 IRI `?path` 优先于属性路径，字面量 `?message` 优先于约束及 Shape 的消息。`?value` 同时产生易读的 `value` 和保留 RDF 拼写的 `value_term`。完全相同的报告仍去重，因此不同违规可能比旧版本多。直接约束或自定义校验器返回布尔真 `?failure` 时整次校验失败。校验数据集未提供 Shapes 命名图，约束引用 `$shapesGraph` 时返回错误。

组合校验的违规报告保留原有的 `focus_node`，并用 `focus_term` 保存带类型的 RDF 拼写。自定义校验器和 `sh:node`、`sh:not`、`sh:and`、`sh:or`、`sh:xone` 的逐值违规均提供 `value` 和 `value_term`。后五种约束原先可能把多个违规值合并为一条，升级后同一 Pack 的违规数可能增加。例如 IRI `<urn:x>`、字符串 `"urn:x"` 和法语字面量 `"urn:x"@fr` 可显示为同一个文本，但必须保留三条违规。完整结果相同时仍去重。原生约束的报告也保留焦点、值的 RDF 拼写以及 `source_shape`、`source_constraint_component`。路径统一为原路径表达式或 null。调用方如依赖旧版空路径字符串、消息文本或违规数量，升级时应核对结果。

属性比较 `equals` 使用对称差，`disjoint` 检查交集。`lessThan` 和 `lessThanOrEquals` 逐对判断，不可比较属于数据违规。结果用 `compared_property` 和有序比较的 `compared_term` 区分重复左值。每个形状和焦点的属性对检查合计最多 4,096 个比较或集合检查项、1 MiB 计费词项。超过任一限制则校验失败。闭合形状的结果用 `subject_term` 指明出边主体，单次访问最多报告 4,096 条闭合约束违规。子属性改变焦点时，`via` 从内到外记录父形状与焦点。详见[用例与兼容影响](correctness.md)。

## Pack/Manifest 合同

[PackV4 合同](pack-v4-contract.md)固定二进制布局与 metadata；
`ontokiln::artifact` 提供 `pack-artifact-manifest/v1` 的 Schema、公共描述和校验。
`OntologyEngine::load_pack_with_manifest` 核对文件长度、摘要及完整 metadata 后加载；
原始 compiler 与当前 reader 可以使用不同的兼容实现。原有 `load_pack` 行为保持不变。

## FaaS 边界

FaaS 保存 `OntologyEngine` 对象即可跨请求复用。应用负责从制品存储获取 Pack，并决定何时预热引擎、切换实例和接收查询。

## 验收标准

```sh
cargo fmt --all --check
cargo clippy --workspace --all-targets --locked -- -D warnings
cargo test --workspace --locked
cargo test --test v4_scale --locked -- --ignored --nocapture
```

百万级合成 N-Triples 验收样本：1,000,000 个显式 RDF 事实，规则 profile 为 `no-rules-v1`，Pack 63,127,217 字节。Release + 无规则快速路径一次观测约为编译 **2.55 秒**、保存 0.55 秒、重载 0.34 秒；更接近实际规则负载的历史冻结语料包含 1,000,000 显式事实与 **862,490** 推导事实，构建含保存约 6.95–9.91 秒（不同 Runner）。它们是 GitHub Runner 上的功能/容量与趋势基线，非真实业务 SLO；分阶段实测和精确 oracle 见 [功能与性能基线](v4-baseline.md)。

## Frozen source preparation

`OntologyEngine::build` 和 `build_prepared` 将规范事实直接交给物化器，最终只构建一次完整 Pack；`compile_sources`、`PreparedSources::compile` 和 `materialize(PackV4, ...)` 仍保留原有入口。`PreparedSources::build(additional_sources, profile, rules)` 是直接构建路径的编译器入口。最终 Pack 仍执行词项、来源、索引和物化完成标记校验。

若需分阶段计量，可调用 `PreparedSources::build_observed(additional_sources, profile, rules, start)`。同步回调依次报告 `BuildPhase::Normalize`（追加输入、词典与编号）、`Materialize`（规则准备和不动点）、`Pack`（来源合并、建索引与校验）的开始。调用方用返回值确认最后一个阶段是否完成。若规则无效，回调到物化阶段即止。保存与重载仍是独立操作。

所有规则头和体的谓词都固定时，可只为涉及的谓词建规则索引。规则头也要保留，否则可能将已显式声明的事实算作新推导。只要有一个变量谓词，或匹配行数超过原输入的一半，就复用完整输入。其余显式事实、具名图及来源全都进入最终 Pack。编译时排序四元组与原始行号，压缩时按原始行号读取来源区间。单文档、跨文档重复和二次物化使用相同的合并逻辑。[回归](../tests/v4_api_composition.rs)核对三种情况和原有 Pack v4 编码。

Turtle/TriG 未指定 `base_iri` 时，先按文档自身的绝对 IRI 或 `@base` 解析；只有需要文件 URL 作为回退时，才把实际 Base IRI 写入 Document 和身份摘要。绝对 IRI 输入不会因 checkout 路径不同而改变 Pack；历史 Pack 继续按原字节加载。

[受控查询](query-control.md)为本地 SELECT / ASK 提供可选的扫描、计划行、连接、传递路径、排序比较、算子缓冲条目和结果行预算。实验入口 `controlled::query_with_derived` 将同一份预算和取消信号用于所有派生步骤及最终查询。

派生查询逐条消费 RDF 结果，在消费时执行 `max_intermediate_rows` 和 `max_derived_facts`，不先完整序列化结果；超限拒绝整次请求，不返回部分 Overlay。这些限制约束输出行/事实，不能代替查询内部排序、聚合或连接的执行预算。

SHACL 的隐式类目标与显式 `targetClass` 使用相同的子类实例语义。常驻 Engine 直接复用 Pack 索引，缓存单个 Shapes 配置的不可变 Schema；配置变化会替换缓存。focus、访问状态、结果缓存与 native runner 保持请求隔离。组合 SHACL 按形状和焦点复用本次请求内已完成的结果。命中不增加深度或工作量，重新进入同一活动键会使校验失败。详见[共享子形状示例](rdf-reference.md#同一子形状被访问两次)。

`ontokiln_compiler::v4::prepare_sources(&[Source])` verifies hashes and retains parsed RDF with document-local blank nodes. `PreparedSources::project(&SourceSelection, max_items)` returns a bounded, structured metadata selection without parsing again or building Pack indexes. Predicates, exact RDF object filters, membership predicates and related predicates are supplied by the caller; the core has no business vocabulary. Metadata is a per-document SPO union; named graphs remain in the retained dataset. Directional language literals retain their RDF 1.2 text direction as `direction: "ltr"` or `direction: "rtl"`; the field is omitted for other literals. Quoted RDF-star triples in selected data are explicitly rejected; this limit does not affect the existing build path.

`OntologyEngine::build_prepared(prepared, additional_sources, profile, rules)` consumes this snapshot, reads only additional sources, and uses the same Pack construction and materialization as `build`. Preparation is not a queryable Engine. Source errors, duplicate document IDs and materialization failures publish no partial Engine. Dropping the preparation releases its memory. Existing `build`, queries, SHACL and Pack v4 are unchanged. The additive capability is `rdf-source-preparation/v1`. The optional `SourceSelection.subject_types` maps selected raw predicate IRIs to allowed raw class IRIs. Subject types are resolved across all original documents before selection; an empty or absent map preserves the existing selection. This adds `rdf-source-type-selection/v1` and does not alter retained RDF or Pack compilation.

## 加载的信任边界

Lean 只在开发和 CI 使用。对 SCM 标识的可信构建，若交付的正文就是构建写出的正文，
[组合定理](../src/engine/LifecycleProof.lean)在[约定前提](core-coverage.md#最后三项的成立条件)下
证明十个字段和最小闭包在往返中保持。读取器沿用 Pack v4 接口和已有校验，无需再次推理。
SCM 版本用于追溯，事实数量相同的两个 Pack 可以有不同内容。

`build` 运行规则至不动点。`from_pack` 和 `load_pack` 读取生产者给出的
`fixpoint_reached`。Pack v4 没有保存完整的自定义规则，读取器无法只凭文件
重算任意配方的闭包。直接加载适用于来自可信生产者且交付路径可信的制品。

可复现的例子是 `Fido rdf:type Dog` 和 `Dog rdfs:subClassOf Animal`。
在 `rdfs-supported-v1` 下，查询 `ASK { <urn:Fido> a <urn:Animal> }` 应为真。
保留构建 metadata，只将两条断言重新编码为 Pack，文件结构及新正文摘要
均合法，普通加载接受它，查询结果为假。这个例子说明了完成位的局限。

跨环境分发时，从可信渠道取得**原始构建制品的 Manifest**，调用
`load_pack_with_manifest`。原始摘要会拦截上述替换。针对收到的文件重新
生成 Manifest 无法提供这一保证。Lean 的 [组合定理](../src/engine/PublicationProof.lean) 保留了摘要碰撞这一例外，不对摘要函数作单射假设。运行
`cargo test --lib completed_producer_manifest_rejects_reencoded_pack_missing_entailment`
可核对原始制品、替换制品与未完成标记三种情况。
