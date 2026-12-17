# OntoKiln 架构

当前实现采用单机内存执行。应用持有 Rust 的 `OntologyEngine`，可以从 RDF 构建，也可以从不可变的 Pack v4 加载。两条路径提供相同的查询与校验接口。产品承诺见 [PRODUCT.md](PRODUCT.md)，具体支持范围见 [内核合同](docs/core-v4.md)。

## 从输入到请求

| 阶段 | 主要实现 | 阶段边界 |
|---|---|---|
| 冻结与编译 | [compiler](crates/compiler/src/v4.rs) | 核对输入摘要，处理词项、空白节点和文档来源。文档身份与图名分开 |
| 规则物化 | [materialize](crates/compiler/src/v4_materialize.rs) | 根据 profile 及自定义规则计算闭包。构建成功前必须达到不动点，失败不可把部分结果标为完成 |
| 索引与制品 | [Pack v4](crates/pack/src/v4.rs) · [Manifest](src/artifact.rs) | 保存词典、四元组、SPO/POS/OSP 索引、断言位图、来源和元数据。词项 ID 仅在当前 Pack 内有意义 |
| 引擎生命周期 | [OntologyEngine](src/engine.rs) | 构建直接得到可用实例，保存是可选操作。加载校验制品并恢复实例。发布、预热和切换由宿主组织 |
| 查询与派生 | [reasoner](crates/reasoner/src/v4.rs) · [查询入口](src/query.rs) | 将选定视图提供给 SPARQL 求值器。请求可以按序叠加临时事实，不改写 Pack |
| 校验 | [数据图](src/rdf_graph.rs) · [SHACL](src/shacl.rs) | 读取完整闭包的去重数据图，使用内置或外部 Shapes。每次校验独立处理焦点、递归状态和报告 |

`build` 和 `build_prepared` 复用同一发布条件。`save_pack` 之后原实例仍可服务。`load_pack_with_manifest` 还核对清单与加载的字节。生产者身份、清单信任来源及读者兼容条件见 [制品合同](docs/pack-v4-contract.md)。普通加载不需要 Lean，也不会重算闭包来判定任意外来文件的逻辑正确性。

## 同一份数据，三个不同的图范围

| 操作 | 输入范围 | 不可破坏的行为 |
|---|---|---|
| 正向物化 | 三元组原子读物理默认图，四元组原子可显式指定图 | 内置 RDFS 规则不会借用 SPARQL 的默认查询图跨图联接 |
| SPARQL | 在显式、推导或闭包视图上求值。默认查询图按 SPO 去重，具名图保留图名 | 多图含同一条边只在默认图合并。合法的重复查询解仍需保留 |
| SHACL | 所有已存四元组的显式与推导并集，按 SPO 去重 | 数据图不随前一请求的视图、临时事实或焦点改变 |

例如，默认图有“B 是 C 的子类”，具名图有“a 属于 B”。默认查询可以同时看到这两个前提。仅启用 `rdfs-supported-v1` 且无其他前提时，内置类型继承规则不会跨图推出“a 属于 C”。把两个前提都放入物理默认图后，这一事实进入推导和闭包视图，显式视图仍然看不到它。

## 依赖与状态边界

- **通用组件。** RDF 读写和词项使用 oxrdfio、oxrdf 等组件。查询复用 Oxigraph 生态的 spargebra、sparopt、spareval。SHACL 原生校验复用 Rudof。实际依赖版本和本地补丁以 [Cargo.toml](Cargo.toml) 与 [Cargo.lock](Cargo.lock) 为准。
- **内核负责的适配。** 图范围、来源、规则配置、请求绑定、结果与错误传播由调用方可观察。即使更换组件也要保留这些行为。定制查询组件见 [sparopt](vendor/sparopt) 和 [spareval](vendor/spareval)。
- **可共享状态。** 已完成的 Pack 只读。可缓存从它得到的不可变数据图、原生图和按配置区分的编译结果。隔离请求的临时派生、访问栈、预算及焦点。评估缓存收益时分别测首次构造、热请求和新旧实例共存的峰值。
- **宿主边界。** CLI 只包装本地操作。分发、重试与实例切换见 [FaaS 适配](docs/adapters/faas-codex-prompt.md) 和 [本地适配](docs/adapters/local-codex-prompt.md)。

## 变更怎样验证

语义变更先列出合法输入、反例和失败行为。沿[合同登记表](docs/core-coverage.md)定位受影响的模块，区分参考规格、生产源码证明和原生回归。更换索引、校验图或依赖时，使用相同输入跨构建和重载比较完整答案。性能比较遵守[基线口径](docs/v4-baseline.md)。
