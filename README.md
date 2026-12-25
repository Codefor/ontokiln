# OntoKiln

OntoKiln 是面向大规模本体的**高性能、可嵌入、可验证的编译与推理引擎**。应用将一版 RDF 与规则编译成只读快照，在本地、CI 和生产环境中复用。当前内核用 Rust 实现，采用纯内存执行。

[产品目标与补丁策略](PRODUCT.md) · [架构与数据流](ARCHITECTURE.md) · [路线图](ROADMAP.md) · [开发与评审](AGENTS.md)

- **Build**：加载 Turtle、N-Triples、TriG 和 N-Quads，在内存中完成规则物化，获得常驻 `OntologyEngine`，可同时保存成 Pack v4。
- **Load**：从 Pack v4 恢复不可变本体及其 RDF 具名图、索引、断言/推导事实和来源元数据。
- **Reason**：基于内存 Pack 执行 SPARQL、SHACL Core 及本地约束查询；请求级派生数据不会写回 Pack。

```bash
cargo build --release --bin ontokiln

# 从 RDF 目录编译完整闭包（还可选 --rules ontology-rule-ir.json）
./target/release/ontokiln build --sources ./ontology --pack ./ontology.pack --profile rdfs-supported-v1

# 查询内存中加载的 Pack
./target/release/ontokiln query --pack ./ontology.pack --query ./query.rq --view closure

# 使用 Pack 内的 Shapes 校验，或通过 --shapes ./shapes.ttl 提供外部 Shapes
./target/release/ontokiln validate --pack ./ontology.pack

# 校验 Pack v4 产物
./target/release/ontokiln inspect --pack ./ontology.pack
```

[可重放分析 v1](docs/analysis-v1.md)提供规则交付、逐条解释、有限域条件推演和两版快照对比的完整命令及 Rust 调用示例。另可通过 [增量构建](docs/incremental-build.md) 从可信的上一版 Pack 生成新快照，保存前可选独立全量核对。

需要先注入临时条件再追溯生效分支时，可重复传入 `query --derived`。详见[整条链的预算和执行计划](docs/query-control.md#给整条派生链设置预算)。

应用嵌入时直接使用 Rust API：

```rust
use ontokiln::engine::OntologyEngine;
let (engine, stats) = OntologyEngine::build(&sources, "rdfs-supported-v1", &rules)?;
engine.save_pack(std::path::Path::new("/tmp/ontology.pack"))?;
let same_engine = OntologyEngine::load_pack(std::path::Path::new("/tmp/ontology.pack"))?;
```

Pack v4 是唯一接受的 Pack 格式，不提供 v3 读取或升级服务。FaaS 负责生命周期、发布和路由，OntoKiln 不承载 FaaS 服务框架。

## 验证

```bash
cargo fmt --all --check
cargo clippy --workspace --all-targets --locked -- -D warnings
cargo test --workspace --locked
cargo test --test v4_scale --locked -- --ignored --nocapture
```

最后一项对 100 万条显式 RDF 事实执行内存编译、Pack v4 保存与加载、SPARQL COUNT 验证。旧 Pack v3、SQLite Full、HTTP/Worker/Session API 不构成公开兼容范围。

## 基线与适配

- [v0.3.0 成本模型与生产证明](docs/cost-model.md)按计算复杂度、空间复杂度和资源计量列出 26 项合同。[按预算执行](docs/governed.md)支持分层采样、批量估价、FILTER 和按预算混用索引与哈希连接。若首个匹配已确定全部返回列，可以按出现次数保存重复行。结果超出预估时可在原工作区内回退一次，累计两次消耗。运行时按字节和工作量检查索引查询与规则推导。覆盖规则物化、Pack 构建和读写、索引访问、按需哈希连接、受控排序及跨阶段预算。
- [统一进程预算与估价质量验收](docs/budget-policy.md)提供 Linux 查询、校验、构建的预算入口，以及固定查询和规则的成本对照。
- [M1 语义与 M2 制品验收](docs/correctness.md)列出标准用例、开源实现对照、已修复错答和同一份制品从构建到重载的证明边界。
- [Core v4 业务承诺与形式化验收](docs/core-v4-audit.md)从七项发布功能定位已证明的部分、尚需验证的生产路径和完成条件。
- [产品 API 语义](docs/product-api.md)按调用方能观察的结果列出九组能力、Lean 证明及 Rust 对照的边界。
- [Lean 验证路线图](docs/lean-roadmap.md)让已有证明与下一步待验证的生产路径对应起来。
- [可验证推理示例](docs/verifiable-reasoning.md)演示如何从 Rust 快照按需生成证据，由 Lean 独立复核内置 RDFS 与自定义 Datalog 子集组合得出的结论。支持[同一快照批量取证与逐条复核](docs/verifiable-reasoning.md#用一份快照复核多个目标)。
- [Lean 核心验证](docs/core-verification.md)：索引查询、默认图并集、规则闭包及生产源码证明的覆盖边界。
- [Pack v4 索引验证](docs/pack-matching-verification.md)：逐行扫描规格、有界符号检查及反例复现。
- [功能/性能回归基线](docs/v4-baseline.md)：冻结 golden 语料、Release 单进程常驻推理、冷热查询、编译物化、SHACL 及指标回归。
- [PackV4 与通用 Manifest 合同](docs/pack-v4-contract.md)：唯一格式规范、JSON Schema、原始生产者描述及共享校验/加载 API。
- [FaaS 适配开发 Prompt](docs/adapters/faas-codex-prompt.md)：应用侧 Bundle 存储、各实例的加载与切换，以及进程模型。
- [本地模式开发 Prompt](docs/adapters/local-codex-prompt.md)：macOS/Linux 单实例 CLI 和 Rust 常驻开发工具。

## 许可证

OntoKiln 采用 [MIT 许可证](LICENSE)。随仓分发的第三方代码保留各自的版权和许可声明，见 [spareval](vendor/spareval/LICENSE-MIT) 和 [sparopt](vendor/sparopt/LICENSE-MIT)。
