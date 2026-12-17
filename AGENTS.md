# OntoKiln 开发与评审约束

## 产品与变更决策

- [产品目标](PRODUCT.md)定义对调用方的承诺，[架构](ARCHITECTURE.md)说明实现边界，[路线图](ROADMAP.md)列出候选工作和验收条件。计划中的能力不能当作现有 API 保证。
- 通用能力优先复用生态。遇到可复现的依赖缺陷，保留最小反例及独立预期，在缺陷所在层修复。允许维护必要的本地补丁，不等待上游合并。额外产品语义优先放在适配层。
- 变更补丁时记录上游版本、影响、回归与移除条件，核对许可与构建身份。上游发行版通过同一反例和相关回归后再移除补丁。涉及性能的主张按下文同机基线核对。

## 当前定位

OntoKiln 是可嵌入的 **Rust 全内存 RDF 编译与推理内核**。当前且唯一支持的持久化格式是 **Pack v4**。无独立 Full/SQLite 引擎，无 Pack v3 兼容，无 HTTP、API-v1、Worker、Session、服务部署与远程存储管理。不要恢复已删除的历史接口或分支。

应用通过 `OntologyEngine::build(&[Source], profile, &[Rule])` 编译并物化规则，直接得到可查询 Engine；通过 `save_pack` 持久化；通过 `load_pack` 恢复；`query`、`query_bound`、`query_with_derived`、`validate`、`validate_shape_sources` 使用同一只读闭包。构建成功意味着不动点已完成，推导失败不能发布部分闭包。

## 调用方与兼容性

内核负责 RDF 语义、规则物化、查询与校验结果，以及 [Pack v4 与 Manifest 公共合同](docs/pack-v4-contract.md)。调用方提供源数据、规则和 Shapes，并管理制品存储、分发与引擎实例。Manifest 中的 `compiler` 记录生成 Pack 的编译器，加载回执标识实际使用的读取器。验证兼容性时，用冻结的 Pack 核对加载后的 metadata，并执行调用方依赖的查询或校验。

报告通用语义缺陷时，提供可公开复现的最小 RDF 输入、规则、查询或 Shape，列出预期与实际结果。

## 公开贡献范围

代码、文档、样例、测试数据、分支和标签名以及提交与 PR 文字只使用公开规范、公开接口和可公开复现的输入。涉及专有系统时，以通用的存储、构建或部署接口描述调用条件。不得写入贡献者所属单位、客户或下游使用单位的名称和缩写，也不得出现能识别这些单位的产品名、网域、仓库路径、环境配置或联系方式。即使单位或产品名称已公开，也使用通用技术术语。

提交和创建标签前核对作者、提交者与标签创建者的身份，使用贡献者的公开 Git 身份或 GitHub noreply 地址。推送前同时检查待发布的差异、提交说明和身份字段。

## 源码职责

| 模块 | 唯一职责 |
|---|---|
| `crates/compiler/src/v4.rs` | 冻结摘要核验，RDF 解析，规范词典、事实和来源 |
| `crates/compiler/src/v4_materialize.rs` | RDFS / Datalog / OWL 属性链等支持的正向规则闭包 |
| `crates/pack/src/v4.rs` | 四元组、SPO/POS/OSP、位图/来源、原子 Pack 保存与完整性校验 |
| `crates/reasoner/src/v4.rs` | 索引查询、SPARQL Dataset 适配及请求级派生 Overlay |
| `src/engine.rs` | 统一内存对象、Pack 生命周期、查询与 SHACL 缓存 |
| `src/rdf_graph.rs` / `src/shacl.rs` | 共享只读数据图、SHACL Core/Property Path/SPARQL |
| `src/main.rs` | `build` / `query` / `validate` / `inspect` 四个本地薄 CLI |

- 不按业务类/属性名/IRI 命名空间进行优化或分支；只实现可解释、通用的 RDF/规则/SHACL 语义。
- RDF 具名图与文档来源分离；默认 SPARQL 图按所选视图做 SPO 去重并集；推导事实不改写显式来源；请求级 derived Overlay 不写回 Pack。
- 确保数据摘要、Pack SHA-256、长度/索引完整性及异常输入检查；不得用输入声明的容量分配未验证的巨大数组。
- 同一 Engine 可以被多线程共享；SHACL 缓存必须只存不可变数据，运行时 focus、规则临时状态和派生事实均请求级隔离。
- 仅在确有业务需求时新增 Rust API；禁止引入数据库或服务端口。部署与分片见 [FaaS 适配任务](docs/adapters/faas-codex-prompt.md)。

## 核心规范与形式化验证

- 参阅 [Lean 验证路线图](docs/lean-roadmap.md)选择需要补强的组合证明。评审说明本次排除的错误、消除的前提和仍需信任的部分。
- 优先定义可观察的行为和不变量，再决定实现。修改规则闭包、查询视图、图语义、索引正确性或 Pack 合同时，先用独立规格和正反例说清「什么结果才对」。已有 Lean 覆盖的语义要先更新其 Lean 规格，再改 Rust 和证明。不从现有实现照抄规格。
- 纯性能优化或重构保持原有语义规格不变。重跑受影响的证明、Rust 回归和性能基准，不能为迁就新实现而放宽规格。CLI、日志、接入层和探索性原型不要求先写 Lean，用适当测试验证即可。
- [Lean 核心验证](docs/core-verification.md) 的模型、生产源码证明和对照测试是不同证据。PR 要交代证明对象、输入前提、未验证的实现或依赖。模型通过不等于生产 Rust 通过。已经绑定 Rust 源码的证明随对应源文件变更重跑。不要用 `sorry`、`admit` 或新增未说明的公理当作证明完成。
- 手写 Lean 规格和证明放在所属 Rust 模块旁。小模块用同名 `.lean`，一组 Anneal 文件用同名子目录，根目录集中维护 Lake 入口。捕获的 MIR 和生成的 Lean 不作为第二份实现提交。
- `OntoKiln production Lean proofs` 在核心源码变更时重新提取 Rust，检查索引验收、匹配、默认图并集、Pack 词典拼写、断言位图、来源表、规则槽分配与验收、Rule IR Atom 列位与编码、Manifest 同字节绑定、冻结 RDF 读入与基址回退、空白节点跨文档命名、整批规则准入与错误传播、RDF 常量规范化、规则 ID 与过滤名称、规则体编码和程序组装、规则建桶、桶内行号追加、查桶、候选迭代、原子绑定与回滚、终端过滤、推导头、递归联接、单条规则的 pivot 循环、外层物化轮次与最小闭包、词项编号与重映射、文档来源、重复语句合并、Pack 正文长度与字段往返、文件头、摘要范围与保存顺序、Dataset 路由、查询类型与词元准入、VALUES 表校验和替换、公开结果行投影、词项回读、请求行去重、具名图供行、Engine 发布条件、缓存和请求状态隔离、SHACL 预算、目标与视图选择、路径递归、组合约束与校验器判定及结果汇总。新增核心源码证明要在模块旁标注关联入口、前提和依赖边界，并加入 CI。逐项以核心验证表和 [固定覆盖口径](docs/core-coverage.md) 为准，不得把未证明的字节操作原语、规则编译接线或上层求值算作已验证。
- 所有 PR 和 `main` 推送由 `Lean core models` 检查核心模型。`Anneal Pack source proofs` 单独验证生产索引选择与上界图坐标比较。这些检查都不替代原有 Rust 与 RDF/SPARQL/SHACL 基线。

### 核心合同维护

- 新功能先说明对调用方可见的行为、成立前提、一个正例和一个反例。已有合同内的行为先更新模块旁的 Lean 规格，再实现 Rust 和源码证明。新增独立行为分配新编号，同步扩充 [覆盖表](docs/core-coverage.md) 和 [证明清单](scripts/core-contracts.txt)，保留已有编号和保证。纯重构沿用原合同。
- 每项登记生产源码、证明模块和必需定理。新增源码提取入口、Rust 单边错误对照和原生回归。CI 核对新文件、定理、合同状态与编译产物。已有文件新增行为仍需评审者判断是否应新增合同。不可仅改文档、缩小分母或把核心逻辑移到未验证的回调来提高比例。
- 评审时分开检查规格、调用位置和编译后的定理类型。给新增语义写独立预期，覆盖允许与拒绝的情况。除 Rust 错误实现外，给关键规格加入能编译但违反预期的对照。逐项标明仍需信任的解析器、回调和调用链。
- 在[独立断言清单](scripts/core-cases.tsv)为每项合同登记相邻 Lean 断言与可编译的错误规格。纯模型用例同步加入 Lake。维护既有 Rust 反例的名称、归属和具体改动。按产出的文件内容去重。改动公开入口或下层调用时，审阅[调用位置](scripts/ast-edges/src/api.rs)、[组合证明](src/engine/ApiProof.lean)、[校验组合](src/engine/ValidateProof.lean)及[跨接口回归](tests/v4_api_composition.rs)。明确检查覆盖哪些语句、跳过哪些适配操作。用 `python3 scripts/check-api-regressions.py` 确认各入口反例同时触发指定的原生测试。
- 在 [Engine 接口清单](scripts/engine-api.txt)登记每个 `OntologyEngine` 固有公开方法的合同和检查组。生产任务通过 rustdoc 核对默认构建，并逐个移除提取器中的方法验证对应证明确实失败。涉及视图的改动同时验证应出现和不应出现的结果。新增复杂前提时给出能满足前提的具体输入或构造定理，并说明外部依赖。对验收逻辑同时检查合法输入会被接受、非法输入会被拒绝。审阅 CI 的 `core-premises.tsv`，不能把未发现直接矛盾视作前提已证明可满足。
- 生产证明的完整名称和命题类型由 [类型清单](scripts/core-types.lock)记录。新增定理后用 `python3 scripts/check-core-coverage.py --print-types` 查看候选结果，核对命题及前提后只登记新增项。保持已有义务，增强保证时追加新定理。不得自动刷新基准使检查通过。
- 定理签名相同也可能改变承诺。用 `python3 scripts/check-core-coverage.py --print-specs` 查看命题引用的本地声明，对照[规格依赖清单](scripts/core-specs.lock)审阅新增定义、间接依赖与前提字段。保留原规格和证明。若有意改变已有合同，单独说明兼容影响并评审基准迁移。同步核对覆盖表各项数量，不把依赖声明或反例计入合同数。
- E1 面向可信生产者和 SCM 可追溯的原制品。保留外部替换 Pack 的反例。Lean 与源码提取工具只用于开发和 CI，普通加载不引入 Lean、签名服务或重复推理。
- 运行 `python3 scripts/check-core-coverage.py` 和 `python3 scripts/test-core-coverage.py`。正向提取后运行 `scripts/check-lean-lifecycle.sh`、`scripts/check-lean-traversal.sh` 和 `python3 scripts/check-core-coverage.py --compiled`。审阅每项依赖，分段证明覆盖率不代表整个程序已获端到端证明。
- 涉及[独立 RDF 参考语义](docs/rdf-reference.md)的改动，先注明依据属于外部规范还是内核约定。参考定义和生成预期的程序只依赖标准库及其他独立定义。生产证明和算法模型通过单独的文件与之比较。保留手写正反例，核对冻结答案差异，禁止从被测 Rust 生成预期。

## 功能与性能门禁

```bash
lake build
cargo fmt --all --check
cargo clippy --workspace --all-targets --locked -- -D warnings
cargo test --workspace --locked
cargo build --release --locked --bin ontokiln
cargo build --release --locked --example v4_resident_bench
python3 -B benchmarks/v4_resident_baseline.py \
  --binary target/release/examples/v4_resident_bench \
  --facts 100000 --samples 3 --warmups 1 --output target/v4-baselines/100k.json
```

CI 的冻结语料 100K/1M：固定 100000/1000000 显式事实，RDFS + 3 条自定义规则，独立期望 86240/862490 推导事实。必须精确核对 SPARQL 解的类型、词法形式、重复行与顺序及 SHACL targets/违规，再发布性能结论。

性能必须区分 compile、materialize、Reasoner init、save、load、first-query 和 resident-hot query/SHACL，单独记录完整 target 与指定 Shape/focus 两种 SHACL。公共 GitHub Runner 性能只是观测，不能与历史不同机器/不同配置数字直接计算“倍速”；固定宿主上三次以上同机 A/B 才允许强性能判断。

[基线合同](docs/v4-baseline.md) · [本地适配](docs/adapters/local-codex-prompt.md) · [核心 API](docs/core-v4.md)。

## 历史证据

`benchmarks/kernel-baseline/` 及旧 Full/SQLite/Pack v3 历史报告作为**只读审计证据**保留，旧脚本不支持当前 Pack v4 CLI，不得当作现行测试入口。当前可执行基线为 `v4_baseline_regression.py` 与 `v4_resident_baseline.py`。评审应同时检查所有新用例的独立 expected oracle，而不能只依赖 CI 绿色状态。
