# M1 与 M2 如何验收

用户希望得到两项保证。换掉一个依赖时，能查出是否少算、多算或算错。把构建结果交给另一个进程后，能确认收到的是同一份制品，得到相同的答案。

## M1 · 用独立答案检查真实入口

[标准对照入口](../tests/standards/check.py)按提交和 SHA-256 固定 [W3C RDF 与 SPARQL](https://github.com/w3c/rdf-tests/tree/ab6f47a1c81b1259d579233ec8be4afd35842e33) 和 [SHACL](https://github.com/w3c/data-shapes/tree/33b7720f7d44fcd5a904b41e353983fbbdfee94e/data-shapes-test-suite) 的原始测试档案。合计 **1,007 个选定用例**。每组都检查清单和数量。标准答案与另一个实现有分歧时，OntoKiln 仍须通过标准答案。引擎运行时无需 Python、这些对照库或 Lean。

| 检查 | 用例 | 预期和实际核对项 | 适用范围 |
|---|---:|---|---|
| [RDF 1.1](../tests/standards/rdf.py) | 827 | 267 个语法正例、272 个反例、288 个求值用例。错误必须来自解析器且不产生 Pack。独立读取显式四元组，以 RDFLib 在整个数据集上核对空白节点同构、图名及字面量 | N-Triples、N-Quads、Turtle、TriG 四份清单。未覆盖后续草案的全部语法 |
| [RDFS](../tests/standards/rules.py) | 7 | 3 个蕴含、4 个不蕴含，与 owlrl 分别核对类或属性成环、多个定义域和值域、错误逆推 | 只核对指定的无变量结论。owlrl 有额外公理，不能直接比较两个引擎的全部闭包 |
| [SPARQL](../tests/standards/sparql.py) | 105 | 97 条 SELECT 和 8 条 ASK。逐项读取 W3C XML 结果，比较列、绑定、未绑定、重复行及显式排序。聚合的 decimal、double 允许同类型等值词法 | 10 份清单中已批准、单一默认 Turtle 图的查询。排除需要额外具名图的 6 项。默认图并集另由原生合同检查 |
| [SHACL Core](../tests/standards/shacl.py) | 68 | pySHACL 和 CLI 分别核对 3 个通过案例及 65 个违规案例的 116 条结果，含焦点、路径、值、形状、约束组件、重数。另核对 CLI 的目标覆盖 | node、property、targets 中报告无需映射空白节点的 67 项，另含 deactivated。排除名单在脚本中。保留数据图，外部 Shapes 移除预期报告和旧版 nodeShape 标注。未比较消息、详情、任意严重度 |

RDFLib 7.1.4 的 SPARQL 结果有三处已知差异。它在 `agg-err-01` 上额外绑定平均值，在 `projexp03` 上返回不同数值类型，在 `pp37` 上重复起点。测试固定这三项的具体差异。升级依赖若消除或改变差异，须复核并更新对照。对 OntoKiln 的期望没有例外。

### 标准之外的产品约定

| 风险 | 怎么证伪 |
|---|---|
| 把可查询的默认图并集当作三元组规则的输入 | [6 条内置规则](../tests/standards/rules.py)用手写的 7 条新增事实做精确差集核对，同时验证每条都被 owlrl 蕴含。具名图干扰项不得触发推导，显式事实即使可推导也不得再次计数 |
| 递归联接串图、漏掉环或产生重复行 | 用 clingo 5.8.0 独立编写正逻辑程序，核对三个节点上包括自环的 512 种边集合。空集无物理行，其余图共用节点但图名不同。比较三视图的全部四元组，显式 2,304 条、推导 4,224 条。只涵盖这组规则 |
| 本地依赖改了，构建身份没变 | [构建身份](../tests/check_build_identity.py)按 Cargo 解析出的本地包逐个修改源码与清单，再检查恢复、文档改动及两个 vendor 补丁 |
| 撤掉补丁后漏解、大整数未绑定、重复行消失 | [同版上游对照](../tests/check_query_patches.py)固定清单和依赖图，恢复 spareval 0.2.9、sparopt 0.3.9。须检出 4 项答案差异和 1 项独立访问量超限，编译失败不能算命中 |
| 前面已有违规，后面执行失败，调用方误收部分结果 | [SHACL 实测](../tests/v4_shacl.rs)覆盖兄弟形状顺序、限定计数与缓存。CLI 对照还要求末尾失败退出且标准输出为空。[逐批求值证明](../src/shacl/ComposedProof.lean)在给定回调、值、顺序和预算前提下连接计数与报告 |

### 这批用例实际发现了什么

[SHACL 规范](https://www.w3.org/TR/shacl/)与 [Rudof 适配](../src/shacl.rs)之间有几处会改变用户答案的差异。保留 Rudof 0.2.12 和 shacl_ir 0.2.9 的解析、编译和通用约束执行。以下适配可逐项撤除，前提是上游版本直接通过对应的原生正反例、W3C 结果和重载复测。

- 属性比较曾在整数与字符串间触发 panic。`lessThan-002` 有两个左值和两个不可比较的右值，应得到四条违规。[属性对实现](../src/shacl/pairs.rs)用带绑定的固定 SPARQL 表达式判断大小。类型不可比产生违规，执行错误和预算耗尽终止整次校验。相等比较取两个 RDF 词项集合的对称差，不相交比较取交集。
- 仅保留显示文本会合并多个值，反向转换还可能把 decimal 报成 double。原生结果现在保留调用时的焦点、Shape、约束组件和原词项。比较结果区分右值。子形状被不同父焦点命中时，仅在取出缓存后补上来源。相同的完整报告仍去重。
- `languageIn` 按语言范围匹配。正则复用 Rudof 编译结果，字符串长度按字符计算。闭合形状使用编译出的允许属性集合，逐个检查值节点的出边。见[原生用例](../tests/v4_shacl.rs)和[预算与失败测试](../tests/v4_shacl_pairs.rs)。

[属性比较模型](../src/shacl/PairReport.lean)证明给定比较结果时，有序比较的每一对失败项在去重后仍可找回，丢弃右值会合并两条结果。另证明相等检查返回对称差。语法树检查约束传参和错误传播。第三方比较器、原始词项映射、正则执行、缓存索引及 JSON 装配仍由回归覆盖。登记合同数保持不变。

## M2 · 一份制品沿两条路径交付

[同一条 Rust 集成用例](../tests/v4_api_composition.rs)和 [Lean 独立模型](../src/engine/ManifestDelivery.lean)使用默认图中的 a、b 和具名图中的 c。三个主体都有整数 9223372036854775808。规则只把物理默认图中的 input 复制到 derived。查询要求外部变量 enabled 已绑定，只投影推导值加一。SHACL 则在并集上要求每个输入主体都有相应的复制值。

| 观察项 | 直接构建 | 保存后用原 Manifest 重载 |
|---|---|---|
| 显式事实 | 3 条，核对图名和来源文档 | 同左 |
| 推导事实 | 2 条，主体恰为 a、b | 同左 |
| 闭包 | 5 条，核对每个四元组及断言状态 | 同左 |
| 有初始绑定时的查询 | 显式视图 0 行。推导及闭包视图各返回两行相同的 xsd:integer 9223372036854775809 | 同左 |
| 无初始绑定时的查询 | 三视图均 0 行 | 同左 |
| 全量与单焦点校验 | 全量只报告 c，单查 a、b 通过，单查 c 违规 | 同左 |

**为什么不能只比总数。** 将推导主体 b 换成 c，重新编码一份结构合法的等长 Pack。元数据、总数和查询的两行投影全部相同，校验却变成 b 违规。原清单拒绝替换件。若连清单也换成替换件自报的清单，加载可以成功。调用方必须从可信生产者取得原清单。另见[损坏、缺失和元数据不匹配测试](../tests/v4_artifact_contract.rs)。

**证明的边界。** `layout_valid`、`layout_bytes`、`layout_size` 从构造推出正文分段合法、编码一致及长度。`load_iff` 连接清单绑定与发布。`IntegerCase.delivery` 和 `replacement` 核对这条具体规则的闭包、来源、六组答案、校验布尔值及等长替换。模型从已解析 RDF 出发，采用给定词典、简化元数据、32 字节摘要，拒绝替换件要求两份文件摘要不同。生产读取器的索引内容、真实序列化、完整 JSON、SHA-256、文件系统及查询优化器由分段合同和实测补充。普通加载不重新执行自定义规则，不依赖 Lean。

## 复现

在仓库根目录运行。标准对照的锁文件面向 Linux x86_64、CPython 3.12。第一次需要下载原始测试档案，之后可复用已校验缓存。损坏缓存或缺少依赖会失败。

```bash
cargo build --locked --bin ontokiln
python3.12 -m venv target/standards-env
target/standards-env/bin/python -m pip install --require-hashes --only-binary=:all: -r tests/standards/requirements-linux.txt
target/standards-env/bin/python -B tests/standards/check.py --binary target/debug/ontokiln
cargo test --locked --test v4_shacl --test v4_shacl_pairs --test v4_api_composition --test v4_artifact_contract
lake build
```

[构建身份与上游对照命令](../ROADMAP.md#验收-p0-和首条交付路径) · [CI](../.github/workflows/contracts.yml) · [生产源码验证](../.github/workflows/pack-source-lean.yml)
