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
| 有限正向规则 | [RdfRules.lean](../crates/compiler/src/v4_materialize/RdfRules.lean) 将应推导事实定义为所有满足输入和规则的模型的交集。`evaluate_exact` 证明参考算法会终止且无遗漏、无额外事实、无重复 | [RdfLeast.lean](../crates/compiler/src/v4_materialize/RdfLeast.lean) 证明非空规则体下旧半朴素 Lean 模型与参考答案成员相同。变量已代入。Rust 中变量替换、过滤和错误传播到该定义的完整证明尚缺 |
| [SPARQL 1.1 §§15.2–15.3](https://www.w3.org/TR/sparql11-query/) 和 [SHACL §4.2.1](https://www.w3.org/TR/shacl/#MinCountConstraintComponent) | [RdfAnswers.lean](../src/engine/RdfAnswers.lean) 证明单谓词投影中一个主语出现的次数等于其值节点数，用同一集合判断直接路径的最小基数 | 对照普通 SELECT、DISTINCT 和单一焦点的 minCount。未涵盖任意查询代数、复合路径及报告字段 |
| 可信制品往返 | `preservation` 证明断言与推导集合成员不变时，默认图、投影重数和基数判断不变 | E1、P8 另行检查交付条件与编解码。此处通过真实保存和重载核对结果，仍缺从 Pack 字节到 RDF 词项的组合证明 |

### P3 的生产证明具体保证了什么

`rdf_union_after_acceptance` 适用于三个视图的无绑定扫描。给定通过索引验收的 Pack，假设实际使用的不同 SPO 编号组合解码后仍可区分，且同一解码四元组具有一致的断言状态。则提取自 Rust 的 `union_triples` 和迭代器输出经该词典解释后，每条参考图中的三元组出现且只出现一次，图外三元组不会出现。`rdf_union_witness` 展示这两个条件与索引验收可同时成立。带绑定扫描仍由原有 ID 层定理检查。

词典解释是证明参数。这里没有从 Rust 解析器或序列化器推出其正确性。索引验收本身也不检查所有 RDF 语义。例如同一四元组同时被标为显式和仅推导就会违反上述前提。不同图的同一 SPO 分别被断言和推导则合法，在两种视图都应该看得见。

## 如何独立复核

[参考输入和答案](../tests/RdfVectors.lean)只导入参考模块。编译时 [CoreProofs.lean](../CoreProofs.lean) 检查实际依赖方向、关键定理的公理和[冻结结果](../tests/fixtures/rdf-reference.tsv)。[Rust 对照](../tests/v4_rdf_reference.rs)只读取该文件，在没有 Lean 的环境也能运行。

- `roles` 穷举 5 种图位置（含默认图）和 4 种主语、谓词、宾语类别，共 320 种。检查 `PackV4::from_statements` 对已解析词项的接受和拒绝。
- `pair` 记录是否跨文档、两种 Turtle 拼写和预期是否合并。包括语言、方向、整数词法、IRI、空白节点和嵌套三元组。
- `graph` 以 6 条候选事实的全部 64 个子集为种子。位从低到高依次为 Dpa、Dpb、Gpa、Gpb、Dqa、Gqa。D 是物理默认图，G 是具名图，后两字母表示谓词和宾语。文档 A 内重复，宾语 a 同时来自文档 B。五条规则包含跨图联接、循环和多轮推导。每行依次记录编号、来源、三个视图各自的四元组、默认图、投影行数、去重行数，最后一列是闭包上的 minCount 结论。空集合写作 `-`。结果排序仅用于忽略未承诺的顺序，保留重复次数。

修改规格前先核对上表的依据和[手写正反例](../crates/pack/src/v4/RdfCases.lean)。独立评审预期变动后再更新冻结结果，禁止用 Rust 输出刷新预期。

```sh
lake build tests.RdfVectors
mkdir -p target
lake env lean --run tests/RdfVectors.lean > target/rdf-candidate.tsv
diff -u tests/fixtures/rdf-reference.tsv target/rdf-candidate.tsv
lake build
cargo test --locked --test v4_rdf_reference
```

生产任务还会分别改坏规格和 Rust，例如把“与显式事实相同”错写成仅比较 SPO，或去重时漏掉宾语。前者必须被独立断言拒绝，后者必须同时被源码证明和指定的原生对照拒绝。现有合同数保持不变。所有参考计算都发生在开发和 CI 阶段。
