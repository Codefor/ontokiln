# PackV4 与通用 Manifest 合同

本规范由 Pack 的读写实现 `crates/pack/src/v4.rs` 拥有。内核实现版本、
API 合同、Pack 格式和应用的发布协议分别演进。本规范只覆盖现有 Pack v4，
不恢复 Pack v3、SQLite 或应用运行协议。

## 二进制格式

所有整数使用小端编码，无额外对齐填充。文件头固定为 52 字节：

| 字段 | 字节数 | 含义 |
|---|---:|---|
| magic | 8 | ASCII `ONTOKILN` |
| format version | 4 | `u32`，固定为 4 |
| body bytes | 8 | `u64`，等于剩余文件长度 |
| body SHA-256 | 32 | 剩余正文的原始 SHA-256 bytes |

正文依次为：

1. 五个 `u64`：词项数 T、四元组数 Q、来源关联数 S、词项 UTF-8 字节数 L、metadata JSON 字节数 M。
2. T+1 个 `u64` 词项偏移；随后为 L 字节的 UTF-8 词项。
3. Q 个 `[u32; 4]` 四元组，列为 graph、subject、predicate、object。
4. `ceil(Q/8)` 字节断言位图，第 i 行使用第 i 位；未断言的行属于推导视图。
5. 三组 Q 个 `u32` 行号索引，分别按 `(s,p,o,g)`、`(p,o,s,g)`、`(o,s,p,g)` 排序。
6. Q+1 个 `u64` 来源偏移，以及 S 个 `u32` 文档 ID。
7. M 字节的 metadata JSON；文件不允许尾随数据。

词项按字符串排序且唯一，写入 RDF 解析器与查询词典共用的规范序列化拼写。
解析后重新序列化若不逐字节等于存储词项，构建和加载都会拒绝。例如正文词项
`"\u0061"` 应序列化为 `"a"`。这不改变带类型字面量的词法值，诸如整数
`"01"` 和 `"1"` 仍是不同词项。官方编译器已经输出这种规范拼写。
四元组按 `(g,s,p,o)`
排序且唯一；`u32::MAX` 表示物理默认图，其余图 ID 指向同一词典。
词项/行 ID 只在一个 Pack 内有效。来源 ID 指向 metadata 的 documents 数组；
推导行不能伪造断言来源。RDF 具名图与来源文档保持独立。

读入前核对头部、摘要、长度及所有节的容量边界，再校验 RDF 词项、列类型、索引
和来源映射。输入声明的容量不能直接用于未验证的大数组分配。保存原子发布新文件，
不覆盖已有路径。默认图并集、断言/推导视图和完整物化语义见 [核心 API](core-v4.md)。

## metadata

metadata 的六个字段为 `semantics`、`profile_id`、`fixpoint_reached`、
`source_tree_digest`、`semantic_fingerprint`、`documents`。文档包含
`document_id`、`sha256`、`format` 和可选 `base_iri`。
Dataset 语义为 `rdf-dataset-union/v1`；供 Engine 使用的产物必须完成物化。
两个摘要是编译器产生的来源/语义身份，reader 读取原值，不能按自身版本重新生成。

## Manifest 公共投影

共享合同为 `pack-artifact-manifest/v1`，机器可读定义为
[JSON Schema](../contracts/pack-artifact-manifest-v1.schema.json)。它复用现有字段：

```text
pack_version: 4
compiler: 原始编译器身份（Core 合同、实现版本、源码 SHA、内核摘要、Pack 版本）
metadata: Pack 中的完整 metadata
pack: {sha256: 整个文件的 SHA-256, bytes: 整个文件长度}
```

共同字段无需新增应用 Manifest 版本字段。外层 Manifest、compiler 的诊断字段、
pack 的存储字段由拥有者管理；公共投影不解释它们。metadata 的字段集在此合同中固定。
源文档 ID 必须唯一，完整产物的摘要为小写十六进制。Rust 校验还检查整数解码、
文档唯一性和真实 Pack；JSON Schema 不能单独证明文件或生产者可信。

### 三个标识如何使用

- `compiler.source_revision` 标明生产者报告的源码版本。未提交的本地修改可能沿用同一个版本号。
- `compiler.kernel_sha256` 标识[构建脚本](../build.rs)收集的相对路径与内容、启用的 Cargo 特性。输入包括根清单、锁文件、构建脚本、工具链配置、Manifest 模式和 `src`、`crates`、`vendor` 下的 Rust 源码与 Cargo 清单。单改说明文档不会改变这个值。新增本地依赖或编译时嵌入的其他文件需检查收集范围。该值不认证生产者身份，也不等同于可执行文件摘要。
- `pack.sha256` 核对交付的整个 Pack 文件。兼容读取器可使用不同的内核版本，保留原始生产者标识，仍须核验实际文件及元数据。

## Rust API

```rust
let schema = ontokiln::artifact::schema();
let descriptor = ontokiln::artifact::describe_pack(&path, &original_compiler_receipt)?;
let value = serde_json::to_value(descriptor)?;
ontokiln::artifact::validate_manifest(&value)?; // 公共字段校验，不读文件
let engine = OntologyEngine::load_pack_with_manifest(&path, &value)?;
```

`describe_pack` 必须显式传入原始 compiler；不能将当前 reader 的 identity 当成
文件生产者。大文件使用[分块读写](cost-model.md)，在一个文件句柄上先验摘要，再解码并对实际解码的内容复核摘要。带 Manifest 的加载还比对文件长度、完整文件摘要及原始
metadata，然后才提供 Engine。兼容的 reader 与 compiler 不要求实现 SHA 相同。
metadata 比较保留原始 JSON 字段和值，包括显式 `base_iri: null`；不从重新序列化的
类型对象生成描述，也不静默省略原始 metadata 或 document 中的未知字段。
调用方仍须核验可信 Manifest、生产者回执和所选 reader 制品的来源。

错误保留 `PACK_MANIFEST_INVALID`（公共字段无效）或 `PACK_MANIFEST_MISMATCH`
（文件/metadata 不符）的前缀。失败不返回部分 Engine。原有 build、load、save、
query、SHACL 和四个 CLI 命令不要求新增参数；新能力标记为 `pack-artifact-manifest/v1`。

## 向后兼容约束

- 同合同保留现有字节布局、字段类型、默认输出、RDF/来源/失败语义。实现优化不升级格式。
- 新公开字段按既有扩展规则处理；未约定可扩展的 metadata 不得静默增加字段。
- 新语义或布局使用新合同，并保留本合同的读写/API 实现；新 writer 为旧消费者继续输出旧合同。
- 新 reader 支持旧产物；旧 reader 支持新增语义不是向后兼容的承诺。
- compiler 身份属于产物，reader 身份属于当前执行。Manifest 的外层发布、统计、存储和应用策略由调用方拥有。

[冻结合成样例](../tests/fixtures/pack-v4-contract/README.md)由变更前的原生 writer
生成。回归核对其读取、重保存、同输入重建的字节及独立 RDF/来源结果；测试不重新生成旧字节。

## 跨版本回放

```bash
python3 -B tests/pack_matrix.py \
  --binary v0.1.0=/path/to/v0.1.0/ontokiln \
  --binary v0.1.1=/path/to/v0.1.1/ontokiln \
  --binary candidate=target/debug/ontokiln
```

为每个版本单独检出源码，使用独立的 Cargo target 目录执行 `cargo build --locked --bin ontokiln`。标签与提交号独立记录，不依赖二进制打印的版本。每个 Writer 构建一次，所有 Reader 重放同一文件。脚本输出每对的摘要和验收结论，有失败时退出非零。

| Writer ＼ Reader | v0.1.0 | v0.1.1 | 698fd86a | 本次候选 |
|---|---|---|---|---|
| v0.1.0 · f1efae32 | 通过 | 通过 | 通过 | 通过 |
| v0.1.1 · 052f0e35 | 通过 | 通过 | 通过 | 通过 |
| 698fd86a | 通过 | 通过 | 通过 | 通过 |
| 本次候选（基于 add04cf） | 通过 | 通过 | 通过 | 通过 |

本表记录 `tests/pack_matrix.py` 单个 TriG 样本的 CLI 实测。8 条显式四元组和 1 条 RDFS 推导，核对三视图、具名图、路径、OPTIONAL、语言标签、排序、未绑定列、重复行和 SHACL 目标、违规数及焦点。四个 Pack 的 SHA-256 均为 `c1d60ad75255f8077c4bb958b94f9bad8acb1d9e9e33315dc00832cac9d124a6`。不外推到所有查询、SHACL 报告字段、旧 SDK 能力或跨版本 Manifest。新 Reader 对冻结制品、错误元数据和文件替换的检查另见 [制品回归](../tests/v4_artifact_contract.rs)。

### 同一份 Rust 消费代码跨版本回放

将 [sdk_replay.rs](../examples/sdk_replay.rs) 原样放到两版源码的 examples 下。分别运行 `cargo build --locked --example sdk_replay`，保留各自的 target 目录。下例把两份二进制分别记为 old 和 new。

```bash
set -eu
d=$(mktemp -d)
"$old" write "$d/old.pack"
"$new" write "$d/new.pack"
"$old" read "$d/new.pack"
"$new" read "$d/old.pack"
cmp "$d/old.pack" "$d/new.pack"
```

写入方同时检查构建后的常驻引擎和保存后重载的引擎。读取方用固定答案检查初始绑定、LATERAL、OPTIONAL、属性路径、具名图、语言标签、重复行、排序、三视图、请求隔离和 SHACL。两份快照相同的前提是本样例输入和规则一致。此检查针对 Rust 源码与 Pack 互操作，不承诺 Rust 二进制 ABI 兼容。
