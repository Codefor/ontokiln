# 从验证引擎到验证一条推导

## 解释已交付 Pack 中的一条事实

`inspect --explain` 在已经物化的 Pack 上按需查找一条有显式依据的推导。普通构建、存储和查询不用记录推导历史。以下用仓库的[字段样例](../examples/scenarios/ontology/lineage.ttl)回答 `Summary.address` 为什么依赖 `Order.city`。

```bash
cargo build --locked --bin ontokiln
o=${CARGO_TARGET_DIR:-target}/debug/ontokiln
d=$(mktemp -d)
r=examples/replay
"$o" build --pack "$d/fields.pack" --sources examples/scenarios/ontology \
  --rules "$r/field-rules.json"
"$o" inspect --pack "$d/fields.pack" --rules "$r/field-rules.json" \
  --explain "$r/field-goal.json" > "$d/witness.json"
"$o" inspect --pack "$d/fields.pack" --rules "$r/field-rules.json" \
  --explain "$r/field-goal.json" --verify "$d/witness.json"
```

这条证据有 11 步。五条显式事实来自 `vocabulary.ttl` 和 `lineage.ttl`。三次子属性推导把 `arg0` 转为 `input`，复用同一条子属性声明。规则 `field-direct` 识别 `FormatAddress` 的输入字段，`field-upstream` 从这里推到 `AddressVM.text`，再推到 `Summary.address`。把目标改为服务返回但没有被读取的 `Geo.debug`，会得到 `not-found`。

只用内置规则时，下面的[类型目标](../examples/replay/type-goal.json)会得到五步证据，包含配送组件实例和两层子类声明。

```bash
"$o" build --pack "$d/types.pack" --sources examples/ontology
"$o" inspect --pack "$d/types.pack" --explain "$r/type-goal.json"
```

### 输入、快照与限制

- [目标](../examples/replay/field-goal.json)由调用方独立指定，顺序为图、主语、谓词、宾语。词项使用 Pack 规范拼写，IRI 带尖括号，字面量保留词法形式，空白节点用快照内标识。图为 `null` 时只查物理默认图。SPARQL 默认并集中的事实要先指定所在图。
- 支持完整的 `no-rules-v1`、`rdfs-supported-v1`、`datalog-v1`、`rdfs-property-chain-v1` 快照。Pack v4 没有自定义规则正文，可使用 [构建回执](analysis-v1.md) 或按构建顺序另交[用户规则](../examples/replay/field-rules.json)。先重算文档清单摘要，再用同一套内置规则和规范化 Rule IR 核对语义指纹。属性链配置从显式图重构规则，拒绝不一致的语义指纹。请求级 Overlay 使用独立的场景重放。
- CLI 在同一次读取的 Pack 字节上计算或核对 `pack_sha256`。有可信交付清单时，生成和复核都可传 `--manifest PATH` 进行联验。SDK 的 `ontokiln::engine::explain::Explainer::new(engine.pack(), &rules)` 可复用，绑定配置、来源树摘要和语义指纹。SDK 调用方负责在加载时核对原始字节与可信生产者。摘要不证明文档真实性。
- `explain(&goal, Limits::default())` 反查规则体，只把显式行作为叶子。每个叶子带一个来源文档标识和 SHA-256。推导步带全部变量绑定和按规则体排序、从 0 开始的前提引用。多个来源或多条推导时只选一条，不保证最短。图变量绑定物理默认图时为 `null`。
- `verify(&goal, &proof, 64)` 顺序重放提交的步骤，从实际前提重新绑定变量并检查过滤器、结论和最终目标。拒绝前向引用、未使用或重复步骤、伪造的来源和绑定。它和生成器共用 Rust 编译与原子绑定实现，信任加载后的 Pack。该检查不能发现整个闭包的漏推。
- `--max-steps` 默认 64。生成时 `--max-visits` 默认 65,536，按规则体索引返回的候选行计数。两者不限制载入、底层索引扫描时长或内存字节。CLI 目标文件最多 1 MiB，证据文件最多 16 MiB。失败返回非零状态，不发布部分证据。复核成功返回 `status=verified`。

| 错误 | 含义 |
|---|---|
| `invalid-target` / `not-found` | 目标词项不合法，或该物理图中没有这条事实。缺失不能证明为假 |
| `snapshot-mismatch` / `unsupported` | 快照或规则身份不符，或当前入口不支持该配置 |
| `exhausted` / `unproven` | 预算耗尽，或目标行存在却无法追到显式依据 |
| `invalid-proof` | 提交的步骤没有按指定规则证明目标 |

### 扇出与搜索预算

每次绑定变量后，反查器用剩余前提各自的 SPO、POS 或 OSP 索引区间上界选择下一步。较小的区间优先，相同则取规则中靠前的一项。估计只读取索引边界，未取候选行。图过滤、重复变量和规则过滤器都可能使真实可用行更少。这个顺序不保证访问数最少，多条合法依据共存时可能选择不同的一条。已生成证据仍按原规则体顺序引用前提，复核器无需重新规划。

例如 `p(a, m) ∧ q(m, z) → r(a, z)`，从 a 出发有 65,537 个 m，只有最后一个 m 有指向 z 的 q 边。固定 r(a, z) 反查时先读这一条 q 边，再用 m 点查 p。两种规则书写顺序均只需两次候选访问。预算为 1 时返回 `exhausted`。互换宽窄两端、绑定后重新选择、具名图和回溯的检查见[原生测试](../tests/v4_explain.rs)。

### 用独立来源复核同一条字段证据

安装项目指定的 Lean 工具链后，在上面的字段示例后运行以下命令。

```bash
lake build
python3 -B "$r/check_pack.py" "$r/field-context.json" "$r/field-goal.json" \
  "$d/witness.json" --binary "$o" --pack "$d/fields.pack" --rules "$r/field-rules.json"
```

[适配器](../examples/replay/check_pack.py)冻结目标与证据，先让 Rust 检查 Pack 和来源摘要，再将同一条证据按下文的 IRI 子集转给 Lean。检查器从[独立指定的五条前提和规则](../examples/replay/field-context.json)取得依据。删除该清单中 `Order.city` 的类型，即使 Pack 和证据保持原样，Lean 也必须拒绝。成功输出 `accepted`。这里沿用每文件 64 KiB 和 64 步的离线限制，可选 `--native`。可信上下文要由复核方准备，不能从待验证证据的叶子自动生成。Lean 只复核投影后的规则推导，仍信任输入、格式转换、摘要和 Rust 的制品校验。

## 按需生成并独立复核

**实验范围**　指定一条目标四元组，Rust 示例从真实的 OntoKiln Pack v4 中找出一条依据，Lean 根据调用方提供的输入逐步复核。常规构建、加载与查询不记录推导历史，也不依赖 Lean。目前覆盖下表中的 IRI 子集，尚未覆盖通用 RDF 词项、完整 RDFS 语义或 OWL。

| 请求中的 `profile` | 物理图与规则 | Rust 物化配置 |
|---|---|---|
| `transitive-iri-v1` | 指定 `graph` 和 `predicate`，对一个谓词取传递闭包 | `datalog-v1` 加一条固定规则 |
| `rdfs-supported-v1` | `graph` 必须为 `null`，内置 6 条规则，可追加 0 至 16 条自定义规则 | `rdfs-supported-v1` 加用户规则 |
| `datalog-iri-v1` | 一张指定图，1 至 16 条自定义规则 | `datalog-v1` 加用户规则 |

在仓库根目录用项目指定的 Lean、Rust 和 Python 3 运行。首次构建后只需重复最后一条命令。

```bash
lake build
cargo build --locked --example derive
python3 examples/replay/prove.py examples/replay/context.json examples/replay/target.json
```

[联合入口](../examples/replay/prove.py)把两份请求文件的字节保留在内存中。Rust 在自己的副本上生成候选证据。生成结束后，入口用原始字节为复核器另建副本，防止误用生成器改写过的目标。两个程序仍在同一操作系统账户下运行，请使用可信的可执行文件。只有复核进程成功并返回 `accepted` 时，才向标准输出写出原证据，状态写入标准错误。使用自定义 Cargo 输出目录时，通过 `--binary` 指定生成器路径。示例中的 A 依赖 C 会得到两条来源和一次规则应用，见下方[推导示例](#例子)。

### 复核一条同时使用 RDFS 和业务规则的推导

下例要解释一个传感器为何属于 `ActiveAsset`。分别查看[可信输入](../examples/replay/mixed-context.json)和[指定目标](../examples/replay/mixed-target.json)，然后运行联合入口。

```bash
python3 examples/replay/prove.py examples/replay/mixed-context.json examples/replay/mixed-target.json
```

| 结论 | 所需前提 | 对应规则 |
|---|---|---|
| 传感器 `within` 洞穴 | 传感器 `locatedIn` 洞穴，且 `locatedIn` 是 `within` 的子属性 | `rdfs-v1:property` |
| 传感器是 `Station` | `within` 的定义域是 `Station`，且上一步的关系成立 | `rdfs-v1:domain` |
| 传感器是 `Asset` | `Station` 是 `Asset` 的子类，且上一步类型成立 | `rdfs-v1:type` |
| 传感器是 `ActiveAsset` | 同一对象属于 `Asset`，且有 `status active` 的显式事实 | `mark-active` |

完整证据含五条带文档来源的事实和四次规则应用。另三条内置规则处理子类传递、子属性传递和值域。[Lean 规则适配](../examples/Derivation/Profiles.lean)从独立的 RDF 规格取六条规则，统一变量名和前提顺序。检查器只从调用方指定的上下文取得自定义规则。即使两条前提都成立，调换 `mark-active` 的引用次序也会被拒绝。

两个新配置的上下文都要求 `profile`、`graph`、`rules`、`sources` 四个字段。仅使用内置规则时显式提供 `"rules": []`。每条用户规则包含唯一的 `id`、一个 `head` 和含一至两个原子的 `body`。每个原子按主语、谓词、宾语排列，沿用上下文指定的同一个物理图。变量用 `?` 开头，后接英文字母、数字或下划线，头部变量必须出现在体内。规则 ID 允许英文字母、数字、下划线、点和连字符。两者均不能为空。暂不接受用户过滤器、否定、图变量或跨图联接。

图名使用简化的 `urn:`，`null` 表示物理默认图。简化 URN 的后缀只含英文字母、数字、下划线、点、连字符或冒号。新增配置的三元组位置还允许 `rdf:type`、`rdfs:subClassOf`、`rdfs:subPropertyOf`、`rdfs:domain`、`rdfs:range` 的完整 IRI。来源可包含其他物理图上的显式事实，不能用它们补全指定图的前提。

### 重复复核时预编译检查器

```bash
lake build ontokiln-replay
python3 examples/replay/prove.py examples/replay/mixed-context.json examples/replay/mixed-target.json --native
```

`prove.py` 和 `check.py` 都可显式指定 `--native`，运行本地构建的 `.lake/build/bin/ontokiln-replay`。两种入口共用同一份 [Lean 源码](../examples/Replay.lean)和 Python 侧的输入冻结、重复键检查与摘要计算。修改检查器后重新构建。找不到可执行文件时返回执行错误，不会跳过复核。默认仍用 `lake env lean --run`，设置好 `LEAN_PATH` 的调用方也可使用 `--direct`。这些选项不影响常规 Rust 引擎。

### 分开执行，复用一次物化的 Pack

```bash
tmp=$(mktemp -d)
demo=examples/replay
target/debug/examples/derive "$demo/context.json" "$demo/target.json" \
  --save-pack "$tmp/demo.pack" > "$tmp/proof.json"
python3 "$demo/check.py" "$demo/context.json" "$demo/target.json" "$tmp/proof.json"

printf '%s\n' '[null,"urn:A","urn:depends","urn:B"]' > "$tmp/other.json"
python3 "$demo/prove.py" "$demo/context.json" "$tmp/other.json" --load-pack "$tmp/demo.pack"
```

第一条请求的 Rust 输出仍是候选证据。复核方只需可信的[上下文](../examples/replay/context.json)、另行指定的[目标](../examples/replay/target.json)和[证据](../examples/replay/certificate.json)，无需访问 Pack、Rust 或物化过程。第二条请求改查 A 依赖 B，命中显式声明，只需一步。**上下文与目标必须由请求方独立选定。** 若允许提交者同时指定三者，复核通过也不能确认它证明的是请求方关心的结论。

- [快照适配](../examples/replay/snapshot.rs)按文档分组、排序并序列化为 N-Quads，根据上表调用 `OntologyEngine::build`。可选的 `--save-pack` 只创建新文件。`--load-pack` 直接加载同一约定生成的可信 Pack，核对文档、内容摘要、规则指纹和固定点标记，不重新物化。该检查可发现版本混用，无法认证生产者身份。
- [Rust 生成器](../examples/derive.rs)先查闭包，显式命中直接取来源。对单谓词传递配置的推导目标，沿同图同谓词的显式索引反向广度优先搜索，选择一条最短的非空路径。从来源表取叶子，再逐步合成结论并核对中间事实。长度为 k 的路径生成 k 个叶子和 k−1 次规则应用。自依赖也必须有真实边或环。证据说明目标可以如何推出，无法还原物化时最先触发的规则顺序。
- [按目标反查规则](../examples/replay/backchain.rs)用于两个新配置。从目标反向匹配规则头，再按已有绑定查找满足前提的 Pack 行。尚无证明的前提等待显式事实或已证规则实例。每个结论只展开一次，只有循环而没有依据时无法生成证据。最后只输出目标依赖的步骤，共用的前提只写一次。此路径取找到的一份有效证明，不保证最短。
- [Lean 命令行](../examples/Replay.lean)使用自己的规则定义，调用[类型化检查器](../examples/Derivation.lean)重新实例化每一步。它不读取 Rust 的闭包，也不需要相信 Rust 选择了正确的路径。

### 用一份快照复核多个目标

同一上下文里有多个待解释的事实时，给 [联合入口](../examples/replay/prove.py) 加 `--batch`。以下示例先查传感器的最终类型，再查其显式状态。目标文件由调用方独立编写，采用 JSON Lines，每行一个四元组。先按上文构建 Rust 示例及编译版 Lean 检查器。若设置了自定义 Cargo 输出目录，给第一条 Python 命令追加 `--binary "$CARGO_TARGET_DIR/debug/examples/derive"`。

```bash
work=$(mktemp -d)
demo=examples/replay
cat > "$work/goals.jsonl" <<'JSONL'
[null,"urn:sensor","http://www.w3.org/1999/02/22-rdf-syntax-ns#type","urn:ActiveAsset"]
[null,"urn:sensor","urn:status","urn:active"]
JSONL
python3 "$demo/prove.py" "$demo/mixed-context.json" "$work/goals.jsonl" \
  --batch --native > "$work/proofs.jsonl"
python3 "$demo/check.py" "$demo/mixed-context.json" "$work/goals.jsonl" \
  "$work/proofs.jsonl" --batch --native
```

两次均应输出两个 `accepted`。证据文件的两行分别有 9 步和 1 步。最后一条命令可独立执行，复核方只需要可信上下文、目标和证据三个文件以及检查器。与单条模式一样，去掉 `--native` 可走 Lean 源码入口。生产加载与查询不依赖这套工具。

**一次批量调用如何执行**

1. Python 保存上下文和目标的原始字节，拒绝重复键。Rust 用独立副本构建一次引擎，或通过 `--load-pack` 打开一次可信快照。同批共享只读 Pack、规则和摘要，每个目标重新分配搜索预算和证明步骤。
2. 生成结束后，[批量入口](../examples/replay/batch.py)用原始输入重新创建复核副本。单个 Lean 进程解码完整上下文，按文档与四元组建立来源索引。每条证据只取引用的来源行，重新核对出处、图、共享变量、前提次序和指定目标。前一条证据的结论不会变成下一条的事实。
3. `prove.py` 按目标顺序将通过的原始证据写到标准输出，失败处写 `null`，每行状态写到标准错误。`check.py` 仅将每行复核状态写到标准输出，`null` 会被判为 `invalid`。全部通过时退出 0，有行失败时退出 1。调用方应检查退出码、行数和对应行的状态。
4. 批次为空、行数不符、上下文无法解析、加载错误或整批资源超限时，入口非零退出，不发布任何行。目标未命中、单行格式错误、单条超预算等只影响本行。手工分开执行时，Rust `derive --batch` 会在失败行输出 `{"error":"not-found"}` 等标记，整批生成过程正常结束即可退出 0。候选证据仍需独立复核。`--save-pack` 只在所有目标都生成证据时创建新文件。

| 限制 | 单条 | 批量 |
|---|---:|---:|
| 显式来源上限 | 256 条 | 100,000 条 |
| 目标数 | 1 | 1 至 1,024，按 LF 分行，允许末尾一个 LF |
| 上下文、目标文件、证据文件各自上限 | 64 KiB | 16 MiB |
| 单个目标或证据上限 | 64 KiB | 64 KiB，不计 LF |
| 每条证据默认与最大步数 | 64 / 256 | 64 / 256 |

批量模式仍需将完整可信输入交给独立复核方。上限约束离线协议，不限制普通引擎的 Pack 容量。生成与复核不跨批保留状态。大于上限的真实来源交付、输入真实性和生产负载仍需单独验证。

### 一个目标需要读取多少前提

设 128 个不同的 `x` 都以 `p` 指向同一个中间节点 `m`，该节点以 `q` 指向 128 个不同的 `y`。用规则 `p(x, m) ∧ q(m, y) → r(x, y)` 可推出 16,384 个结论。指定一对端点后，先由 `x` 查到唯一的 `m`，再核对 `q(m, y)`。

[Rust 回归](../examples/replay/backchain.rs)核对推导行数，并把规则体匹配预算降到两行。两行足够，一行返回 `exhausted`。[跨进程回归](../examples/replay/test_engine.py)从两条显式前提扩到 256 条，检查上下文摘要随之变化，目标证据仍是相同的两个叶子和一次规则应用，删除 Pack 后 Lean 仍能复核。这个预算只统计反查期间索引返回的匹配行，不包含物化、加载、索引内部比较或复核时读取可信上下文的成本。多个中间节点和递归规则可能需要搜索更多候选。

### 拒绝路径与资源限制

把候选证据第二步的来源 D2 换成 D1，或把最后一步中 y 的绑定从 B 换成 C，重新运行 `check.py` 应得到 `invalid`。对原证据追加 `--limit 2` 会得到 `exhausted`。下列回归分别检查独立复核、快照与三节点小图穷举、跨进程生成和复核。

```bash
python3 -B examples/replay/test_replay.py
cargo test --locked --example derive
python3 -B examples/replay/test_engine.py --binary target/debug/examples/derive
lake build ontokiln-replay
python3 -B examples/replay/test_batch.py --binary target/debug/examples/derive --native
```

| 输出 | 退出码 | 调用方能得出的结论 |
|---|---|---|
| `accepted` | 0 | 在给定上下文和解码前提下，目标有一条成立的推导 |
| `invalid` | 1 | 输入或这份证据未通过检查。目标仍可能由其他路径成立 |
| `unsupported` | 2 | 请求超出演示支持的范围，例如未知 profile |
| `exhausted` | 3 | 超过显式资源上限，不能判断目标真假 |

以上为单条独立复核协议。生成阶段另有 `not-found`（4，目标未命中这份快照）和 `error`（5，快照不匹配、引擎或文件错误）。未命中无法证明目标为假。启动失败或工具链故障应按执行错误处理。单条命令限制每文件 64 KiB，每数组最多 256 项，默认最多 64 步，可调到 256。步数限制约束所选证据的长度。两个新配置的反查还限制每次请求最多访问 65,536 条规则体匹配行，超过时返回 `exhausted`，不会输出部分证据。该限制不约束构建和物化的耗时或内存，原单谓词传递搜索不计入此限制。四元组按图、主语、谓词、宾语排列。前提从 0 编号，必须引用之前的步骤。每步绑定表是待验证的见证，变量必须恰好各出现一次。检查器用同一组绑定重新生成全部前提和结论，逐项比较，拒绝错绑、顺序错误和前向引用。

[Python 入口](../examples/replay/check.py)拒绝重复 JSON 键，冻结本次读取的三个文件，并对可信上下文原始字节计算 SHA-256。即使只改变换行也要更新证据。摘要绑定字节，文档来源仍由调用方负责确认。批量复核会在内存中建立来源索引，尚未支持流式交付或全量闭包比对。

## 两个不同的问题

| 问题 | 核对对象 | 适用范围 |
|---|---|---|
| 执行算法符合预期吗？ | 独立规格与生产源码之间的证明 | 满足定理前提的输入，具体范围见[核心合同](core-coverage.md) |
| 这条结论根据什么成立？ | 指定输入版本、规则和一份有限推导记录 | 本次请求核对的结论。其他结论是否齐全要另行判断 |

一个规则执行器可能漏掉一条事实，却能为已经返回的每条事实给出有效依据。所以既要保留[最小闭包证明](../crates/compiler/src/v4_materialize/SaturationProof.lean)，又可以按需提供单条证据。

## 例子

在物理默认图中，输入只有两条边。调用方额外提供一条正向规则，声明依赖可以传递。

| 步骤 | 事实 | 可核对的依据 |
|---|---|---|
| 1 | A 依赖 B | 输入文档 D1 的显式事实 |
| 2 | B 依赖 C | 输入文档 D2 的显式事实 |
| 3 | A 依赖 C | 传递规则的两个前提引用 1 和 2，共用同一中间项 B |

若把第二步改成“D 依赖 C”，第三步就不能由这两个前提推出。即便快照恰好通过另一条路径包含“A 依赖 C”，也应拒绝这份错误证据。反过来，有效证据只证明存在一条推导路径，不要求枚举全部路径。

## 扩展到生产引擎的条件

先限定为同一版本、固定规则、无外部调用的正向规则子集。先用离线工具按需重放，不给所有快照预存全部推导路径。

1. **固定环境。** 调用方独立选择可信输入、规则与 profile。证据引用其摘要、语义版本和目标四元组。保留图名、RDF 词项身份和空白节点作用域，禁止直接跨 Pack 比较内部 ID。
2. **检查叶子。** 逐条核对显式视图和来源。若要声称事实来自某份原始文档，须用可信文档和解析约定复核。推导视图中已有目标不能替代叶子检查。
3. **检查每次应用。** 每一步只允许引用更早的节点。按规则体位置核对前提，重建变量绑定，检查共享变量、常量、图范围和受支持的过滤器，重新实例化规则头。允许多个步骤复用同一前提。无显式基础的循环不能自证。
4. **核对结论。** 末步必须与指定目标一致。区分证据无效、能力不支持和资源不足。找不到证据或检查超时不能据此宣判事实为假。

## 证明的结论与前提

| 定理 | 保证 |
|---|---|
| `accepted_scope` | 上下文摘要非空且匹配，规则有效，证据非空且未超出步数上限 |
| `accepted_entails` | 对每个满足可信输入及规则的模型，目标都成立。证明按步骤归纳，叶子逐对核验文档和四元组，后续步骤只能消费已证事实 |
| `accepted_trace` | 末步恰为请求目标。每一步都可推出且有合法依据，包括末步未使用的分支。规则体各位置必须引用对应的更早步骤 |
| `accepted_in_build` | 若独立 Datalog 参考模型构建成功，则被接受的目标必在其闭包中。检查本身无需构建闭包 |

这四条定理证明[实际运行的类型化检查函数](../examples/Derivation.lean)。[独立案例](../examples/DerivationCases.lean)覆盖多步推导、另一条合法依据无法挽救错误路径、空白节点作用域和文字身份。`wire_templates` 固定了六条内置规则的变量名、前提顺序和过滤条件。`mixed_profile` 检查一个混合推导在规则齐全、缺失和前提倒置时的判定。类型化模型支持的范围比命令行更宽。输入解码、摘要计算、来源真实性、编译运行环境、Rust 证据生成算法和生产闭包均在本证明边界之外。即使单条推导成立，也未检查其他规则实例是否存在非法结论。

### 批量复核的证明边界

[来源投影和逐行复核](../examples/Derivation/Indexed.lean)还有以下保证。它们针对解码后的输入，实际 CLI 使用相同的 `checkIndexed` 和 `checkRows`。

- `indexed_entails` 与 `indexed_trace` 允许索引返回任意偏移。检查器只能从调用方提供的原始数组取行，仍要核对文档和四元组。即使索引出错，只要检查通过，目标与每一步仍在完整可信来源下成立。错误索引可能漏掉有效依据。
- `checkRows_invalid` 排除空批和行数不匹配。`checkRows_exact` 保证成功配对时结果与两侧输入等长，第 i 行就是对第 i 个目标和第 i 份证据应用单条检查函数的结果。Python 的字节冻结、行切分和子进程通信由[跨进程用例](../examples/replay/test_batch.py)覆盖。

### 进入产品的条件

- 已有真实排障任务需要跨进程或跨版本独立复核，单靠来源与重放仍难定位。
- 正例覆盖直接声明、多步推导和同一结论的多条有效路径。反例覆盖换图、换版本、伪造来源、错绑变量、前向引用、自证循环和改写目标。
- 独立测量生成延迟、证据大小、检查成本、构建开销和常驻内存。未启用时不改变 Pack 格式、常规查询结果与加载依赖。

[Lean 验证路线图](lean-roadmap.md) · [产品路线图](../ROADMAP.md)
