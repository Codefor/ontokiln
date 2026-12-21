# 可重放分析 v1

本页约定三组可选的调用方适配接口。沿用 Pack v4、已有查询控制和物化语义，输入为可信完整快照。调用方仍负责来源认证。

* 请求条件用有限 RDF 值域表示。已知值只选一个，缺失值枚举所有补全。给定两个区域、三种等级且只知道区域，必须比较三份结果。一个分支出现在全部补全时才算确定，缺值不能直接当成 false。预算只够两份就拒绝整次请求。
* 对比两份独立快照时，物理图、显式性、查询多重集、返回次序与约束违规分别报告。一条推导转为显式时闭包不变。单独调整外部 Shape 能改变违规，不能据此宣称事实改变。任一侧拒绝或截断都不能交付差异。
* 单条证据必须可在相同规则、来源和目标上复核。规则交付回执与快照绑定，改动规则正文或换错版本要拒绝。请求临时事实单独记录产生步骤并重放，不能作为已物化的证明叶子。

新版本也可以通过[增量构建](incremental-build.md)生成。完整输入和规则仍由调用方提供。

## 从构建到复核

在仓库根目录运行以下命令。全部输入来自本仓库，第二版移除两条用户规则。

```bash
set -eu
cargo build --locked --bin ontokiln
o=${CARGO_TARGET_DIR:-target}/debug/ontokiln
d=$(mktemp -d)
src=examples/scenarios/ontology
"$o" build --sources "$src" --rules examples/replay/field-rules.json \
  --pack "$d/a.pack" --analyze --include-recipe > "$d/a.json"
"$o" build --sources "$src" --pack "$d/b.pack" --include-recipe > "$d/b.json"
"$o" inspect --pack "$d/a.pack" --recipe "$d/a.json" \
  --explain examples/replay/field-goal.json > "$d/proof.json"
"$o" inspect --pack "$d/a.pack" --recipe "$d/a.json" \
  --explain examples/replay/field-goal.json --verify "$d/proof.json"
"$o" query --pack "$d/a.pack" --scenario examples/scenarios/finite.json \
  --max-worlds 6 --timeout-ms 5000 > "$d/worlds.json"
"$o" query --pack "$d/a.pack" --scenario examples/scenarios/finite.json \
  --verify-scenario "$d/worlds.json"
echo 'SELECT ?s ?v WHERE { ?s <urn:ontokiln:lab:dependsOn> ?v } ORDER BY ?s ?v' > "$d/read.rq"
"$o" inspect --pack "$d/a.pack" --compare "$d/b.pack" --query "$d/read.rq" \
  --before-recipe "$d/a.json" --after-recipe "$d/b.json" > "$d/diff.json"
```

使用 `build --analyze` 时，标准错误输出准备、规范化、物化、压缩建索引、引擎初始化和保存六段用时、轮次与规则求值次数。准备从冻结的 Source 列表开始，文件发现与生成预期摘要不计入。Linux 的 rss_kib 为阶段结束时的进程驻留内存，sampled_peak_kib 为开始、每隔约 10 ms 和结束时各次采样的最大值。samples 是成功采样数。读不到 /proc 时返回 null，无法启动采样线程时只保留边界值，sample_interval_ms 为 null。采样会漏掉很短的尖峰，也包含同进程其他任务的内存。默认构建和校验不启动采样线程。`validate --analyze` 分开报告重载和校验耗时、内存、目标数和违规数，支持与 [Shape、焦点和来源](query-control.md)组合。两个命令的标准输出仍保留各自的结果。

`--include-recipe` 显式导出有序用户规则、profile、文档树和语义指纹。请按规则正文的访问权限保存。复核时可传完整构建 JSON 或其中的 recipe 对象。目标、证据和构建回执分开提供。原始 Pack、Manifest 和规则数组的用法继续支持。回执不能替代可信制品来源。属性链的规则仅从原有显式列表重建。详见[单条证据](verifiable-reasoning.md)。

## 条件推演

[完整请求](../examples/scenarios/finite.json)中的 program 包含输入谓词、输入域、依次运行的派生语句和最终 SELECT 或 ASK。业务使用者定义输出列，可以在 SELECT 中返回分支标识、依赖字段及值。程序和查询由调用方维护，用户数据走独立的 known 和 facts。

| 字段 | 约定 |
|---|---|
| program.input_predicate | 选一个 Pack 词典未占用的 IRI 作为输入谓词。引擎保留该谓词。用户派生步骤一旦输出使用该谓词的三元组，整次请求失败。动态谓词和重复事实同样检查 |
| program.domains | 用规范 IRI 指定输入名。各值域非空且不重复，值为 RDF 词项拼写的 IRI 或字面量，保留类型、语言标签和 RDF 1.2 文字方向（如 `@en--rtl`）。最多 128 个独立输入 |
| known | 已知输入必须已声明且在域内。示例固定蓝色，三个区域与两种等级生成六个补全 |
| facts | 请求级 SPO 数组。只允许 IRI 主语与谓词。禁止通过临时事实覆盖输入谓词。解析后的 RDF 词项只绑定到内部注入步骤。用户派生和最终查询中的 VALUES 保持原意，即使变量同名 |
| program.derived | 最多 31 个本地 CONSTRUCT 或 SELECT s/p/o。输入和临时事实存在时，第一步自动注入。其后每步只看此前已生成的临时事实与选定视图 |
| program.query | 最终 SELECT 或 ASK。请使用确定性查询，避免随机值、当前时间、非稳定分页和新生成的空白节点。需要逐行复核时指定稳定全序 |
| expect_version | 可选，使用上次返回的 version 锁定 Pack 元数据、视图和程序。具体输入和 trace 开关另由 request_sha256 标识 |
| trace | 设为 true 时在 alternatives 中按步骤返回首次生成的临时事实及查询摘要。同一步内按词项排序。报告可能包含请求数据 |

`summary.rows` 给出每个解在所有补全中的最低和最高重复次数。最少一次为 certain，只在部分补全中出现为 possible。ASK 的 `summary.ask` 区分 certain_true、certain_false 和 unknown。`unknown` 记录缺失输入，`affects_results` 只列能改变答案多重集的缺失输入。每行的 witnesses 用两个从零开始的 alternatives 下标举证，两种补全只改变对应输入，且该行出现次数不同。

例如标准分支必然出现。东区分支需要东区与 plus 同时成立，西区分支只依赖区域。删除 known 中的颜色会使组合数从 6 增加到 12，颜色仍不会出现在影响列表。假定所有输入域可独立组合。互斥选项应建模为同一个多值输入。结果描述给定程序下的静态可行性，实际执行次序、仲裁和命中仍需运行时证据。

每次调用默认最多 256 种补全，硬上限 4096。CLI 默认合计 10 万条最终解、10 万条不同临时事实和 100 万次中间访问。各补全顺序运行，跨补全累加所有工作量，缓冲区按峰值限制。超时和取消为协作式，不能硬性约束内存字节或单次内部操作的返回时间。超限拒绝整份结果。临时事实不写入 Pack 或具名图。`--analyze` 附加各补全的计量，复核时仅忽略 metrics。重放校验阶段产物及完整答案，不能据此推导每个 SPARQL 算子的最小因果解释。

### 用 Lean 独立核对条件推演

同一程序重放两次可能重复同一个错误。例如两个补全的 ASK 答案分别为真、假。如果把任一为真写成必然为真，错误版本的 `--verify-scenario` 仍能复现这份报告。以下两种离线复核都会拒绝这个结论。沿用上面的 `$d/worlds.json` 和[请求](../examples/scenarios/finite.json)。

```bash
lake build ontokiln-check-scenario
check=.lake/build/bin/ontokiln-check-scenario
"$check" examples/scenarios/finite.json --summary "$d/worlds.json"
"$check" examples/scenarios/finite.json examples/scenarios/finite.expected.json "$d/worlds.json"
```

| 复核方式 | 预期来自哪里 | 通过后可以说什么 |
|---|---|---|
| `--summary` | 请求的值域、已知条件和报告中各补全的答案 | `summary-consistent` 表示补全无遗漏、无重复，汇总、见证及影响因素与逐项答案一致。若所有逐项答案一起算错，汇总仍可能自洽 |
| [独立答案表](../examples/scenarios/finite.expected.json) | 调用方事先给出的逐项答案 | `accepted` 还要求列名和逐项结果与独立预期一致。每个合法补全都要登记一次，即使答案为空。请勿从待测报告生成预期 |

答案表的 `vars` 在 SELECT 时为有序变量名数组，在 ASK 时为 `null`。`answers` 中每项用 `requires` 指定完整输入，用 `answer` 给出绑定对象数组或布尔值。绑定按多重集比较，计入重复次数，区分未绑定、词项类型、语言和文字方向。行序不影响判定。复核成功返回 0，语义不符返回 1，格式或范围不支持返回 2。

[结果规格](../src/scenario/Contract.lean)对所有合法补全量化。[检查器](../src/scenario/Check.lean)的 `check_iff` 与 `certify_iff` 证明接受与满足规格等价。独立表模式只假设已给出的逐项答案正确，完整性由检查器验证。最小值和最大值必须可达，某行在每个补全都出现才是 certain。每个影响见证须指向只改动指定输入且该行次数不同的两个补全。

[最小充分输入定理](../src/scenario/Inputs.lean) `least_inputs` 还说明，给定当前已知条件，一组输入能决定结果多重集，当且仅当它包含 `affects_results` 的全部成员。即使同时改变多个未列出的输入，结果也不变。这个结论利用各值域可自由组合的前提，不适用于任意删减或带有关联限制的组合子集。它也不承诺每次改变列出的输入都会改变答案。

两种模式都检查报告的视图取值、摘要格式、请求中指定的 `expect_version` 及 SELECT 列与绑定的结构。未绑定的变量允许缺省，答案与汇总一起加入未声明的变量也会被拒绝。离线工具不重新计算 Pack 和请求摘要，未指定版本时无法仅凭汇总判断报告来自哪个快照。

数学定理面向有限列表。示例程序限定为规范 RDF 拼写、对象键唯一的 JSON，最多 8 个输入，每域 64 个值，32 个补全，每侧合计 64 条解。它信任 JSON 解码、调用方选择的请求与答案表，未证明 SPARQL 求值、Rust 生成过程、摘要绑定、trace、计时或失败传播。保留原生重放以核对版本和执行记录。普通构建和查询不依赖 Lean。

[接入回归](../examples/scenarios/test_contract.py)使用实际 CLI 输出，并在临时副本中单独改坏 Rust 的 ASK 判定。运行前先执行 `cargo build --locked --bin ontokiln` 和上面的 Lake 构建，再运行 `python3 -B examples/scenarios/test_contract.py`。

## 在同一进程复用

```rust
use ontokiln::{delivery, diff, scenario};
use ontokiln_pack::v4::View;

let (old, _, phases) = delivery::build(&sources, "rdfs-supported-v1", &rules)?;
let recipe = delivery::Recipe::new(old.pack(), &rules)?;
let reader = recipe.explainer(old.pack())?;
let request: scenario::Request = serde_json::from_str(request_json)?;
let limits = scenario::Limits::default();
let report = scenario::evaluate(&old, &request, View::Closure, &limits)?;
scenario::verify(&old, &request, View::Closure, &limits, &report)?;
let queries = [("inventory".into(), "ASK { ?s ?p ?o }".into())];
let plan = diff::Plan { queries: &queries, ..Default::default() };
let delta = diff::compare(&old, &new, &plan)?;
```

[版本对比](pack-diff.md)的查询预算分别用于每个版本的每个视图。比较前确认两份完整快照都可驻留。文件入口提供真实的 Pack 字节摘要，内存入口复用现有引擎的语义身份。观察值的变化不自动归因。独立构建、加载和读请求继续使用原有内核合同。

[接入测试](../tests/v4_analysis.rs)覆盖受控失败、并发、逐行见证、属性链复核、变更规则、CLI 完整流程和被篡改的记录。新增适配代码由 Rust 测试和跨版本重放核对，现有 Lean 定理未直接证明这些适配器。
