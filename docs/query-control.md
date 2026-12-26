# 受控查询与校验诊断 v1

针对已完成物化的 Pack v4，在本地 SELECT / ASK 上选择开启。沿用现有准入、参数、VALUES、初始 RDF 绑定、列投影、图和视图语义。每次调用有独立的统计与停止状态。既有 API 和 Pack 格式不变。

- 正例：三行 SELECT 恰好允许三行时返回完整三行，包括重复行。只允许两行时，确认存在第三行才算超限。仅当调用方显式允许时交付标为 Truncated 的前缀。
- 反例：COUNT 虽只输出一行，扫描超过预算时也不能交付计数。取消、超时、超预算和求值失败不交付答案。空 SELECT 和 ASK false 是完整答案。
- 需要执行前估价、按工作区字节准入和计划选择时，使用[预算执行入口](governed.md)。该入口只接收已支持的查询或规则，不能与下列经典选项混用。
- [K3、K11–K14](cost-model.md)核对受控排序、工作预算、阶段增量及缓冲区归还。发生超额归还或结束时仍有余额，请求以 `failed` 结束且不交付答案。若已有停止原因，保留首次原因。时钟、取消信号、优化器、事件是否完整及统计树仍需原生回归。
- 六个累计工作字段在无上限时饱和到 `u64::MAX`。互不重叠的派生阶段增量加上剩余工作等于报告总量。缓冲区峰值按同一时刻的占用计算，不能累加各阶段峰值。

## CLI

```bash
ontokiln query --pack graph.pack --query task.rq --view closure \
  --analyze --timeout-ms 2000 --max-scan-rows 1000000 --max-rows 1000 \
  --max-plan-rows 4000000 --max-join-candidates 2000000 --max-buffered-rows 100000 \
  --max-path-steps 500000 --max-sort-comparisons 2000000
ontokiln validate --pack graph.pack --shapes roots.ttl --shapes constraints.ttl \
  --shape '<urn:Shape>' --focus '<urn:node>'
```

不加新查询选项时沿用原调用。启用任一选项时，标准输出只交付 SPARQL Results JSON，标准错误输出一条 JSON 报告。受控请求失败退出 2，无答案。读取 Pack、RQ 文件和 CLI 解析失败仍走原错误路径。仅使用 `--max-rows N --allow-truncation` 时允许返回前 N 行和 `truncated`，退出 0。没有稳定排序时前缀可能变化。ASK 不受 SELECT 输出行上限影响。

`validate` 可重复传入外部 Shapes 文件和根 Shape，先加载全部文件，再选根和焦点。文件内的匿名节点各自独立，跨文件链接应使用 IRI。省略焦点时按目标声明选取，显式焦点会覆盖目标选择。

`validate --analyze` 在标准错误的 `stages` 中列出完整 Rudof 数据图的构造次数和耗时（`native_graph_builds`、`native_graph_ms`）、求值（`evaluation_ms`）和报告（`report_ms`）。求值包含 Shapes 解析、局部图和可能的 SPARQL 数据转换。报告从最终排序去重开始，包含可选的来源标注。Pack 加载单列，输出到终端的时间不计入校验。计时只覆盖本线程的一次同步校验。

外部 Shapes 的无路径节点约束若只依赖当前值，直接把显式焦点传给原生校验器。比如 `sh:or` 的两个 `sh:datatype` 分支都能直接检查传入的字面量。每个分支独立判断，保留所有错误传播和访问预算。

外部 Shapes 的简单正向谓词若只需读取当前焦点的属性值，可直接用 Pack 闭包索引取得的去重值构造临时原生图。支持计数、nodeKind、datatype、数值上下界、长度、pattern、uniqueLang、in 及其组合。临时图仅用于这一项原生校验，不进入共享缓存。嵌套形状仍可访问完整数据。需要其他三元组的原生约束（如 class）、复杂路径和未识别的组件走完整图。若完整原生图已缓存则复用它。uniqueLang 消息中同一语言的多个值按 RDF 词项文本排序，便于比对局部与全量结果。

[复测同一 Reader 中的取消、扫描截停、单焦点校验和带绑定的联接](reader-regression.md)。

## 给整条派生链设置预算

用两次 CONSTRUCT 模拟一次请求。第一步写入三个临时布尔值，第二步按这些值选中分支，最后用 SELECT 沿生效的边追溯字段。本例中合作方模式开启、别名不可用、徽标关闭，配送面板应取邮编。

```bash
cargo build --locked --release --bin ontokiln
bin=${CARGO_TARGET_DIR:-target}/release/ontokiln
src=examples/scenarios
d=$(mktemp -d)
"$bin" build --sources "$src/ontology" --pack "$d/data.pack"
"$bin" query --pack "$d/data.pack" --derived "$src/request.rq" \
  --derived "$src/choose.rq" --query "$src/trace.rq" \
  --max-derived-facts 6 --max-intermediate-rows 6 --max-scan-rows 1000 --analyze
```

把扫描上限改成 0，再运行最后一条命令。第一步只读 VALUES，因此仍能完成。第二步需要读取图，报告中 `derived_stages[1].complete` 为 false，`status` 为 `scan_budget_exceeded`，`final_started` 为 false。进程退出 2，标准输出为空。再次读取这份 Pack，临时条件和分支均不可见。

Rust 应用可直接传入已加载的引擎、参数、初始绑定和 VALUES 表。普通 `OntologyEngine::query_with_derived` 的签名、返回值和停止条件保持不变。下面是同一受控调用的示意，变量由宿主提供。

```rust
use ontokiln::engine::{DerivedOptions, controlled::{self, DerivedRequest, Options}};
use ontokiln_pack::v4::View;

let response = controlled::query_with_derived(&engine, DerivedRequest {
    query: &text, view: View::Closure, parameters: &parameters,
    rdf_bindings: &bindings, values: &tables,
    derived: DerivedOptions {
        queries: &assets, max_derived_facts: 6, max_intermediate_rows: 6,
    },
}, &Options {
    max_scan_rows: Some(1000), analyze: true, ..Default::default()
});
let status = response.report.total.status;
```

- 每个请求最多 32 个派生文件，按传入顺序执行。只接受本地 CONSTRUCT 或投影含 s、p、o 的 SELECT，最终查询仅接受本地 SELECT 或 ASK。派生结果仅进入下一步和最终查询的默认图。CLI 不传模板参数，带参数时使用 Rust 接口。
- 整次调用共用取消信号、超时以及扫描、计划行、联接、路径、排序预算。算子缓冲上限按同时占用的条目数计。CLI 在加载 Pack 和读取输入文件之后开始计时。检查采用协作式停止，单次解析、索引操作、临时图编码与清理仍可能延迟返回。
- CLI 新入口默认最多接收 100 万条中间三元组和 10 万条不同的临时事实。前者计重复，后者在整条链内去重。超出任一限制都返回 `failed`，`error` 中保留原入口的 `BUDGET_EXHAUSTED` 及具体原因。`--max-rows` 和显式截断只对最终 SELECT 生效，中间结果永不截断。
- CLI 将 Rust 的 `report.total` 展开到报告顶层。总计数覆盖整次请求，`solution_rows` 和顶层 `explanation` 只对应最终查询。`derived_stages` 按执行顺序列出已开始的步骤，`index` 从 1 开始。每步单独记录工作量、已接受的中间行和新增去重事实数，开启 `--analyze` 后另含该步执行计划。失败步骤中的计数只供诊断，整份临时图均丢弃。输入文件读取和 CLI 参数错误在进入受控执行之前处理。
- [端到端测试](../tests/v4_controlled/derived.rs)核对预算跨步骤累计、错误停止、并发隔离、空白节点、绑定和投影。普通与受控路径复用派生准入、行校验、事实计量及请求隔离。新增计量、取消与报告适配代码不在现有 Lean 定理覆盖范围内。

## 追溯 SHACL 违规来源

```bash
ontokiln validate --pack graph.pack --shapes roots.ttl --shapes constraints.ttl \
  --shape '<urn:Shape>' --focus '<urn:node>' --provenance
```

Rust 可调用 `engine::provenance::validate(&engine, Some(&sources), selected, focus, 64)`。传入 `None` 使用 Pack 内嵌 Shapes。此入口在常规校验完成并去重后附加诊断，不改变覆盖范围、结果顺序或违规数。默认入口不建立来源表。外部 Shapes 只读一次，摘要不符直接失败。

- `report.provenance.documents` 只列被引用的文档，包含 document_id、sha256、format 和可选 base_iri。`pack:N` 是 Pack 元数据中的文档位置，`shapes:N` 是外部来源的位置，均从 0 开始。CLI 按 `--shapes` 参数顺序分配 `shapes-N`。源树摘要与语义指纹来自当前 Pack 的元数据。校验具体制品身份仍应使用可信 Manifest。
- 每条违规的 `provenance.shape_documents` 列出以该 Shape 为主语的定义文档。单独报告的 SPARQL 约束还提供 `constraint_documents`。跨文件定义全部保留，空白节点按文档隔离。文档定位粒度为主语，不承诺具体行号。
- `provenance.data` 用 subject_term（默认 focus_term）、path、value_term 精确匹配 Pack 闭包。`matched` 会列出全部物理四元组对应的 graph_term（默认图为 null）、asserted 和文档引用。属性对约束另查 `comparison`。例如两个不同文档在同一具名图声明相同事实时，得到一条物理匹配和两份文档。推导事实按原有来源表报告，空表不补造规则前提。
- 缺少值、无直接谓词、找不到完整三元组时分别返回 `no_value`、`no_direct_path`、`no_match` 和空数组。即使计算值碰巧与事实相同，匹配也只表明该三元组存在。复杂路径、规则推导和 SPARQL 的完整因果证明超出此入口范围。来源索引和多图匹配增加额外内存，建议按需开启。

[独立用例](../tests/v4_shacl.rs)覆盖局部和全量、重载、跨图重复、缺失属性、计算值、属性对、闭合形状和推导事实。来源适配器由原生测试覆盖，不在现有 Lean 定理内。

## Rust

```rust
use ontokiln::engine::controlled::{self, Options, Status};
use ontokiln_pack::v4::View;
use std::time::Duration;

let limits = Options {
    timeout: Some(Duration::from_secs(2)),
    max_scan_rows: Some(1_000_000),
    max_join_candidates: Some(2_000_000),
    max_path_steps: Some(500_000),
    max_buffered_rows: Some(100_000),
    max_rows: Some(1000),
    max_output_bytes: Some(1_048_576),
    analyze: true,
    ..Options::default()
};
let cancel = limits.cancellation.clone(); // 可交给另一线程调用 cancel.cancel()
let response = controlled::query(&engine, text, View::Closure, &limits);
if response.report.status == Status::Complete {
    consume(response.answer.unwrap());
}
```

另有 `controlled::query_bound`，参数与 `OntologyEngine::query_bound` 一致，末尾追加 `&Options`。令牌克隆共享取消信号，每个独立请求创建新令牌。

| 字段 | 口径 |
|---|---|
| status | complete、truncated、timed_out、cancelled、scan_budget_exceeded、plan_budget_exceeded、join_budget_exceeded、path_budget_exceeded、sort_budget_exceeded、buffer_budget_exceeded、result_budget_exceeded、output_budget_exceeded、failed |
| elapsed_ms | 从参数和查询准入到投影、可选诊断结束，排除 Pack 加载 |
| scan_requests / scan_rows | Dataset 的模式扫描和具名图枚举次数、实际交付的行数。不同扫描重复计费。拒绝超限行前会多探测一行。底层索引跳过或合并的物理行不计入 |
| plan_rows | 每个执行计划节点成功交付的元组数之和，同一行经过多层分别计量。包含聚合输入和根节点 |
| join_candidates | 笛卡尔积、哈希连接、可选连接和 MINUS 检查的候选对，含不匹配的候选。索引绑定、循环左连接和 LATERAL 按启动的关联探测计量 |
| path_steps | `*` 和 `+` 传递闭包产生的初始项和后继项，在去重前计量。可含零长度起点。普通谓词、固定长度序列及无需展开的短路分支由扫描和计划行反映 |
| sort_comparisons | ORDER BY 比较两行算一次，与排序键个数无关。排序键的求值、收集行和移动行不计入比较次数 |
| peak_buffered_rows | 同一请求中同时保留的算子缓冲条目峰值。消费或提前丢弃迭代器时释放额度 |
| solution_rows | 已序列化的 SELECT 行数，失败时仅用于诊断，答案已丢弃 |
| explanation | 仅 analyze 开启。执行后的优化计划树、各节点结果数和包含子节点的时间，不能相加。中止时为部分统计。移除绑定样本和没有计量来源的字段，计划文本仍可能包含输入常量 |
| error | 普通执行失败的错误信息 |

## 预算与停止边界

每个上限独立生效。未设置则只计量，零表示不允许发生该类工作。计数器最多记录已接受的 N 个单位，尝试第 N+1 个才拒绝。即使隐藏在 EXISTS、OPTIONAL、聚合等子表达式里，首次观测到的停止原因也会保留到请求返回。`allow_truncation` 只影响输出行上限。计划变化可能改变物理工作量，不能将计数器当作跨版本的语义断言。

例如下列查询在当前计划下扫描零行 RDF，检查 12 个候选对，返回一个计数。设置 `--max-join-candidates 11` 时收到 `join_budget_exceeded` 和空标准输出。设为 12 时完整返回 12。无须打开 `--analyze` 即可执行预算。

```sparql
SELECT (COUNT(*) AS ?n) WHERE {
  VALUES ?a { 1 2 3 4 }
  VALUES ?b { 1 2 3 }
}
```

`--max-buffered-rows` 限制同时保留的条目数。`--max-plan-rows` 限制经过计划节点的累计行数。例如 `SELECT ?x WHERE { VALUES ?x { 3 1 2 } } ORDER BY ?x` 在当前计划下需要同时保留三行。上限设为 3 时返回 1、2、3，设为 2 时返回 `buffer_budget_exceeded`，没有答案。即使允许输出截断，这一限制也不允许返回未完成排序的前缀。

- 计入连接和 MINUS 的构建行、带条件的可选连接暂存的匹配行、等待消费的排序行、分组键（含隐式组）、DISTINCT 和去重聚合保留的不同键。嵌套算子共享同一额度。笛卡尔积、哈希内连接和无条件哈希左连接每次只生成下一行，LIMIT 提前结束后释放构建侧。
- 哈希连接按实际尝试计费。若桶尾兼容，取一行只计一个候选。若需跳过不兼容项，每项也计一次。过去因整桶暂存或提前遍历超限的请求，现在可能在同样预算内完成。构建侧仍须先放得下。
- 行宽、哈希表和向量预留空间、排序索引、静态 VALUES、当前探测行、错误对象、聚合字符串和路径去重集合均不按字节计量。路径展开可另设 `--max-path-steps`。使用[同机实验](../benchmarks/v4_operator_memory.py)单独采集进程峰值。

取消和超时为协作式。检查点覆盖准入前、求值准备、Dataset 取行和词项转换、计划节点、连接候选、传递路径、排序比较与分批移动、结果消费和交付前。解析和优化、单次表达式或索引调用、分配和释放仍可能延迟返回。上述上限均不保证进程峰值字节数。

受控 SELECT、ASK 和派生查询的默认并集与具名图游标每扫描最多 256 个物理候选就检查取消和截止时间。图限制、视图过滤、跨图去重也占用这段物理窗口，`scan_rows` 继续只统计交付给求值器的行。首个停止原因禁止交付答案。

对照 `15df698`，冻结 Pack 将同一个显式三元组放入 100 万个具名图，SHA-256 为 `387f508b9b1f8fdb0643de4e220b0765ced665506131943fcddd87be41a4dbd4`。Linux 同核交错 15 对 Release 进程，各先预热一轮。计时从已加载 Pack 的受控查询入口到响应，截止为 2 ms。

| 视图 | 完整计数和扫描行 | 完整耗时中位数 | 超时返回中位数 |
|---|---:|---:|---:|
| Inferred，物理行均被过滤 | 0 | 8.26 → 8.50 ms | 4.05 → 2.04 ms |
| Closure，物理行经过去重 | 1 | 9.89 → 9.86 ms | 9.95 → 2.03 ms |

每次超时均无答案。该结果衡量数据游标能观察到期限后的返回速度。256 是物理候选数上限，实测毫秒数受主机调度、准备和清理影响。两版在同一主机使用相同的 [Release 示例](../examples/v4_union_stop.rs) 生成且读取同一 Pack。使用 `v4_union_stop --build union.pack` 生成一次，再分别运行 `v4_union_stop union.pack`。

以 `9f4e16e` 为基线复用同一 Pack，查询最末端的固定具名图，前 999,999 个候选因图不匹配被过滤。相同 Linux 核交错 15 对 Release 进程，2 ms 截止的返回中位数为 3.85 → 2.02 ms。完整查询中位数 3.96 → 4.07 ms，计数和扫描行均为 1。基线示例只需加入固定具名图查询。原生反例在拉取前取消，语料只有一条将被过滤的默认图行，预期返回停止错误。

受控排序对已有序或严格逆序的输入只比较相邻行，其他输入使用两个行索引数组，额外空间约为每行两个 `usize`。比较时可直接退出，等键保留输入顺序。普通入口保留原排序实现。需要按序比对、分页或稳定前缀时，查询应包含能消除并列的排序键。开启诊断还会执行逐节点统计。诊断树根节点深度为 0，深度 48 仍有子节点时，输出空 children 数组和 `children_truncated: true`。限制只作用于计划展示，完整执行计数和答案仍按请求预算计算。原生平台使用单调时钟记录执行时长，不改变 SPARQL NOW()。

[回归用例](../tests/v4_controlled.rs)覆盖预算边界和答案。[同机对照脚本](../benchmarks/v4_query_control.py)接受两个支持受控查询的 Release CLI。共用一个 Pack，先核对完整结果、超限退出码和空输出，再交替测量超时、只计量、计量加诊断。脚本保留每次实际状态及查询耗时，按状态分开统计中位数，快速机器可能在截止前完成。可加 `--stress 80` 交替尝试 30 到 120 ms 的截止时间。旧版比较器在超时后读取不到词项，可能触发标准排序的全序断言。脚本只在基线侧把该特定崩溃记为 `baseline_sort_panic`，候选侧任何崩溃直接判失败。比较停止延迟时只使用确实超时的样本，并用候选版的比较数判断是否已进入排序。

```bash
python3 -B benchmarks/v4_query_control.py --before /tmp/ontokiln-before \
  --after target/release/ontokiln --samples 5 --timeout-ms 80
```

## 常驻 SHACL

`engine::controlled::validate` 接受已加载的 Engine 和可选的已解析 Shapes。用 `None` 选择嵌入式 Shapes。它复用 `controlled::Options` 的取消令牌和期限，并把扫描、计划行、联接、路径、排序及缓冲条目额度施加于 SHACL-SPARQL，包括 SPARQL 自定义目标。成功返回完整 JSON。校验结果可以是 `conforms=false`。预算耗尽或取消时 `answer=None`，即使内层 EXISTS 吞掉了错误。成功报告和普通校验的 JSON 一致。

过期检查覆盖外部 Shapes 准入、目标和依赖间遍历、每次进入组合约束、SPARQL 求值、汇总及 [JSON 写出](#rust-输出字节上限)。Core 的简单谓词路径、属性对取值和闭合形状的出边读取，在已加载 Pack 上复用每 256 个物理候选的检查窗口。它们保留默认闭包并集去重，以及各自的行数和字节限制。SPARQL 的 `scan_rows` 继续只计进入该求值器的行。完整原生数据图的初始化和等待也观察当前请求的期限。违规排序前后各检查一次。Rudof 求值、其他缓存的初始化和等待、排序内部及释放仍可能延迟返回。SHACL 只交付完整报告，忽略普通 SELECT 的 `max_rows`、`allow_truncation` 与 `analyze`。

使用同一个百万物理行 Pack，运行 `v4_union_stop --shacl union.pack`。约束通过子查询计数去重并集。15 次同核 Release 测量中，完整校验中位数为 13.04 ms，均返回一个目标和一条违规。2 ms 截止的返回中位数为 2.04 ms，最大观察值 2.06 ms，均无报告。此处是新入口的绝对观测。独立原生回归核对给一个扫描单位时报告完全一致，少一个单位时即使开启截断也拒绝报告。

使用 `v4_union_stop --core union.pack` 对照 Core 简单谓词路径。Shape 检查一个显式目标的指定值是否存在。完整运行与普通校验的报告一致，包含一个目标和一条违规，`scan_rows=0`。每次超过期限均无部分报告。

用同一个冻结 Pack 对照 `39d859f`，Linux 同核交错 15 对 Release 进程，各先预热一次。2 ms 截止的返回中位数为 9.94 → 2.02 ms，最大观察值为 13.34 → 2.04 ms。完整校验中位数为 13.53 → 13.88 ms。两版完整报告在排除源码版本和内核摘要字段后，SHA-256 均为 `97567dcf9b0af1c189f44bde19a36673e6391032be6a3cdc743ee0b7b07cdfe3`。耗时从已加载 Pack 的受控入口到响应，包含报告写出。

### 原生图初始化与等待

同一 Engine 同时只构建一份完整原生图。受控构建按每 256 个物理候选检查停止状态，在发布前再检查一次。以已解码内存图为输入时，每 256 个词项或三元组检查一次。已观察到停止的构建丢弃临时状态，后续请求可以重试。仍有期限的请求等待其他构建者时，以 1 ms 为睡眠间隔重新检查自己的停止状态。分配、清理、线程调度及单次 Rudof 操作影响实际延迟。

```bash
cargo build --locked --release --example v4_native_stop
bin=${CARGO_TARGET_DIR:-target}/release/examples/v4_native_stop
d=$(mktemp -d)
"$bin" --build "$d/native.pack"
"$bin" "$d/native.pack"
```

冻结 Pack 的 SHA-256 为 `e57b3afb6c1d590d17253dce000dee77a9400330e9e6e05c00bd36c8bbbc30b3`。每版在同一台 Linux 主机的同两个核上预热一轮，再交错运行 15 对 Release 进程。每次从已加载 Pack 开始计时，使用要求完整原生图的单焦点类约束。基线 `2be918b` 加相同示例。

| 场景 | 中位数 |
|---|---:|
| 冷构建，5 ms 截止 | 115.23 → 5.85 ms |
| 冷构建超时的新增堆峰值 | 38,041,484 → 4,373,651 B |
| 等待并发构建，5 ms 截止 | 109.32 → 5.47 ms |
| 并发构建者完成 | 122.45 → 120.10 ms |
| 超时后在同一 Engine 重试 | 0.11 → 116.18 ms |

两种超时均无部分报告。新版冷构建和等待的最大观察值分别为 6.08 ms 和 5.56 ms。基线的超时请求完成并缓存了整张图，重试直接命中。新版重试实际构建一次，其后热读复用该图。重试、热读和并发构建者均按同一报告摘要验收，摘要排除源码版本及内核身份字段。

### 嵌入 Shapes 的冷准备

嵌入 Shapes 的索引读取见[直接读取 Pack 中的形状](#直接读取-pack-中的形状)。需要完整有序图时，按每 256 个物理候选检查请求状态，从相同的 Pack 闭包去重并集解码 RDF 行。完成读取后再检查一次，随后构造有序图。读取期间停止会释放已解码行，缓存保持空，后续请求可以重新构建。普通和受控请求共享同一个不可变图与构建锁。等待中的受控请求以 1 ms 为睡眠间隔重新检查自己的状态，构建者也在交付缓存前检查。热读复用已准备的图。

256 候选窗口约束读取阶段。如果停止发生在最后的有序集合构造中，会在缓存发布前观察到。形状准入从 Pack 有序词典定位 SHACL 命名空间，用闭包视图检查未支持的词项是否实际用作谓词，并单独检查 `owl:imports`。遇到可能违规的谓词或命名空间词项超过 128 个时，按有序图逐行检查，以保留首条错误。受控请求在逐项检查、等待共享准入缓存和缓存发布前观察停止。第三方求值和释放仍可能延长返回时间。[入口提取证明](../src/engine/RoutesProof.lean) · [物理窗口证明](../crates/pack/src/v4/matching_kernel/SearchCostProof.lean)

以 `2dc5fd4` 为基线，两版使用同一个 262,149 物理行 Pack，SHA-256 为 `ad0917fdfe381994e5648d16ff9f4a509ba493635b57c171481d1a595db90697`。一个焦点的相同事实分布在默认图与具名图，去重后只有一个值，应产生一条最小基数违规。两版均从已加载 Pack 开始计请求耗时。Linux Rust 1.95 Release，两个 CPU 亲和配置分别预热后交错运行 5 对。

| 场景 | 两组中位数 |
|---|---:|
| 5 ms 截止，从请求入口到超时返回 | 194.10 → 6.33 ms / 206.37 → 6.24 ms |
| 发出取消到返回 | 211.34 → 5.94 ms / 201.29 → 1.80 ms |
| 截止批次的请求新增堆峰值 | 71,354,500 → 3,589,744 B / 71,354,500 → 3,534,448 B |
| 停止返回时尚存新增堆 | 33,605,740 → 0 B / 33,605,740 → 0 B |

停止请求无部分报告。成功重试及随后热读均产生同一报告。摘要排除源码版本和内核标识后是 `28b7953472526b52249adaa950b252c90714ad2c6b0abc1a5b235f4184970867`。候选的超时重试含被中断的冷准备，耗时配对差为 +239.13 / +157.12 ms。正常冷校验的配对差为 +56.48 / +69.71 ms，其中 Rudof 原生图构造增加 45.66 / 52.38 ms，候选在该阶段的中位数为 2.33 / 2.28 s。

进程峰值 RSS 还覆盖 Pack 加载和后续正常请求。截止批次的 RSS 配对差为 +88 / +32 KiB，取消批次为 +268 / +412 KiB，完整冷校验批次为 0 / +312 KiB。配对记录的 SHA-256 为 `54950c105b1a341f4992e1dc1b49c45fdf219801038538061723f0df667ea4ed`、`f41d1c97e50dc105ae7b6f249e59bb67f37bbc09d4ef2f73a34936030c86813b`。

```sh
cargo build --locked --release --example v4_embedded_stop
bin=${CARGO_TARGET_DIR:-target}/release/examples/v4_embedded_stop
d=$(mktemp -d)
"$bin" --build "$d/embedded.pack"
"$bin" --build --targets 8192 "$d/many.pack"
"$bin" --targets 8192 "$d/many.pack"
"$bin" --cancel --targets 8192 "$d/many.pack"
"$bin" --complete "$d/embedded.pack"
```

### 嵌入 Shapes 的焦点局部图

完整 Rudof 图尚未缓存时，嵌入 Shapes 也可以为基数、词项类型等现有白名单中的约束只构造当前焦点的局部图。取值沿用 Pack 闭包的去重并集。投影在第一个值前、此后每 256 个值和交付局部图前检查停止。局部图只存活于单次约束访问。类约束需要值节点的类型事实，继续使用完整原生图。已有的完整图可供后续请求复用。[入口提取证明](../src/engine/RoutesProof.lean) · [局部值与形状边界](../src/shacl/SiblingsProof.lean)

以 `08bf47f` 加同一示例为基线。冻结样本保留单焦点 Pack，另加 8,192 焦点、要求完整图的类约束，以及 262,145 个具名图共享同一 SPO 的宽词典。两版 Rust 1.95 Release 在同一 Linux 主机用单 Rayon 线程，两个 CPU 亲和配置各预热后交错五对。逐对核对全部目标、违规类型及完整报告。报告摘要只排除两个内核身份字段。冷校验从 Pack 加载完成开始计时，进程峰值 RSS 覆盖 Pack 加载、冷校验、报告核对和热校验。

| 场景 | 冷校验中位数，ms | 峰值 RSS 配对差，KiB |
|---|---:|---:|
| 单焦点基数 | 2,083.03 → 208.14 / 1,887.36 → 217.74 | −319,704 / −319,924 |
| 8,192 焦点基数 | 2,269.85 → 545.68 / 2,371.46 → 516.52 | −316,244 / −316,856 |
| 单焦点类约束 | 1,882.88 → 1,882.84 / 1,927.86 → 1,944.13 | +260 / −32 |
| 宽词典基数 | 6.45 → 6.29 / 6.56 → 6.48 | +52 / −332 |

8,192 焦点的热校验配对差为 +14.00 / −1.91 ms。基数样本的冷校验没有构建全图。类约束两版均构建一次，后续读复用该图。

同一单焦点 Pack 给 5 ms 截止，返回耗时中位数为 6.33 → 6.37 ms / 6.31 → 6.34 ms。发出取消到返回为 1.85 → 1.54 ms / 2.53 → 1.54 ms。两组共 20 对停止请求均无报告，返回时新增存活堆均为 0 B。重试与随后热读的完整报告摘要一致。257 个值的原生回归在第二个窗口和局部图交付前分别触发停止。

单焦点与宽词典 Pack 的摘要分别为 `ad0917fdfe381994e5648d16ff9f4a509ba493635b57c171481d1a595db90697`、`098fa037505672ef3cfb7377ed64d2d31958bdd220a838277e4d2dc1db89f954`。多焦点与类约束 Pack 的摘要分别为 `1e4e1e21c467f6a5b12b49502c9185a217bde136de13b0897777734e6f6ce37b`、`eb922e6bb8592ef21258a9866793d38d3f14bef2f080e09d26ab19cd504b3972`。

两组交错对照记录的 SHA-256 为 `2dba743930c495f37f9266544631ef7b74014cdf06d27305ca7d4becf3627aa8`、`c88a799c8ad5a00e7fad7277305229fcc3078cef1f44da3002048befc6866453`。

```sh
cargo build --locked --release --example v4_embedded_stop
bin=${CARGO_TARGET_DIR:-target}/release/examples/v4_embedded_stop
d=$(mktemp -d)
"$bin" --build "$d/single.pack"
"$bin" --build --targets 8192 "$d/many.pack"
"$bin" --build --with-class "$d/class.pack"
"$bin" --build --named-duplicates "$d/wide.pack"
"$bin" --complete "$d/single.pack"
"$bin" --complete --targets 8192 "$d/many.pack"
"$bin" --complete --with-class "$d/class.pack"
"$bin" --complete "$d/wide.pack"
```

### 嵌入 Shapes 的谓词准入实测

以 `074f580` 为基线，候选为 `52b0de8`。两版以相同示例读取上述四份冻结 Pack。Linux Rust 1.95 Release 使用单 Rayon 线程，在两个逻辑核上分别预热一对并交错运行七对。每次核对内核身份和完整报告摘要。

| 场景 | 冷校验中位数，ms | 进程峰值 RSS 配对差，KiB |
|---|---:|---:|
| 单焦点基数 | 186.40 → 99.04 / 203.21 → 102.18 | +16 / +44 |
| 8,192 焦点基数 | 557.51 → 432.74 / 600.95 → 484.54 | −80 / −140 |
| 单焦点类约束 | 2,254.93 → 2,100.91 / 2,144.14 → 2,013.00 | +36 / −96 |
| 宽词典基数 | 6.38 → 6.45 / 7.39 → 7.49 | −124 / −112 |

单焦点和多焦点基数请求的新增堆峰值逐对相同。单焦点热读的配对耗时差为 +0.32 / −0.13 ms。相同单焦点输入给 5 ms 截止，从请求入口到停止返回的中位数为 6.30 → 6.36 ms / 6.30 → 6.36 ms。从发出取消到返回为 5.15 → 6.07 ms / 5.35 → 5.67 ms。28 对停止请求均无部分报告，停止时新增存活堆均为 0 B，随后重试和热读通过报告摘要核对。该样本的停止发生在有序图准备阶段。

具名图中的违规谓词、仅推导出的违规谓词及超出 128 项的词典尾部进入 Rust 反例。将索引查询改成仅显式事实，或到达探测上限后直接准入，均被入口提取检查拒绝。配对记录 SHA-256 为 `db75f7d153dc4631b7e88ea68c2373106e764a67ec90e08938e9fa0e6809115c` 和 `7ac42cfac237300c94ce41ac872250791ff0fdc79ce4c99a838d99f51da34b77`。

### 按可达主语读取形状

可达主语数乘以八小于有序图的三元组数时，形状入口检查和原生 schema 投影按主语直接读取有序区间。其他情况下顺序读取并筛选可达主语。两种路径都按 SPO 顺序交付三元组，并在查找区间前、逐行读取和返回前检查取消及期限。Rudof 解析与求值仍有各自的停止边界。[入口提取证明](../src/engine/RoutesProof.lean)

以 `d79fb47` 为基线，候选为 `3296da5`。两版用上述四份冻结 Pack，在同一 Linux 主机用单 Rayon 线程、Rust 1.95 Release。两个逻辑核分别预热一对，再交错七对。每次核对内核身份、目标和完整报告摘要。

| 场景 | 冷校验中位数，ms | 热校验中位数，ms |
|---|---:|---:|
| 单焦点基数 | 100.17 → 74.42 / 103.85 → 82.84 | 8.24 → 0.12 / 7.97 → 0.11 |
| 8,192 焦点基数 | 476.07 → 430.53 / 474.10 → 448.94 | 343.98 → 311.54 / 399.92 → 350.13 |
| 单焦点类约束 | 1,994.43 → 1,980.74 / 2,166.24 → 2,133.59 | 8.08 → 0.18 / 7.79 → 0.18 |

基数请求的新增堆峰值逐对相同。两组单焦点基数的完整进程耗时配对差为 −28.33 / −34.24 ms，进程峰值 RSS 配对差为 +48 / +8 KiB。宽词典冷读首批第二组的单边中位数为 6.71 → 7.74 ms，配对差中位数为 −0.10 ms。两组各追加十五对，冷读配对差为 −0.07 / −0.32 ms，进程耗时配对差为 +5.82 / +1.03 ms。

28 对停止场景均无部分报告，新增存活堆均为 0 B，后续重试通过报告摘要核对。5 ms 截止从入口到返回为 6.39 → 6.30 / 6.43 → 6.35 ms。发出取消到返回为 5.40 → 5.68 / 5.27 → 6.09 ms。该样本在闭包解码阶段停止。原生回归分别覆盖顺序和区间路径，跳过每个区间首行会漏掉基数限制，同时触发 Lean 接线检查和原生测试失败。

两组完整配对记录 SHA-256 为 `7bedde6417c0aa813b5293348ad8bbf69fd76e078a23cb38c692ca686289ca78` 和 `8ee5d8030b63ac206bca21e1d52fd2e74c79c29a2048509710169f64fb1a1997`。宽词典复测记录为 `af45dddd1fcbf8e3224c3637d72bcde3a1a26090a3aaf59cd7badade010a8d9d` 和 `566418fce5a0d806673175e0ca209845117ba869513eee59e8a678fb9766fde1`。

### 直接读取 Pack 中的形状

嵌入 Shapes 的目标发现、可达形状、属性和列表从 Pack 索引读取显式与推导事实的去重并集。主语和属性查找只解码匹配的词项。受控读取按 256 个物理候选检查期限和取消，包括被去重的具名图行。准备阶段和编译缓存发布前再次观察请求状态。准入回退按需构造有序图，以保留首条错误的顺序。要求完整数据图的原生约束走[直接构造原生图](#直接构造原生图)。

有多个焦点时，请求内复用完整的小对象范围。缓存最多 128 组主语与谓词查询，每个词项键最多 256 字节。范围入口先检查物理候选的上界，最多四行才保存去重结果。较大的范围继续按游标读取，停止后的部分范围不会写入缓存。该缓存随请求释放。外部 Shapes 沿用原有内存图索引与 schema 配置摘要。[入口提取证明](../src/engine/RoutesProof.lean)

以 `b987ea2` 为基线，候选为 `9effe75`。两版读取相同的四份冻结 Pack，使用同一 Linux 主机、Rust 1.95 Release 和单 Rayon 线程。两个逻辑核分别预热一对再交错七对，每次核对完整报告摘要。

| 场景 | 冷校验中位数，ms | 热校验中位数，ms | 进程峰值 RSS 配对差，KiB |
|---|---:|---:|---:|
| 单焦点基数 | 83.65 → 0.77 / 79.26 → 0.82 | 0.14 → 0.11 / 0.11 → 0.11 | −54,804 / −54,740 |
| 8,192 焦点基数 | 456.14 → 351.16 / 430.17 → 309.15 | 350.67 → 317.26 / 325.36 → 307.45 | −45,152 / −45,116 |
| 单焦点类约束 | 2,209.73 → 2,288.10 / 2,207.14 → 2,186.83 | 0.16 → 0.17 / 0.19 → 0.18 | +264 / +108 |
| 宽词典基数 | 6.68 → 3.98 / 6.54 → 4.13 | 2.82 → 2.73 / 3.07 → 3.14 | +168 / +92 |

请求新增堆峰值在单焦点两组从 71,354,500 降到 27,281 B，多焦点从 72,626,787 降到 21,198,288 B。单焦点完整进程耗时配对差为 −108.66 / −102.43 ms，包含 Pack 加载。类约束仍构造完整原生图，两组冷读方向不同。

停止对照使用同一个 8,192 焦点 Pack。5 ms 截止从入口到返回的中位数为 6.34 → 5.91 / 6.37 → 5.34 ms，发出取消到返回为 5.90 → 1.64 / 6.24 → 1.08 ms。28 对停止请求均无部分报告，后续重试的完整报告摘要一致。停止返回的新增存活堆中位数为 0 B。

错误实现对照覆盖仅显式图、跳过物理窗口检查和反转缓存上界。原生回归分别检查具名图中的 Shapes、仅由推导产生的基数约束，以及越过 600 个重复物理行前的取消和重试。两组配对记录的 SHA-256 为 `ea8d049ae61c362c8464c697b54091d3033e4cd4eb6af55b72d3595e2574b8b9` 和 `51a1c67fcc5408fcb4b833f3a9213744a7fe005dbf637955d7e6591e2827b29a`。

### 直接构造原生图

嵌入式类约束等需要完整 Rudof 图时，直接按 Pack 的 SPO 去重并集建图。嵌入式路径按已出现的词项 ID 保留解码结果，仅作具名图名称或从未使用的字典词项无需分配槽位。词项表随构建结束释放，完整原生图由原有缓存共享。外部 Shapes 的完整原生图沿用按 ID 索引的密集表。

受控构建在每 256 个物理候选前检查取消和期限，完成遍历后及发布缓存前再检查。停止时丢弃建到一半的图。缓存的后续使用者可以重新构建。原生回归覆盖仅由推导产生的类型、具名图重复行、第二个物理窗口内停止、构建完成前停止和成功重试。[入口提取证明](../src/engine/RoutesProof.lean) · [物理窗口证明](../crates/pack/src/v4/matching_kernel/SearchCostProof.lean)

以 `46dfcf7` 为基线，候选为 `c979f54`。同一台 Linux 主机以 Rust 1.95 Release 和单 Rayon 线程运行，两个逻辑核分别预热一对后交错七对。宽词典类约束样本含 262,150 个物理四元组，去重后六条三元组，仅用到 12 个词项。

| 冻结用例 | 冷校验中位数，ms | 热校验中位数，ms | 进程峰值 RSS 配对差，KiB |
|---|---:|---:|---:|
| 单焦点类约束 | 2,863.33 → 2,742.65 / 2,164.04 → 2,000.64 | 0.234 → 0.371 / 0.199 → 0.278 | −47,868 / −48,040 |
| 宽词典类约束 | 10.51 → 9.74 / 7.20 → 6.70 | 4.51 → 4.12 / 3.07 → 3.03 | −120 / +336 |

常规类约束的两组冷校验配对差为 −165.05 / −112.63 ms，完整进程耗时配对差为 −292.01 / −193.55 ms。请求新增堆峰值配对差为 −37,761,153 / −37,887,873 B。宽词典的请求新增堆峰值两组均为 29,372 → 28,085 B。独立的基线阶段探针在常规样本上观察到字符串图约 84 ms、词项解码与查表约 221 ms、查表并向 Rudof 插入三元组约 1.56 s。

三个基数对照的请求新增堆峰值逐对相同。全部 98 对核对了正常或重试后的完整报告摘要。常规类约束的 28 对 5 ms 截止或主动取消均无部分报告。每次停止返回时的新增存活堆均为 6,916 B。截止从请求入口到返回的中位数为 6.20 → 5.63 / 6.05 → 5.57 ms，发出取消到返回为 6.11 → 2.60 / 5.97 → 2.08 ms。

另用 `v4_native_stop` 的 32,768 条显式三元组验证外部 Shapes。两组各交错七对，均核对冷初始化截止、并发等待者截止及完整报告。重试耗时的配对差为 +11.37 / −6.09 ms，完整进程耗时配对差为 +19.52 / −4.13 ms，RSS 配对差为 +144 / +8 KiB。第二组在嵌入式对照和提取任务结束后运行。

嵌入式两组配对记录的 SHA-256 为 `a49bc8f4c666de4e65bae48f80fe47194d4869e5814e6ef2f6f0877f47da94b0` 和 `3f3152be00c9f58ca1548815a3897da66564af8e1c313d3fd435013bd7a00aac`。外部两组为 `7afabb58f8cae48044a9213bafb78fe807e57e1034aee984177cc7e4a890075c` 和 `7c7ece3fb68cb13512d151e917c7759e606836397353c0d9cbc1b064f1b1c45c`。

```sh
cargo build --locked --release --example v4_embedded_stop --example v4_native_stop
bin=${CARGO_TARGET_DIR:-target}/release/examples/v4_embedded_stop
external=${CARGO_TARGET_DIR:-target}/release/examples/v4_native_stop
d=$(mktemp -d)
"$bin" --build --with-class "$d/class.pack"
"$bin" --build --with-class --named-duplicates "$d/wide-class.pack"
"$bin" --complete --with-class "$d/class.pack"
"$bin" --complete --with-class "$d/wide-class.pack"
"$bin" --with-class "$d/class.pack"
"$bin" --cancel --with-class "$d/class.pack"
"$external" --build "$d/external-class.pack"
"$external" "$d/external-class.pack"
```

### 按焦点值读取类约束邻域

嵌入式节点形状和直接谓词属性形状可从 Pack 闭包读取值节点的 `rdf:type`，并为每种不同的类型读取一跳 `rdfs:subClassOf`。把这些实际存在的三元组加入本次焦点的原生图，继续由 Rudof 生成报告。无规则 Pack 上只验证已有的一跳子类关系。物化 Pack 可提供新增的类型和子类事实。具名图的重复物理行仍按闭包合并。

类型和子类的物理区间合计最多 4,096 行，具名图的重复行也占用这个额度。超额时丢弃局部图，按原路径构造或复用完整原生图。构建前、每 256 个物理候选前和交付前观察取消与期限。复杂路径、闭合形状和外部 Shapes 的类约束沿用完整原生图。第三方求值仍按原边界执行。[生产入口与类成员证明](../src/engine/ValidateProof.lean)

## Rust 输出字节上限

`Options.max_output_bytes` 可限制受控 SELECT、ASK、派生链的最终答案以及 SHACL 报告。额度按实际 JSON 字节计算，含头、标点、转义和闭合符。恰好 N 字节可交付，少一字节返回 `output_budget_exceeded` 和 `answer=None`。即使允许 SELECT 行数截断，最终前缀编码也必须放得下。

JSON 写出在每个 4 KiB 字节窗口边界、申请有界缓冲前及交付前检查取消与期限。该上限约束答案缓冲的容量请求，分配器占用、SHACL 报告对象、SPARQL 诊断、编码回调之间的工作和进程 RSS 需单独测量。CLI 的输出预算见 [Linux 进程入口](budget-policy.md)。

### 冻结报告对照

复跑示例用 8,192 条显式事实生成 Pack，固定 SHA-256 为 `c1bba7b850e342ac5d102bed44bf14fea32faa1ec70c70480a4d53e6646117a0`。每个焦点产生一条违规，消息包含 Unicode 和引号。完整 JSON 为 4,850,455 字节。示例逐条核对焦点顺序和消息，并单独输出原始摘要，以及排除 `source_revision` 和 `kernel_sha256` 后的报告摘要。

```bash
cargo build --locked --release --example v4_output_budget
bin=${CARGO_TARGET_DIR:-target}/release/examples/v4_output_budget
d=$(mktemp -d)
"$bin" --build "$d/report.pack"
"$bin" "$d/report.pack"
"$bin" --prepared "$d/report.pack"
```

默认模式测已加载 Pack 上的一次完整校验，以及以 64 KiB 为上限的一次校验。`--prepared` 先准备同一个报告，再比较完整编码后检查大小与写出时检查大小。堆峰值按相对测量开始的新增存活分配采集。

Linux 同核交错 15 对 Release 进程，每版先预热一轮。基线 `3ee20cf` 使用相同示例的两次受控校验，两次都完整序列化，第二次由示例检查报告是否超过 64 KiB。两版完整校验在排除上述两个内核身份字段后有相同的报告摘要 `f995c1dd8a9125cda1615f3f107ea2245820b839bd33563b006f14a9d46c1423`。

| 口径 | 耗时中位数 | 新增堆峰值中位数 |
|---|---:|---:|
| 完整请求，无上限 | 272.35 → 275.86 ms | 32,169,824 → 32,169,824 B |
| 热请求，64 KiB 拒绝 | 244.64 → 244.46 ms | 32,163,527 → 32,163,527 B |
| 已准备报告，无上限，仅写出 | 9.82 → 13.60 ms | 8,388,608 → 8,388,632 B |
| 已准备报告，64 KiB 拒绝，仅写出 | 8.09 → 0.54 ms | 8,388,608 → 65,735 B |

截停节省了超过额度的编码与答案缓冲。报告构造仍占据请求堆峰值，热请求的整体耗时没有观察到可分辨的变化。

### SHACL 汇总避免复制报告

报告直接接收已排序去重的违规数组与覆盖数组，外层结果直接接收整份报告。复用上面的 Pack，用 `v4_output_budget --report report.pack` 分别测首次校验和同一 Engine 上的第二次校验。报告阶段从违规排序开始，到外层结果完成为止。完整校验计入求值和报告，排除 Pack 加载与最终 JSON 字节写出。

对照 `a307ff7`，在 Linux 同核交错运行 15 对 Release 进程，每版先预热一次。基线使用相同示例的 `--report` 分支。完整输出排除内核身份字段后的摘要与上面一致，包含全部违规的顺序、内容和覆盖。

| 场景 | 汇总耗时中位数 | 完整校验耗时中位数 | 新增堆峰值中位数 |
|---|---:|---:|---:|
| 首次校验 | 99.76 → 34.79 ms | 272.16 → 210.59 ms | 32,169,800 B |
| 第二次校验 | 109.67 → 45.54 ms | 251.77 → 188.64 ms | 32,163,503 B |

两版峰值相同，去除的是校验后段的复制。另一次独立试验只缓存排序键，报告阶段的变化较小，首次与第二次校验的总耗时变化方向不同。

### SHACL 重复约束读取缓存

对相同 Shape 与焦点的已完成访问，节点、逻辑列表及限定值约束直接借用缓存判断是否有违规。首次访问仍按原深度和工作额度求值，转发违规的父级继续持有可独立标注的行。每次访问先检查请求停止状态。

在同一 Pack 上运行 `v4_output_budget --report --repeated report.pack`。每个焦点的 `sh:and` 列表两次引用同一个子 Shape，输出一条父级违规。基线 `6aa56f1` 加同一示例，Linux 同核各预热一次后交错运行 15 对 Release 进程。下表使用同一 Engine 上第二次调用的中位数，测量区间同前。

| 场景 | 求值耗时 | 完整校验耗时 | 新增堆峰值 |
|---|---:|---:|---:|
| 重复逻辑成员 | 215.57 → 187.65 ms | 262.75 → 230.96 ms | 27,543,900 B |
| 属性报告转发 | 129.69 → 128.00 ms | 174.08 → 170.35 ms | 32,163,503 B |

完整报告排除内核身份字段后的摘要两版一致。重复逻辑成员的摘要为 `b170d2f6ccca34ea030fc491a6fb118ced823bbd24c2e8bf47e352281f7a3384`。报告转发作为控制场景保留。整份缓存改用引用计数的候选在两种场景都多占用约 1.7 MiB 堆峰值。

### SHACL 报告排序复用缓冲

每次比较分别在两个复用缓冲中写入紧凑 JSON，再按 UTF-8 字节比较。锁定的 serde_json 用同一个紧凑序列化器实现原来的 `Value::to_string`，两个版本都使用稳定排序和相同的去重规则。单次比较前清空缓冲，容量可供下一次比较复用。

以 `d28c185` 为基线，使用同一个冻结 Pack，运行 `v4_output_budget --report report.pack` 及 `v4_output_budget --report --repeated report.pack`。在同一台 Linux 主机的两个逻辑核上分别预热一轮，每种场景交错九对 Release 进程。下表是请求热测的配对差中位数。完整校验计入报告构造，排除 Pack 加载和最终 JSON 编码。

| 场景 | 两核报告阶段差 | 两核完整校验差 |
|---|---:|---:|
| 属性报告转发 | −17.20、−13.88 ms | −27.73、−9.92 ms |
| 重复逻辑成员 | −12.35、−14.67 ms | −12.63、−11.42 ms |

所有成对报告的语义摘要相同，请求新增堆峰值相同，进程峰值 RSS 的各档配对差在 −72 至 +52 KiB。两批日志的 SHA-256 为 `385149aab3f35fb5cfec8961e6007785017d1509d1af89d9b0b8b08e7390fdec` 和 `4b6a2b62a297d44407d8bd8bfeae0848b058731bdd233b84f9e3b8d51fa6d4b7`。[比较器源码证明与反例](ap09-validation.md)

### SHACL 报告排序前后的停止检查

受控入口在求值状态释放后检查同一请求的取消令牌与期限。排序完成后复查，通过后才去重和装配报告。已停止时释放持有的违规行，随后返回空答案。排序内部仍可能延迟观察停止。

以 `fa6ba07` 为基线复用上述 Pack 和两种 Shapes。在 Release 诊断副本的求值结果移交后、排序返回后设置标记，分别在标记处触发真实请求的取消令牌。用同一个常驻 Engine 先进行一次完整校验，再执行该受控请求。两个逻辑核各预热一对后对每个 Shape 和阶段交错七对。下表是取消到返回的配对差中位数，两核按同一顺序给出。

| 触发位置 | 属性报告转发 | 重复逻辑成员 |
|---|---:|---:|
| 排序前 | −16.85、−13.00 ms | −15.85、−10.96 ms |
| 排序后 | −2.41、−2.26 ms | −3.54、−4.70 ms |

排序前触发的首次观察中位数从各档 32.03–34.28 ms 降到 0.025–0.027 ms。观察后的释放仍用 28.42–32.68 ms。两版共 112 次取消都无答案，生产版排序前触发的样本均跳过排序与去重，排序后触发的样本均跳过去重。28 对未取消的完整请求逐次核对语义摘要，新增堆峰值在所有档一致。两批诊断日志的 SHA-256 为 `b0213eff6a1260b375e40ec92c843c06ec9f8c5ca5fd5177d84b89bb10a9bad5` 和 `2ea3f40ce6de17882fcadf8ce8630ecca00b982e31a88dab174fea26ba45b6e7`。[生产证明与原生反例](ap09-validation.md)

用 `9aa5213` 在两个核上分段测量了排序前取消后的析构。两份原报告分别释放 122,881 和 147,457 次，累计布局字节为 9,732,096 和 7,421,952。将释放调用记入预留队列，再在同一请求中回收，析构遍历和收集耗时 3.72–4.92 ms，队列实际回收耗时 24.65–27.23 ms。直接析构各档中位数为 28.65–31.03 ms。两种计数方式得到相同的释放次数和字节，全部取消均无报告。

### SHACL 报告按焦点首字段比较

两行的 JSON 首字段都为字符串焦点时，先编码焦点。如果在任一编码结束前已经遇到不同字节，排序可直接使用这项比较。焦点相同、字段缺失或某一编码是另一编码的前缀时，按整行的紧凑 JSON 排序。继续使用稳定排序和原去重规则。[生产证明与反例](ap09-validation.md)

以 `9aa5213` 为基线，复用同一冻结 Pack。运行此前的 `--report` 和 `--report --repeated`，再以 `v4_output_budget --report --same-focus report.pack` 校验回退。回退用例含一个焦点及 4,096 条不重复的 SPARQL 违规，并逐条核对值和消息。两个 Linux 逻辑核分别预热并各交错九对 Release 进程，表中是热请求的配对差中位数。完整校验包括求值与报告构造，排除 Pack 加载和最终 JSON 字节写出。

| 场景 | 两核报告阶段差 | 两核完整校验差 |
|---|---:|---:|
| 属性报告转发 | −9.31、−9.03 ms | −9.48、−6.80 ms |
| 重复逻辑成员 | −6.47、−6.14 ms | −7.36、−23.25 ms |
| 同一焦点的 4,096 条违规 | +0.49、+0.36 ms | −1.95、−0.13 ms |

三份报告的每对语义摘要与新增堆峰值一致。进程峰值 RSS 的配对差在 −76 至 +268 KiB。两批日志 SHA-256 为 `fa0effc1c51d9393f177ded49ad3d0fea8678bd1b6b21290f73aeee1c2934cc7` 和 `92c773f4f4f705224626fa57338f3d935f4c8f17ae5474d76b65b4c531d9ecf1`。

### 受控 SHACL 保留紧凑违规行

受控校验在每个焦点返回后检查请求状态，再将符合条件的违规行保存为紧凑 JSON。提前编码采用保守的 4,096 字节和四层 JSON 上限。含数值、超宽或更深的行继续使用普通 JSON 值。混合比较先看可决定顺序的首焦点字段，再按需比较整行。结构去重保留普通校验的等价关系，包括正负零这类字节不同的数值。

最终报告将已编码的行直接交给既有的预算化写入器。输出上限仍按完整报告的物理字节检查。聚合在排序前后检查请求，提前编码也在每行前检查。受控报告的等额、少一字节与零额度在含两种行表示及重复解的原生用例中复验。排序中检查粒度沿用原合同。[生产源码证明](../src/shacl/WireReportProof.lean)

以 `aad69f2` 为基线，同一 Linux 主机固定 Rust 1.95 Release、单 Rayon 线程及同一个 8,192 事实 Pack。两版分别使用独立的 Cargo 目标目录。每个逻辑核、每个场景和阶段各预热一对并交错九对，计时从热请求入口到返回。以下为新版减基线的配对中位数，两个值对应两个逻辑核。

| 冻结报告 | 完整请求差，ms | 请求新增堆峰值差，B | 进程峰值 RSS 差，KiB |
|---|---:|---:|---:|
| 属性转发，8,192 行 | −10.05 / −13.98 | −4,757,947 | −592 / −640 |
| 重复逻辑成员，8,192 行 | −33.25 / −41.72 | −4,709,573 | −2,340 / −2,496 |
| 同一焦点的 SPARQL 约束，4,096 行 | −8.25 / −10.50 | −130,048 | −184 / −340 |
| 属性报告加 128 条约 32 KiB 的宽行 | −9.30 / −11.67 | −4,759,552 | −6,652 / −6,604 |

Pack 由 `v4_output_budget --build` 生成，SHA-256 为 `c1bba7b850e342ac5d102bed44bf14fea32faa1ec70c70480a4d53e6646117a0`。同焦点用例选择上述 Pack 上的 4,096 个值。混合宽度样本每隔 64 个焦点追加一份包含 400 次固定诊断消息的属性违规。完整输出在调用返回后只覆盖两个内核身份字段并直接散列字节，逐对核对摘要。进程 RSS 使用 Linux `wait4`，包含预热。

在收集结束时触发确定性取消，四份语料均不返回答案。属性转发与重复逻辑的释放次数分别减少 114,688 和 139,264 次，从取消到返回的配对中位数减少 13.43–15.75 ms。两份属性报告的请求总耗时随逻辑核出现不同方向的变化。同一焦点样本的取消总耗时配对差为 +0.31、+2.57 ms。

## 旧版 Pack 重放

[重放脚本](../tests/controlled_pack_replay.py)用指定 Writer 写入一份含五个具名图的 Pack，随后只读。Writer 自带的普通查询和待验 Reader 的普通、受控查询都与独立遍历结果核对。80 个用例包含环路、正反向路径、重复行、语言标签、关联可选列及空解。对于每个有消耗的算子，把上限调低一个单位，要求指定的停止原因、退出码 2，且标准输出为空。此处使用通用合成图，三视图及 SHACL 另见 [Writer/Reader 矩阵](../tests/pack_matrix.py)。

```bash
python3 -B tests/controlled_pack_replay.py --writer /tmp/ontokiln-before \
  --reader target/release/ontokiln
```
