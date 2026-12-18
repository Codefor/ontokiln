# 受控查询（实验性 SDK 适配器）

针对已完成物化的 Pack v4，在本地 SELECT / ASK 上选择开启。沿用现有准入、参数、VALUES、初始 RDF 绑定、列投影、图和视图语义。每次调用有独立的统计与停止状态。既有 API 和 Pack 格式不变。

- 正例：三行 SELECT 恰好允许三行时返回完整三行，包括重复行。只允许两行时，确认存在第三行才算超限。仅当调用方显式允许时交付标为 Truncated 的前缀。
- 反例：COUNT 虽只输出一行，扫描超过预算时也不能交付计数。取消、超时、超预算和求值失败不交付答案。空 SELECT 和 ASK false 是完整答案。
- 这是新的接入实验。已有 Q1–Q4 证明不覆盖计时器、计数器、取消信号、优化器或统计树。用原生入口回归核对这些适配行为。

## CLI

```bash
ontokiln query --pack graph.pack --query task.rq --view closure \
  --analyze --timeout-ms 2000 --max-scan-rows 1000000 --max-rows 1000 \
  --max-plan-rows 4000000 --max-join-candidates 2000000 \
  --max-path-steps 500000 --max-sort-comparisons 2000000
ontokiln validate --pack graph.pack --shapes roots.ttl --shapes constraints.ttl \
  --shape '<urn:Shape>' --focus '<urn:node>'
```

不加新查询选项时沿用原调用。启用任一选项时，标准输出只交付 SPARQL Results JSON，标准错误输出一条 JSON 报告。受控请求失败退出 2，无答案。读取 Pack、RQ 文件和 CLI 解析失败仍走原错误路径。仅使用 `--max-rows N --allow-truncation` 时允许返回前 N 行和 `truncated`，退出 0。没有稳定排序时前缀可能变化。ASK 不受 SELECT 输出行上限影响。

`validate` 可重复传入外部 Shapes 文件和根 Shape，先加载全部文件，再选根和焦点。文件内的匿名节点各自独立，跨文件链接应使用 IRI。省略焦点时按目标声明选取，显式焦点会覆盖目标选择。外部 Shapes 中的简单正向谓词若只有原生 minCount / maxCount 约束，可将索引已取出的当前焦点的值交给原生校验器。这个临时图不进入共享缓存。混合原生约束、复杂路径等保留原有通路。存在完整原生图时优先复用它。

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
    max_rows: Some(1000),
    analyze: true,
    ..Options::default()
};
let cancel = limits.cancellation.clone(); // 可交给另一线程调用 cancel.cancel()
let response = controlled::query(&engine, text, View::Closure, &limits);
if response.report.status == Status::Complete {
    consume(response.answer.unwrap());
}
```

另有 `controlled::query_bound`，参数与 `OntologyEngine::query_bound` 一致，末尾追加 `&Options`。令牌克隆共享取消信号，每个独立请求创建新令牌。派生 Overlay 链暂未接入。

| 字段 | 口径 |
|---|---|
| status | complete、truncated、timed_out、cancelled、scan_budget_exceeded、plan_budget_exceeded、join_budget_exceeded、path_budget_exceeded、sort_budget_exceeded、result_budget_exceeded、failed |
| elapsed_ms | 从参数和查询准入到投影、可选诊断结束，排除 Pack 加载 |
| scan_requests / scan_rows | Dataset 的模式扫描和具名图枚举次数、实际交付的行数。不同扫描重复计费。拒绝超限行前会多探测一行。底层索引跳过或合并的物理行不计入 |
| plan_rows | 每个执行计划节点成功交付的元组数之和，同一行经过多层分别计量。包含聚合输入和根节点 |
| join_candidates | 笛卡尔积、哈希连接、可选连接和 MINUS 检查的候选对，含不匹配的候选。索引绑定、循环左连接和 LATERAL 按启动的关联探测计量 |
| path_steps | `*` 和 `+` 传递闭包产生的初始项和后继项，在去重前计量。可含零长度起点。普通谓词、固定长度序列及无需展开的短路分支由扫描和计划行反映 |
| sort_comparisons | ORDER BY 比较两行算一次，与排序键个数无关。排序键的求值、收集行和移动行不计入比较次数 |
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

取消和超时为协作式。检查点覆盖准入前、求值准备、Dataset 取行和词项转换、计划节点、连接候选、传递路径、排序比较与分批移动、结果消费和交付前。解析和优化、单次表达式或索引调用、分配和释放仍可能延迟返回。哈希桶、聚合状态、路径去重集合和排序输入仍可能驻留内存，工作量上限不保证峰值字节数。

受控排序对已有序或严格逆序的输入只比较相邻行，其他输入使用两个行索引数组，额外空间约为每行两个 `usize`。比较时可直接退出，等键保留输入顺序。普通入口保留原排序实现。需要按序比对、分页或稳定前缀时，查询应包含能消除并列的排序键。开启诊断还会执行逐节点统计。原生平台使用单调时钟记录执行时长，不改变 SPARQL NOW()。

[回归用例](../tests/v4_controlled.rs)覆盖预算边界和答案。[同机对照脚本](../benchmarks/v4_query_control.py)接受两个支持受控查询的 Release CLI。共用一个 Pack，先核对完整结果、超限退出码和空输出，再交替测量超时、只计量、计量加诊断。脚本保留每次实际状态及查询耗时，按状态分开统计中位数，快速机器可能在截止前完成。可加 `--stress 80` 交替尝试 30 到 120 ms 的截止时间。旧版比较器在超时后读取不到词项，可能触发标准排序的全序断言。脚本只在基线侧把该特定崩溃记为 `baseline_sort_panic`，候选侧任何崩溃直接判失败。比较停止延迟时只使用确实超时的样本，并用候选版的比较数判断是否已进入排序。

```bash
python3 -B benchmarks/v4_query_control.py --before /tmp/ontokiln-before \
  --after target/release/ontokiln --samples 5 --timeout-ms 80
```

## 旧版 Pack 重放

[重放脚本](../tests/controlled_pack_replay.py)用指定 Writer 写入一份含五个具名图的 Pack，随后只读。Writer 自带的普通查询和待验 Reader 的普通、受控查询都与独立遍历结果核对。80 个用例包含环路、正反向路径、重复行、语言标签、关联可选列及空解。对于每个有消耗的算子，把上限调低一个单位，要求指定的停止原因、退出码 2，且标准输出为空。此处使用通用合成图，三视图及 SHACL 另见 [Writer/Reader 矩阵](../tests/pack_matrix.py)。

```bash
python3 -B tests/controlled_pack_replay.py --writer /tmp/ontokiln-before \
  --reader target/release/ontokiln
```
