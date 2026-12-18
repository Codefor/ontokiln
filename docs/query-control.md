# 受控查询（实验性 SDK 适配器）

针对已完成物化的 Pack v4，在本地 SELECT / ASK 上选择开启。沿用现有准入、参数、VALUES、初始 RDF 绑定、列投影、图和视图语义。每次调用有独立的统计与停止状态。既有 API 和 Pack 格式不变。

- 正例：三行 SELECT 恰好允许三行时返回完整三行，包括重复行。只允许两行时，确认存在第三行才算超限。仅当调用方显式允许时交付标为 Truncated 的前缀。
- 反例：COUNT 虽只输出一行，扫描超过预算时也不能交付计数。取消、超时、超预算和求值失败不交付答案。空 SELECT 和 ASK false 是完整答案。
- 这是新的接入实验。已有 Q1–Q4 证明不覆盖计时器、计数器、取消信号、优化器或统计树。用原生入口回归核对这些适配行为。

## CLI

```bash
ontokiln query --pack graph.pack --query task.rq --view closure \
  --analyze --timeout-ms 2000 --max-scan-rows 1000000 --max-rows 1000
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
| status | complete、truncated、timed_out、cancelled、scan_budget_exceeded、result_budget_exceeded、failed |
| elapsed_ms | 从参数和查询准入到投影、可选诊断结束，排除 Pack 加载 |
| scan_requests / scan_rows | Dataset 的模式扫描和具名图枚举次数、实际交付的行数。不同扫描重复计费。拒绝超限行前会多探测一行。底层索引跳过或合并的物理行不计入 |
| solution_rows | 已序列化的 SELECT 行数，失败时仅用于诊断，答案已丢弃 |
| explanation | 仅 analyze 开启。执行后的优化计划树、各节点结果数和包含子节点的时间，不能相加。中止时为部分统计。移除绑定样本和没有计量来源的字段，计划文本仍可能包含输入常量 |
| error | 普通执行失败的错误信息 |

取消和超时为协作式，在准入前、准备求值时、Dataset 取行和词项转换时、消费结果时、交付前检查。首次观察到停止后整次请求失败。分析会实际执行查询并产生额外开销。长时间不返回控制权的解析、单次索引调用、纯内存排序或连接仍可能延后停止。扫描预算不能约束全部算子中间行、字节数或内存峰值。
