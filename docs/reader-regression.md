# 同一 Reader 中的中止、校验与联接回归

从仓库根目录运行。合成 Pack 默认含 12,460,000 条显式四元组，19,830 个背景槽位各自连接 100 个证据节点，其中 17,000 个槽位另有规则。词典复用率较高。背景行没有来源文档，五个校验焦点保留原文档。该样本用于测量读取，不能据此推算其他数据集的编译或内存成本。

```bash
cargo build --release --locked --bin ontokiln --example v4_reader_fixture --example v4_resident_stops
bin=target/release
data=tests/fixtures/bound_slot
export ONTOKILN_READER_PACK=target/reader.pack
"$bin/examples/v4_reader_fixture" --pack "$ONTOKILN_READER_PACK"
```

## 中止后是否还有请求分配

每种模式单独启动一个进程。每进程只加载一次 Pack，预热 10 轮，再记录 40 轮。必须在扫描开始后中止、没有答案，并在每轮通过同一 Reader 的独立 ASK。扫描预算固定行数。外部线程按存活分配量触发取消，调度可能使实际扫描行数略有波动。跨版本比较时用 `scan_rows` 校准中止位置。

```bash
probe() {
  "$bin/examples/v4_resident_stops" --pack "$ONTOKILN_READER_PACK" \
    --query "$data/stop.rq" --check "$data/check.rq" --analyze \
    --warmups 10 --rounds 40 "$@"
}
probe --scan-rows 700000 > target/scan.jsonl
probe --cancel-bytes 114760000 > target/cancel.jsonl
```

每条记录在释放应答和取消令牌后采样。比较首尾、最大值及变化趋势。再去掉函数中的 `--analyze`，在新进程中重复两组并单独记录。计划统计也会影响分配顺序，即使扫描行数和存活字节相同，空闲页能否归还也可能不同。

- `live_bytes` 是 Rust 全局分配器尚未释放的请求字节总数，包含常驻 Pack 和程序自身。它不计分配器内部开销及外部库直接分配的内存。`live_delta` 相对预热后第一轮，`peak_extra_bytes` 相对本轮起点。
- Linux 上 `rss_kib` 来自进程 VmRSS，`loaded_rss_kib` 在正式负载前测量。分别观察首次扩容和预热后的变化。其他系统可能为 null。
- Linux glibc 可加 `--trim-at-end`。它只在最后一轮之后调用一次进程级 `malloc_trim(0)`，向标准错误输出前后 RSS。若存活分配稳定且空闲页能归还，这支持分配器保留的解释。引擎不会替宿主执行此操作。

## 区分缓冲扩容与中止清理

```bash
cargo test --release --locked --test v4_scale -- --ignored --exact reader::repeated_buffers --nocapture
```

[七组公开查询](../tests/scale/reader.rs)共用上面生成器的默认数据。测试自行建 Pack，每组单独启动进程并加载一次，使用 asserted 视图，关闭 analyze。预热 10 轮，再执行 40 轮。每轮检查状态、扫描数和峰值缓冲行数，中止必须没有答案，完成必须返回预期数量的解。每轮再用同一 Reader 验证 ASK 为真。

| 负载 | 扫描预算 | 峰值缓冲行 | 预期 |
| --- | ---: | ---: | --- |
| ASK 空跑 | 1 | 0 | true |
| 大缓冲联接完成 / 截停 | 180000 / 179999 | 179999 | 一行 / 无答案 |
| 小缓冲联接完成 / 截停 | 180000 / 179999 | 2 | 一行 / 无答案 |
| 笛卡尔积 COUNT 截停 | 180000 | 180001 | 无答案 |
| ORDER BY 截停 | 180000 | 180000 | 无答案 |

子进程在第 11 和 50 轮释放响应后暂停，父进程用 `ps` 读取 RSS（KiB），在 macOS 上另调用 `vmmap -summary -pages`，保留大块分配统计。比较第 50 轮减第 11 轮的 RSS、`live` 和 `MALLOC_LARGE (empty)` 驻留页数，注意页数需要按所在主机的页大小换算。系统工具不可用时只能判断已采集的指标。相同条件下完成和截停都增长时，先检查缓冲规模与分配器保留。不能用临时峰值代替 RSS。

`live` 为释放后的存活字节，`peak` 为当轮临时分配峰值，`largest` 是该次查询中单笔分配或重分配的最大请求字节数，对应单独探针的 `largest_request_bytes`。这组固定输入每轮检查单笔申请不超过 64 KiB，捕捉重新引入整块大数组的回归。此阈值只适用于这些查询，RSS 和页分类只作为环境观测。受控笛卡尔积和排序使用每段 512 项的行头或索引，目录仍随段数增长，行内绑定和其他算子也仍会分配内存。

## 单焦点校验

```bash
"$bin/ontokiln" validate --pack "$ONTOKILN_READER_PACK" \
  --shapes "$data/shape.ttl" --shape '<urn:example:SourceShape>' \
  --focus '<urn:example:number>' --provenance --analyze
cargo test --locked --test v4_shacl logical_datatype_branches
```

字符串与 anyURI 通过。空串违反 `sh:minLength`，整数违反 `sh:or`，IRI 同时违反 `sh:nodeKind` 和 `sh:or`。新加载的 Reader 应报告零次完整原生构图。原生测试在另一实例上用依赖类型关系的约束预先构造全图，逐焦点比较完整报告、覆盖和来源。跨版本核对时另行核验构建身份。对照旧实现可先用 `--facts 1000000 --slots 8000` 生成小样本，避免旧实现的全图内存开销。

## 初始绑定和宽联接

```bash
cargo test --locked --test v4_bound_slot
cargo test --release --locked --test v4_bound_slot field_entry_large_pack -- --ignored --nocapture
```

两份查询均用 asserted 视图和相同的五个 RDF 词项绑定。预期 `$.total` 返回 total，`$.missing` 无解，空串回退到 wire。大样本按 2,000,000 行缓冲预算执行，并单独限制扫描量和峰值。小样本另查未绑定列、语言标签、整数原始词法、冲突状态和去掉 DISTINCT 后的重复行。优化器只改变同一组内的起始模式，不跨过 OPTIONAL 或 BIND 移动过滤表达式。
