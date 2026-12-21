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
