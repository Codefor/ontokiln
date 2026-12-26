# OntoKiln Pack v4 功能与性能回归基线

## 目标与原则

使用 **同一套冻结输入、同一套独立期望、一个 Release 构建与明确的计时边界** 验证编译、规则物化、Pack 保存/加载、SPARQL、SHACL 的正确性和速度。Pack v4 是唯一生产格式；历史 Full 的基线语料仅作为测试输入和正确性参考，不恢复 Full/SQLite 执行代码。

错误答案必须导致 CI 失败，性能数字只在确认答案正确后发布。公共 GitHub Actions 虚拟机负载会漂移，所以默认 CI 将延迟作为报告和趋势监控；严格速度门槛要求同一固定机器/同一环境进行重复 A/B。

## 测试分层

| 层级 | 输入与方法 | 硬判定 | 计时范围 |
|---|---|---|---|
| 单元/语义 | crates/pack、compiler、reasoner、shacl/engine 的 Rust 测试 | Pack 完整性、规则闭包、绑定语义、具名图、SHACL-SPARQL | 非性能基准 |
| frozen CLI | benchmarks/v4_baseline_regression.py，100K 与 1M | 原冻结生成器的显式/推导公式，七类 SPARQL 精确 RDF 解、Shapes 违规 | 每次 CLI 新进程与 Pack 重载 |
| resident 100K | benchmarks/v4_resident_baseline.py，1 次预热、3 次正式采样 | 同上，并验证编译前/后、持久化前/后的答案 | 每组请求复用同一实例，全量和单焦点的首次校验分别使用独立实例 |
| resident 1M | 同上，1 次预热、1 次采样，容量/正确性门禁 | 同上 | 记录单样本；不能由此计算 P95 |
| 生产本体 | 实际 Ontology TTL、Rule IR、SPARQL、SHACL 资产 | 独立 golden cases，视图、RDF 类型、完整 target 解析 | 单机固定 A/B，重复 3 次以上 |

固定生成器是 benchmarks/kernel_baseline.py 中的 `kernel-baseline-orders/v1`；每档包含十条 schema、每个记录十条事实、三条自定义正向规则、RDFS 层级/域/值域/短链。100K 的期望为 86,240 条推导事实，1M 为 862,490 条；**期望来自生成公式而不是从新引擎输出反推**。

每个 SPARQL 对答案的比较含变量列、RDF IRI/字面量类型、语言标签、数值词法、重复行和 ORDER BY 顺序；SHACL 检查四个 Shapes、目标集合大小以及负控制违规。发现任何不一致时整个性能报告失效。

## 常驻基准的时间边界

Rust example: examples/v4_resident_bench.rs。
- `compile_ms`：Source 内容摘要核验 + RDF 解析 + 词典构建 + Pack SPO/POS/OSP 索引。
- `materialize_ms`：规则准备、正向不动点求值、最终闭包组装；独立于 compile。
- `reasoner_init_ms`：从完成的 Pack 创建 Engine，不包含文件读取。
- `save_ms`：完整 Pack v4 写入、数据摘要/原子发布。
- `load_ms`：第一次读取、校验、解码与构造 Engine。供单焦点校验使用的第二次加载另计。
- `cold_after_load_ms`：首次读取该 Query 或首次 SHACL 校验（可能构建数据图/缓存）。
- `shacl_focused` 固定 ProbeShape 和单个目标节点，按下表区分实例状态。
- `hot.{query,shacl}.median_ms`：同一 Engine 对象预热后进行的 N 次实际请求；不重新 load_pack。
- `memory.*`：Linux `/proc/self/status` 的阶段 RSS / 高水位；macOS 阶段字段为 null，Python 使用 `/usr/bin/time -l` 记录整个 Rust 进程高水位到 `process_peak_rss_kib`。它们不等于 PSS。

**不要将 CLI 每请求 Pack 加载的查询时间与 resident 热查询时间相比较。不要将 Debug 与 Release 结果直接除法宣称优化收益。**

## 单焦点 SHACL 的计时边界

同一份 Pack 先后加载两次。第一次加载的实例执行查询和全量校验，随后执行一次单焦点对照并释放。第二次加载的实例只执行单焦点请求。每次都核对形状、目标节点、覆盖范围和违规数，预热和正式采样的结果必须与首次请求一致。

| `shacl_focused` 字段 | 比较指标 | 测量内容 |
|---|---|---|
| `after_full_ms` | `after_full.shacl_focused` | 全量校验之后的首次单焦点请求，可能复用已构建的数据图 |
| `load_ms` | `load.shacl_focused` | 为独立实例重新加载 Pack 的时间，单独记录 |
| `cold_after_load_ms` | `first.shacl_focused` | 独立实例收到的第一个请求，包含按需构图成本 |
| `median_ms` | `hot.shacl_focused` | 同一独立实例首次请求和预热之后，正式样本的中位数 |

Rust 原始报告和 Python 汇总报告均升级到 v2。旧版本 `shacl_focused.first_ms` 对应上表的 `after_full_ms`。跨版本比较会被拒绝，请使用同一版基准重新测量。此变更仅涉及基准报告，Pack v4 和生产接口保持不变。

本套件的外部 `ProbeShape` 通过 `rdf:type` 和 `sh:hasValue` 检查一条推导类型，直接读取 Pack 索引。外部 Shapes 的[单焦点属性值约束](query-control.md)可委托 Rudof 校验临时图。需要完整数据的原生约束才从 Pack 的去重闭包直接构建原生图，按词项 ID 解析，并沿用同一实例的只读缓存。嵌入式 Shapes 仍从数据图读取形状定义。Pack 上的 SHACL-SPARQL 直接借用去重闭包作为默认图，具名图对这些约束不可见。独立 `Graph` 上的 SPARQL 按需构造 RDF Dataset。

这里的“冷”指引擎实例尚未执行过校验。进程、内存分配器和文件系统页缓存仍可复用。Linux 上用 `memory.before_validation` 与 `after_first_full`、`before_focused` 与 `after_first_focused` 查看首次校验前后进程的驻留量。高水位覆盖整个进程，不能据此分摊每个实例或某个缓存的内存。

### 外部单焦点 SHACL-SPARQL 的共享 Pack 对照

冻结 Pack 包含 100,000 个不同三元组和一条跨图重复物理行。约束要求在默认图中恰好命中一条事实，同时具名图查询返回空。每次报告均须包含一个目标和一条指定违规。以 `dc62160` 为基线，在同一 Linux 核交错执行 15 对 Release 进程，各自先预热一个进程。每个进程加载相同 Pack 后，执行一次首次校验与三次热校验。对照用的 Pack SHA-256 为 `3db6cddbd20d30a271809cd81e96f67379d2b27188b043d9dff63d368cce1f3b`。

| 中位数 | 基线 | 借用 Pack |
|---|---:|---:|
| 首次校验耗时 | 617.87 ms | 1.92 ms |
| 热校验耗时 | 555.52 ms | 0.173 ms |
| 热校验期间的新增堆峰值 | 106,210,955 B | 24,192 B |
| 首次校验结束后额外保留的堆 | 10,125,194 B | 5,186 B |
| 整个进程的 RSS 峰值 | 141,396 KiB | 24,688 KiB |

请求计时从 `validate` 入口到 Rust 返回报告，包含请求内的 Shape 准备和查询求值。堆峰值以每次请求前的存活分配为基线。RSS 由 Linux `wait4` 读取，包含 Pack 加载。此样本衡量单点索引探测省掉的整图复制成本。扫描型约束和 Rudof 全图校验需要各自的测量。

在两个源码工作区用相同的 [example](../examples/v4_shacl_sparql.rs) 运行 `cargo build --release --locked --example v4_shacl_sparql`。基线只需加入 example 源文件。随后用同一可用 CPU 运行：

```sh
taskset -c 0 python3 -B benchmarks/v4_shacl_sparql.py \
  --before /path/to/baseline/v4_shacl_sparql \
  --after target/release/examples/v4_shacl_sparql --pairs 15
```

## 可复现命令

```bash
cargo fmt --all --check
cargo clippy --workspace --all-targets --locked -- -D warnings
cargo test --workspace --locked

cargo build --release --locked --example v4_resident_bench

# 常驻热查询、常驻 SHACL：100K 3 样本
python3 -B benchmarks/v4_resident_baseline.py \
  --facts 100000 --samples 3 --warmups 1 \
  --binary target/release/examples/v4_resident_bench \
  --output target/v4-baselines/100k.json

# 100 万事实与 862,490 条完整推导事实
python3 -B benchmarks/v4_resident_baseline.py \
  --facts 1000000 --samples 1 --warmups 1 \
  --binary target/release/examples/v4_resident_bench \
  --output target/v4-baselines/1m.json

# 同机前后对比，必须是同一生成器、规模和查询集；只有
# 在固定机器和明确容忍度下才启用 hard regression gate。
python3 -B benchmarks/v4_resident_baseline.py \
  --facts 100000 --samples 3 --warmups 1 \
  --binary target/release/examples/v4_resident_bench \
  --output target/v4-baselines/100k-after.json \
  --compare target/v4-baselines/100k.json
```

可选使用 `--max-regression-ratio 1.25` 在控制宿主上拒绝超过 25% 的耗时回退；GitHub 公共 Runner 默认只报告性能数字，不按绝对时延硬拒绝。CI 运行结果存放于 GitHub Actions `v4-resident-benchmark` 工件，含完整 JSON，包括各样本、基线身份、内核阶段时间、冷/热时延、目标数量和 RSS。

## 同机比较检查

Rust 基准拒绝 Debug 或未优化的构建，记录 Cargo profile / 优化等级、真实编译器、target、代码 SHA 和内核摘要。Python 报告另记录二进制 SHA-256、宿主身份摘要（不保存主机名）、OS/架构/CPU 数量、线程数、采样和预热次数。

`--compare` 要求以上环境、生成器、源摘要（包含 SPARQL 文本、查询 View 和 SHACL Shapes 内容）、规模、规则数和查询集一致；代码 SHA / 二进制摘要允许变化，用于比较不同实现。缺少环境字段的报告必须重新生成。比较 JSON 同时保存编译、物化、保存、加载、每项首次/热查询、SHACL 首次/热校验的比值；不只检查热查询。低于毫秒的单次计时更容易受噪声影响，默认不设置速度门槛。CI 的同二进制重复运行只验证比较合同，并非不同引擎提交间的性能回归证明。启用回归门槛时，如有指标超限，输出报告标记为 FAIL，进程以非零状态退出。

## 固化观测样本

历史 CI 的原始指标摘要随仓库保存在 [v4-baseline-observations.json](../benchmarks/v4-baseline-observations.json)，记录 100K/1M 的解析、物化、保存、加载、常驻查询、SHACL 全目标与单 focus 测试数据，并保留每组 GitHub Actions run ID、精确代码提交和测量边界。完整 JSON golden 报告保存在对应 run 的 v4-resident-benchmark artifact；这些公共 Runner 观测不是跨机器比较的速度门槛。

## 历史参考值与已知问题

2026-11-13 的固定 Full 46e0fb5 Release 1M 语料中，编译中位 8.767 秒，规则物化中位 11.046 秒（不同内核和机器，不能直接比较）。新的 Pack v4 在另一个 GitHub Runner 的相同生成器中：1M Build + Save 6.951 秒（另一次 9.908 秒），推导 862,490 条且七类查询结果正确。优化最长索引绑定前的 1M join / aggregate 为 3.254 / 30.353 秒，优化后单次 CLI 分别为 0.421 / 0.606 秒；仍然包含 Pack 重载并受 Runner 负载影响。这些结果作为历史审计证据，不是固定性能承诺。

相关：benchmarks/kernel-baseline/46e0fb5-scaling.md、benchmarks/v4_baseline_regression.py、tests/v4_scale.rs、docs/core-v4.md。适配 Prompt：docs/adapters/faas-codex-prompt.md 与 docs/adapters/local-codex-prompt.md。

## 性能优化纪律

1. 先固定用例和预期并得到优化前 JSON。
2. 定位高成本阶段：词典/规则物化、Pack 读取、索引 join、SHACL 数据图构造与本地 SPARQL。
3. 小范围修改并证明完整 RDF 语义不变；绝不为了“更快”缩小 SHACL focus、忽略规则、裁剪变量或静默丢弃中间结果。
4. 同机重复运行优化后 JSON，检查 `--compare` 输出；保留所有回退和未通过测试，不能选择性汇报最快样本。
5. 如果只是公共 CI 噪声，在报告中注明，避免从单次读数推断加速比。
