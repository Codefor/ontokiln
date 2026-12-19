# OntoKiln Pack v4 基线

当前可执行性能测试只针对 **Pack v4 全内存引擎**：

```bash
cargo build --release --locked --bin ontokiln --example v4_resident_bench
python3 -B benchmarks/v4_resident_baseline.py \
  --binary target/release/examples/v4_resident_bench \
  --facts 100000 --samples 3 --warmups 1 \
  --output target/v4-baselines/100k.json
python3 -B benchmarks/v4_resident_baseline.py \
  --binary target/release/examples/v4_resident_bench \
  --facts 1000000 --samples 3 --warmups 1 \
  --output target/v4-baselines/1m.json
```

[详细功能/性能基线合同](../docs/v4-baseline.md) · [机器可读历史观测](v4-baseline-observations.json) · [冻结语料回归](v4_baseline_regression.py)。

基线使用 `kernel_baseline.py` 中冻结的 `kernel-baseline-orders/v1` **输入生成器与独立正确性预期**。此历史脚本保留原生 Full/API 部分仅供审计；其旧执行入口不能用于现行 Pack v4。功能结果错误立即阻断性能发布；常驻热查询与每请求 CLI 加载不能混测。公共 CI 虚拟机仅报告，不设置不合理的延迟绝对门槛。

## 同一 Pack 上的校验与排序峰值

用 Linux、Python 3.11+ 和两个 Release CLI。基线需支持受控查询。候选版还需支持 `--max-buffered-rows`。

```bash
RAYON_NUM_THREADS=1 python3 -B benchmarks/v4_operator_memory.py \
  --before /tmp/ontokiln-before --after target/release/ontokiln \
  --nodes 50000 --width 1000 --limit 4096 --samples 5
```

基线只写一次 Pack。跨文件 Shapes 校验单焦点和全部目标，核对目标数、指定违规及去除内核身份后的完整报告。无扫描查询对两个 VALUES 的乘积排序，核对首行。候选版另测在开始排序前耗尽缓冲额度的情况，要求退出 2 且无答案，单列统计。各项预热一次后交替测量，记录每次独立进程的墙钟时间和 wait4 峰值 RSS（KiB），含启动及加载。小进程的读数可能受启动时继承的内存影响。缓冲条目数和进程 RSS 应分别解读，常驻校验另用上面的基准。

## 历史研究档案（不支持当前 CLI）

以下文件是特定版本与特定主机的原始实验资料，保留供横向分析，不属于 Pack v4 的可执行测试合同，也不代表当前性能：`kernel-baseline/`、`kernel-20261113.md`、`shacl-sqlite-20261113.md`、`shacl-query-sqlite-20261113.md`、`shacl-bind-joins-20261113.md`、`indexed-queries-v3.md` 以及历史 `business_baseline.py` 和相关 Python 测试。不得重建 Full、SQLite、Pack v3 或旧 HTTP 服务来运行这些档案。

业务真实库应通过 OntoKiln Library 的 `OntologyEngine` 统一适配，并从真实 RDF/Rules/Shapes/SPARQL 资产生成相同的黄金答案及 Release 计时记录。

## 按显式事实数扩容

新增独立的 `v4-chains/v1` 合成探针。固定负载后可以增加机器资源。线程数、并发读者、RSS 保护线分别设定，未指定保护线时不限制 RSS。大规模运行请把 TMPDIR 指向有足够空间的磁盘目录。

```bash
cargo build --release --locked --example v4_capacity
for n in 1000000 10000000 30000000 100000000; do
  RAYON_NUM_THREADS=8 target/release/examples/v4_capacity \
    --facts "$n" --readers 4 > "capacity-$n.jsonl" || break
done
```

- 每个节点 100 条显式事实，每十个节点组成一条链。非末尾节点有一条 next、99 条 ref，末尾有 100 条 ref。引用按环上偏移生成。两条 Datalog 规则计算 next 的传递闭包，每条链独立预期 45 条 reach。用 `--plain` 关闭两条规则，复用同一输入。该分布复用大量词项，不能代表高词典基数或高规则扇出。
- 先准备源文件，保留物化与索引构造总计并用 `phase_start` / `phase_end` 分开记录规范化、物化和压缩建索引的耗时与 RSS。单独测量 Engine 初始化、保存、描述、原实例在场时带 Manifest 重载、首次及热查询、并发读取和校验。重载前后对照第一条链的路径、连接、排序和精确词项。核对全库推导计数。SHACL 先检查 n0，再校验所有 next 主体，目标数为每链 9 个。并发阶段含线程启动和同步。
- 启用规则时，选取均匀分布的至多 101 条链，从首节点到末节点解释 `reach`。每次检查 18 步证据、九条原始边和来源文件摘要。单列准备、首次解释和首次重放。其余不同目标复用同一解释器，分别报告反查和重放的 P50/P95 纳秒数，排除生成目标、额外核对和 JSON 输出。固定九跳不代表长链和高扇出表现。
- 默认 `overlapping_reload` 在重载时保留旧引擎。`--serial-reload` 在保存后释放旧引擎，仍执行完整的描述和 Manifest 联验。`--resident-only` 只验收构建、内存查询和 SHACL，跳过所有持久化与重载检查。两选项互斥。最后一行的 `scope` 表示实际验收范围。
- 每阶段开始、结束单独刷新 JSON 行。Linux 每 10 ms 采样进程 RSS，短暂峰值可能漏采，非 Linux 缺失项写 null。可选 `--rss-limit-mib 7150` 只用于 Linux 实验保护，采样达到阈值时记录 stop 并退出 3。它不是硬内存上限。仅退出 0 且最后一行含 `"status":"pass"` 表示验收通过。保留中途失败的最后阶段，不能把它当成成功样本。跨主机比较应另记 CPU、内存和容器限额。

### v4-chains/v1 首轮观测

开发构建，Rust 1.95.0 Release，Linux 可见 9 个逻辑 CPU、约 9.7 GiB 内存。使用磁盘临时目录、8 个 Rayon 线程、4 个并发读者、7150 MiB 进程保护线。下表为单次观测，时间单位为秒。对照期间还增加了并发阶段的线程同步和保护线退出清理。三轮对照只用于评估 SHACL 阶段，既有百万冻结基准另跑。

| 显式事实 | 推导事实 | 源准备 | 物化及索引 | 保存 | 新旧共存重载 | SHACL 全目标 | 采样峰值 MiB |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 1000 万 | 45 万 | 1.76 | 13.37 | 0.79 | 1.31 | 1.97 | 1537 |
| 3000 万 | 135 万 | 3.96 | 39.65 | 3.42 | 5.02 | 7.94 | 4104 |
| 1 亿 | 未完成 | 12.57 | 触发保护线 | — | — | — | 7154 时停止 |

在 100 万显式事实上交替运行 3 轮，首次单焦点检查的完整图耗时为 4653、4275、6098 ms，按焦点供图为 0.566、0.656、0.723 ms。进程采样峰值中位数从 1096 降到 144 MiB。紧接着的全目标检查受益于已经构建的完整图，耗时分别为 241、216、248 ms 和 456、183、643 ms。**按焦点供图后这一步的中位数上升**，应单独跟踪多次全目标校验的成本。1000 万显式事实对照组在首次单焦点构图时触发保护线。以上仅适用于本测试的直接谓词数量约束。

### 固定谓词规则与扁平来源列的复测

对照版本 `f68db6c`。同一台 Linux 机器、Rust 1.95 Release、8 个 Rayon 线程、4 个读者，100 万条显式事实各跑三次，按旧新、新旧、旧新顺序交替。物化和索引的总计仍含规范化。下表为中位数。

| 指标 | 对照 | 本次 |
|---|---:|---:|
| 物化与索引耗时 | 926.18 ms | 299.50 ms |
| 物化与索引阶段 RSS 采样峰值 | 134.95 MiB | 62.23 MiB |
| 保存 | 111.76 ms | 103.79 ms |
| 保留旧引擎时的 Manifest 重载 | 127.20 ms | 177.84 ms |
| 全目标 SHACL | 177.34 ms | 192.41 ms |

重载和全目标 SHACL 的中位数上升。读取器和校验器在这次对照中没有改动，三轮数据不足以定位波动来源。两版的百万档六份 Pack 摘要一致。1000 万和 3000 万档的 SHA-256 也与首轮逐档相同。该语料只有 0.9% 的输入行是 next。变量谓词规则仍会索引全量输入，此处的优化幅度不能外推至 RDFS 或高扇出规则。

以下是同机单次容量观测，时间单位为秒。亿级运行指定 `MALLOC_ARENA_MAX=2 MALLOC_TRIM_THRESHOLD_=131072`，期间同机还运行了部分回归，不能据此推断独占机器的吞吐。

| 显式事实 | 推导事实 | 源准备 | 规范化 | 规则物化 | 压缩与建索引 | 构建阶段峰值 MiB | 检查范围 |
|---:|---:|---:|---:|---:|---:|---:|---|
| 1000 万 | 45 万 | 1.96 | 0.12 | 2.32 | 2.25 | 761 | 重叠重载 |
| 3000 万 | 135 万 | 3.82 | 0.41 | 7.18 | 6.56 | 2014 | 重叠重载 |
| 1 亿 | 450 万 | 16.55 | 2.19 | 31.79 | 22.82 | 5849 | 内存路径 |

亿级 `--resident-only` 验证了 10 轮求值、1.045 亿条闭包、路径连接与排序、4 个并发读者、推导计数和单焦点、90 万个目标的 SHACL，后两项分别为 4.14 ms 与 24.37 s。另跑 `--serial-reload` 时，进程在保存阶段被系统终止。此时内存 Pack 与完整编码缓冲区共存，精确预分配仅消除扩容，串行重载也只减少保存后的重叠。该机器尚未验证亿级制品交付。
