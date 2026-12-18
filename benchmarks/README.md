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
- 先准备源文件，然后合并测量物化与索引构造，单独测量 Engine 初始化、保存、描述、原实例在场时带 Manifest 重载、首次及热查询、并发读取和校验。重载前后对照第一条链的路径、连接、排序和精确词项。核对全库推导计数。SHACL 先检查 n0，再校验所有 next 主体，目标数为每链 9 个。并发阶段含线程启动和同步。
- 每阶段开始、结束单独刷新 JSON 行。Linux 每 10 ms 采样进程 RSS，短暂峰值可能漏采，非 Linux 缺失项写 null。可选 `--rss-limit-mib 7150` 只用于 Linux 实验保护，采样达到阈值时记录 stop 并退出 3。它不是硬内存上限。仅退出 0 且最后一行含 `"status":"pass"` 表示验收通过。保留中途失败的最后阶段，不能把它当成成功样本。跨主机比较应另记 CPU、内存和容器限额。
