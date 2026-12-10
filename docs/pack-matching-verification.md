# Pack v4 索引验证

`PackV4::matching` 通过 SPO/POS/OSP 索引缩小扫描范围。这组检查以不读取索引的逐行扫描为规格，验证索引查询返回相同的行，不漏、不多、不重复，返回的四元组也与原行一致。它不要求返回顺序一致。

固定样例包含四个四元组，覆盖物理默认图、两个具名图，以及同一个 SPO 分别存在于两个图的情况。原生测试对 16 个显式位图逐一调用 Pack 校验，再以 S、P、O、G 各 8 种选择和三个视图对照扫描，共 196,608 次。

## 运行

仓库原生测试不依赖 Kani。

```bash
cargo test --locked -p ontokiln-pack --lib v4::matching_verification::
```

[Kani](https://model-checking.github.io/kani/) 是 Rust 的模型检查器。下面的命令已在 Linux x86-64 上用 [Kani 0.68.0](https://github.com/model-checking/kani/releases/tag/kani-0.68.0) 运行。

```bash
cargo install --locked kani-verifier --version 0.68.0
cargo kani setup
cargo kani -p ontokiln-pack --harness symbolic_matching_equals_scan \
  --no-assertion-reach-checks --output-format terse
```

符号检查覆盖固定布局上的 `S/P/O/G` 各自不绑定或取任意 `u32`、三个视图及 16 个显式位图。循环展开上界为 6，展开断言保持开启。`--no-assertion-reach-checks` 跳过独立的断言可达性诊断，不关闭安全检查或相等性断言。结果不推广到任意 Pack 大小或布局，也不验证索引构造、Pack 解码、RDF 解析或 SPARQL。

## 复现两组负对照

在临时工作树中一次只改一处。每次运行下面的命令应报 `indexed result differs from scan oracle`，并打印出可重放的输入。还原改动后，harness 应通过。

```bash
cargo kani -p ontokiln-pack --harness symbolic_default_graph_boundary \
  --no-assertion-reach-checks --output-format terse \
  -Z concrete-playback --concrete-playback print
```

1. **改错实现。** 在 `crates/pack/src/v4/matching_bounds.rs` 中把最后一列的比较从 `graph <= high_graph` 改为 `graph < high_graph`。对 `S=0, P=2, O=1, G=u32::MAX`，物理默认图的四元组恰好位于上界。在 `Closure` 视图下，不应丢掉它。
2. **改错规格。** 还原实现。在 `crates/pack/src/v4/matching_verification.rs` 的 `scan` 中，只把 `View::Asserted => is_asserted` 改为 `View::Asserted => true`。没有显式位的推导行不能进入 `Asserted` 视图。此负对照展示的是实现与规格不一致，并不意味着工具能自动判定业务规格是否写对。

## Anneal / Lean 4 证明

[Anneal](https://github.com/google/anneal) 捕获 `matching` 实际调用的 [`select_index`](../crates/pack/src/v4/index_selection.rs) 的 Rust MIR。它直接读取生产源码，不使用一份单独的 Rust 样例。独立的 [Lean 规格](../crates/pack/src/v4/index_selection/Spec.lean) 分别计算 SPO、POS、OSP 的连续绑定前缀长度并选最长者。同长优先 SPO，其次 POS，再次 OSP。[证明](../crates/pack/src/v4/index_selection/Proof.lean) 对三个布尔输入的全部八种组合检查正常返回与终止，并证明 Anneal 模型里的无故障义务。

这是 **Profile v1 的单函数证明**，在 x86-64 Linux 上把该源文件独立捕获。它不验证调用方传入的绑定状态、索引构造、二分区间、图或视图过滤、或最终返回的行集合。固定 Pack 上的结果等价性仍由上面的 Kani 和原生测试覆盖。Anneal `0.2.0-alpha.16` 的 Cargo 快捷入口拒绝带常规依赖的 `ontokiln-pack`，这不是对整个 `PackV4::matching` 的验证。

在有 Anneal 支持的 Lean 隔离后端的 x86-64 Linux 上复现：

```bash
rustup toolchain install 1.100.1 --profile minimal
cargo +1.100.1 install --locked cargo-anneal@0.2.0-alpha.16
cargo +1.100.1 anneal setup
mkdir -p target/anneal
cargo +1.100.1 anneal verify \
  --request crates/pack/src/v4/index_selection/request.json \
  --receipt-out target/anneal/pack-index-receipt.json
cargo +1.100.1 anneal inspect target/anneal/pack-index-receipt.json \
  --check --require-containment
```

通过时应显示 `[SCOPED]`。JSON 凭据和 `inspect` 输出记录选中的函数、编译配置、Lean 审计和信任假设。单独的 Linux PR 工作流使用同一命令并保留凭据，不允许无隔离验证通过。

可在临时工作树中复现两种故意改错，每次单独修改并重新验证，预期 `proof_failed`。

1. **改错 Rust。** 在 `select_index` 的 `else if object` 分支把 `2` 改为 `1`。只绑定 O 时，正确结果是 OSP，不是 POS。
2. **改错 Lean 规格。** 还原 Rust，把 `expectedIndex` 中的 `osp ≤ pos` 改成 `pos ≤ osp`。这会在 POS 前缀严格更短时错误地偏向 POS。

## 生产上界的源码证明

`PackV4::matching` 上界闭包在前三列与上界相等时直接调用生产函数
[`upper_keeps`](../crates/pack/src/v4/matching_bounds.rs)。Anneal 捕获这一个函数，
对任意两个 `u32` 证明它正常终止且恰好在图坐标小于等于上界时返回真。
含默认图的最后一列用 `u32::MAX` 表示，相等必须保留。

[OrderSpec.lean](../crates/pack/src/v4/matching_bounds/OrderSpec.lean) 是两套检查共享的独立规格。
源码证明使用 `graphAtMost`，Lake 中的 `rankKey_le_iff_atMost` 证明它作为字典序最后一项时
与算法模型的数值键上界相同。尚未机器证明 Rust 的前三列比较、调用接线、二分和迭代
与模型一致。

CI 对原源码要求 `inspect --check --require-containment` 通过。另复制源码和未改动的证明到临时目录，
只把 `graph <= high_graph` 改为 `graph < high_graph`。CI 要求该副本确实返回 `proof_failed`，
而不是把安装失败或捕获失败误认成反例。

```bash
mkdir -p target/anneal
cargo +1.100.1 anneal verify \
  --request crates/pack/src/v4/matching_bounds/request.json \
  --receipt-out target/anneal/matching_bounds.json
cargo +1.100.1 anneal inspect target/anneal/matching_bounds.json --check --require-containment
```

## 完整查询算法的 Lean 模型

[matching.lean](../crates/pack/src/v4/matching.lean) 建模 `PackV4::matching` **和**后续反复调用 `Matches::next`，不限定 Pack 大小。它包含三种索引顺序、Rust 1.95 `partition_point` 的 `base/size` 二分算法、包含式上界、图和视图过滤，以及最终返回 `None` 的迭代过程。`None` 图过滤表示匹配所有物理图，不在这里做 SPARQL 默认图的 SPO 去重。

Lean 在合法索引的前提下证明了以下结论。前提具体是物理行 ID 唯一，每个索引按其键排序，而且恰好包含每个物理行一次。

- `matchingAll_perm_fullScan`：和独立全表扫描结果互为排列，所以不漏、不多。索引顺序和物理行顺序可以不同。
- `matchingAll_iff_eligible`：一行被返回，当且仅当它存在于物理行且满足 S、P、O、图和视图条件。
- `matchingAll_no_duplicate_ids` 与 `matchingAll_exhausts`：不重复返回同一个行 ID，迭代在有限步内返回 `None`。

用 `elan` 在固定工具链上复现，或者查看单独的 GitHub `Lean core models` 工作流。

```bash
lake build +crates.pack.src.v4.matching
```

**边界。** 这是完整算法模型的定理，不是生产 Rust 的精化证明。模型从已解析的四元组、行 ID、显式/推导标志和索引出发。尚未机器证明实际 Rust 的切片、位图位读取和迭代器状态与该模型等价，也不证明 Pack 解码器或索引构造函数建立了上述前提。

试验中，Anneal 0.2.0-alpha.16 的 Cargo 和显式 rustc 入口都没能捕获带外部依赖的完整 `ontokiln-pack`。Charon 0.1.338 和 Aeneas `nightly-2026.12.09-0a8562f` 能提取实际 `matching` 与 `Matches::next` 的 Lean 函数体，但其 `FunsExternal_Template.lean` 仍把 `partition_point`、数组排序比较、迭代计数和位与等调用留成外部公理模板。这里没有采用那些公理，也没有把提取成功算作验证成功。
