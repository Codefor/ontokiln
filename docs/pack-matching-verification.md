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

1. **改错实现。** 在 `crates/pack/src/v4.rs` 中把结束位置的二分谓词从 `<= high` 改为 `< high`。对 `S=0, P=2, O=1, G=u32::MAX`，物理默认图的四元组恰好位于上界。在 `Closure` 视图下，不应丢掉它。
2. **改错规格。** 还原实现。在 `crates/pack/src/v4/matching_verification.rs` 的 `scan` 中，只把 `View::Asserted => is_asserted` 改为 `View::Asserted => true`。没有显式位的推导行不能进入 `Asserted` 视图。此负对照展示的是实现与规格不一致，并不意味着工具能自动判定业务规格是否写对。

## Anneal / Lean 4 证明

[Anneal](https://github.com/google/anneal) 捕获 `matching` 实际调用的 [`select_index`](../crates/pack/src/v4/index_selection.rs) 的 Rust MIR。它直接读取生产源码，不使用一份单独的 Rust 样例。独立的 [Lean 规格](../verification/anneal/pack-index-selection/Spec.lean) 分别计算 SPO、POS、OSP 的连续绑定前缀长度并选最长者。同长优先 SPO，其次 POS，再次 OSP。[证明](../verification/anneal/pack-index-selection/Proof.lean) 对三个布尔输入的全部八种组合检查正常返回与终止，并证明 Anneal 模型里的无故障义务。

这是 **Profile v1 的单函数证明**，在 x86-64 Linux 上把该源文件独立捕获。它不验证调用方传入的绑定状态、索引构造、二分区间、图或视图过滤、或最终返回的行集合。固定 Pack 上的结果等价性仍由上面的 Kani 和原生测试覆盖。Anneal `0.2.0-alpha.16` 的 Cargo 快捷入口拒绝带常规依赖的 `ontokiln-pack`，这不是对整个 `PackV4::matching` 的验证。

在有 Anneal 支持的 Lean 隔离后端的 x86-64 Linux 上复现：

```bash
rustup toolchain install 1.100.1 --profile minimal
cargo +1.100.1 install --locked cargo-anneal@0.2.0-alpha.16
cargo +1.100.1 anneal setup
mkdir -p target/anneal
cargo +1.100.1 anneal verify \
  --request verification/anneal/pack-index-selection/request.json \
  --receipt-out target/anneal/pack-index-receipt.json
cargo +1.100.1 anneal inspect target/anneal/pack-index-receipt.json \
  --check --require-containment
```

通过时应显示 `[SCOPED]`。JSON 凭据和 `inspect` 输出记录选中的函数、编译配置、Lean 审计和信任假设。单独的 Linux PR 工作流使用同一命令并保留凭据，不允许无隔离验证通过。

可在临时工作树中复现两种故意改错，每次单独修改并重新验证，预期 `proof_failed`。

1. **改错 Rust。** 在 `select_index` 的 `else if object` 分支把 `2` 改为 `1`。只绑定 O 时，正确结果是 OSP，不是 POS。
2. **改错 Lean 规格。** 还原 Rust，把 `expectedIndex` 中的 `osp ≤ pos` 改成 `pos ≤ osp`。这会在 POS 前缀严格更短时错误地偏向 POS。
