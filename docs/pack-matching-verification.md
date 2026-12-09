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
