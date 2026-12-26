# AP02 冻结前缀和追加源

给定成功冻结的非空前缀，后续按输入顺序追加任意后缀。与从相同内容一次构建相比，进入公共编译阶段的文档、顺序、解析结果及文档作用域相同，或者两边在同一位置返回同一错误。追加源可以为空。前缀冻结后换掉原文件时，比较基准仍是原内容。

## 从调用到结论

[提取器](../scripts/ast-edges/src/decisions/prefix.rs)要求匹配整个 `parse_sources` 语句块，包括空、单文档和并行分支、顺序收集、重复检查与错误传播。还检查准备和追加两次调用的初始状态、文档 ID 的存储、两个 Engine 入口。提取的 `document` 和 `slot` 分别来自真实布尔表达式与编号计算。[生产证明](../crates/compiler/src/v4/PrefixProof.lean)在此基础上解释已匹配的批量操作。

| 登记定理 | 接通的结论 |
|---|---|
| `crates/compiler/src/v4/PrefixProof#admission` | 只接受非空且尚未出现的 ID，已冻结文档也在已见集合中 |
| `crates/compiler/src/v4/PrefixProof#position` | 后缀第 i 个文档的编号为冻结长度加 i |
| `crates/compiler/src/v4/PrefixProof#ordered` | 先找出 ID 合法的最长前缀，再按原序收集解析结果，与逐文档先检查 ID 再解析相同。先前文档的错误优先 |
| `crates/compiler/src/v4/PrefixProof#append` | 对任意分割位置逐项归纳。前一批的完整结果传给后一批，或直接保留错误 |
| `crates/compiler/src/v4/PrefixProof#prepared` | 将相等的结果交给同一个后续操作，调用方观察的返回相同 |

前提沿用 B1、B2、B5 和标准集合、按索引次序收集的并行迭代器。Rust 在扫描前检查加法和文档编号空间。成功冻结后两种入口都检查总数小于 `u32::MAX`，超出时在后缀解析之前拒绝。对界内输入，调用相同解析器时参数包含绝对文档编号、相同字节、格式、基址和路径观测。解析器可以失败，证明保留其错误。异步到达顺序、耗时和失败后的额外只读 I/O 不属于返回值。

C1 的 `crates/compiler/src/v4/frozen_input/Proof#verify_correct` 核对摘要与解析输入。C2 的 `crates/compiler/src/v4/blank_scope/Proof#label_correct` 和 `crates/compiler/src/v4/blank_scope/WalkProof#scoped_at_both_entries` 核对标签与遍历。两条入口共享规范化后的处理，具体闭包的正确性归 AP01。本项证明相同输入的构建等价性，不要求解析任意 RDF 都成功。

## 受控准备

`engine::controlled::prepare_sources(&[Source], &Options)` 观察同一请求的期限和取消令牌，返回 `PrepareResponse`。只有 `Complete` 带 `PreparedSources`。普通输入失败按源顺序选择错误，停止检查失败也会沿当前源的位置传播。成功结果可以直接交给 `OntologyEngine::build_prepared`。该入口的请求期限覆盖冻结准备阶段。随后的追加源、规范化、物化和 Pack 构建拥有各自的执行边界。

读取和哈希共用 64 KiB 分片，完成一份快照后才比对期望摘要。两种准备路径复用同一验证与解码规则。每推进 256 条四元组、扫描每 256 个文档 ID 和交付完整快照前检查请求。沿用切片解析器，保留大词项和两次解析尝试的 RDF 行为。单次解析推进可以跨多个不产出四元组的语法结构。阻塞的文件调用、向量扩容、释放与线程调度也会推迟返回。K29 核对生产读取与摘要切片、检查窗口和交付前的控制流。

### 冻结输入对照

Linux 同机 release 对照使用 100 万条 N-Triples，共 70,000,000 字节。一个文件用 1 个线程，按原顺序均分为四个文件时用 4 个线程。两组各预热一次，再轮换测 8 组。准备计时从已经加载的 Source 清单开始，到返回或停止结束。进程 CPU 和最大 RSS 取 Linux `wait4`，包含进程启动及准备结果析构。成功产物核对在计时之外执行。

| 输入 | 原普通准备中位数 | 新普通准备中位数 | 新受控准备中位数 | 5 ms 截止中位数 / 最慢 | 原普通 / 超时中位数 CPU | 原普通 / 超时 RSS 中位数 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 单文件 | 2,423.77 ms | 2,421.22 ms | 2,415.07 ms | 5.23 / 5.30 ms | 2.712 s / 8.43 ms | 338,796 / 18,460 KiB |
| 四文件 | 653.63 ms | 637.69 ms | 667.52 ms | 5.93 / 7.14 ms | 2.748 s / 23.11 ms | 302,852 / 19,528 KiB |

停止的 16 个测量均返回 `TimedOut`，且未返回准备结果。各个分片方式下三种成功路径的 Pack SHA-256 一致。相对于原普通准备，受控准备的配对时延差中位数为单文件 +17.20 ms、四文件 +8.89 ms，差值在个别轮次异向。首批同机测量的配对差为 −10.03 ms 和 +31.49 ms。收益集中在被期限停止的请求。

在锁定的工具链运行 `cargo build --locked --release --example v4_prepare_bench`。每行按下式生成，索引从 0 到 999,999，四文件按索引顺序均分。Source 清单指定 `ntriples`、单文件 ID `combined` 或四文件 ID `part-0` 至 `part-3`，各文件摘要由实际字节计算。用 `v4_prepare_bench sources.json`、`--checked`、`--checked --timeout-ms 5` 分别运行三条路径，加 `--verify-pack FILE` 可在成功后保存并核对摘要。普通基线以 `5cb0823` 的 `ontokiln_compiler::v4::prepare_sources` 调用替代例程中的分支，清单和计时位置相同。

```python
line = f'<urn:s:{i:08d}> <urn:p> "ABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789-{i % 256:03d}" .\n'
```

- 全输入 SHA-256 `b50bf4e75da5ae4f6bf05a26a38c18cf386740e947569373ec33ae0ddf42c5c6`
- 单文件 Pack SHA-256 `83f7c16993368c40063dfff81cba7186b004f55108a312bb0055576e4ff717be`
- 四文件 Pack SHA-256 `a2c3c56a5bb567cb8890af98d780ce5040f5f63fb14f4d9827c1c272fbfe27d7`

## 反例与复验

[SDK 回归](../tests/v4_build_compatibility.rs)的 `prepared_and_direct_agree_on_scopes_and_first_error` 独立要求三个同名空白节点落在三个不同的主语 ID，并分别断言摘要错误和重复 ID 应当优先的情况。`duplicate_id` 拒绝把“未出现”改为“已出现”的规格。`decision-02` 将真实 ID 条件的与改为或，必须同时使 `counter02` 和原生重复 ID 测试失败。

[生产任务](../.github/workflows/pack-source-lean.yml)重建提取和证明，复验负例。[原生任务](../.github/workflows/contracts.yml)检查变体可以编译且正确测试失败。

## 验收标识

- [错误规格](../scripts/core-cases.tsv)对应 `duplicate_id`。
- [单边 Rust 变体](../scripts/check-lean-source-mutants.py)包含 `decision-02`。
- [原生复验](../scripts/check-api-regressions.py)使用 `invalid_sources_keep_first_source_error_and_existing_rule_admission`。

[同一提交的生产证明和反例检查](core-v4-decisions.md#复验)须同时通过。
