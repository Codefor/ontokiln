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

## 反例与复验

[SDK 回归](../tests/v4_build_compatibility.rs)的 `prepared_and_direct_agree_on_scopes_and_first_error` 独立要求三个同名空白节点落在三个不同的主语 ID，并分别断言摘要错误和重复 ID 应当优先的情况。`duplicate_id` 拒绝把“未出现”改为“已出现”的规格。`decision-02` 将真实 ID 条件的与改为或，必须同时使 `counter02` 和原生重复 ID 测试失败。

[生产任务](../.github/workflows/pack-source-lean.yml)重建提取和证明，复验负例。[原生任务](../.github/workflows/contracts.yml)检查变体可以编译且正确测试失败。

## 验收标识

- [错误规格](../scripts/core-cases.tsv)对应 `duplicate_id`。
- [单边 Rust 变体](../scripts/check-lean-source-mutants.py)包含 `decision-02`。
- [原生复验](../scripts/check-api-regressions.py)使用 `invalid_sources_keep_first_source_error_and_existing_rule_admission`。

[同一提交的生产证明和反例检查](core-v4-decisions.md#复验)须同时通过。
