# AP15 · 独立全量核对

**结论**　给定同一份新版输入，`delivery::verify_rebuild` 成功，当且仅当独立全量构建成功，且候选快照与它的元数据、完整词典、每一行物理四元组、断言位和有序来源全部相同。空表也必须比较元数据和词典。若全量构建失败，任何候选都不能通过。

`build --previous-pack ... --verify-full` 在普通和计时路径上都先核对再保存。核对失败时不会调用 `save_pack`。通过后仍可能因回执生成或 I/O 失败而无法交付。SDK 调用方须自行处理返回的 `Result`，核对函数本身不会写文件。

## 证据如何连接

[独立要求](../src/delivery/Rebuild.lean)按完整记录定义相等。[提取器](../scripts/ast-edges/src/rebuild.rs)从[生产函数](../src/delivery.rs)读取两组比较表达式和循环范围，从 [CLI](../src/main.rs)读取错误是否向上传播。它检查全量调用使用同一份 sources、profile 和 rules，且错误先经 `?` 传播。它还核对 Engine 到 Pack 的只读访问器、元数据和文档的派生相等，以及两种增量分支到保存前的控制顺序。当前源码提取出三个表头检查和三个逐行检查，范围从 0 到行数左闭右开。

[生产证明](../src/delivery/RebuildProof.lean)使用 CI 当次生成的 `RebuildRust.lean`。以下条目在 [E1 清单](../scripts/core-contracts.txt)内登记，沿用同一套命题类型、依赖和公理审计。

| 定理 | 结论 |
|---|---|
| `src/delivery/RebuildProof#comparison` | 从行数相同和逐个下标三项相同，推出整张有序表相同。反向说明同一份数据不会被误拒 |
| `src/delivery/RebuildProof#required_iff` | 提取的核对决策与独立规格双向一致，覆盖全量构建失败 |
| `src/delivery/RebuildProof#accepts` | 返回成功恰好要求全量结果存在且等于候选 |
| `src/delivery/RebuildProof#publication` | 在增量候选已产生的分支，到达保存调用恰好要求其他保存前操作成功，若启用核对还要通过核对 |
| `src/delivery/RebuildProof#product_iff` | 在逻辑行上实例化同一比较程序，与 [AP15 模型](../src/engine/Product.lean) 的 `verifyFull` 等价 |
| `src/delivery/RebuildProof#checked_read` | 开启核对且到达保存时，全量结果存在。两份快照经任意相同的纯解码后仍通过产品模型的核对。仅凭一次解码后相同，不能倒推物理行相同 |

## 独立验收

[原生回归](../tests/v4_incremental.rs)先构建两个来源的两行事实，第一行由两份文档共同断言，第二行仅来自第一份文档。保留元数据、词典、行数、断言位和所有四元组，把末行来源从第一份文档换成第二份。结构检查仍能成功。SDK 必须拒绝。再把这个人为改坏的快照用作旧包，命令行两条路径均须报第 2 行不一致（从 0 编号为 1）、无成功输出、无新包、旧包字节不变。这是注入故障，不能据此断言正常的增量构建会产生这种错误。

- 正例包含相同快照和启用核对的真实增量构建。还检查输入摘要错误引发的全量失败。
- [四种错误规格](../scripts/core-cases.tsv)分别忽略元数据、只看词典长度、只看行数或放行全量失败。每一种都必须能编译并被[独立断言](../src/delivery/RebuildCases.lean)拒绝。
- [八种 Rust 变体](../scripts/check-lean-source-mutants.py)逐项删除六个比较、缩短循环或忽略核对错误。[原生测试](../scripts/check-api-regressions.py)要求对应测试运行并失败。源码证明要求提取成功且 Lean 能算出具体反例，解析失败或缺少工具均不算检出。

## 保证边界

证明覆盖合法、不可变 Pack 上的核对决策及保存前的检查。采用[审计表](core-v4-audit.md)的 B1、B2、B5 和公共工具前提。依赖受限 Rust 语法投影正确、标准相等与迭代语义、有效的物理行访问和可表示的来源区间。P6 和 P7 分别约束断言位及来源表。CLI 从已解析且有旧包的构建命令开始。提取器核对指定语句的结构，不解释宏、计时、操作系统行为或任意 Rust 程序。

AP01 决定全量结果是否忠实执行规则。两条路径若共同算错，核对仍可能通过。AP14 负责未开启核对时复用和调度的正确性。AP04 负责保存与重载。本项不要求生成的文件逐字节相同，也不验证未由该函数比较的索引和统计。

## 复核

使用生产证明配置中的 Lean 4.36.0，将其 bin 目录设为 `PACK_LEAN_BIN`。在仓库根目录运行以下命令。

```bash
scripts/check-lean-rebuild.sh
cargo test --locked --test v4_incremental
python3 -B scripts/check-api-audit.py --show AP15
```

[PR #18 的检查记录](https://github.com/Codefor/ontokiln/pull/18/checks)中，生产证明任务收集生成的比较程序、前提和边界报告，Pack 回归任务重放原生测试。重新验收时以对应提交的检查结果为准。

## 验收标识

- [错误规格](../scripts/core-cases.tsv)对应 `changed_metadata`、`changed_terms`、`last_source`、`build_failed`。
- [单边 Rust 变体](../scripts/check-lean-source-mutants.py)包含 `rebuild-bit`、`rebuild-count`、`rebuild-dictionary`、`rebuild-ignore-error`、`rebuild-metadata`、`rebuild-quad`、`rebuild-sources`、`rebuild-tail`。
- [原生复验](../scripts/check-api-regressions.py)使用 `full_verification_compares_every_field_and_the_last_source`、`failed_full_verification_never_saves_the_candidate`。

[同一提交的生产证明和反例检查](core-v4-decisions.md#复验)须同时通过。
