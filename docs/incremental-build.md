# 从上一版 Pack 构建新快照

默认的 `build` 仍独立编译所有输入。使用 `--previous-pack` 时，请给出**本版完整有序的文档列表、profile 和规则**。未给出的旧文档视为已删除。构建成功后得到一份独立的 Pack v4，可以单独保存、加载、解释和做版本对比。构建期间原实例保持只读。

## 复现一次新增与撤回

从仓库根目录运行。新文档引入一个实例，旧文档提供子类关系。新增后应得到一个显式类型和一个推导类型，撤回后应与初版字节一致。

```bash
set -eu
cargo build --locked --bin ontokiln
o=${CARGO_TARGET_DIR:-target}/debug/ontokiln
d=$(mktemp -d)
mkdir "$d/input"
echo '<urn:Sub> <http://www.w3.org/2000/01/rdf-schema#subClassOf> <urn:Base> .' > "$d/input/a.ttl"
"$o" build --sources "$d/input" --pack "$d/first.pack"
echo '<urn:x> a <urn:Sub> .' > "$d/input/b.ttl"
"$o" build --sources "$d/input" --previous-pack "$d/first.pack" \
  --pack "$d/second.pack" --verify-full --analyze --include-recipe > "$d/second.json"
"$o" inspect --pack "$d/first.pack" --compare "$d/second.pack"
mv "$d/input/b.ttl" "$d/withdrawn.ttl"
"$o" build --sources "$d/input" --previous-pack "$d/second.pack" \
  --pack "$d/third.pack" --verify-full
cmp "$d/first.pack" "$d/third.pack"
```

Rust 调用方可以直接复用已挂载的实例。以下代码假设 `previous` 为可信的 `&OntologyEngine`，使用当前的 `&[Source]`、`&str` 和 `&[Rule]`。

```rust
use ontokiln::delivery;

let (next, stats, report) = delivery::rebuild(previous, sources, profile, rules)?;
delivery::verify_rebuild(&next, sources, profile, rules)?;
next.save_pack(output)?;
```

通过 `delivery::rebuild_observed` 还能取得各阶段的计时和内存采样。CLI 的 `--analyze` 将加载旧包和可选的全量对照分别记为 `load_previous` 和 `verify_full`。只有指定旧包时，标准输出才增加 `incremental` 对象。

## 如何阅读构建回执

| mode | 使用的事实与规则 |
|---|---|
| `assertions_only` | 本版禁用推导，按当前文档重建显式来源 |
| `unchanged_closure` | 旧闭包已包含本版的全部显式事实，且没有旧断言消失。无须执行规则，仍重新计算显式性和来源 |
| `insertions` | 旧显式事实全部保留，首次联接只用旧闭包之外的新事实触发。后续逐轮处理新结论 |
| `partial_rederivation` | 存在删除。按谓词传播影响，撤销受影响的推导，用当前断言和无关结论重算所有受影响谓词的产生规则 |
| `full_after_removal` | 删除时存在变量谓词头，或所有规则都需要重算。包括带变量谓词头的内置 RDFS 规则 |
| `full_after_recipe_change` | 当前规范化规则与上一版快照指纹不匹配。包括 profile、用户规则和由 RDF 列表生成的属性链变化 |

`reused_documents` 和 `parsed_documents` 分别统计恢复和重新解析的文档。复用要求文档位置、ID、格式、基址和内容摘要相同，并重新读取文件核验 SHA-256。依赖文件路径回退基址的文档会重新解析。恢复时只读取显式四元组和命中的来源，词典按本版有效词项重排。具名图、空白节点和多来源都参与核对。

`retained_inferred` 只统计原样保留的推导。转成显式的行只保留当下的断言来源。`initial_delta` 为新增路径中未被旧闭包包含的不同断言数，包含规则无需读取的谓词。`rederived_rules` 为撤销或配方变化后重新计算的规则数，正常增量轮次的求值次数见 `--analyze`。

## 信任与失败处理

旧包须来自可信的完整构建，且解析和规则语义兼容。分发场景可传 `--previous-manifest` 核对单独可信的 Manifest。文件校验和及完成标志本身无法证明来源和语义完备性。生产者不可信或更换语义实现时，请直接全量构建。

[`--verify-full` 的核对合同](ap15-rebuild.md)要求独立重读输入、执行全量规则，并在保存前核对元数据、完整词典、每条物理四元组、显式标记和来源列表。失败时不会发布候选 Pack。输出路径必须是新路径。调用方可继续使用旧实例，再用相同输入单独全量构建。旧包和候选包会占用额外内存，CLI 在全量核对前释放旧包。新包仍需整理词典、压实来源、构建索引和写入完整文件。小改动不保证端到端提速。

[回归测试](../tests/v4_incremental.rs)覆盖逐字节对照、多个来源、循环与替代证明、规则变化、错误拒绝、SHACL 和 32 × 32 组版本切换。[Lean 模型](../crates/compiler/src/v4_materialize.lean)证明固定正向规则下的单调续算，以及按依赖隔离后重新求值的最小性。[跨版本合同](product-api.md)还证明了使用新版完整输入和规则重新饱和时，允许复用哪些旧事实，以及重载后哪些观察应保持一致。模型不覆盖文件缓存、词典映射、规则依赖分析和 Rust 调度接线。
