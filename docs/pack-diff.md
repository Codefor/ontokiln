# 两版 Pack 的离线差异

[diff::compare](../src/diff.rs) 和 `inspect --compare` 面向发布前的回归检查。两侧均须提供来自可信构建者的完整 Pack v4。比较器读取两份快照，不写回，不依赖增量物化。比较前应独立核验制品来源。输出中的 SHA-256 来自本次实际解码的字节。

## 复现一次规则变更

在仓库根目录运行。第二次全量构建去掉自定义规则，两次读取相同的 TTL。

```bash
set -eu
cargo build --release --locked --bin ontokiln
b=${CARGO_TARGET_DIR:-target}/release
d=$(mktemp -d)
src=examples/scenarios/ontology
"$b/ontokiln" build --sources "$src" --rules examples/replay/field-rules.json --pack "$d/a.pack" --include-recipe > "$d/a.json"
"$b/ontokiln" build --sources "$src" --pack "$d/b.pack" --include-recipe > "$d/b.json"
echo 'SELECT ?s ?v WHERE { ?s <urn:ontokiln:lab:dependsOn> ?v } ORDER BY ?s ?v' > "$d/read.rq"
"$b/ontokiln" inspect --pack "$d/a.pack" --compare "$d/b.pack" --query "$d/read.rq" --before-recipe "$d/a.json" --after-recipe "$d/b.json"
```

查看 `facts.asserted`，两侧显式四元组相同。再查看 `facts.inferred.removed` 和 `queries[0].closure.rows.removed`，前者列出消失的推导，后者列出固定查询实际丢失的行。把两侧路径指向同一份 Pack，分别传入 `--before-shapes a.ttl --after-shapes b.ttl`，即可独立检查约束改动。每侧可重复传入多个 Turtle 文件，按传入顺序解析。要比较包内约束，请改用 `--embedded`。

## 如何读报告

- `before` 和 `after` 分别记录 Pack 摘要、规则配置、来源树摘要、语义指纹和四元组数。仅来源文档变化，物理四元组可能保持不变。`documents` 列出文档描述变化，包含文档名、摘要、格式和基址。
- 同时提供两份构建回执时，先验证各自与对应快照匹配，再按 ID 和规则内容摘要比较用户规则，顺序变化单独报告。缺少回执时 `rules` 为 null。
- `metrics` 记录读取及摘要核对、事实比较耗时和进程 RSS 的结束值与采样峰值。每个查询分别列出三个视图两侧的工作量与耗时。校验用时在 `shacl.metrics`。这些单次观察会受缓存、执行顺序和另一份快照驻留影响。
- `facts` 通过有序归并对比物理图中的四元组，使用规范词项拼写，图列为 null 表示物理默认图。相同 SPO 从一张具名图迁往另一张时记一删一增。相同四元组从推导转为显式时，推导少一条、显式多一条、闭包不变。
- 可重复传入 `--query`。每个文件读取一次，在两侧的显式、推导、闭包三个视图各运行一次。SELECT 按多重集计数，保留未绑定列、重复、词法形式和语言标签。`sequence_changed` 单独表示本次返回的行序列有变化。仅在查询定义了稳定全序时才据此判定顺序回归。ASK 分别输出两个布尔值。请固定输入并避开随机值、当前时间和无稳定排序的分页。
- `shacl` 未请求时为 null。请求时记录两侧的目标数、通过状态、违规数和外部 Shapes 摘要，按完整违规行比较。消息或路径改变也可能产生一删一增。没有比较每个验证目标的身份或独立重放违规来源。
- `--samples` 只限制每个方向展示的样本数，默认 20，设为 0 只保留计数。`--max-rows` 默认每次 SELECT 100,000 行。查询超限、校验失败或 Pack 损坏均非零退出，标准输出没有部分结果。成功有差异仍退出 0，由调用方依据报告决定是否阻断。

## 适用边界

空白节点只按制品内标签比较。标签相等不能证明跨版本的对象身份，标签变化也可能只是编号改变。需要语义对齐时，请先提供稳定 IRI 或独立的空白节点规范化。这里比较的是两次可观察的结果，不能从差异自动认定因果关系。

事实归并无需复制两张全图作为集合，两个引擎仍需同时驻留。加载时还需要单包字节缓冲。查询结果、违规报告及其分组占用额外内存，输出样本上限不约束这些开销。请单独测量适用规模，不用串行重载容量代替双实例容量。
