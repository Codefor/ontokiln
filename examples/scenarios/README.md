# 配送组件字段血缘与实现选择实验

本次实验手工建模了一个结算页的三个视图属性，用 3 份 TTL、67 条去重三元组表达字段加工、公共实现、业务线覆盖、可用性降级和徽标扩展。字段与分支均来自仓库内的合成 Go 示例。每个加工或选择节点通过函数符号定位依据，映射由人工编写。[Go 样例](checkout.go) · [词表](ontology/vocabulary.ttl) · [字段事实](ontology/lineage.ttl) · [实现选择事实](ontology/variants.ttl)

## 实测结果

| 问题 | 观察到的答案 |
|---|---|
| 摘要地址由什么生成？ | `Summary.address → AddressVM.text → FormatAddress(Order.city, Order.detail)`。两个字段同属一次格式化加工，分别占用参数 0 和 1 |
| 调用服务就意味着使用了响应字段吗？ | 样例调用 `GeoLookup` 并丢弃返回值。三个视图对 `Geo.debug` 的反向影响集为空 |
| 谁复用了公共地址格式？ | 默认业务中，修改 `Order.city` 可影响摘要和配送面板。合作方覆盖生效时，仅摘要仍使用该字段 |
| 定制、降级和扩展怎样组合？ | 别名可用时合作方面板取 `Order.alias`，不可用时取 `Order.postcode`。打开徽标后，`PrependBadge` 接收 `Campaign.badge` 和已选中的基础文本 |
| 上下文只有“启用徽标”时能确定什么？ | 徽标字段确定参与。城市、详情、别名和邮编各自只在部分分支中参与。已知是合作方但缺少可用性时，仅别名和邮编是候选 |

**把所有候选分支都当作生效依赖会产生多少误报？** 在 V1～V4 四个场景中，以“场景、源字段”配对计数。同一组 TTL 只改变遍历策略，人工预期共有 6 对。

| 遍历策略 | 命中预期 | 多报 | 漏报 |
|---|---:|---:|---:|
| 沿所有候选实现遍历 | 6 | 14 | 0 |
| 按给定上下文选择分支 | 6 | 0 | 0 |

14 个用例按人工定义的确定集和候选集逐项比较。直接编译 TTL 和加载独立 pack 均通过，包含分支、参数顺序和函数定位的文本轨迹逐字节一致。[预期答案](cases.json)

## 请求级条件推演

[实验程序](../scenario_lab.rs)使用 `OntologyEngine::query_with_derived`。每次补全把布尔值注入请求的 `requestValue` 临时事实，由[选择规则](choose.rq)沿 `onTrue` 或 `onFalse` 生成 `selected` 边。[轨迹查询](trace.rq)只沿这些边和共同输入追到源字段。临时事实只在同一次调用中可见，下一次调用重新选择。联合输入保留参数位置和手工标注的 Go 符号。

举例来说，`partner=true`、`badge=false`，缺少 `aliasReady` 时，存在两条路径。

| 缺少的条件 | 可成立的分支 | 依赖字段 |
|---|---|---|
| `aliasReady=true` | `PartnerText` | `Order.alias` |
| `aliasReady=false` | `PostcodeText` | `Order.postcode` |

两个分支没有共同字段。若已知 `partner=false`，路径会绕过这个条件，结果中不再要求补充 `aliasReady`。

| JSON 字段 | 如何解读 |
|---|---|
| `certain` / `possible` | 所有可行补全共有的结果，以及仅在部分补全中出现的结果。两组互斥 |
| `alternatives` | 可行分支的条件 `requires`、对应结果 `results` 和可选的逐节点轨迹 `trace`。未访问的条件无需赋值 |
| `unknown` | 相关轨迹中遇到且未提供的条件 |
| `affects_results` | 保持其他值不变，只切换这个未知条件就可能改变当前问题的结果集。例如反查城市字段时，徽标会改变路径，只有合作方开关能改变受影响的视图集合 |
| `snapshot` / `version` | Pack 语义指纹，以及该指纹和本示例的 Rust、选择与轨迹查询源码组成的版本摘要。可用 `--expect` 锁定后者。制品可信性和内核版本由调用方另行核对 |

这里假设布尔输入相互独立，最多 32 个已登记条件，缺失不能超过 8 个。每次补全最多 256 条临时事实、1,024 条派生中间结果。样例从登记的视图出发，适合这组小型、无环、输入位置为 `arg0` 和 `arg1` 的表达式。重复输入、未知标记、版本不匹配或不能完整展开时失败。静态可行性无法确定实际执行顺序、写入仲裁或运行时命中。

## 复现

在仓库根目录运行。前两条分别检查 14 项预期和指定场景，后两条可以更换条件或反查字段影响。

```sh
cargo run --locked --example scenario_lab -- --compare
cargo run --locked --example scenario_lab -- --case V4 --trace
cargo run --locked --example scenario_lab -- --sources DeliveryPanel.text --flag partner=true --flag badge=false --trace
cargo run --locked --example scenario_lab -- --impact Order.city
```

使用交付后的标准 Pack v4 重放。若要锁定原版本，在查询命令后追加 `--expect` 和前次输出的 `version` 值。

```sh
d=$(mktemp -d)
cargo run --locked --bin ontokiln -- build --sources examples/scenarios/ontology --pack "$d/scenarios.pack"
cargo run --locked --example scenario_lab -- --pack "$d/scenarios.pack" --compare --trace
cargo test --locked --example scenario_lab
```

[回归](tests.rs)还检查全部 27 种部分输入与八个完整取值的对应关系、三态输入下各分支是否互斥且完备、反向影响、直接构建与重载的结果字节，以及八个相反输入的并发请求。已物化的单条事实可另用[按需解释](../../docs/verifiable-reasoning.md)核对。请求级临时边不会写入 Pack。
