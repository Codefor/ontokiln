# Lean 核心验证

OntoKiln 先用独立规格说明结果应是什么，再验证查询与物化等核心实现或算法模型。没有证明 Rust 与模型等价的部分，明确标为模型证明。

| 对象 | 已验证的性质 | 边界 |
|---|---|---|
| [Pack 匹配模型](../verification/lean/pack-matching/PackMatching.lean) | 在索引合法的前提下，查索引直到迭代结束和全表扫描返回相同的物理行，不重、不漏 | 模型，不是 `PackV4::matching` 和 `Matches::next` 的 Rust 精化证明 |
| [默认图并集模型](../verification/lean/dataset/DatasetUnion.lean) | 对所选视图投影 SPO 后，只去掉相邻重复项，与跨物理图的去重并集相符 | 验证 `union_triples` 的算法模型，不覆盖 SPARQL 求值器 |
| [正向规则闭包模型](../verification/lean/materialization/Materialization.lean) | 增量求值和朴素单轮在相同前提下产出同一事实集合。有限输入上终止，并返回最小闭包 | 已实例化的有限正向规则，不验证 RDF 解析、Rule IR 实例化、联接、过滤或 Rust 循环 |
| [索引选择源码证明](pack-matching-verification.md#anneal--lean-4-证明) | Anneal 捕获 Rust `select_index`，用 Lean 验证选中最长绑定前缀，平局顺序确定 | 单函数凭据，不覆盖二分边界和结果迭代 |

## 物化规则覆盖的假设

`LeastClosure` 是独立规格。结果包含全部种子事实，对给定规则封闭，并且包含在任何满足这两条的集合中。模型的前提和 Rust 接口对应如下。

- 有限事实域包含全部种子和所有规则头。输入是变量已经绑定、静态过滤已经通过的规则实例。
- 每条规则有非空的正向前提。第一次以全部种子作为 delta，此后以本轮新增加的事实作为下一轮的 delta。每个规则实例只需有一个前提来自 delta 即可触发。
- Lean 证明每个未停机的轮次都会增加事实，因此有限事实域上不会提前截断，也不会无限循环。空种子不能凭循环规则推出新事实。

还没证明 Rust 的 Rule IR 编译、联接游标和过滤器与这个模型等价。Rust 原生回归仍覆盖真实生产路径。

## 运行

安装 `elan` 后，从仓库根目录运行下列命令。Lean 工具链已固定，不依赖 Mathlib。

```bash
cd verification/lean
lake build
```

`Lean core models` 在所有 PR 和 `main` 推送上运行，编译时把警告当错误，并审计核心定理没有引入 Lean 标准基础之外的公理。`Anneal Pack index selection` 在相关源码和规格变更时重跑，并单独产出源码验证凭据。不要把其中一个检查的绿灯解读成另一个范围的证明。
