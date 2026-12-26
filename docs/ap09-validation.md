# AP09 内置与外部 Shapes 的校验

以固定快照和选定的 Shapes 输入为界。逐目标保留覆盖、焦点、违规值与原因。发现违规后如果另一个焦点或依赖求值失败，整份校验仍须失败。

适用[公共前提和 B1、B2、B3、B4](core-v4-audit.md#b-类可信边界)。[适配器检查](../scripts/ast-edges/src/decisions/adapters.rs)与[生产决策证明](../src/shacl/SiblingsProof.lean)分别核对调用和提取后的语义。

| 必验定理 | 结论 |
|---|---|
| `src/shacl/SiblingsProof#follow`、`src/shacl/SiblingsProof#link_set`、`src/shacl/SiblingsProof#dependency_closure`、`src/shacl/SiblingsProof#reachable` | 从选定根开始按链接追踪依赖。互斥限定计数还要回到父属性寻找兄弟。对结束的工作栈证明结果包含根、对依赖闭合且不加入无关节点。 |
| `src/shacl/SiblingsProof#direct_only`、`src/shacl/SiblingsProof#path_order`、`src/shacl/SiblingsProof#local_values` | 只在路径匹配且所有原生组件均只依赖值时缩小数据图。无路径时以显式焦点为唯一值，直接属性用索引取值。反向路径既调整方向又调整组合次序，直接取值恰好来自当前焦点和谓词。 |
| `src/shacl/SiblingsProof#framed_key`、`src/shacl/SiblingsProof#key_injective`、`src/shacl/SiblingsProof#fail_closed` | 可表示的长度前缀使字节段序列可唯一还原。深度耗尽、目标展开或焦点作业错误不能伪装成合规。 |
| `src/shacl/SiblingsProof#violation_rows` | 已聚合的违规序列原样进入报告数组。生产 AST 检查输入来源与字段接线，数组构造依赖 serde_json。 |
| `src/shacl/SiblingsProof#violation_order` | 生产比较器按紧凑 JSON 的 UTF-8 字节比较违规。源码检查固定两侧缓冲清空、序列化输入和稳定排序调用，编码和排序依赖锁定的库。 |
| `src/shacl/SiblingsProof#focus_order`、`src/shacl/SiblingsProof#focus_fallback` | 若两行首字段均为字符串焦点，且编码在任一结束前已有不同字节，后续字段不改变已有顺序。相同焦点、前缀遇到结束和缺少可用首字段时比较整行。生产 AST 固定首字段、保守判定和回退。JSON 字段迭代与编码由锁定的 serde_json 提供。 |
| `src/shacl/SiblingsProof#cached_conforms` | 请求检查通过后，对同一 Shape/焦点的缓存以借用方式判空，与原有预算化访问的判定及状态一致。 |
| `src/shacl/SiblingsProof#cached_visit_key` | 借用查找的两级索引按形状、焦点的顺序选择原来的缓存项。 |
| `src/shacl/SiblingsProof#cached_report` | 转发命中缓存的完整违规序列与原预算访问返回相同的行和访问状态。行复制沿用 Rust 的 Vec 与 JSON Value 实现。 |

## 前提如何成立

`src/shacl/TargetsProof#choose_correct` 和 `src/shacl/TargetsProof#discover_correct` 给出根与目标。S1 的 `src/shacl/VisitProof#evaluate_restores` 在结束时恢复访问状态。内置配置使用当前引擎的固定图，外部配置纳入三元组数及全部词项，二者均纳入有序可达集。`src/engine/IsolationProof#fetch_sound` 只在相同配置复用。`src/shacl/ComposedProof#qualified_batch_exact`、`src/shacl/ValueReportProof#aggregate_values_exact` 接通逐值和批量结果。第三方解析、编译、求值依 B4，来源标注见 [AP10](ap10-provenance.md)。

受控的简单属性路径、属性对取值和闭合 Shape 读取使用 [K1 的物理窗口](cost-model.md)。入口检查核对当前作用域、闭包视图以及停止错误传播。普通读取沿用原游标。Rudof 原生调用、约束内比较与属性读取后的工作各自保留现有停止粒度。

受控报告在求值状态释放后检查请求，在排序与去重之间复查。`src/shacl/ReportProof#aggregate_checked_correct` 从生产 MIR 核对求值错误优先、两次检查的传递以及两次成功时得到原规格的完整报告。入口检查核对读取同一作用域。两个阶段的停止与跳过相应工作由原生对照复验。

完整原生图的初始化使用同一物理窗口。入口检查固定单构建者、等待时检查作用域、读取已完成结果，以及构建后先检查停止状态再发布的顺序。原生对照分别绕过发布前检查和等待检查，验证同一缓存能重试，以及等待者能独立返回。依赖标准锁、线程调度和 Rudof 单次调用。

## 独立对照

[数据类型分支对照](../tests/v4_shacl.rs)在新加载的引擎和预先构造全图的引擎间比较五个完整报告与来源。路径分类及组件白名单由 Rust 语法检查固定，Lean 检查布尔准入条件，第三方校验器对单焦点的处理由原生测试核对。

只选择其中一个属性时，其兄弟仍影响计数。改变外部 Shapes、反转组合路径、后续出现环和不同值分别复验。跨图重复的游标反例在读取第一个值后取消，要求直接属性与出边读取都能在返回前观察错误。字节分帧证明不对摘要无碰撞作断言。

## 验收标识

- [错误规格](../scripts/core-cases.tsv)对应 `sibling`、`byte_order`。
- [单边 Rust 变体](../scripts/check-lean-source-mutants.py)包含 `decision-09`、`decision-09report`、`decision-09cache`、`decision-09sort` 和 `decision-09focus`。 `decision-09cache-key` 调换了两级查键，原生回归 `shacl::tests::repeated_property_child_preserves_the_exact_visit_budget` 检出预算被多扣。
- [原生复验](../scripts/check-api-regressions.py)使用 `selected_property_keeps_native_sibling_constraints`、`direct_select_preserves_each_solution_before_deduplication`、`logical_lists_propagate_late_errors_and_keep_repeated_members`、`shacl::tests::report_rows_keep_compact_json_order_with_reused_keys` 和 `shacl::tests::report_focus_preview_matches_the_full_json_order`。
- `decision-09cache-report` 把命中的违规序列替换为空，由 Lean 和 `native_values_preserve_lexical_identity_and_parent_visits` 检出。
- `api-validate-projection-components` 移除局部原生组件前的请求检查，由入口语法检查与 `shacl::native_cache_tests::projected_native_checks_between_components` 拒绝。
- 报告检查使用独立反例 `report_check_order`、Rust 变体 `report-before-sort`、`report-after-sort` 及原生测试 `shacl::report::tests::report_stops_before_sort_and_after_sort`。

[同一提交的生产证明和反例检查](core-v4-decisions.md#复验)须同时通过。
