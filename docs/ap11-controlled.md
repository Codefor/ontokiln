# AP11 受控执行、诊断和取消

同一快照、确定性选择和请求下，执行完整时交付普通答案。取消、超时、工作超限和输出耗尽具有独立结果。仅显式允许的 SELECT 行数超限可返回标记过的前缀。

适用[公共前提和 B2、B3、B5](core-v4-audit.md#b-类可信边界)。[适配器检查](../scripts/ast-edges/src/decisions/meter.rs)与[生产决策证明](../crates/reasoner/src/v4/StopProof.lean)分别核对调用和提取后的语义。

| 必验定理 | 结论 |
|---|---|
| `crates/reasoner/src/v4/StopProof#boundary`、`crates/reasoner/src/v4/StopProof#bounded_increment`、`crates/reasoner/src/v4/StopProof#usage`、`crates/reasoner/src/v4/StopProof#poll` | 第 N 次可用，第 N+1 次拒绝。有限上限内不会靠饱和加法绕过拒绝。检查计划行回调及到达截止时刻的判断。 |
| `crates/reasoner/src/v4/StopProof#frame`、`crates/reasoner/src/v4/StopProof#comparisons`、`crates/reasoner/src/v4/StopProof#ordered` | 缓冲以同时占用计算，显式释放和析构合起来还原其他持有者的用量。归并时每次比较消费一个下标，输出有序并保留两侧全部重数。 |
| `crates/reasoner/src/v4/StopProof#first_failure`、`crates/reasoner/src/v4/StopProof#one_event`、`crates/reasoner/src/v4/StopProof#sticky`、`crates/reasoner/src/v4/StopProof#stop_wins` | 从首次停止开始，后续成功与其他错误均不能取代原停止原因。 |
| `crates/reasoner/src/v4/StopProof#collect_rows`、`crates/reasoner/src/v4/StopProof#outcome` | 对任意已观察需求序列、空答案、错误、ASK 和 SELECT，交付结果等于产品发布规格。 |
| `crates/reasoner/src/v4/SortCostProof#bound`、`crates/reasoner/src/v4/SortCostProof#progress` | 受控排序比较次数上界和安全下标条件。 |
| `crates/reasoner/src/v4/StageCostProof#boundary`、`crates/reasoner/src/v4/StageCostProof#marginal`、`crates/reasoner/src/v4/StageCostProof#total` | 六类不重叠阶段增量与请求总量一致。 |
| `crates/reasoner/src/v4/HashJoinCostProof#prefix_exact`、`crates/reasoner/src/v4/HashJoinCostProof#minimal` | 内连接和无条件左连接按需读取同一哈希桶，保留既有输出前缀，只计实际尝试的候选。 |
| `crates/reasoner/src/v4/RequestCostProof#delivery`、`crates/reasoner/src/v4/RequestCostProof#reserved`、`crates/reasoner/src/v4/RequestCostProof#work`、`crates/reasoner/src/v4/RequestCostProof#resident` | 超额释放和未清余额阻止发布。给定访问与占用轨迹时，工作量和共享空间可组合。 |
| `crates/reasoner/src/v4/RuntimeBudgetProof#machine_exact`、`crates/reasoner/src/v4/RuntimeBudgetProof#separator_exact`、`crates/reasoner/src/v4/RuntimeBudgetProof#releases_exact` | 常驻请求共享聚合的实时 UTF-8 额度，包含分隔符，归还后恢复原占用。派生阶段和最终查询共用这一作用域。原生 SHACL 的准备、组件输入和报告按同一加法边界准入。[原生计算单位](../src/shacl/NativeMeterProof.lean)核对每个焦点的输入数和空输入最低费用。Rudof 求值前提归 AP09。 |
| `crates/reasoner/src/v4/OutputCostProof#append_exact`、`crates/reasoner/src/v4/OutputCostProof#exact`、`crates/reasoner/src/v4/OutputCostProof#window_bound` | 逐片写入的接受边界等于最终 JSON 字节上限，窗口余量为 1 到 4096 字节。由原生回归核对序列化器的完整结果和取消后丢弃。 |
| `crates/compiler/src/v4_materialize/governed/ForecastProof#batch`、`crates/compiler/src/v4_materialize/governed/ForecastProof#rounds` | 给定扇出和容量后，预算入口按区间价格计算批量查找并约束成功的闭包轮次。 |
| `crates/compiler/src/v4_materialize/governed/GovernorProof#trace`、`crates/compiler/src/v4_materialize/governed/GovernorProof#pool` | 所有收费事件都通过时累计值不超过上限。归还一份预留保留其他持有者的份额。 |
| `crates/compiler/src/v4_materialize/governed/StrategyProof#optimal`、`crates/compiler/src/v4_materialize/governed/StrategyProof#cheapest_access` | 按给定代价及可行性，在两个候选中选出较便宜的可行方案。 |
| `crates/compiler/src/v4_materialize/governed/OptionalProof#complete`、`crates/compiler/src/v4_materialize/governed/OptionalProof#bagBound` | 在右侧已完整求值的前提下，无匹配时补一行，有匹配时保留重数。 |
| `crates/compiler/src/v4_materialize/governed/DistinctProof#runs`、`crates/compiler/src/v4_materialize/governed/DistinctProof#address`、`crates/compiler/src/v4_materialize/governed/DistinctProof#portfolio` | 在首键有序或词典有效的前提下验证去重判断及位图地址，三个候选按可行性选择最低报价。 |
| `crates/compiler/src/v4_materialize/governed/PredicateProof#scope`、`crates/compiler/src/v4_materialize/governed/PredicateProof#charge` | 按三值语义保留满足条件的可选解，右侧为空时补左行。给定指令序列时按每次求值计费。 |
| `crates/compiler/src/v4_materialize/governed/SampleProof#inside`、`crates/compiler/src/v4_materialize/governed/SampleProof#bounded`、`crates/compiler/src/v4_materialize/governed/SampleProof#sparse` | 采样位置在物理区间内，校准扇出位于均摊估计与区间上限之间。稀疏样本整批估算匹配数，实际命中数需独立计量。 |
| `crates/compiler/src/v4_materialize/governed/BatchProof#exact`、`crates/compiler/src/v4_materialize/governed/BatchProof#saving` | 给定一批区间宽度时，批量估价等于逐次定位与物理访问之和。宽度来自采样时，费用仍是预测。 |
| `crates/compiler/src/v4_materialize/governed/HybridProof#payload`、`crates/compiler/src/v4_materialize/governed/HybridProof#minimum` | 移除单张表保留其他载荷。给定候选及其估价，按两项额度筛选后保留预计工作量最低者。 |
| `crates/compiler/src/v4_materialize/governed/RetryProof#remaining`、`crates/compiler/src/v4_materialize/governed/RetryProof#held`、`crates/compiler/src/v4_materialize/governed/RetryProof#together` | 回退只使用已预留空间和剩余额度。峰值保留较大值，扣费等价于两段连续执行。 |
| `crates/compiler/src/v4_materialize/governed/BlockProof#sliced`、`crates/compiler/src/v4_materialize/governed/BlockProof#ordered` | 首匹配已确定投影时，每个有结果的首匹配只需一条记录。假设分段及切片正确，按次数展开保持行顺序和重数，记录数不超过首区间宽度与 LIMIT 中较小者。 |
| `crates/compiler/src/v4_materialize/governed/AdmissionProof#authorized`、`crates/compiler/src/v4_materialize/governed/AdmissionProof#metered` | 报价筛选后若尝试重复投影绑定计划，其最大工作区须装得下，工作额度须为正。仍由原额度限制计量轨迹。 |
| `crates/compiler/src/v4_materialize/governed/RuleByteAdmissionProof#boundary`、`crates/compiler/src/v4_materialize/governed/RuleByteAdmissionProof#lease_fits`、`crates/compiler/src/v4_materialize/governed/RuleByteAdmissionProof#append_fits` | 规则绑定计划的初始工作区须装入可租用的整字空间，首轮报价须装入正工作额度。追加事实仍逐次核对实际租约。 |

[预算执行](governed.md)是独立入口。限定代数内，计划可改变未排序的枚举顺序，公开结果按 SPARQL 多重集合同判定。固定工作区含紧凑结果，不含准备和序列化。

## 前提如何成立

Q2–Q4 给出绑定、叠加图和读取序列，见 `crates/reasoner/src/v4/RoutedProof#connected`。`src/engine/IsolationProof#derive_correct` 管理逐次输入。检查 Metered 和 Scope 共用本次计量、缓冲成对释放、排序比较点及 eval 中按所属函数排列的回调。排序按同一全序比较，等键间不附加稳定次序要求。AP08 负责链内去重、阶段访问与事实预算。

## 独立对照

在聚合、ASK、排序和子查询中分别超限。即使求值器吞掉中间错误也应停止。关闭首次错误记录会使这类请求泄漏答案。这里的工作单位是实际扫描、计划行、连接候选、路径步、排序比较及缓冲项。线程调度、RSS 和从取消到停止的墙钟时间由 C 类测量。

## 验收标识

- [错误规格](../scripts/core-cases.tsv)对应 `exact_cap`、`sticky_stop`。
- [单边 Rust 变体](../scripts/check-lean-source-mutants.py)包含 `decision-11`、`decision-11stop`、`cost-runtime-ceiling`。
- [原生复验](../scripts/check-api-regressions.py)使用 `inner_scans_cannot_publish_partial_aggregates_or_false_negatives`。

[同一提交的生产证明和反例检查](core-v4-decisions.md#复验)须同时通过。

K2 的 `crates/pack/src/v4/SpaceCostProof#sort_bound` 和 K3 的 `crates/reasoner/src/v4/MeterCostProof#bounded`、`crates/reasoner/src/v4/MeterCostProof#cleanup` 分别核对分页逻辑空间、有限额度与清理。详见[成本模型与前提](cost-model.md)。
