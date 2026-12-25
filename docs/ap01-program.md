# AP01 规则展开、最小闭包与构建交付

四种 profile 只接受声明的组合。普通入口和计时入口对相同有序输入给出相同物理事实、断言位与来源，计时值不参与相等。未知 profile、无规则模式下附加用户规则、非法规则或可达的非法头必须拒绝。

适用[公共前提和 B1、B2、B5](core-v4-audit.md#b-类可信边界)。[适配器检查](../scripts/ast-edges/src/decisions/program.rs)与[生产决策证明](../crates/compiler/src/v4_materialize/ProfileSeedProof.lean)分别核对调用和提取后的语义。

| 必验定理 | 结论 |
|---|---|
| `crates/compiler/src/v4_materialize/ProfileSeedProof#profiles`、`crates/compiler/src/v4_materialize/ProfileSeedProof#user_rules`、`crates/compiler/src/v4_materialize/ProfileSeedProof#templates` | 逐项核对准入列表、两条构建路径的守卫、内置规则头、体顺序与过滤条件。以变量改名后的签名对照独立模板。 |
| `crates/compiler/src/v4_materialize/ProfileSeedProof#extensions`、`crates/compiler/src/v4_materialize/ProfileSeedProof#list_edges`、`crates/compiler/src/v4_materialize/ProfileSeedProof#step`、`crates/compiler/src/v4_materialize/ProfileSeedProof#list_guard`、`crates/compiler/src/v4_materialize/ProfileSeedProof#list_spec` | 列表从物理默认图读取，逐步检查空白节点、未访问、长度上限 16 和唯一 first/rest。空链拒绝，逆向成员交换端点并检查资源条件。 |
| `crates/compiler/src/v4_materialize/ProfileSeedProof#seed`、`crates/compiler/src/v4_materialize/ProfileSeedProof#variable_and_fixed` | 固定谓词的索引并集包含头与体。遇到变量谓词保留全部输入，稠密优化不删除所需断言。 |
| `crates/compiler/src/v4_materialize/ProfileSeedProof#no_invalid_head`、`crates/compiler/src/v4_materialize/ProfileSeedProof#published` | 非完成状态不得组装结果。成功仅追加不属于断言集的推导，仍为最小闭包。 |

## 前提如何成立

C1–C4 将冻结数据映射到统一词典与来源列。`crates/compiler/src/v4/RdfSourceProof#compact_sources` 给出分组来源。M1–M6 对正规化程序核对准入、绑定、过滤、实例化。M7 的 `crates/compiler/src/v4_materialize/RdfSaturationProof#checked_exact` 与 `src/engine/RdfKernelProof#pipeline` 提供上表最后一步所需的饱和结果。无规则路径直接组装断言。计时回调只接收阶段，`BuildMeter::finish` 将相同 Pack 送入 `src/engine/PublicationProof#publish_correct` 对应入口。

## 独立对照

对照含仅作规则头的显式谓词和跨文档递归链。将唯一边判断取反会拒绝合法链。将未知 profile 当作有效、遇到无效头仍发布也违反成功和失败两侧规格。

## 验收标识

- [错误规格](../scripts/core-cases.tsv)对应 `profiles_exact`、`list_branch`。
- [单边 Rust 变体](../scripts/check-lean-source-mutants.py)包含 `decision-01`、`decision-01list`。
- [原生复验](../scripts/check-api-regressions.py)使用 `public_build_and_compile_materialize_paths_keep_the_same_complete_pack`、`property_chain_lists_across_documents_retain_full_recursive_closure`。

[同一提交的生产证明和反例检查](core-v4-decisions.md#复验)须同时通过。


## 全量构建的请求期限

`engine::controlled::build` 从源准备开始使用同一个取消令牌和截止时间。已有冻结源时，`build_prepared` 从追加源及规范化开始计时。只有完成物化、Pack 校验及最终停止检查才返回 Engine。Pack 的写出仍通过保存入口应用输出字节上限。

规范化每 256 条词项或四元组检查停止。Pack 压实每 256 条语句在校验前检查，并在建立索引前后检查。来源行按最多 8,192 行排序，每段开始前和全部分段排序结束后检查停止。各段在 Pack 压实时按四元组归并并逐段释放，归并继续使用压实窗口。初始规则索引、前沿转换、Pack 索引和词典排序的检查分别见下文。K30 的 `crates/compiler/src/v4/BuildBudgetProof#normalize_window`、`crates/compiler/src/v4/BuildBudgetProof#compact_window`、`crates/compiler/src/v4/BuildBudgetProof#pack_gate` 和 `crates/compiler/src/v4/BuildBudgetProof#delivery_gate` 绑定这些位置及错误传播。底层闭包、词项和行压实继续用原源码规格验证。

### 冻结链式语料对照

固定 100 万条显式三元组，生成器与 `v4_capacity --facts 1000000` 相同。输入总长 7,099,915 B，SHA-256 为 `e047dd2117d3e7d7b3c722f218441c1196fd8f2d6bfd48e45420266ee752ef6a`。使用 `datalog-v1` 和两条可达规则，独立期望 45,000 条推导、10 轮。冻结源在计时前读入。Linux 同机单核、单 Rayon 线程，预热一组后轮换八组。进程 CPU 和最大 RSS 取 `wait4`，包含进程启动、源准备和析构。

| 路径 | 准备后耗时中位数 | 截止样本最慢 | 进程 CPU 中位数 | 峰值 RSS 中位数 |
| --- | ---: | ---: | ---: | ---: |
| `f9508ff` 普通构建 | 288.92 ms | | 1.024 s | 53,316 KiB |
| 新版普通构建 | 301.30 ms | | 1.048 s | 53,466 KiB |
| 新版受控构建，无期限 | 281.09 ms | | 1.004 s | 53,438 KiB |
| 30 ms 期限 | 69.43 ms | 79.18 ms | 0.803 s | 40,176 KiB |
| 120 ms 期限 | 155.38 ms | 166.73 ms | 0.881 s | 53,488 KiB |

两种期限均有八组返回 `TimedOut` 且无 Engine。三种完成路径保存的 Pack SHA-256 一致，为 `141da45de177b374894df214812b9c57e07df88da50f2dab8d7587063ddf8441`。首批完整受控与普通路径相对基线的配对中位差为 −1.65 ms 和 +19.06 ms。同一对二进制复验时，配对差为 +2.37 ms 和 −3.28 ms。复验的 30 ms 期限返回中位数为 34.33 ms，最慢 37.00 ms，120 ms 期限为 211.89 ms，最慢 229.10 ms。两批的收益集中在提前停止的请求，取消延迟仍随耗时最长的单次调用波动。

运行 `cargo build --release --locked --example v4_build_budget_bench`。按 `v4_capacity` 的同一 Turtle 生成器写一份 `0.ttl`，Source 文档 ID 为 `0.ttl`。将 `v4_capacity` 的两条规则以 JSON 传给 `--rules`。调用 `v4_build_budget_bench sources.json datalog-v1 --rules rules.json` 测普通构建，加 `--checked` 测受控构建，可选 `--timeout-ms 30` 或 `--timeout-ms 120`。成功时加 `--verify-pack FILE` 以在计时之外生成可比字节。旧版对照使用同一例程的普通构建调用。

### 受控来源行排序

用上述冻结输入，对照 `aa68d0e` 和分段排序，在同一 Linux 核和一个 Rayon 线程上各预热一次、轮换 15 组 Release 进程。两版均使用受控入口。耗时从冻结源准备后计，峰值 RSS 包含进程启动、冻结源准备和析构。

| 路径 | 构建耗时中位数 | 进程 CPU 中位数 | 峰值 RSS 中位数 |
| --- | ---: | ---: | ---: |
| 120 ms 期限 | 159.81 → 123.12 ms | 0.910 → 0.855 s | 53,436 → 41,944 KiB |
| 完整受控 | 279.15 → 241.08 ms | 1.023 → 0.984 s | 53,484 → 56,888 KiB |
| 完整普通 | 283.67 → 278.79 ms | 1.037 → 1.023 s | 53,472 → 53,460 KiB |

15 对超时均无 Engine，最慢返回 185.98 → 125.29 ms。四线程上的 8 对完整受控构建中位数为 247.66 → 213.09 ms，峰值 RSS 为 53,664 → 56,854 KiB。每次成功的规则构建核对 100 万显式事实、45,000 条推导和 10 轮。两版各自的普通和受控 Pack 在 `datalog-v1` 和 `no-rules-v1` 上逐字节一致。

先收集所有段再释放来源列的候选，使完整受控进程的峰值 RSS 升到约 60,832 KiB。交付版本从末端取出四元组，在剩余来源跨过一半、四分之一和零时缩小缓冲。早停减少了进程 RSS，完整构建仍多约 3.3 MiB。单次分配、缩容和析构也会影响取消耗时。K31 从生产 Rust 核对分段、边界检查、来源位置、归并和错误传播。排序及堆采用 Rust 标准库合同。

### 规则饱和的取消检查

受控构建在首次种子索引前、每轮开始、每轮更新前沿前和返回闭包前检查同一请求。每轮中，各规则的 pivot 与候选四元组共用 256 次访问的窗口。遇到停止时逐层还原绑定，丢弃本次构建。普通构建沿用原来的索引和规则求值路径。[K32](cost-model.md#k32-受控规则饱和的候选检查) 的窗口以开始处理的访问计数。

以 `d96abaf` 为基线复用百万事实语料。单核和 1 个 Rayon 线程轮换 15 对 Release 进程，60 ms 期限的返回中位数从 72.57 降到 63.70 ms，最慢从 93.82 降到 67.14 ms，14 对更快。15 对均超时且无 Engine，进程峰值 RSS 中位数为 40,228 → 40,156 KiB。完整受控构建中位数为 216.62 → 227.64 ms，配对差中位数为 +7.48 ms。四线程的 8 对中位数为 218.54 → 218.50 ms。另一批在同一核同时交错比较基线、初版受控实现和交付版，9 组百万事实的完整构建中位数分别为 224.49、228.02 和 213.79 ms。完整用时随批次波动。所有完成构建仍产生 45,000 条推导、10 轮及逐字节相同的 Pack；无规则配置也通过 Pack 对照。

过滤密集样本包含 5,120 条默认图 N-Triples，先写 `<urn:left:i> <urn:left> <urn:seed> .`（`i=0..1023`），再写 `<urn:shared> <urn:right> <urn:right:i> .`（`i=0..4095`），每行一个换行符。源文档 ID 为 `filtered.nt`，输入 SHA-256 为 `9ef01431c55108931f52309c975ec960f8a4d1a8fe88f7847d245fa672531c6e`。规则对以上两条模式的 `?l`、`?r` 组合应用 `isLiteral(?r)`，通过时推导 `?l <urn:inferred> ?r`。完整闭包只含 5,120 条显式事实。8 对同核 Release 构建的 60 ms 截止返回中位数为 137.06 → 60.47 ms，最大值为 176.00 → 60.68 ms。完整构建中位数为 143.57 → 167.15 ms，两边峰值 RSS 中位数均为 16,084 KiB。三版本交错复验的完整中位数分别为 146.80、186.09 和 172.40 ms。该样本仍有控制开销。

### Pack 最终校验的取消检查

受控构建的最终校验分别按 256 个词项对、四元组、文档、来源行、来源 ID 和索引行检查请求。来源 ID 的窗口跨行，SPO、POS、OSP 各自保留跨窗口的前一个键。通过全部校验后再检查一次。普通构建与加载继续使用原来源和索引校验器。[K33 规格](cost-model.md#k33-pack-最终校验的停止窗口)

以 `a173098` 为基线，在同一 Linux 核和一个 Rayon 线程上，使用 225 万条已排序事实和一份来源，交错测 15 对 Release 进程。阶段期限从索引构建后的最后一个检查点开始，返回时计到临时数据释放。CPU 包含前面的整个 Pack 构建。

| 最终校验阶段 | 耗时中位数 | 最大观测值 | 进程 CPU 中位数 |
| --- | ---: | ---: | ---: |
| 2 ms 期限 | 84.41 → 9.78 ms | 112.85 → 11.53 ms | 0.288 → 0.215 s |
| 25 ms 期限 | 88.46 → 32.29 ms | 108.49 → 36.57 ms | 0.290 → 0.229 s |
| 完整校验 | 81.46 → 83.24 ms | 107.26 → 94.46 ms | 0.302 → 0.297 s |

停止样本均无 Pack，完成样本的 Pack 摘要一致。两边在进入最终校验前已构建列和索引，提前停止的峰值 RSS 中位数都约 91 MiB。阶段截止独立于 SDK 的完整构建期限。

在两个源码版本上用同一个 [阶段探针](../examples/v4_pack_validation_probe.rs) 构建 `cargo build --release --locked --example v4_pack_validation_probe`。同核交错运行 `v4_pack_validation_probe --deadline-ms 2`、`--deadline-ms 25` 和不加期限的调用。成功时加 `--pack FILE` 在计时外写出。默认生成 225 万条事实。对尚无 K34 检查的版本，传入 `--index-polls 1` 时最终校验的计时起点是第 `ceil(rows / 256) + 4` 次调用。

复用百万事实递归链语料和 `v4_build_budget_bench --checked --timeout-ms 210`。15 对同核 Release 构建中，基线 15 次超时，新版 14 次超时、1 次在 208.03 ms 完成。两版都超时的 14 对中，返回中位数为 220.43 → 215.61 ms，最大值为 247.66 → 235.71 ms。无期限的完整受控构建中位数为 229.76 → 227.76 ms。同一语料的普通和受控完成路径 Pack 摘要与上文相同。索引构造和其他阶段仍可能推迟停止。


### Pack 二级索引构造的取消检查

密集路径的计数、游标前缀和、重置、散射在每批最多 4,096 项前检查请求。相邻窗口延续同一计数和输出游标，普通构建执行同一遍历并编译掉检查。稀疏路径在 POS 与 OSP 排序之间检查。单次比较排序、SPO 排序、索引向量分配和释放仍可能延迟返回。[K34 规格](cost-model.md#k34-pack-二级索引构造的停止窗口)

AP01 的索引阶段依赖 `crates/pack/src/v4/IndexBudgetProof#window_bound` 和 `crates/pack/src/v4/IndexBudgetProof#saturating_end` 约束每次检查前后的窗尾，`crates/pack/src/v4/IndexBudgetProof#count_resume` 和 `crates/pack/src/v4/IndexBudgetProof#scatter_resume` 核对跨窗计数及散射，`crates/pack/src/v4/IndexBudgetProof#sparse_gate` 核对两次稀疏排序之间的错误传播。

以 `7f16e60` 为基线，在同一 Linux 核和一个 Rayon 线程上，每组预热后交错测 15 对 Release 进程。两组均为 225 万行，密集组沿用最终校验样本。稀疏组有 281,266 个词项，每个主语至多八行，谓词序号依次递增，宾语为探针生成的确定性整数序列。

| 二级索引阶段 | 耗时中位数 | 最大观测值 | 进程 CPU 中位数 |
| --- | ---: | ---: | ---: |
| 密集，2 ms 期限 | 71.44 → 8.43 ms | 82.68 → 10.46 ms | 0.205 → 0.135 s |
| 密集，完整 | 65.50 → 69.57 ms | 81.00 → 76.79 ms | 0.286 → 0.294 s |
| 稀疏，2 ms 期限 | 940.34 → 504.76 ms | 1,013.37 → 554.30 ms | 1.177 → 0.731 s |
| 稀疏，完整 | 878.99 → 874.43 ms | 982.40 → 973.22 ms | 1.270 → 1.241 s |

期限从二级索引开始前的检查计时，提前停止计到返回，完整样本计到索引构造后的检查。CPU 和 RSS 覆盖整个探针进程。停止时密集组峰值 RSS 均约 91 MiB，稀疏组均约 131 MiB。60 次停止均无 Pack。两组完成样本逐字节一致，SHA-256 分别为 `9501ea269c263498b5dfab345488feb500d12abe8cc613c0d4be4d07f794fa6d` 和 `5be361b8670bce118a6b815f24ab564164bb8f4f1e4052f74cca008f21739820`。

将本版探针放到两个源码版本。运行 `cargo build --release --locked --example v4_pack_validation_probe` 后，同核交错调用 `v4_pack_validation_probe --index --deadline-ms 2`，稀疏组另加 `--sparse`。基线调用加 `--index-polls 1`。完整阶段省略期限，字节对照另加 `--pack FILE` 后运行 `cmp`。


### 稀疏索引的分窗排序

受控稀疏构建从 4,096 行起，给宾语和谓词分别做稳定分桶。宾语沿用 SPO 的同键顺序生成 OSP，再按谓词生成 POS。窄编号区间用一趟计数散射，较宽区间逐字节处理。两阶段在扫描、清零、复制和散射的窗口前检查期限。OSP 复用尚未填充的 POS 行号缓冲区。高基数谓词可能额外需要每行四字节的行号暂存。[K35 规格](cost-model.md#k35-受控稀疏二级索引)

AP01 通过 `crates/pack/src/v4/IndexRadixProof#full_order` 和 `crates/pack/src/v4/IndexRadixProof#compact_order` 核对两种稳定排列，`crates/pack/src/v4/IndexRadixProof#osp_order` 和 `crates/pack/src/v4/IndexRadixProof#pos_order` 接到完整索引键，`crates/pack/src/v4/IndexRadixProof#final_buffer` 核对缓冲轮换的落点。

以 `0bc6d60` 为基线复用上节 225 万行语料。每档在同一台 Linux 主机上预热后交错运行 15 对 Release 进程。用 CPU 亲和性和 Rayon 线程数固定为 1 或 4。截止从索引构造前的检查开始计时，提前停止记录到函数返回，包含部分构建的释放。进程 CPU 和峰值 RSS 用 `wait4` 观察。

| 稀疏二级索引 | 阶段中位数 | 最大观测值 | 进程 CPU 中位数 |
| --- | ---: | ---: | ---: |
| 1 核，2 ms 期限 | 537.40 → 18.01 ms | 644.77 → 26.36 ms | 0.797 → 0.287 s |
| 4 核，2 ms 期限 | 149.34 → 17.90 ms | 176.67 → 24.57 ms | 0.749 → 0.267 s |
| 1 核，完整 | 955.76 → 176.42 ms | 1,008.86 → 200.45 ms | 1.359 → 0.564 s |
| 4 核，完整 | 256.57 → 172.94 ms | 304.61 → 208.78 ms | 1.372 → 0.571 s |

两组冻结 Pack 和上轮摘要逐字节一致。60 个期限样本均没有输出 Pack，稀疏峰值 RSS 约 131 MiB。单核密集索引中位数 66.40 → 71.31 ms，配对差 +5.46 ms，包含准备和最终校验的构造中位数 299.61 → 297.03 ms，峰值 RSS 约 91 MiB。稀疏对照语料使用 8 个谓词，未触发宽跨度谓词的行号暂存。

把本版探针放到两版源码并构建 `cargo build --release --locked --example v4_pack_validation_probe`。稀疏调用 `v4_pack_validation_probe --index --sparse`，基线加 `--index-polls 2`。期限档另加 `--deadline-ms 2`。对 225 万行冻结输入，可在两版传相应的 `--index-polls 2` 和 `--index-polls 3441`，跳过探针在准备期的统计。完整档另行用 `--pack FILE` 逐字节核对。

### 宽谓词的计数暂存

受控稀疏索引的谓词跨度大于 256 个编号、且不超过行数四分之一时，按跨度分配计数器并做一次稳定散射。[K35 的 `cursor_span`](../crates/pack/src/v4/IndexRadixProof.lean)证明准入等价于计数器载荷不超过物理行数对应的字节数。更大的跨度仍按有效字节处理。

以 `aa6f5dd` 为基线，在 225 万行冻结稀疏语料上把谓词扩到 281,265 个编号。同机按 1 核或 4 核固定亲和性和 Rayon 线程数，每档预热后交错测 15 对 Release 进程。谓词排序的额外数组从 9,000,000 字节降到 1,125,060 字节。

| 宽谓词二级索引 | 阶段中位数 | 含准备及校验的构造中位数 | 进程峰值 RSS 中位数 |
| --- | ---: | ---: | ---: |
| 1 核，完整 | 310.21 → 234.84 ms | 818.79 → 735.18 ms | 140.09 → 131.36 MiB |
| 4 核，完整 | 326.67 → 238.88 ms | 822.75 → 765.65 ms | 140.12 → 131.35 MiB |
| 1 核，200 ms 期限 | 221.59 → 219.39 ms | 608.17 → 608.80 ms | 140.11 → 131.31 MiB |

期限档计到返回并包含释放，30 次均无 Pack。完整档在计时外保存，三个输入的 Pack 逐字节一致。宽谓词 Pack 的 SHA-256 为 `3f6b138366447f286d3e793561f755f14b7fcae183804ea384c4aeedc0ddb37a`。8 谓词稀疏对照的索引中位数为 171.52 → 155.19 ms，密集为 65.78 → 60.62 ms，两组 RSS 持平。

将本版 [探针](../examples/v4_pack_validation_probe.rs)放到两版源码并构建。在候选版执行 `v4_pack_validation_probe --index --sparse --wide-predicates`，基线另加 `--index-polls 6194`。相同设置加 `--deadline-ms 200` 测期限档。

### 多图 SPO 的取消检查

受控构建直接归并至多 64 个连续的物理图段。图数更多时按宾语、谓词、主语做三趟稳定分桶，用已有三个索引缓冲区轮转。每次扫描、散射和最多 4,096 行的归并输出前都检查期限。单图直接使用行号顺序，小表用单个有界比较排序。K36 的 `crates/pack/src/v4/IndexPrimaryProof#graph_run`、`crates/pack/src/v4/IndexPrimaryProof#least_head` 和 `crates/pack/src/v4/IndexPrimaryProof#take_preserves` 核对同图排序、跨图选择及行号保全。 [K36 规格](cost-model.md#k36-受控多图-spo-排列)

以 `1a3e6f2` 为基线，固定 225 万行。图内按相同生成器设置主语、谓词和宾语，物理图编号顺序递增，末段使用默认图。每档交错跑 15 对 Release 进程，固定 Linux CPU 亲和性和 Rayon 线程数。数千图样本以 4,096 为目标，按每段 550 行实际写出 4,091 个图。SPO 阶段包含三组行号缓冲区的初始化，停止档计到返回并包含释放。

| 样本 | SPO 阶段中位数 | 含准备、二级索引和校验的构造中位数 |
| --- | ---: | ---: |
| 8 图，1 核，10 ms 截止 | 382.43 → 37.74 ms | 590.40 → 244.75 ms |
| 4,091 图，1 核，10 ms 截止 | 520.16 → 37.13 ms | 738.42 → 251.29 ms |
| 8 图，1 核，完整 | 371.57 → 84.81 ms | 947.10 → 660.91 ms |
| 8 图，4 核，完整 | 164.41 → 78.04 ms | 744.16 → 647.22 ms |
| 4,091 图，1 核，完整 | 458.88 → 293.55 ms | 1,047.38 → 873.35 ms |
| 4,091 图，4 核，完整 | 143.70 → 292.31 ms | 716.26 → 825.97 ms |
| 单图，1 核，完整 | 23.86 → 19.24 ms | 560.69 → 539.29 ms |

两个截止档的最大返回耗时分别为 423.12 → 49.89 ms 与 599.04 → 39.84 ms，60 次均无 Pack。三组完成 Pack 逐字节一致。进程峰值 RSS 约 131 MiB。4 核多图完整档耗时上升，进程 CPU 中位数由 1.112 降到 0.864 s，受控稳定分桶在请求线程上运行。

将本版 [阶段探针](../examples/v4_pack_validation_probe.rs)放到两版源码。运行 `cargo build --release --locked --example v4_pack_validation_probe` 后，交错调用 `v4_pack_validation_probe --primary --sparse --graphs 8` 或 `--graphs 4096`。基线加 `--primary-polls 1`。期限档加 `--deadline-ms 10`，完整档另行用 `--pack FILE` 对照。

### 多图 SPO 共用直方图

词项数不超过物理行数四分之一且走多图分桶时，从同一次物理行扫描累计三个词项坐标。三份计数先放在 POS，随后按需要搬到已读完的索引缓冲区。三个稳定散射共用原排序逻辑。生产提取的 `crates/pack/src/v4/IndexPrimaryProof#counted_scratch` 核对缓冲区准入，`crates/pack/src/v4/IndexPrimaryProof#counted_histogram` 核对预统计与对当前排列逐趟计数等价。

以 `2e922d3` 为基线，沿用 225 万行、4,091 图的冻结稀疏语料。Linux 同机固定 CPU 亲和性和 Rayon 线程数，每档交错运行 15 对 Release 进程。

| 样本 | SPO 阶段中位数 | 含准备、二级索引和校验的构造中位数 |
| --- | ---: | ---: |
| 4,091 图，1 核，完整 | 264.74 → 113.32 ms | 780.23 → 628.14 ms |
| 4,091 图，4 核，完整 | 341.43 → 146.18 ms | 999.13 → 812.61 ms |
| 4,091 图，1 核，10 ms 截止 | 28.63 → 28.51 ms | 194.31 → 192.71 ms |

4 核完整档的进程 CPU 中位数 1.040 → 0.867 s。三个布局的 Pack 逐字节一致，峰值 RSS 约 131 MiB。两个 10 ms 截止档共 60 次均无 Pack。8 图和单图沿用原路径，8 图单核完整构造中位数 434.01 → 454.99 ms，四核 449.64 → 455.51 ms，单图单核 623.21 → 636.84 ms。8 图四核和单图的配对构造差中位数分别为 −0.86 和 +5.24 ms。

沿用上节复现命令。基线用 `2e922d3` 版本的探针计算原分窗数，候选使用本版探针，均省略 `--primary-polls`。两个版本的生成器使用相同输入。

### 规则前沿转换的取消检查

首次规则建表在每个最多 4,096 条输入的窗口前检查期限。首现事实按输入顺序写入索引，重复事实仍占用一个窗口位置。每轮发射完成后，按 4,096 条的窗口排除已知事实、分段排序并写入下一轮前沿。排序在新事实向量中进行，堆头大小与段数成正比，归并结果直接写入完整关系、下一轮前沿和推导日志。停止时丢弃构建的私有状态。[K37 的生产源码提取与规格](cost-model.md#k37-受控规则前沿转换)

固定数字四元组使用 `[s % 17, s, p, s / 13]`，`s` 取 0 至 499,999。种子是 `p=1`，发射集合同时含 `p=1` 与 `p=2`，只建谓词索引。基线使用 `849e521` 的原前沿转换，在前后检查请求。对照版运行受控转换。Linux 同核、单 Rayon 线程，每档预热后交错 15 对 Release 进程。前沿耗时从进入转换前计到返回，包含转换内部的释放。进程 CPU 和峰值 RSS 包含种子、发射集合、结果核对和析构。

| 前沿期限 | 返回中位数 | 最慢样本 | 进程 CPU 中位数 | 峰值 RSS 中位数 |
| --- | ---: | ---: | ---: | ---: |
| 8 ms | 348.29 → 10.50 ms | 431.48 → 11.54 ms | 0.737 → 0.400 s | 107,256 → 73,628 KiB |
| 50 ms | 366.88 → 52.66 ms | 434.41 → 54.02 ms | 0.815 → 0.467 s | 107,260 → 76,156 KiB |
| 完整 | 361.98 → 393.21 ms | 451.22 → 453.36 ms | 0.793 → 0.836 s | 107,304 → 107,296 KiB |

两种期限的 60 次调用都返回停止。受控转换在过滤阶段停止，未写入下一轮。基线每次已写 50 万条后才返回停止。完整档逐行对照排序后的 50 万个期望事实，核对下一轮关系、推导顺序和集合大小。完整转换的配对耗时中位差为 +31.27 ms。

编译 `cargo test --release --locked -p ontokiln-compiler --lib --no-run`，用同一个测试可执行文件交错运行 `frontier_timing --ignored --nocapture`。设 `FRONTIER_MODE=baseline` 或 `checked`，设 `FRONTIER_TIMEOUT_MS=0`（完整）、`8` 或 `50`。在 Linux 用 `taskset` 固定同一 CPU、设 `RAYON_NUM_THREADS=1`，进程通过 `wait4` 采集 CPU 和峰值 RSS。

另用 50 万行真实 N-Triples 触发宽前沿。每行是 `<urn:s:{i:06d}> <urn:input> <urn:o:{i%251:03d}> .` 加一个换行符，`i=0..499999`。文件与文档 ID 都是 `copy.nt`，共 20,500,000 B，SHA-256 为 `4a6d4583505dc17c37e02076bfee478104669d215fed7e855610d7a5980c412e`。规则把 `?s <urn:input> ?o` 复制为 `?s <urn:derived> ?o`。复用 `v4_build_budget_bench sources.json datalog-v1 --rules rules.json --checked`。每次核对 50 万条显式事实、50 万条推导、两轮。通过 `--verify-pack` 比较基线普通、基线受控和本版受控三份 Pack，SHA-256 均为 `b9567289419b1ff25664182e5c97f480a989ccadd91d4b94fbb174cdf68f0c47`。

Linux 同核交错 15 对 Release 完整构建。冻结源就绪后，耗时中位数 1,361.42 → 1,393.28 ms，配对差中位数 +55.58 ms。进程 CPU 为 2.327 → 2.387 s，峰值 RSS 为 187,860 → 185,556 KiB。该批完成耗时前后有波动。受控转换的直接收益出现在宽前沿提前停止时，完成路径付出分段归并成本。

### 初始规则建表的取消检查

复用上一节的 50 万条 `copy.nt` 和复制规则。基线 `f8ac094`。Linux 固定一个逻辑核和一个 Rayon 线程，从冻结源准备完成开始计时。每档先预热一对，再交错运行 8 对 Release 进程。`--checked --timeout-ms 260` 档中，基线的阶段探针记录到 8 次均已完成初始索引才返回。新版在每批最多 4,096 条输入前检查期限，单批内共享普通构建的去重和索引写入。

| 截止时间 | 返回中位数 | 配对差中位数 | 最慢样本 | 进程 CPU 中位数 | 峰值 RSS 中位数 |
| --- | ---: | ---: | ---: | ---: | ---: |
| 240 ms | 311.75 → 252.79 ms | −53.52 ms | 397.59 → 260.04 ms | 1.149 → 1.071 s | 156,914 → 156,920 KiB |
| 260 ms | 324.90 → 273.61 ms | −51.88 ms | 361.61 → 279.61 ms | 1.126 → 1.085 s | 156,920 → 157,020 KiB |

所有测量均在超时后返回，无 Engine。240 ms 档的 8 个基线中有 4 个完成初始索引。另一逻辑核的 220 ms 和 260 ms 档分别得到 −51.87 ms 和 −25.04 ms 的配对差。该核的 380 ms 和 415 ms 档分别为 −2.29 ms 和 −1.35 ms。完整档的 8 对存在同核调度波动，配对差为 −19.56 ms，峰值 RSS 中位数为 160,838 → 160,786 KiB。

复跑命令为 `cargo build --release --locked --example v4_build_budget_bench` 和 `v4_build_budget_bench sources.json datalog-v1 --rules rules.json --checked --timeout-ms 260`。在没有截止时间的副本上以 `--verify-pack` 分别保存基线与新版的普通和受控构建，四份 SHA-256 均为 `b9567289419b1ff25664182e5c97f480a989ccadd91d4b94fbb174cdf68f0c47`。每次完整构建含 50 万显式事实、50 万推导和两轮。CPU 和 RSS 包含准备与析构。期限命中阶段随同机负载变化，可在初始索引调用返回后记录完成标记来确认。

### 全量规则编译直接查词典

全量构建直接借用合并后的有序词典。规则常量按规范拼写二分查找，以找到的位置为 Pack ID。用 `e36dca9` 的前一节语料复测时，这一步省去为每个词项建立的哈希项。增量构建有基底时，转换表只在复用旧快照的调用中存活。[K38 的生产提取与规格](cost-model.md#k38-全量规则编译的词项查找)

两份输入均为 50 万个显式三元组。宽词典沿用前一节的 `copy.nt`，合并后有 500,253 个词项。窄词典将每行主语编号换为 `i % 1000`，宾语换为整数除法 `i / 1000`，其余拼写、补零、换行、文档 ID 和规则相同，合并后有 1,502 个词项。输入 SHA-256 分别为 `4a6d4583505dc17c37e02076bfee478104669d215fed7e855610d7a5980c412e` 和 `5410644d90a51e66df888370150f6667e70b7414e49a838e483ad463b4f98a1f`。

Linux 同机固定一核、一个 Rayon 线程，预热一组后交错运行。宽词典 15 对，窄词典 7 对。构建计时从冻结源就绪后到 Pack 构造完成。进程 CPU 和峰值 RSS 用 `wait4` 观测，包含准备和析构。规则编译阶段用 `Instant` 从准备查找表或借用词典前计到 `compile_rules` 返回。探针同时分开计时 `words.par_sort_unstable_by`、`source_ids::allocate`、`rule_seed` 和 `frontier::seed_with`。

| 样本 | 查找准备与规则编译中位数 | 构建耗时中位数 | 进程 CPU 中位数 | 进程峰值 RSS 中位数 |
| --- | ---: | ---: | ---: | ---: |
| 宽词典 | 95.615 → 0.019 ms | 1,289.60 → 1,142.45 ms | 2.206 → 2.067 s | 184,228 → 158,512 KiB |
| 窄词典 | 0.078 → 0.006 ms | 649.61 → 644.94 ms | 1.078 → 1.110 s | 130,420 → 130,452 KiB |

构建的配对耗时中位差分别为 −104.65 ms 和 +2.13 ms。窄词典的完整构建差异在本批波动范围内。新版宽词典内，源词典排序中位数仍为 123.29 ms，词项编号为 25.20 ms。宽、窄两组的种子建表中位数为 83.05 和 80.73 ms。

每次核对 50 万条推导和 2 轮。以 `v4_build_budget_bench sources.json datalog-v1 --rules rules.json --checked` 对照，分别用 `--verify-pack` 保存两版普通和受控的结果。宽、窄两组的各四份 Pack 均逐字节一致，SHA-256 分别为 `b9567289419b1ff25664182e5c97f480a989ccadd91d4b94fbb174cdf68f0c47` 和 `2b67fbf3732d6d16ee3afad5b9eb0cd09972de389e800acdf557927ca6b4d7a7`。

### 受控词典排序和编号

受控编译先找公共拼写前缀，再对每个词项缓存后缀开头的八字节键和原位置。最多 4,096 项组成一个有序段，两路归并用两个键数组交替保存段的合并结果。键相同的词项按完整后缀比较。最后按排序结果移动拼写，沿用 C3 的编号和文档回填。在排序、归并及编号中检查同一请求。编号中途停止时丢弃部分词典。[K39 的生产提取与规格](cost-model.md#k39-受控词典排序与词项编号)

以 `e662ff2` 为基线，复用上节哈希固定的两份 50 万事实语料。Linux 同机单核、单 Rayon 线程，预热一次后交错运行。宽词典 15 对，窄词典 7 对。词典阶段从原拼写已经收集完成计到编号返回。完整构建从冻结输入准备完成计到 Pack 构造完成，进程 CPU 和峰值 RSS 由 `wait4` 取得。

| 样本 | 排序与编号中位数 | 完整构建中位数 | 进程 CPU 中位数 | 进程峰值 RSS 中位数 |
| --- | ---: | ---: | ---: | ---: |
| 宽词典 | 280.01 → 204.55 ms | 1,846.36 → 1,749.15 ms | 3.201 → 3.123 s | 159,948 → 161,112 KiB |
| 窄词典 | 0.272 → 0.298 ms | 1,095.93 → 1,083.12 ms | 1.818 → 1.832 s | 130,544 → 130,436 KiB |

完整构建配对耗时的中位差分别为 −82.71 和 +15.42 ms。两组均核对 50 万显式事实、50 万推导及两轮，基线与新版的普通和受控 Pack 在各自组内均逐字节一致，摘要与上节相同。复用上节的 `v4_build_budget_bench` 命令。词典阶段的 `Instant` 放在 `compile_parsed_with` 的词典排序前和 `Dictionary` 编号返回后。

独立探针用相同的 500,253 个拼写，以固定种子 1209 洗牌。每档交错 9 对 Release，另预热一对。期限从词典工作区准备前计起，耗时包括提前停止时的析构。5 ms 期限的返回中位数 169.07 → 57.30 ms，最慢 174.60 → 62.57 ms。20 ms 档的中位数 174.72 → 76.89 ms。完整排序及编号中位数 176.37 → 184.39 ms，进程峰值 RSS 51,180 → 65,128 KiB。这一探针的峰值反映词典暂存，完整构建中的其他阶段另占内存。

运行 `cargo test --release --locked -p ontokiln-compiler --lib --no-run`，在同一个测试可执行文件上用 `dictionary_timing --ignored --nocapture`。设置 `WORD_SORT_MODE=baseline` 或 `candidate` 和 `WORD_SORT_TIMEOUT_MS=0`、`5` 或 `20`。用 `taskset` 和 `RAYON_NUM_THREADS=1` 固定同一 Linux 核，交错启动各组进程。

再用相同的宽词典语料，从冻结源准备完成时启动受控构建期限，每档预热一对后交错八对。120 ms 档的返回中位数为 252.97 → 252.28 ms，配对差接近零。220 ms 档为 554.09 → 340.56 ms，最慢由 565.95 降到 344.82 ms。两档含预热共 36 次均返回 `TimedOut`，且无 Engine。绝对期限的返回包括已创建编译状态的释放，分别记录早期与词典阶段的取消表现。复现时给前述受控构建命令加 `--timeout-ms 120` 或 `--timeout-ms 220`。

### 复用具名节点的拼写缓冲

源解析后的具名节点已经拥有原始 IRI。编译词典时取出该字符串，按 OxRDF 的规范拼写在两端加入 ASCII 括号。缓冲容量足够时直接复用，容量不足时由 `String` 补足两个字节的空间。空白节点、字面量和嵌套三元组继续使用原格式化及类型标签。[C3 的生产提取与规格](../crates/compiler/src/v4/SourceSpellingProof.lean)

以 `b7eadbd` 为基线，沿用上节两份各 50 万条显式事实的冻结输入。同一 Linux 核、单 Rayon 线程，预热一对后交错运行 15 对宽词典及 7 对窄词典。收集从进入 `compile_parsed_with` 的词项搬运段计到词典排序开始前。构建耗时从冻结源准备后计到返回，进程 CPU 与峰值 RSS 包含准备及析构。

| 样本 | 拼写收集中位数 | 完整构建中位数 | 进程 CPU 中位数 | 进程峰值 RSS 中位数 |
| --- | ---: | ---: | ---: | ---: |
| 宽词典 | 196.53 → 148.22 ms | 1,756.19 → 1,580.70 ms | 3.137 → 2.855 s | 161,084 → 160,872 KiB |
| 窄词典 | 0.162 → 0.131 ms | 728.40 → 719.63 ms | 1.247 → 1.199 s | 130,432 → 130,440 KiB |

宽词典构建的配对耗时中位差为 −179.87 ms，窄词典为 −0.02 ms。两组核对 50 万推导与两轮，两版普通和受控构建均产生逐字节相同的 Pack。两份 Pack 的摘要与上节一致。复用 `v4_build_budget_bench` 命令和固定规则。可在 `compile_parsed_with` 的词项循环前及建立 `Dictionary` 前加阶段计时。

宽词典每个期限档预热一对并交错八对。120 ms 档的返回中位数为 262.05 → 256.17 ms，配对差 −3.97 ms，两版都在约 120.04 ms 发现超时。220 ms 档的返回中位数为 339.14 → 336.73 ms，配对差 −3.80 ms。两档各 18 次含预热，均返回 `TimedOut` 且无 Engine。使用 `--timeout-ms 120` 或 `220` 运行同一受控构建。

诊断探针在 `check_source_request` 发现超时时记录时间，在词项收集错误分支计时释放剩余 `HashMap::IntoIter` 以及已生成的拼写向量。120 ms 档两项释放合计的中位数为 63.71 → 59.23 ms。另一批基线的四次细分取样中，前述两项释放结束至编译调用返回仍耗时 74.39 至 80.83 ms，超时错误构造约 0.01 ms。释放成本仍是较短请求的主要延迟。

进一步对同一基线的词项收集错误分支显式依次释放 `mappings` 和 `parsed_sources`。同机三次 120 ms 期限样本中，释放文档的局部 ID 映射向量耗时 69.77 至 76.31 ms，释放剩余文档与事实列耗时 0.043 至 0.054 ms。映射原先在遍历各文档的拼写前分配，词项排序后才用于编号。

### 暂存左段的词典归并

归并时每次只复制左侧的有序段，再向原键数组写回。左段耗尽时，未读的右段已经位于输出位置。左段复制和归并写入都按 4,096 项检查期限，编号和相等前缀的完整拼写比较沿用原合同。[K39 的游标与行保全证明](cost-model.md#k39-受控词典排序与词项编号)

基线 `d94021d`。复用两份 50 万事实的冻结输入，每个样本在同一 Linux 核、单 Rayon 线程交错运行，先预热一对。宽词典有 500,252 个源词项进入排序，归并暂存的观测容量为 8,004,032 → 4,194,304 B，主键数组为 8,004,032 B。两份键数组的总容量从 15.27 降到 11.63 MiB。这里的容量只计键和行号的数组。

| 宽词典 | 排序与编号中位数 | 完整构建中位数 | 完整构建配对差 | 进程峰值 RSS 中位数 |
| --- | ---: | ---: | ---: | ---: |
| 12 对 | 105.85 → 100.86 ms | 909.61 → 927.99 ms | +25.29 ms | 160,880 → 160,480 KiB |
| 另一逻辑核 16 对 | 112.95 → 101.68 ms | 970.69 → 938.53 ms | −31.72 ms | 160,886 → 160,462 KiB |

两次词典阶段的配对差中位数为 −3.70 与 −7.64 ms。完整构建受其他阶段波动影响，两批配对差的方向不同。窄词典 6 对完整构建的配对差为 −11.71 ms，采用单段排序。宽词典 220 ms 截止档 8 对均超时且无 Engine，返回中位数为 232.32 → 232.34 ms。正式构建计时从冻结源准备后开始，进程 RSS 包含准备和析构。

复用 `v4_build_budget_bench` 及固定的源表和规则文件。在 `word_order::allocate` 外计时，在 `order` 返回前读取两个向量的 `capacity()` 并乘键的 `size_of`，用 `wait4` 记录进程峰值 RSS。在基线和新版上以 `--verify-pack` 分别保存普通和受控结果。每份输入的四份 Pack 字节一致，含 50 万显式事实、50 万条推导和两轮。

### 常驻进程的重复取消

在 `d94021d` 的宽词典冻结输入上，用同一进程先准备源，再调用 `controlled::build_prepared`，连续执行七次 120 ms 请求，最后无期限完整构建。前一次取消用于预热，后六次的返回时间、返回时 `VmRSS` 和 `VmHWM` 取进程内中位数，再跨进程取中位数。所有截止请求均无 Engine，完整请求均得到 50 万条推导和两轮。Linux glibc 2.36 上固定一核、一个 Rayon 线程，比较三组依次轮转的进程。

| 进程参数 | 准备中位数 | 受控调用返回耗时 | 返回时 RSS | 进程 RSS 高水位 |
| --- | ---: | ---: | ---: | ---: |
| 默认 | 745.62 ms | 184.40 ms | 83,272 KiB | 195,204 KiB |
| `MALLOC_MMAP_THRESHOLD_=131072` | 752.54 ms | 142.59 ms | 18,950 KiB | 158,180 KiB |
| 同一 mmap 阈值及 `MALLOC_TRIM_THRESHOLD_=-1` | 725.75 ms | 143.64 ms | 19,056 KiB | 158,288 KiB |

第一次用四对进程单独改变 trim 参数，配对差为准备 +43.75 ms、返回 −40.01 ms、返回时 RSS −63,298 KiB。glibc 2.36 的两个参数都会关掉动态阈值调整。只固定 mmap 阈值就复现了返回延迟及 RSS 差异。三组最终那次完整构建的返回中位数依次为 856、1,002、891 ms，每组各三次。参数只用于进程级诊断。[glibc 2.36 实现](https://github.com/bminor/glibc/blob/release/2.36/master/malloc/malloc.c#L5310-L5335)

### 本地词典按词项类型存储

每个解析文档的本地词典让具名节点使用只容纳 `NamedNode` 的哈希条目。空白节点、字面量和嵌套三元组使用另一份词项表。两个表共享原有的首次出现编号。源码投影的反向表引用同一份词项，按旧局部 ID 还原顺序。C3 核对两份表的合计与类型分支查找，C2 的选择、去重、跨文档类型约束及输出检查沿用既有规格。[C3 源码提取](../crates/compiler/src/v4/SourceSpellingProof.lean)

固定基线 `a311499`。宽、窄两份输入和复制规则沿用上文。字面量对照逐行写入 `<urn:s> <urn:input> "value-{i:06d}" .`，`i=0..499999`，每行结尾为换行符。文档 ID 为 `copy.nt`，文件 SHA-256 为 `6ad67871a64dcd1d54c7a2e898a9eb5d85028f8877cf81afce2c3dab5210fe90`。Linux 固定一核、单 Rayon 线程，预热一对后交错运行。

| 语料 | 准备中位数 | 准备后构建中位数 | 两段合计的配对差中位数 | 进程峰值 RSS 中位数 |
| --- | ---: | ---: | ---: | ---: |
| 宽词典，10 对 | 752.41 → 690.06 ms | 930.41 → 952.80 ms | −16.90 ms | 160,506 → 160,490 KiB |
| 窄词典，5 对 | 442.35 → 435.45 ms | 655.75 → 648.73 ms | −21.16 ms | 130,416 → 130,420 KiB |
| 字面量，6 对 | 716.28 → 722.97 ms | 1,369.39 → 1,403.27 ms | +48.71 ms | 163,724 → 163,694 KiB |
| 字面量复测，另一逻辑核 8 对 | 738.01 → 770.24 ms | 1,395.92 → 1,460.19 ms | +48.08 ms | 159,796 → 161,876 KiB |

复用 `v4_build_budget_bench --checked`，在 `prepare_sources` 外单独计时，随后累加调用返回的构建耗时。对三份输入各用 `--verify-pack` 保存两版普通和受控结果。每份输入的四份 Pack 字节一致，均核对 50 万条显式事实、50 万条推导和两轮。

同一宽输入的源码投影用 `subject_predicates={"urn:input"}` 和 `max_items=500000`。在另一逻辑核交错运行六对，预热一对。逐项核对 50 万个具名主体、词法顺序和文档成员 ID。准备的配对差 −88.70 ms，投影阶段 +35.18 ms，合计 −54.51 ms。进程峰值 RSS 中位数 227,244 → 190,254 KiB。

复用前一节的常驻重复取消步骤，默认 glibc 回收设置，每版四个进程。宽输入的 120 ms 档每次均无 Engine，调用返回中位数 185.64 → 184.68 ms，返回时 RSS 75,580 → 73,822 KiB，取消阶段的 RSS 高水位 187,518 → 107,610 KiB。每进程最后一次无期限构建均得出完整结果。在独立 `strace -k` 诊断中，最大本地表映射由 38,277,120 降到 17,305,600 B，释放栈指向 `reserve_rehash`。约 20.5 MB 的冻结源映射和约 21.0 MB 的拼写向量映射在两版都可观察到。系统调用诊断用于分配归因，耗时来自另起的同机对照。
