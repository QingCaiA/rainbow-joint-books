# 定理、原题接口与证明位置

[论文](PAPER.md)中的阶数断言针对实际最小起点。若定理输入含有限集合，图只取该集合上的限制。除原例、图接口和继承模块外，本次代码位于 Rainbow.Hinge 命名空间，九点图位于其 Nine 子命名空间。

| 结论 | 定义与 Lean 声明 | 范围 |
|---|---|---|
| 原题量词及实际计边 | [Copy](Rainbow/Graph.lean#L17) · [Universal](Rainbow/Graph.lean#L22) · [mass](Rainbow/Basic.lean#L16) · [Matches](Rainbow/Simultaneous.lean#L11) | 沿用，一条无向边的两个方向分别计数 |
| 线性、超线性、旧幂次与判定接口 | [LinearGrowth](Rainbow/Boundary.lean#L15) · [Superlinear](Rainbow/Boundary.lean#L24) · [Gap](Rainbow/Boundary.lean#L19) · [Decides](Rainbow/Classification.lean#L14) | 沿用，Gap 的下界指数为 23/22 |
| §2 反向排序精确配额 | [ReversePay](Rainbow/Alternate.lean#L10) · [alternate](Rainbow/Alternate.lean#L54) | 镜像及分配沿用，改变黑点次序 |
| 定理 1 与三边路径阻碍 | [Thick](Rainbow/Spine.lean#L9) · [Stars](Rainbow/Spine.lean#L12) · [thick_rule](Rainbow/Spine.lean#L77) · [star_test](Rainbow/Spine.lean#L100) · [star_linear](Rainbow/Spine.lean#L118) · [path](Rainbow/Test.lean#L27) | 任意有限简单图。失败时所有正整数 k 都有 8k 起点 |
| §3 第二条保留边与叶点限制 | [second](Rainbow/Test.lean#L49) · [two_in_book](Rainbow/Test.lean#L35) · [arm_of_stars](Rainbow/Test.lean#L86) | 只需度数和及两块交集条件 |
| §4 深度与唯一色 | [Deep](Rainbow/Depth.lean#L16) · [Seed](Rainbow/Pivot.lean#L16) · [Hot](Rainbow/Pivot.lean#L13) · [unique](Rainbow/Pivot.lean#L38) | Deep 沿用。新起始构形需要四条边全异色 |
| §4 局部阻挡及分歧列 | [localObstruction](Rainbow/LocalViews.lean#L19) · [localViews](Rainbow/LocalViews.lean#L50) · [promote](Rainbow/Separate.lean#L30) · [shared](Rainbow/Separate.lean#L41) · [weak_pair](Rainbow/Separate.lean#L51) | 局部化已有双视角方法，区分两个方向 |
| §5 集中估计 | [incoming_sum](Rainbow/Profiles.lean#L21) · [focused](Rainbow/Profiles.lean#L51) · [hot_pairs](Rainbow/Incidence.lean#L24) · [residual](Rainbow/Incidence.lean#L64) · [coverage](Rainbow/Rows.lean#L18) · [column](Rainbow/Rows.lean#L75) | 前两项沿用。新估计对全体和可接入点集各使用一次计费 |
| §6 跨档计数 | [echoes](Rainbow/Switch.lean#L15) · [switch](Rainbow/Switch.lean#L36) · [misses](Rainbow/CrossTier.lean#L12) · [cross](Rainbow/CrossTier.lean#L69) | 无起始构形时第二档行数总量受限 |
| §7 有限强迫与整数尺度 | [distribute_two](Rainbow/Quotas.lean#L6) · [jointRate](Rainbow/JointRate.lean#L9) · [integral](Rainbow/JointRate.lean#L27) · [finite_seed](Rainbow/ForceSeed.lean#L15) · [force_seed](Rainbow/ForceSeed.lean#L65) | 分配沿用。有限引理和所有充分大 k 的强迫都是对全部实现 |
| §8 任意页及枝条 | [Draw](Rainbow/Start.lean#L9) · [start](Rainbow/Start.lean#L15) · [addStep](Rainbow/Grow.lean#L8) · [coneDraw](Rainbow/Assembly.lean#L61) · [bookDraw](Rainbow/Assembly.lean#L103) | 禁止所有已占点对的颜色，涵盖不相连的底森林 |
| §8 单页改换锥点 | [toHook](Rainbow/Hook.lean#L21) · [hookStart](Rainbow/Hook.lean#L36) · [hookDraw](Rainbow/Hook.lean#L88) · [arm_copy](Rainbow/Join.lean#L28) | 三角形可以接在任意底树点。两个分支共同给出副本 |
| 定理 2 混合情形下界 | [JointGap](Rainbow/Dichotomy.lean#L11) · [arm_gap](Rainbow/Dichotomy.lean#L25) · [weaken](Rainbow/Dichotomy.lean#L17) | 16/15 下界，存在性与一般上界沿用 |
| 定理 2 完整二分 | [Arm](Rainbow/Test.lean#L11) · [Test](Rainbow/Test.lean#L16) · [necessary](Rainbow/Dichotomy.lean#L49) · [dichotomy](Rainbow/Dichotomy.lean#L72) | 无排除 Mixed 的假设。两部分各自至少三点且边数满足下限 |
| 定理 3 三项检验 | [Back](Rainbow/Reverse.lean#L9) · [Slot](Rainbow/Slot.lean#L8) · [sufficient_orders](Rainbow/Certificates.lean#L34) · [three_tests](Rainbow/Certificates.lean#L55) | 两个旧次序无需共用秩。充要性限于定理 2 的输入 |
| 原图 A、B 及未定例 C 的旧性质 | [example_linear](Rainbow/Blocks.lean#L128) · [linear](Rainbow/Variants.lean#L64) · [remaining](Rainbow/Variants.lean#L167) | 前作结果，完整重放 |
| C 的线性问题与定量界 | [caseC](Rainbow/Contrast.lean#L10) · [all_books](Rainbow/BookCap.lean#L112) · [contains](Rainbow/Brackets.lean#L10) · [bounds](Rainbow/Brackets.lean#L24) | 超线性和下界新增，上界由所含书图转移 |
| D 的分离与四例对照 | [D](Rainbow/Contrast.lean#L28) · [obstruction](Rainbow/Contrast.lean#L137) · [caseD](Rainbow/Contrast.lean#L149) · [comparison](Rainbow/Contrast.lean#L160) | D 通过旧次序、分支和划分，仍为线性 |

## 复核入口

[Audit.lean](Audit.lean) 打印阈值和结构定义，对全部公开具名定理与引理逐项检查类型并打印公理，还打印本次 Hinge 命名空间的全部公开定理证明。最后对所有项目声明合并审计传递公理，包括私有及自动生成的声明。[Replay.lean](Replay.lean) 在只含外部导入的环境重放全部项目声明。[核验记录](verification/check.txt) 可直接用完整名字查找目标。Lean 安装和锁定的外部依赖是信任输入。

[有限实验](examples.py)不参与证明。它既不枚举所有可能的精确配额实现，也不计算最小起点。定理 1 的全图方向是必要性，定理 2 与定理 3 的双向性限于各自写出的两部分假设。
