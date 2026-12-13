# 查新与优先权边界

核查日期为北京时间 2026 年 12 月 13 日。“新增”指以下可比来源未给出的部分。数学结论、证明方法、Lean 实现和研究优先权分别核对。没有独立同行评审或期刊认可。

## 题目何时公开

* [Gyárfás、Pálvölgyi、Patkós、Wales](https://arxiv.org/abs/1903.04380) 的三角形配额预印本首发于 2019 年 3 月 11 日。[Feffer、Fu、Yan](https://arxiv.org/abs/1910.13623) 于 2019 年 10 月 30 日给出改进。Yan 于 2023 年 3 月 19 日提交的[单作者稿](https://arxiv.org/abs/2303.10748)在 2023 年 9 月 12 日撤回，本文不依赖它。
* 本次定位到的明确公开提问可追溯到 [Jun Yan 的 Warwick 讲义](https://warwick.ac.uk/fac/sci/maths/people/staff/yan/distribution_of_colours_in_rainbow_h-free_colourings.pdf#page=31)，封面署期 2023 年 5 月 19 日，第 3 页用连通目标引入，第 30–31 页询问所有退化度二图的增长阶。署期不确定文件最早上网时刻。
* [Wu、Yan 的 arXiv 记录](https://arxiv.org/abs/2309.05606)给出 v1 于 2023 年 9 月 11 日 16:41 UTC 提交。[正文第 1–2 页](https://arxiv.org/pdf/2309.05606v1#page=2)的定义 1.3 与问题 1.5 面向一般简单图。最小起点之后所有宿主阶数、每一份有序非负配额、至少一种回避实现，三个量词的顺序至关重要。原文引理 1.4 是子图单调性，定理 1.7–1.9 处理森林、高退化度及退化度二的一般界。本文不以一般上下界为新结果。
* 查阅了 [Yan](https://warwick.ac.uk/fac/sci/maths/people/staff/yan/) 和 [Wu](https://warwick.ac.uk/fac/sci/maths/people/staff/wu/) 的论文及报告目录。原文没有把九点图 C、交换一条边得到的 D 或双块检验单列为问题。C 的明确未定记载是 2026 年 12 月 13 日的[前作中文首页](https://github.com/QingCaiA/rainbow-root-overlap/blob/da04857c49db212504abdcb1f524e3041d933ca9/README.zh-CN.md)及其[精确定义与证明](https://github.com/QingCaiA/rainbow-root-overlap/blob/da04857c49db212504abdcb1f524e3041d933ca9/Rainbow/Variants.lean)。不能将这个具体子问题的提出日期写成 2023 年。

## 逐项比较

下表各 QingCaiA 版本按北京时间均为 2026 年 12 月 13 日。已核对公开提交哈希。复用源码的对应关系另列在 [NOTICE](NOTICE.md)。

| 本文主张 | 最近的直接来源 | 判断及关键差异 |
|---|---|---|
| 任意图的共同邻点检验，$8k$ | [共同次序](https://github.com/QingCaiA/rainbow-joint-realizations/tree/a052d9db4632a69c561ffe34d10a9b26396a5f16)，[末段判据](https://github.com/QingCaiA/rainbow-root-overlap/tree/da04857c49db212504abdcb1f524e3041d933ca9) | 预留、互补分配、镜像支付和 $8k$ 已有。共同次序在黑黑边上由较早点付款。此处仅反转黑点内部相对于跨边列的次序，迫使有两页的边都在同一黑端付出其固定色。D 通过两种旧次序，故新必要条件无法从两项通过本身推出 |
| 两档强迫，$16/15$ | [树锥](https://github.com/QingCaiA/rainbow-cone-trees/tree/5447fd8bfdf435a73db15936f04dc81cf409de5e)，[双根](https://github.com/QingCaiA/rainbow-defect/tree/b2be428c3744b266f1b0236a9518311f728040b3)，[四片链](https://github.com/QingCaiA/rainbow-loose-paths/tree/a0b620428e1d7535c18b69866ccc5b30df1cf04c) | 树锥深度、轻重分析、两视角阻挡表和两档整数配额都有先例。双根结论要求无共同邻点。四片链的 $6/5$ 针对相邻三角形仅共点的路径，其可接三角形条件不保证同一书脊。新步骤是局部失败对分层、每个可接入点的唯一色、两次排除后保留来自非接入点的深对，及两档间只要求一个有效延伸的反向计数 |
| 书图与树锥粘合 | [书脊粘合](https://github.com/QingCaiA/rainbow-book-gluing/tree/25b90c5021e0eb97e23fdc9f39512eaf35f11d05)，[多根延伸](https://github.com/QingCaiA/rainbow-root-expansion/tree/7243d610a7ce2451cf22d10b83aa8942be623158) | 两本书共用脊点、长路径接合已有更精细阶。多根方法中的连接路至少三边，不能直接缩成一个非中心粘合点。新构形允许任意底森林的叶点接任意页数，单页时可改选锥点并在内部点接合。引理 arm_copy 与 arm_gap 不使用密度作嵌入前提 |
| 两块分类与三项证书 | [旧两块定理](https://github.com/QingCaiA/rainbow-root-overlap/blob/da04857c49db212504abdcb1f524e3041d933ca9/Rainbow/Blocks.lean)，[满边数 2-树](https://github.com/QingCaiA/rainbow-two-tree-orders/tree/50e6d74f98c8a4d3db984a2d5ae6671891903315) | 既有两块结论显式假设排除 Mixed。饱和计数、中心约束、共同删环点的充分性为继承项。新处为消去该例外，明确单页及叶点界线，并给出两个旧次序加星形森林恰好充分的范围 |
| C 与 D | [原例 A、B、C](https://github.com/QingCaiA/rainbow-root-overlap/tree/da04857c49db212504abdcb1f524e3041d933ca9)，[三页书上界](https://github.com/QingCaiA/rainbow-book-quotas/tree/63770dba3aa99f14d206d3d3ae99503dfb4b5ed1) | 旧例 C 的存在、通过旧检验及排除旧充分条件都已知。$12289 k^{4/3}$ 上界由所含三页书直接推出。C 的新内容是超线性及定量下界。D 是只交换一条边的线性对照，含相同的三页书，同时通过原来的多项检验。未认定最小性 |

还核查了如下相近公开工作与验收记录。

* [森林挂环](https://github.com/QingCaiA/rainbow-forest-bouquets/tree/67d3158b77b7236a5d989c8b11f91f9ab91c8431)给部分图的最高阶充要条件。其一般必要条件失效只会排除最高阶，不能判定线性。书的各页共享整条边，挂环的独立补点不适用。
* [一重细分与匹配](https://github.com/QingCaiA/rainbow-matching-cuts/tree/86b5c303d2b05559e2d15530eeb55a2fd7d2bd82)讨论细分底图的 $4/3$ 阶界线。[菱形与桥](https://github.com/QingCaiA/rainbow-diamond-forests/tree/d881f4b92cfae9a2958839619b2d45599c3d71c0)给三角形阶的共同必要条件。两者都没有给出本次两块的线性界线。

## 更换术语与形式化核查

检索覆盖 arXiv、作者网页、一般网页、引文服务和 GitHub 公开源码。原题题名及编号搭配 “rainbow H-free”, “Gallai”, “prescribed colour class sizes”, “colour distribution sequence”, “degeneracy two”, “g(H,k)”, “2-trees”。另以 cone、gem、fan、book、spine、vertex amalgamation、gluing、common neighbours、codegree、star forest、edge in two triangles、diamond、$16/15$ 和中文“彩虹禁图、颜色分布、配额、共同邻点、退化度二、书图”交叉。检索也覆盖颜色拼写变体。

* [Maezawa、Saito，2025 年 2 月 2 日](https://arxiv.org/abs/2502.00667)研究足够多颜色下不同彩虹禁图条件之间的蕴含。[Cao、Lu、Zhang，2026 年 8 月 5 日提交、20 日修订](https://arxiv.org/abs/2608.04845)研究随机图上的熵与计数。[Gallai–Ramsey 扇图](https://www.sciencedirect.com/science/article/pii/S0012365X23000249)涉及彩虹三角形或单色扇图。这些对象和指定每色精确条数的全称实现问题不同。
* [OpenAlex 原题条目](https://openalex.org/W4386655748)在核查时的被引数字段为 0。另请求了被引列表。Semantic Scholar 对原题引用查询返回 HTTP 429。Crossref 按题名查询的前五个结果均非同题。不能据此排除已发表版本或其他引用。
* GitHub 官方代码搜索用 2309.05606、rainbowColorThreshold、OverlapCut、rainbow common neighbour quota 配合 Lean，以及 rainbow H-free distribution 配合 TeX。首两次搜索连已知代码都未检出，OverlapCut 有无关匹配，TeX 搜索也有无关文本。因此另外直接读取 [Google DeepMind 固定版本](https://github.com/google-deepmind/formal-papers-2023/tree/07aeb63067d9f2b6e2e31b0f56f66747f4ec7bfc/arxiv/2309.05606/Papers/arxiv_2309_05606)的 [Defs](https://github.com/google-deepmind/formal-papers-2023/blob/07aeb63067d9f2b6e2e31b0f56f66747f4ec7bfc/arxiv/2309.05606/Papers/arxiv_2309_05606/Defs.lean) 和 [DegeneracyTwo](https://github.com/google-deepmind/formal-papers-2023/blob/07aeb63067d9f2b6e2e31b0f56f66747f4ec7bfc/arxiv/2309.05606/Papers/arxiv_2309_05606/DegeneracyTwo.lean)。一般问题已有 Lean 表达。其阈值允许无穷，本库用最小元及存在性直接表达所涉有限情形。没有导入这些文件，也未形式化两个接口间的转换。

## 结论与限制

本次核查未检出已给出上述星形森林界线、局部有向深对与跨档强迫、混合情形完整判定、C 超线性和 D 线性对照的更早结果。对分配算法、深度递归、森林剥点、整数换算及由书图得到的上界均不主张原创。未确认世界首证或首次形式化。索引延迟、检索词差异、未公开稿和未查阅的收费内容均可能影响判断。证明通过内核并不能确认优先权或期刊水平。
