# 布尔函数的 Möbius 模式复杂度

**一个布尔函数只有两个可能的输出，但组成它的四个单项式，能留下七种不同的取值记录。为什么恰好是七种？**

**Hexagon 英文预印本**　[Möbius Patterns of Boolean Functions at Fixed Sparsity](https://hexagonmath.org/2612.09765v1)

[Zhongshu Li](https://hexagonmath.org/users/user_abbd0e08-0f77-45cf-b74a-f015d55821b1) · 2612.09765v1 · [阅读 PDF（6 页）](https://hexagonmath.org/pdf/2612.09765v1) · [下载 LaTeX 源码](https://hexagonmath.org/src/2612.09765v1) · [BibTeX](https://hexagonmath.org/api/bibtex/2612.09765v1) · [引用信息](CITATION.cff)

[查看极值定理的形式化证明](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/0cf8095332bd25ec148072031d26039e97617d3f/lean/Conjectures/LogRank/MobiusPatternMaximum.lean#L863) · [查看原猜想](https://drops.dagstuhl.de/storage/00lipics/lipics-vol219-stacs2022/LIPIcs.STACS.2022.49/LIPIcs.STACS.2022.49.pdf#page=14)

李忠恕 · [我们的哥德巴赫社区](https://www.goldbach.tech/)

## 从四项到任意多项

考虑四个布尔变量构成的函数

$$
f(v,z,u,y)=v-zv+zu-zyu.
$$

当 $z=0$ 时，输出是 $v$。当 $z=1$ 时，输出是 $u(1-y)$。现在按 $v,zv,zu,zyu$ 的顺序，记录每个单项式取零还是取一。

| 输入条件 | 可能的记录 |
| --- | --- |
| $z=1$ 且 $v=0$ | 0000、0010、0011 |
| $z=1$ 且 $v=1$ | 1100、1110、1111 |
| $z=0$ | 0000、1000 |

去掉重复的 0000，恰好剩七种。当 $z=1$ 时，前两项在求和中抵消，但它们的取值仍记录了 $v$。重复这个操作，每增加两个单项式，模式数就翻倍再加一。

**对每个非负整数 $s$，在所有实多线性展开恰有 $s$ 个非零项的布尔函数中，模式数的最大值为**

$$
2^{\lceil s/2\rceil}+2^{\lfloor s/2\rfloor}-1.
$$

这里允许有限变量集任意变化，非零常数项计入 $s$。例如 $s=4$ 时，任何构造都不能产生第八种模式。

## 这个公式回答了什么问题？

2022 年，Mande、Sanyal 与 Sherif 在[会议论文的猜想 4.5](https://drops.dagstuhl.de/storage/00lipics/lipics-vol219-stacs2022/LIPIcs.STACS.2022.49/LIPIcs.STACS.2022.49.pdf#page=14)中提出，模式数的对数能否由稀疏度的某个严格低于一次的幂控制。该猜想在[长版论文](https://arxiv.org/pdf/2105.01963v3#page=20)中编号为 4.7。

- **否定猜想**　只用偶数项构造就够了。令 $s=2k$，模式数达到 $2^{k+1}-1$，其二进制对数至少为 $k$。
- **证明最优性**　所有模式对交运算封闭。通过同时追踪单元素模式的个数，可以证明一个更一般的集合族上界，排除所有更大的例子。
- **计算通信量**　对实秩为 $r\ge 2$ 的完整布尔与运算通信矩阵，确定性单向通信所需的最坏定长消息恰为 $\lceil r/2\rceil+1$ 比特。这里对所有此秩的矩阵取最大值。一般双向通信的对数秩猜想仍在这一结论的范围之外。

[Haemers 与 Peeters 在 2012 年的论文](https://emis.de/ft/34073#page=2)已给出相关对称零一矩阵的数量级上界和递推构造。本文第六节逐块说明已有构造与布尔函数的关系，并区分两类矩阵的适用范围。

## 证明与正文如何对应？

下表按 [Hexagon 预印本第 1 版](https://hexagonmath.org/2612.09765v1)的章节顺序列出证明。Goldbach 已收录的结果链接到原始提交，补充证明链接到本仓库首次收录该声明的提交。

| 论文位置 | Lean 证明 |
| --- | --- |
| 第 1 节 · 展开与极值 | [展开存在性](https://github.com/CARL-JOSEPH-LEE/mobius-patterns/blob/f2a9d00fc6492bdde49be49c8d83a55b5e6585bb/Paper/Rank.lean#L55) · [系数唯一性](https://github.com/CARL-JOSEPH-LEE/mobius-patterns/blob/f2a9d00fc6492bdde49be49c8d83a55b5e6585bb/Paper/Rank.lean#L58) · [Goldbach 极值定理](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/0cf8095332bd25ec148072031d26039e97617d3f/lean/Conjectures/LogRank/MobiusPatternMaximum.lean#L863) · [直接对布尔函数取最大值](https://github.com/CARL-JOSEPH-LEE/mobius-patterns/blob/f2a9d00fc6492bdde49be49c8d83a55b5e6585bb/Paper/Results.lean#L44) |
| 命题 2.1 · 选择器 | [系数公式](https://github.com/CARL-JOSEPH-LEE/mobius-patterns/blob/f2a9d00fc6492bdde49be49c8d83a55b5e6585bb/Paper/Selector.lean#L38) · [模式集合分解](https://github.com/CARL-JOSEPH-LEE/mobius-patterns/blob/f2a9d00fc6492bdde49be49c8d83a55b5e6585bb/Paper/Selector.lean#L109) · [两条递推式](https://github.com/CARL-JOSEPH-LEE/mobius-patterns/blob/f2a9d00fc6492bdde49be49c8d83a55b5e6585bb/Paper/Selector.lean#L135) · [四项七模式](https://github.com/CARL-JOSEPH-LEE/mobius-patterns/blob/f2a9d00fc6492bdde49be49c8d83a55b5e6585bb/Paper/Results.lean#L61) |
| 第 2 节 · 取等 | [Goldbach 的带符号构造](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/0cf8095332bd25ec148072031d26039e97617d3f/lean/Conjectures/LogRank/MobiusPatternMaximum.lean#L828) · [论文的逐阶构造](https://github.com/CARL-JOSEPH-LEE/mobius-patterns/blob/f2a9d00fc6492bdde49be49c8d83a55b5e6585bb/Paper/Extremizers.lean#L62) · [偶数项](https://github.com/CARL-JOSEPH-LEE/mobius-patterns/blob/f2a9d00fc6492bdde49be49c8d83a55b5e6585bb/Paper/Extremizers.lean#L72) · [奇数项](https://github.com/CARL-JOSEPH-LEE/mobius-patterns/blob/f2a9d00fc6492bdde49be49c8d83a55b5e6585bb/Paper/Extremizers.lean#L77) |
| 推论 2.2 · 否定原猜想 | [最初的幂次反例](https://github.com/CARL-JOSEPH-LEE/mobius-patterns/blob/7f6c2a88097f75b05d77908f3eb643aa0bde0aa1/Paper/Refutation.lean#L24) · [显式偶数项反例](https://github.com/CARL-JOSEPH-LEE/mobius-patterns/blob/f2a9d00fc6492bdde49be49c8d83a55b5e6585bb/Paper/Extremizers.lean#L98) · [对数的增长阶](https://github.com/CARL-JOSEPH-LEE/mobius-patterns/blob/f2a9d00fc6492bdde49be49c8d83a55b5e6585bb/Paper/Results.lean#L105) |
| 引理 3.1 · 区间限制 | [Goldbach 中的交封闭情形](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/0cf8095332bd25ec148072031d26039e97617d3f/lean/Conjectures/LogRank/MobiusPatternMaximum.lean#L418) · [去掉交封闭假设的完整陈述](https://github.com/CARL-JOSEPH-LEE/mobius-patterns/blob/f2a9d00fc6492bdde49be49c8d83a55b5e6585bb/Paper/Results.lean#L17) |
| 定理 3.2 与第 4 节 · 上界 | [归纳估计](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/0cf8095332bd25ec148072031d26039e97617d3f/lean/Conjectures/LogRank/MobiusPatternMaximum.lean#L515) · [整数形式](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/0cf8095332bd25ec148072031d26039e97617d3f/lean/Conjectures/LogRank/MobiusPatternMaximum.lean#L536) · [正文的实数形式](https://github.com/CARL-JOSEPH-LEE/mobius-patterns/blob/f2a9d00fc6492bdde49be49c8d83a55b5e6585bb/Paper/Results.lean#L93) |
| 第 3 节 · 取等条件 | [单元素模式与极小支撑等价](https://github.com/CARL-JOSEPH-LEE/mobius-patterns/blob/f2a9d00fc6492bdde49be49c8d83a55b5e6585bb/Paper/Minimal.lean#L15) · [最少个数](https://github.com/CARL-JOSEPH-LEE/mobius-patterns/blob/f2a9d00fc6492bdde49be49c8d83a55b5e6585bb/Paper/Minimal.lean#L30) · [每步增加一个](https://github.com/CARL-JOSEPH-LEE/mobius-patterns/blob/f2a9d00fc6492bdde49be49c8d83a55b5e6585bb/Paper/Minimal.lean#L50) · [仅有一个时的取等例子](https://github.com/CARL-JOSEPH-LEE/mobius-patterns/blob/f2a9d00fc6492bdde49be49c8d83a55b5e6585bb/Paper/Extremizers.lean#L83) |
| 引理 5.1 · 实秩与模式 | [矩阵分解](https://github.com/CARL-JOSEPH-LEE/mobius-patterns/blob/f2a9d00fc6492bdde49be49c8d83a55b5e6585bb/Paper/Rank.lean#L90) · [秩等于稀疏度](https://github.com/CARL-JOSEPH-LEE/mobius-patterns/blob/f2a9d00fc6492bdde49be49c8d83a55b5e6585bb/Paper/Rank.lean#L104) · [行与模式的等价性](https://github.com/CARL-JOSEPH-LEE/mobius-patterns/blob/f2a9d00fc6492bdde49be49c8d83a55b5e6585bb/Paper/Results.lean#L75) · [不同行数](https://github.com/CARL-JOSEPH-LEE/mobius-patterns/blob/7f6c2a88097f75b05d77908f3eb643aa0bde0aa1/Paper/Rows.lean#L67) |
| 推论 5.2 · 最优单向代价 | [定长二进制编码](https://github.com/CARL-JOSEPH-LEE/mobius-patterns/blob/f2a9d00fc6492bdde49be49c8d83a55b5e6585bb/Paper/Communication.lean#L22) · [最小位数](https://github.com/CARL-JOSEPH-LEE/mobius-patterns/blob/f2a9d00fc6492bdde49be49c8d83a55b5e6585bb/Paper/Communication.lean#L43) · [幂次界](https://github.com/CARL-JOSEPH-LEE/mobius-patterns/blob/7f6c2a88097f75b05d77908f3eb643aa0bde0aa1/Paper/Rows.lean#L81) · [给定秩时的最大值](https://github.com/CARL-JOSEPH-LEE/mobius-patterns/blob/f2a9d00fc6492bdde49be49c8d83a55b5e6585bb/Paper/Communication.lean#L57) |
| 第 5 节 · 交互通信 | [按位置读取数据位](https://github.com/CARL-JOSEPH-LEE/mobius-patterns/blob/f2a9d00fc6492bdde49be49c8d83a55b5e6585bb/Paper/Interaction.lean#L59) · [受限读位协议](https://github.com/CARL-JOSEPH-LEE/mobius-patterns/blob/880ff9624510ec5dce2ce5d369d5f971bbb52b4a/Paper/Interaction.lean#L115) · [全输入双消息协议](https://github.com/CARL-JOSEPH-LEE/mobius-patterns/blob/f2a9d00fc6492bdde49be49c8d83a55b5e6585bb/Paper/Interaction.lean#L74) · [同一函数的单向与双向界](https://github.com/CARL-JOSEPH-LEE/mobius-patterns/blob/f2a9d00fc6492bdde49be49c8d83a55b5e6585bb/Paper/Interaction.lean#L98) |
| 第 6 节 · 约化矩阵 | [行代表](https://github.com/CARL-JOSEPH-LEE/mobius-patterns/blob/f2a9d00fc6492bdde49be49c8d83a55b5e6585bb/Paper/Reduction.lean#L61) · [无重复行](https://github.com/CARL-JOSEPH-LEE/mobius-patterns/blob/f2a9d00fc6492bdde49be49c8d83a55b5e6585bb/Paper/Reduction.lean#L36) · [无零行](https://github.com/CARL-JOSEPH-LEE/mobius-patterns/blob/f2a9d00fc6492bdde49be49c8d83a55b5e6585bb/Paper/Reduction.lean#L40) · [恢复原矩阵](https://github.com/CARL-JOSEPH-LEE/mobius-patterns/blob/f2a9d00fc6492bdde49be49c8d83a55b5e6585bb/Paper/Reduction.lean#L80) · [秩不变](https://github.com/CARL-JOSEPH-LEE/mobius-patterns/blob/f2a9d00fc6492bdde49be49c8d83a55b5e6585bb/Paper/Reduction.lean#L103) |
| 第 6 节 · 分块递推 | [各分块的值](https://github.com/CARL-JOSEPH-LEE/mobius-patterns/blob/f2a9d00fc6492bdde49be49c8d83a55b5e6585bb/Paper/Blocks.lean#L44) · [新代表的完备性](https://github.com/CARL-JOSEPH-LEE/mobius-patterns/blob/f2a9d00fc6492bdde49be49c8d83a55b5e6585bb/Paper/Blocks.lean#L62) · [偶数初值](https://github.com/CARL-JOSEPH-LEE/mobius-patterns/blob/f2a9d00fc6492bdde49be49c8d83a55b5e6585bb/Paper/Blocks.lean#L113) · [奇数初值](https://github.com/CARL-JOSEPH-LEE/mobius-patterns/blob/f2a9d00fc6492bdde49be49c8d83a55b5e6585bb/Paper/Blocks.lean#L126) · [完整递推](https://github.com/CARL-JOSEPH-LEE/mobius-patterns/blob/f2a9d00fc6492bdde49be49c8d83a55b5e6585bb/Paper/Blocks.lean#L147) |

两种取等证明相互独立。Goldbach 原证明先构造集合族，再实现为带符号的多项式。本文从零函数和单变量函数出发，每一层加入一个开关位和一个数据位。补充代码从布尔函数出发定义稀疏度、模式与通信矩阵，证明了同一批选择器只需 $s$ 个变量即可达到模式数上界。当 $s\ge 3$ 时，取等所需的单元素模式数也恰好最少。

读位任务与全输入任务的通信量不同。在受限任务中，Bob 发送所需位置，Alice 回传一位。在任意输入上，两人各发送 $\lceil\log_2(k+1)\rceil$ 位就足够计算偶数项选择器的值。这里给出的是双向上界。

## 在本地复核

使用仓库指定的 Lean 4.36.0 与锁定的数学库版本。在已安装 Lean 工具链管理器的环境中，从仓库根目录运行以下命令。

~~~sh
lake exe cache get
lake build
lake env lean Audit.lean
~~~

[公理检查](https://github.com/CARL-JOSEPH-LEE/mobius-patterns/blob/880ff9624510ec5dce2ce5d369d5f971bbb52b4a/Audit.lean)覆盖 47 项声明，均只依赖命题外延、经典选择与商类型公理。官方源文件保留了原有的模块导入方式，编译器可能提示采用新模块系统。

## 来源与致谢

[哥德巴赫研究题目](https://www.goldbach.tech/problems/log-rank/?lemma=L-log-rank-mobius-pattern-maximum)的[已采用证明](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/0cf8095332bd25ec148072031d26039e97617d3f/lean/Conjectures/LogRank/MobiusPatternMaximum.lean#L863)按原样收录，其余证明见上表。感谢哥德巴赫社区提供研究与验证平台。OpenAI Codex 参与研究、形式化和写作。

预印本于 2026 年 12 月 28 日在 Hexagon 公开，采用 [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) 许可。仓库代码采用 [Apache 2.0](LICENSE) 许可。引用形式化证明时请注明所用的提交哈希，原始证明的出处见[来源声明](NOTICE)。

## Palomar 核验版本

本分支将论文配套代码迁移到 Lean 模块系统。上文的历史链接、文件哈希及原样保留的说明均对应[迁移前的版本](https://github.com/CARL-JOSEPH-LEE/mobius-patterns/tree/b3df1cb79285db0425d144b272730e5732f95771)。

核验范围见[独立命题](Challenge.lean)、[证明入口](Solution.lean)和[来源与范围说明](formalization.yaml)。命题文件按核验规范留空。证明入口单独导入已证明的模块，不导入命题文件。

```sh
lake exe cache get
lake build Challenge Solution
```
