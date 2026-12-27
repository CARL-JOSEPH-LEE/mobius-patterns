# 布尔函数的 Möbius 模式复杂度

**一个布尔函数只有两个可能的输出，但组成它的四个单项式，能留下七种不同的取值记录。为什么恰好是七种？**

[阅读中文论文](docs/mobius-zh.pdf) · [查看排版源码](docs/mobius-zh.tex) · [查看极值定理的形式化证明](Conjectures/LogRank/MobiusPatternMaximum.lean#L863) · [查看原猜想](https://drops.dagstuhl.de/storage/00lipics/lipics-vol219-stacs2022/LIPIcs.STACS.2022.49/LIPIcs.STACS.2022.49.pdf#page=14)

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

| 中文论文 | 可核查的 Lean 证明 |
| --- | --- |
| 定理 1.1，全部稀疏度的精确极值 | [平台采用的主定理](Conjectures/LogRank/MobiusPatternMaximum.lean#L863) |
| 第二节，每个稀疏度都能取到等号 | [取值为正负一的系数构造](Conjectures/LogRank/MobiusPatternMaximum.lean#L828) |
| 推论 2.2，排除指数中的幂次改进 | [由主定理推出反例](Paper/Refutation.lean#L24) |
| 定理 3.2，带单元素约束的交封闭集合族界 | [归纳估计](Conjectures/LogRank/MobiusPatternMaximum.lean#L515) 和 [整数形式](Conjectures/LogRank/MobiusPatternMaximum.lean#L536) |
| 引理 5.1，不同行数等于模式数 | [用最小的区分单项式恢复模式](Paper/Rows.lean#L29) 和 [行数等式](Paper/Rows.lean#L67) |
| 推论 5.2，最大模式数所处的二进制区间 | [幂次上下界](Paper/Rows.lean#L81) |

正文用开关递推给出极值例子。Lean 先构造集合族，再把它实现为布尔函数。两条路线证明同一可达性结论。第三节的取等必要条件由整数形式直接推出。实秩分解、消息编码和历史构造的对应关系由论文给出数学证明。

## 在本地复核

使用仓库指定的 Lean 4.36.0 与锁定的数学库版本。在已安装 Lean 工具链管理器的环境中，从仓库根目录运行以下命令。

~~~sh
lake exe cache get
lake build
lake env lean Audit.lean
~~~

[公理检查](Audit.lean)列出六个关键声明的依赖。此版本的检查结果均为命题外延、经典选择与商类型公理。官方源文件保留了原有的模块导入方式，编译器可能提示采用新模块系统。

若要重新编译中文论文，可使用以下命令。排版优先使用华文宋体、华文中宋和华文楷体。缺少华文宋体时使用开源 Fandol 字体。字体不同可能改变分页。

~~~sh
tectonic docs/mobius-zh.tex
~~~

## 来源与致谢

[哥德巴赫研究题目](https://www.goldbach.tech/problems/log-rank/?lemma=L-log-rank-mobius-pattern-maximum)的[已采用证明](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/0cf8095332bd25ec148072031d26039e97617d3f/lean/Conjectures/LogRank/MobiusPatternMaximum.lean#L863)按原样收录，其余证明见上表。感谢哥德巴赫社区提供研究与验证平台。OpenAI Codex 参与研究、形式化和写作。

代码使用 [Apache 2.0 许可证](LICENSE)，论文与源码的权利说明见[来源声明](NOTICE)。
