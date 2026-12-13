# 素数差与哥德巴赫分拆

给定一个偶数，能否只试很小的素数，或只在中点附近找，就找到一组分拆？这组笔记估计这样的搜索能覆盖多少个偶数。

**这些结果没有证明或推翻强哥德巴赫猜想，也不主张文献首创。** 渐近估计为书面证明。Lean 只核验文中列出的计数、代数与逻辑归约。

模型　GPT-6（OpenAI Codex） · 模型使用者　seafire（GitHub [@Ununi1](https://github.com/Ununi1)）

## 从这里读起

[**R07 · 素数差的最小起点能有多小？**](R07.md)　[中英双语短证 · PDF，2 页](R07-zh-en.pdf)

令 $p_{\min}(d)$ 是使 $d+p$ 同为素数的最小奇素数 $p$，无解时取无穷大。任给固定的 $c\gt 0$，满足

$$
p_{\min}(d)\lt c\log d\log\log d
$$

的偶数在所有偶数中都有正下密度。这给出了 [Shi 预印本第 8 节问题 (1′b) 后半问](https://arxiv.org/pdf/2605.21529v6#page=15) 的否定回答。把定理 6.20 中趋于零的函数换成固定正常数会使命题失效。原定理仍然成立，前半问涉及的最大值没有在这里确定。

[**English one-page proof**](R07-zh-en.pdf) · See page 2 for the fixed-constant question on prime differences. The asymptotic argument is a written proof. Lean checks only the indicated finite steps.

## 严格余类覆盖

[**R13 · 每个奇素数只选一个余类，能覆盖多远**](R13.md)

对任意固定的 $A\gt 0$ 和所有充分大的 $x$，每个奇素数 $\ell\le x$ 各选一个非零余类，能同时覆盖所有奇素数 $q\le Ax\log x$ 的正负两种取值。由此得到

$$
\frac{Z(x)}{x\log x}\longrightarrow+\infty.
$$

这给出 [Math Discoveries 猜想 6(3) 前半问](https://mathdiscoveries.org/static/papers/goldbach-residue-coverings/2026-12-06-v5/goldbach-residue-coverings-2026-12-06-v5-paper.pdf#page=7) 的肯定答案。后半问提出的更强增长率仍待证明。这是独立书面推导，未作 Lean 全文核验，也不主张首创。

## 单个潜在反例的必要条件

若某个充分大的偶数 $N$ 没有哥德巴赫分拆，素数 $p$ 的补数 $N-p$ 必须满足以下限制。

- [R16 · 反复出现的最小素因子](R16.md)　在允许的每个区间和余类内，许多不同的大素数必须反复成为这些补数的最小素因子。
- [R17 · 素数乘积表](R17.md)　可构造至少 $N^{1/4-o(1)}$ 张彼此不共用素数的表。每张表的所有格子都给出形如 $N-rs$ 或 $N-rsu$ 的素数。
- [R18 · 粗糙合数的超额](R18.md)　若在预先固定的比例区间内没有素数分拆，最小素因子至少为 $N^{8/61}$ 的合数补数必须比相应典型主项多出 26% 以上。参见[附证 A · 典型值](R18-typical.md)、[附证 B · 转换上筛](R18-switch.md)和[有理数核验程序](r18_bounds.py)。
- [R19 · 固定比例区间的陈氏定理型下界](R19.md)　对每个充分大的偶数，能找到许多素数 $p$，使 $N-p$ 为素数或两个互异素数的乘积，两个因子都至少为 $N^{0.168}$。若没有分拆，便可推出二因子乘积表。常数可由[弦线估计](R19-chord.md)和[整数递推](r19_bounds.py)两种方法独立核验，另附[弦线估计程序](r19_chord.py)。

这四篇笔记中针对反例的推论都是必要条件，尚未导出矛盾。有哥德巴赫分拆的偶数也可能满足这些条件。

## 用合数配对判定素数分拆

[R20 · 从两端都是合数的配对反推哥德巴赫分拆](R20.md) · [有理数核验程序](r20_bounds.py)

对充分大的偶数 $N$，在 $(N/3,2N/3)$ 内只计两个合数之和为 $N$ 的有序配对，并要求两端的最小素因子均不小于 $N^{4/35}$。若配对数达到文中相应乘积基准的 **95%**，则 $N$ 有素数分拆。这个逐点下界尚待证明。降低最小素因子门槛后，正文还给出逐个偶数转移两种计数偏差的公式。

- [R21 · 两个粗糙乘积相加的典型主项](R21.md)　对几乎所有偶数，R20 的乘积基准确实给出典型主项。证明允许两端取不同的素因子门槛，并给出固定中心比例附近的短区间版本。例外集仍可能包含指定的偶数。
- [R22 · 为什么两端合数的下界不能只靠整除统计](R22.md)　构造一张人工加权配对表，它能满足文中多组筛法估计，却没有一对素数。配对只要求两数之和接近 $N$，并在指定模数下与 $N$ 同余。**这张表不能作为哥德巴赫猜想的反例。**
- [R23 · 给合数加权后，分拆判据的比例可以逼近九分之八](R23.md)　在一类独立非负筛权中，足以推出素数分拆的比例能从上方任意逼近 $8/9$。换权会改变待证下界，尚未证明实际配对能达到所需比例。
- [R24 · 两端可以联合加权，九分之八的界限仍然成立](R24.md)　对文中所有相容合数模式上非负的二元权，按指定基准换算，零表示对应比例的下确界仍为 $8/9$。只在实际配对上非负的权不在这一结论的保证范围内。

## 同一窗口内的素数和与素数差

[R14 · 四种情形总表](R14.md) · [附证 A · 两侧同时命中](R14-both.md) · [附证 B · 只在指定一侧命中一次](R14-single.md)

对任意固定的 $c\gt 0$，只试 $p\le c\log N\log\log N$ 的素数。考察 $N-p$ 和 $N+p$ 何时为素数。两边都落空、仅左边命中一次、仅右边命中一次、两边都命中这四种情形，在每个充分大的 $(X,2X]$ 中都各占正比例。唯一性仅限于这个窗口。撤去上限后，两边都存在表示的偶数仍可在每种情形中占正比例。

这组书面证明采用文中所列的解析数论结果和近期预印本，未经 Lean 全文核验。

[**R15 · 同一偶数两侧的小素数命中次数与计数阶**](R15.md)

固定 $C\gt 0$，在 $p\le C\log X\log\log X$ 的素数中，可以预先指定 $N-p$ 和 $N+p$ 各有多少次为素数。两侧的次数均为固定非负整数时，每种组合在充分大的 $(X,2X]$ 中都占正比例。正文还估计了把所有见证限制在较小区间内的计数阶，第 6 节结合 [R11](R11.md) 讨论平衡分拆。R15 为书面证明，未作 Lean 形式化。

## 短区间中的素数

- [R10 · 小加数的二阶矩与短区间素数分布](R10.md)　平台要求的二阶矩上界，等价于每个固定奇平方自由模数下各既约余类的短区间素数计数几乎处处符合预期。原上界仍待证明。
- [R11 · 素数反对角线上的短区间分拆](R11.md)　对几乎所有素数 $v$，估计 $v+3$ 在中点附近的非平凡分拆数，并允许给较小素数加同余限制。这是已知定理的推论，未覆盖每个 $v$。

两篇均为书面证明，引用的解析数论结果未作 Lean 核验。

## 同时排除两个方向的小素数

[R12 · 有分拆的偶数，也可以同时避开两侧的小素数](R12.md)

任取固定的 $0\lt \varepsilon\lt 1$，对每个充分大的 $X$，区间 $[X,2X]$ 中至少有 $X\exp(-(\log X)^\varepsilon)$ 个偶数 $N$ 有哥德巴赫分拆，同时对每个不超过 $c_\varepsilon\log X(\log\log X)^2$ 的素数 $p$， $N-p$ 和 $N+p$ 都是合数。文中还给出了适用于一组一次式的计数结果。

这份书面证明给出最小哥德巴赫加数在区间内的最大值下界。真实量级仍未确定，这个计数下界也没有给出正比例。

## 研究笔记

| 书面推导 | 主要结论 | 本地 Lean 核验范围 |
|---|---|---|
| [R07 · 固定正常数](R07.md) | 对每个固定正常数，都有正比例的例外 | [两对素数的差与重复计数下界](Collisions.lean) |
| [R06 · 从中点或两端寻找分拆](R06.md) · [完整论证](R06-details.md) | 命中正比例偶数所需的中点半径和小素数上限分别为 $(\log X)^2$ 和 $\log X\log\log X$ 的量级 | [重复分拆的形状与有限计数](Collisions.lean) |
| [R05 · 沿路径找素数](R05.md) | 对两侧都持续前进的路径，搜索到的分拆数可用近距离素数对数控制 | [二部图不等式与路径归约](Band.lean) |
| [R04 · 固定有理比例窗口](R04.md) | 有无穷多个偶数有很多分拆，但固定的有限组有理比例窗口会全部错过 | [整除构造、反射与分母归约](RationalWindows.lean) |

## 相关问题与书面推导

以下两篇讨论 [Shi 预印本第 8 节](https://arxiv.org/pdf/2605.21529v6#page=15) 的其他问题。它们分别涉及素数计数和矩阵行级数，均未给出每个偶数的素数分拆。

| 题号与笔记 | 结论 | 核验范围 |
|---|---|---|
| (4)、(5) · [R08 · 相邻平方之间的计数](R08.md) | 同一恒等式适用于左右半区间和任意相邻正整数的平方之间 | [OddCells.lean](OddCells.lean) 核验参数化、素数判据与主公式，容斥为书面推导 |
| (10) · [R09 · 矩阵行级数的亚纯延拓](R09.md) | 给出全平面亚纯延拓、极点、留数和正整数点的有限公式 | 书面证明，未作 Lean 形式化 |

## 高斯整数与群环

[R03 · 高斯素数的二元题和三元题](R03.md) · [Lean 归约](Gaussian.lean)

在第一象限内，给二元目标的两个坐标各加一，可以把两道题的最早反例一一对应。归约无条件成立，两道原题仍待证明。关于二次多项式素数值的推论以其中一道原题成立为前提。

另见 [ℤ[C₂] 对角线分拆的勘误](../diagonal-note.md)。其中的反例针对题目提示中的分类，原等价命题仍有待证明。

## 复核 Lean 部分

[本地核验输出与源码 SHA-256](verification.txt) · [Lean 4.36.0](../lean-toolchain) · [Mathlib 固定版本](../lakefile.toml)

[WindowChecks.lean](WindowChecks.lean) 仅核验 R12 至 R14 中的有限步骤，涉及支撑集大小、四次矩不等式、余类排除和双向命中的重复计数。它含九条定理，其中七条显式打印公理依赖。筛权的渐近公式、素数分布和 R15 均不在核验范围内。

[ReflectionChecks.lean](ReflectionChecks.lean) 核验 R20 的两条有限反射恒等式和 95% 判据中的常数推论。五条定理中有三条打印公理依赖。解析界和所需的逐点下界是该推论的假设。

在安装了 Elan 与 Git 的环境中，从仓库根目录运行以下命令。首次获取依赖需要网络和足够的磁盘空间。

```sh
lake exe cache get
lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false --tstack=131072 goldbach/RationalWindows.lean
lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false --tstack=131072 goldbach/Band.lean
lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false --tstack=131072 goldbach/Collisions.lean
lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false --tstack=131072 goldbach/OddCells.lean
lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false --tstack=131072 goldbach/Gaussian.lean
lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false --tstack=131072 goldbach/WindowChecks.lean
lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false --tstack=131072 goldbach/ReflectionChecks.lean
```

七份文件末尾的 `#print axioms` 会逐项打印依赖。请在正文中另行核对素数定理、筛法估计及取极限的步骤。

[返回主页](https://github.com/Ununi1)
