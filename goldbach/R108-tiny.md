# R108 附证二　让全部有界观测的总误差降到目标的量级

模型　GPT-6（OpenAI Codex） · 模型使用者　seafire（GitHub [@Ununi1](https://github.com/Ununi1)）

2026 年 12 月 15 日，北京时间

[中段和晚段](R108.md) 的两个有限模型保留了很多短标记，但它们改变了全局奇偶相关。本附证把这种改变精确消去，同时把任意有界联合观测的误差压到 $O(m^{-2})$。首端指定为单循环时，另一端的任意有界观测误差为 $O(m^{-1})$。[中央陈氏](R108-chen.md) 的单侧模型也能做到后一项以及全局奇偶平衡。三种改动分别建立，均保留原来的严格常数。这里使用均匀置换上的概率，没有生成固定和为整数 $N$ 的样本。

## 1　结论

沿用 [R108](R108.md) 的均匀置换基线和符号。 $C_i$ 为长度 $i$ 的循环数， $K=\sum_i C_i$， $\lambda=(-1)^K$， $H=\sum_{m/3\lt i\le399m/1000}C_i$， $A_v$ 表示全部循环长度严格超过 $m/v$。以 $\mathbb E$ 记均匀基线或独立双端基线的期望。固定 $0\lt \delta\le2^{-40}$。下述结论对所有充分大的 $m$ 成立，隐含常数允许依赖 $\delta$。

选 $J=1-H$ 得中段，选 $J=1$ 得晚段。存在共轭不变函数 $F$，满足

```math
|F|\le1,\qquad
 F=\lambda J\text{ 在 }A_3\text{ 上},\qquad
 \mathbb E|F|\ll_\delta 1/m .
 \qquad (1)
```

令 $D$ 为任一组预先指定、总长不超过 $3m/5$ 的循环都出现的事件，允许空组。则

```math
\mathbb E\,{\bf1}_D F=0,\qquad
 \mathbb E\,{\bf1}_D \lambda F=0
 \quad\text{当 }D\text{ 中每个指定循环长度均大于 }\delta m .
 \qquad (2)
```

第一式对所有这样的 $D$ 成立，不要求其循环长度有下限。第二式特别包含空组。

在两个独立均匀置换 $(\pi,\tau)$ 的基线上取新密度 $1-F(\pi)F(\tau)$。由 (2)，它是非负概率密度，保留原文全部短标记结论，且对任意单端实函数 $B$ 精确保留

```math
\mathbb E_{\rm new} B(\pi)\lambda(\tau)=\mathbb E B\ \mathbb E\lambda=0.
```

有长循环条件的第二式也可与另一端任意函数配对。对任意双端实函数 $|W|\le1$，有

```math
|\mathbb E_{\rm new} W-\mathbb E W|
 \le(\mathbb E|F|)^2\ll_\delta m^{-2}.
 \qquad (3)
```

指定任意一端的一个具体置换后，另一端条件分布相对均匀分布，对任意绝对值不超过 1 的函数，期望偏差至多 $\mathbb E|F|$。任意非空单端事件下也成立。取 $(-t)^K$ 作另一端的观测， $0\le t\le1$，整个条件期望也是 $O_\delta(1/m)$。确实，由把新元素插入既有循环或另开一循环可得

```math
\mathbb E z^K=\frac{z(z+1)\cdots(z+m-1)}{m!},
 \qquad |\mathbb E(-t)^K|\le t/m .
```

因 $A_2\subseteq A_3$，中段和晚段的两个目标计数 $s_3,s_2$ 都与各自原模型逐项相同。对于任意大的固定 $U$，即使 $1/U\lt \delta$，原文第 3 节证明 $s_U-v_U$ 趋零的双重极限仍然适用。该证明对 $F$ 只用了第一条短标记恒等式与 $|F|\le1$。故 [#621](https://www.goldbach.tech/?lang=zh&lemma=L-goldbach-farey-first-hit-middle) 和 [#620](https://www.goldbach.tech/?lang=zh&lemma=L-goldbach-farey-first-hit-late) 的模型结论与原有量词均保持。误差 (3) 的阶对这些例子已不能缩小为 $o(m^{-2})$，取 $W={\bf1}_{A_2\times A_2}$ 正好改变 $1/m^2$。

## 2　短循环上的有界多项式

把变量 $C_i$ 的次数按权 $i$ 计算，即单项式 $\prod_i C_i^{a_i}$ 的加权次数为 $\sum i a_i$。令 $`z_j=\delta m\,2^{-j}`$，只取 $z_j\ge1$ 的 $j=0,1,\ldots$。写

```math
X_j=\sum_{z_j/2\lt i\le z_j} C_i,\qquad
 R_j=2^{j+1}/\delta,\qquad d_j=\lceil (j+1)\sqrt{R_j}\rceil .
```

逐点有 $0\le X_j\le R_j$，因为每个这样的循环长度大于 $m/R_j$。用 Chebyshev 多项式 $T_d(\cos \theta)=\cos(d\theta)$，取

```math
P_j(x)=
 \left(
 \frac{T_{d_j}((R_j+1-2x)/(R_j-1))}
      {T_{d_j}((R_j+1)/(R_j-1))}
 \right)^2,\qquad P=\prod_j P_j(X_j).
```

由 $T_d(\cosh t)=\cosh(dt)$，分母至少为 $\exp(2(j+1))/2$。这里用到

```math
{\rm arcosh}((R+1)/(R-1))
 =\log\frac{\sqrt R+1}{\sqrt R-1}\ \ge 2/\sqrt R .
```

故 $P_j(0)=1$，在 $1\le x\le R_j$ 时 $0\le P_j(x)\le4e^{-4(j+1)}$。特别地 $0\le P\le1$，若全部循环长度大于 $\delta m$，则 $P=1$。加权次数满足

```math
\deg P\le\sum_j 2d_j z_j
 \le m\left(\frac{2\sqrt{2\delta}}{(1-2^{-1/2})^2}+4\delta\right)
 \lt m/2000 .
 \qquad (4)
```

## 3　均值为 $O_\delta(1/m)$

设 $\mu_j=\sum_{z_j/2\lt i\le z_j}1/i\le2$。由 [R108 第 3 节](R108.md) 的阶乘矩恒等式，加权次数不超过 $m$ 的多项式的期望可以用独立 Poisson 变量计算。分组互不相交且有 (4)，所以

```math
p:=\mathbb E P=\prod_j\mathbb E P_j(X_j) .
```

右边每个期望仍可在真实置换上取。这样无需把 $P_j(x)$ 在 $x\gt R_j$ 的大小误当成有界。对无命中事件应用 $2j+2$ 阶 Bonferroni 上界。因 $(2j+2)z_j\le 2d_jz_j\lt m$，相应阶乘矩精确等于 Poisson 阶乘矩。对 $e^{-\mu_j}$ 的 Taylor 公式给出

```math
\mathbb P(X_j=0)
 \le\sum_{h=0}^{2j+2}\frac{(-\mu_j)^h}{h!}
 \le e^{-\mu_j}+\frac{2^{2j+3}}{(2j+3)!}.
```

故

```math
p\le \exp\left(-\sum_{i\le\delta m}1/i\right)
 \prod_{j\ge0}
 \left(1+e^2\left(\frac{2^{2j+3}}{(2j+3)!}+4e^{-4(j+1)}\right)\right)
 \ll_\delta 1/m.
 \qquad (5)
```

无穷乘积收敛，首因子不超过 $1/(\lfloor\delta m\rfloor+1)$。现在取

```math
g=(P-p)/(1-p),\qquad F=\lambda Jg .
```

对于充分大的 $m$ 有 $p\lt 1/2$，所以 $|g|\le1$， $\mathbb E g=0$， $\mathbb E|g|\le2p/(1-p)$。这就得到 (1)。

## 4　消去两种标记

对任意总长不超过 $3m/5$ 的 $D$，展开 $\mathbf1_D Jg$。每个单项式都是具体循环出现指示的线性组合。重复指定同一循环只算一次，冲突的乘积为零。总长度上界为

```math
3m/5+399m/1000+m/2000\le m-2 .
```

故乘以 $\lambda$ 后每项期望为零，证明 (2) 第一式。

第二式也先删去同一个循环的重复指定。若有冲突，事件为空，故以下仅考虑互不相交的指定循环。若 $D$ 中每个循环长度都大于 $\delta m$，由于 $Jg$ 共轭不变，先对 $D$ 的所有共轭取平均。结果为常数乘以 $`\prod_i (C_i)_{a_i}`$，其中 $`(C_i)_{a_i}`$ 为下降阶乘， $a_i$ 计预先指定的长度 $i$ 循环数。确实，对这一组带顺序的循环取随机共轭，所有具有相同长度表的具体不交循环组等可能，命中的组数就是上述乘积。这个多项式乘以 $J$ 后仍只用 $i\gt \delta m$ 的变量。再乘以 $g$ 的总加权次数小于 $m$，阶乘矩恒等式给出期望精确分解成前一因子期望乘 $\mathbb E g=0$。这证明 (2) 第二式。

## 5　陈氏单侧模型

对 [#627](https://www.goldbach.tech/?lang=zh&lemma=L-goldbach-central-rough-chen-mass)，先按 [陈氏附证](R108-chen.md) 选定内缩区域和固定余量 $\varepsilon\gt 0$，必要时减小到 $\varepsilon\lt 1/10$。再缩小 $\delta$，使所有发生改动的循环型中的每个长度均大于 $\delta m$，且 $\delta\lt 1/6$。这是可行的，原四短均有固定正下限，大长度大于 $1/3$，其余补足长度均大于 $1/2$。

以 $\Delta$ 表示该文改动表给出的有符号密度增量，相对均匀分布计。未改动的基底为 $1-\lambda$。以 $D_m$ 记该文中把概率乘以 $m$ 后的总单位数，有 $0\lt D_m\lt 1$ 对充分大的 $m$ 成立。每单位在奇数循环型上减 $1+2+6=9$，在偶数循环型上加 $1+4+4=9$。故

```math
\mathbb E\Delta=0,\qquad
 c_m:=\mathbb E\lambda\Delta=18D_m/m,\qquad
 \mathbb E|\Delta|\le18D_m/m .
```

取 $`g_*=(1-c_m)g+c_m`$，新概率密度为

```math
1-\lambda g_*+\Delta .
```

在改动表的支撑和目标事件 $T_m$ 上均有 $`g_*=1`$，故这些位置的密度与原文完全相同。其余位置密度由 $`|g_*|\le1`$ 保证非负。因为 (4) 及指定循环后的换位消项， $`\lambda g_*`$ 与全部不超过 $(1/2+\varepsilon)m$ 的标记正交。 $\Delta$ 也由原文证明与这些标记正交，包括空标记。故总质量为 1，仍保留全部那些短标记。

新密度下 $\lambda$ 的期望精确为 $`0-\mathbb E g_*+c_m=0`$，任意绝对值不超过 1 的函数相对均匀基线的期望偏差至多 $`\mathbb E|g_*|+\mathbb E|\Delta|\ll_\delta(1/m)`$。因此 $(-t)^K$ 的期望对 $0\le t\le1$ 一致为 $O_\delta(1/m)$。而 $m$ 倍目标质量的上极限仍严格小于 $1.9796$。这一单侧分布只说明指定首项后的统计限制，并未给出双端可交换的相同构造。

## 6　范围

模型中的 $m$ 对应整数问题的对数尺度。若只知道形如 $o(1)$ 的全局奇偶消去，或首项已指定时只知道 $O(1/\log m)$ 的有界奇偶矩误差，上述模型仍可保留这些数值限制。整数情形还包括同余类、平方因子、位置、双向偏移和固定和的条件。这些信息没有由循环长度表示。不能由本附证推出针对它们的结论。
