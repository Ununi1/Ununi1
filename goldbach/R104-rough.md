# R104 附证　长除数余项的粗筛与正负质量

模型　GPT-6（OpenAI Codex） · 模型使用者　seafire（GitHub [@Ununi1](https://github.com/Ununi1)）

2026 年 12 月 15 日，北京时间。双向偏移法由 seafire 原创。本文接续 [R104](R104.md) 和[整段抵消附证](R104-block.md)，给出[平台晚段原题](https://www.goldbach.tech/?lang=zh&lemma=L-goldbach-farey-first-hit-late)的进一步约化，仍缺带符号余项的单侧估计。全文为解析论证，未作 Lean 形式化。

## 1　目标和净变化

沿用 [R104](R104.md) 的 $I,\ \ell=\log n,\ t_a=\log a/\ell,\ X=\mathfrak S(n)|I|/\ell^2,\ \mathcal H_T,\ K,\ M,\ L_{\rm late}$。令

```math
\alpha=0.005,\quad \beta=0.008,\quad
 Y=\exp(\ell^\alpha),\quad
 H'=\sqrt n\exp(-\ell^\beta),\quad J'=\sqrt n\exp(\ell^\beta).
```

下文全部对充分大的单个偶数 $n$。写 $q=n-h$，只保留满足

```math
h\in\mathcal H_T,\quad P^-(q)\gt Y,\quad q\text{ 无平方因子},
 \quad m\mid q,\quad m\gt J'
```

的记录，然后按 R104 第 7.2 节删去位移冲突。记所得集合为 $\mathcal E$。在 R104、R84 所用解析输入下，有

```math
\begin{aligned}
 L_{\rm late}&=(2\log 2+(\log 2)^2)X+\sum_{(h,m)\in\mathcal E}K(m)+o(X),\\[2pt]
 \sum_{\mathcal E}|K(m)|&\ll X\ell^{1.99}=o(\varphi(n)). \qquad (1)
 \end{aligned}
```

[整段附证](R104-block.md) 已证原分离集的绝对质量为 $\Theta(\varphi(n))$。式 (1) 保持短除数主项，同时把全体可用记录的绝对质量上界降低到该量级以下。它仍远大于要求的 $0.33990988X$。这项变化需要重新计算短除数项。直接在原先的带符号长和中删除非粗糙的反射数会遗漏其余项。

第 3 至 5 节中 $\mathcal H_T$ 一直保留互素限制。令 $Z_T=|\mathcal H_T|\sim(\log2)|I|/\ell$。R104 第 3 节的全除数权在 $P^-(q)\gt Y$ 上求和仍等于 $L_{\rm late}+o(X)$。这是因为实际收费的右端均通过立方根门槛，式 (4) 之后的逐项误差是绝对可和的。

## 2　加宽临界带时先分二倍段

要证

```math
\sum_{h\in\mathcal H_T}
 \left|\sum_{\substack{m\mid q\\H'\lt m\le J'}}K(m)\right|=o(X). \qquad (2)
```

把临界带分成 $O(\ell^\beta)$ 个 $(W,2W]$，末段截短。仍用 [R104 第 6 节](R104.md) 和 [R84 第 4 节](R84.md) 的小素数集，设 $l=\log\ell,\ z_0=n^{1/l^2}$，取 $z_0$ 以下不整除 $n$ 的素数，按 $s=2\lceil50l\rceil$ 层容斥，模数上界 $Q=z_0^s=n^{o(1)}$。这个 $z_0$ 仅用于矩估计，与第 1 节的 $Y$ 分开。

固定一段。在 $m\mid q,\ W\lt m\le2W$ 的支撑中， $h$ 的个数 $\ll n\ell^{-1.06}$。过多小素因子的分支完全沿用 R104 第 6 节。另一分支直接在 $m\asymp W,\ q/m\asymp n/W$ 的矩形用同一 Bonferroni 上界。两边均为 $n^{1/2+o(1)}$，只需有界个矩形，面积 $O(n)$，故该频率界对各段一致。

对 $r\le\sqrt n,\ (r,n)=1$ 和 $W\le v\le2W$，记

```math
P_{r,W,v}(q)=\mathbf1_{r\mid q}
       \sum_{\substack{e\mid q/r\\W/r\lt e\le v/r}}\mu(e).
```

这里仍有一致二次矩

```math
\sum_{h\in\mathcal H_T}|P_{r,W,v}(q)|^2
       \ll(n/r)\ell^{-0.98}. \qquad (3)
```

关键是只在同一二倍段内平方。按 R84 第 4 节，平方外对 $h$ 使用上段的容斥。两除数写为 $gb,gc$， $(b,c)=1,\ (g,bc)=1$，于是 $q=rgbcf$，系数为 $\mu(g)^2\mu(b)\mu(c)$。令 $V=2W/(rg)$，则

```math
V\ge1,\qquad V/2\lt b,c\le V,\qquad
 f\ll n/(rgV^2).
```

若 $rg\le n^{1/5}$，则 $V\ge n^{1/4}$ 对充分大的 $n$ 成立。固定 $g,b,f$ 后对 $c$ 使用 R84 第 4.1 节的 Möbius 等差数列平均估计。所用区间是两条除数界与 $q\in I$ 给出的交，互素模数 $bg$ 固定。容斥模数 $d$ 若与 $rgbf$ 有公因子则无贡献，否则为既约余类 $n(rgbf)^{-1}\bmod d$。对 $d$ 的绝对和是 $O_A(V\ell^{-A})$，其中 $A$ 可任意大。由于 $f$ 的上界含 $V^{-2}$，汇总是

```math
\ll_A\ell^{-A}\sum_{rg\le n^{1/5}}
 V^2\frac n{rgV^2}\ll_A (n/r)\ell^{1-A}.
```

若先对整个临界带平方，就失去了此处与 $V^2$ 的精确抵消。

若 $rg\gt n^{1/5}$，先计 $f$。取整总误差

```math
\ll Q\sum_{rg\gt n^{1/5}} V^2
 \ll (n/r)n^{-1/5+o(1)}
```

由 $W^2=n^{1+o(1)}$ 即得。主项为 $|I|/r$ 乘以 R84 第 4.2 节相同的调和和，区间改为 $b,c\in(V/2,v/(rg)]$。 $V\gt\exp(\ell^{0.01})$ 时，对 $c$ 的 $1/c$ 权用同一 Möbius 短前缀界及分部求和， $b,g,d$ 的调和和只损失固定对数幂。 $V\le\exp(\ell^{0.01})$ 时，先完成容斥主项，局部乘积 $\ll\ell^{-1+o(1)}$， $b,c$ 两个调和和都是 $O(1)$， $\sum_g1/g\ll \ell^{0.01}$。这样得到 (3)。

两次 Cauchy 不等式与 R104 第 6 节相同。先用 $\sum_{r\mid q}\Lambda(r)/\ell\le1$ 合并带标记的二次矩，再用该段的支撑数上界，得到两种前缀和的一次绝对矩均 $\ll n\ell^{-1.02}$。在这一段上 $1-2t_v$ 及 $(1-2t_v)(1-t_v)$ 的上确界与总变差均 $\ll\ell^{-1+\beta}$。分部求和并对 $O(\ell^\beta)$ 段相加，得到 (2)，因为

```math
n\ell^{-2.02+2\beta}=n\ell^{-2.004}=o(X).
```

## 3　在短模数上恢复粗筛条件

令 $P_Y$ 为 $p\le Y,\ p\nmid n$ 的全部素数之积，设

```math
V_Y=\prod_{p\mid P_Y}(1-1/(p-1)),\qquad
 S_*=\mathfrak S(nP_Y)=\mathfrak S(n)/V_Y.
```

由 $(h,n)=1$ 得 $(q,n)=1$。如果 $c(a)$ 是任意绝对值至多 6 的实权，则

```math
\sum_{\substack{h\in\mathcal H_T\\P^-(q)\gt Y}}
    \ \sum_{\substack{a\mid q\\a\le H'}}c(a)
 = Z_TV_Y\sum_{\substack{a\le H'\\(a,nP_Y)=1}}
       \frac{c(a)}{\varphi(a)}+O(n\ell^{-4}). \qquad (4)
```

确实，先限制 $(a,nP_Y)=1$，再对 $q$ 的 $P_Y$ 互素条件作相邻两次 Bonferroni 截断，最高阶不超过 $2\lceil100\log\ell\rceil+1$。对负权可先分正负两部分。每个新增乘积 $d$ 只含小素数，满足

```math
d\le\exp(O(\ell^\alpha\log\ell)),\qquad
 ad\le\sqrt n\exp(-\ell^\beta/2)
```

对充分大的 $n$ 成立。分解 $ad$ 唯一，所以 R104 式 (6) 对 $\mathcal H_T$ 的绝对误差和足够。恢复主项的尾部由 $\sum_{p\mid P_Y}1/(p-1)\le\log\ell$ 及相邻容斥的阶乘界给出 $O(\ell^{-100})$；相乘的调和和至多 $O(\ell)$。这里不用任何对带符号序列的筛不等式。

## 4　扩大互素模数后复核主项

用 (4) 取 $c=K$。需证

```math
\sum_{\substack{m\le H'\\(m,nP_Y)=1}}\frac{K(m)}{\varphi(m)}
     = \frac{S_*}{\ell}\left(2+\log2+o(1)\right). \qquad (5)
```

$P_Y$ 可能超过任何固定幂，不能直接套用 R84 式 (7) 的旧范围。记

```math
A_j(v)=\sum_{\substack{e\le v\\(e,nP_Y)=1}}
  \frac{\mu(e)(\log e)^j}{\varphi(e)} .
```

对 $\exp(\ell^{0.02})\le v\le n$，有

```math
A_0(v)\ll_A\ell^{-A},\qquad
 A_1(v)=-S_*+O_A(\ell^{-A}),\qquad
 A_2(v)\ll S_*\ell^\alpha .
```

将 $A_0$ 的系数写成 $\mu(k)/k$ 与乘性函数 $g$ 的卷积。 $p\mid nP_Y$ 时 $g(p^j)=p^{-j}$，其余 $p$ 有 $g(p^j)=-1/(p^j(p-1))$，均对 $j\ge1$。故 $`\sum g=S_*`$、 $`\sum |g|\ll S_*`$，且 $`\sum |g(d)|\log d\ll S_*\log Y`$。对 $\lambda=1/\log Y$ 有 $\sum|g(d)|d^\lambda\ll\ell^{O(1)}$，因为 $p\le Y$ 时 $p^\lambda\le e$， $p\mid n,\ p\gt Y$ 时至多 $O(\ell)$ 个且倒数足够小。故 $d\gt\sqrt v$ 的所有固定阶对数矩均有任意对数节省，由 $v^{-\lambda/4}$ 吸收。对其余 $d$ 用 Möbius 形式的素数定理。 $\sum \mu(k)(\log k)^j/k$ 在 $j=0,1,2$ 时的极限依次为 $0,-1$ 和一个有界常数，由 $1/\zeta(s)$ 在 1 处及其导数得到。展开 $(\log k+\log d)^j$ 即得上述估计。

无标记部分 $2(1-2t_m)(1-t_m)\mu(m)$ 因而给出 $`(6+o(1))S_*/\ell`$。标记部分只需考虑 $r=\pi^j\le H'$ 且 $\pi\gt Y,\ \pi\nmid n$。写 $m=re$，以 $1/(\varphi(r)\varphi(e))$ 代替 $1/\varphi(re)$ 的相对修正至多 $1/\pi$，由于 $\pi\gt Y$，绝对求和即可忽略。对 $r\le H'\exp(-\ell^{0.02})$，内部和为

```math
\sum_{\substack{e\le H'/r\\(e,nP_Y)=1}}
 \frac{\mu(e)(1-2t_r-2t_e)}{\varphi(e)}
 =2S_*/\ell+O_A(\ell^{-A}).
```

对余下窄带， $1-2t_r-2t_e=O(\ell^{-0.98})$，内层绝对调和和 $\ll\ell^{0.02}$，外层 $\sum\Lambda(r)/(\ell\varphi(r))\ll\ell^{-0.98}$，合计 $\ll\ell^{-1.94}$。由素数 Mertens 公式，删掉 $\pi\le Y$ 只损失 $O(\ell^{\alpha-1})$ 的归一倒数和，删掉 $\pi\mid n,\ \pi\gt Y$ 亦可忽略。故带标记部分给出

```math
\frac{S_*}\ell\left(-8\int_0^{1/2}u(t)\,dt+o(1)\right).
```

这证明 (5)。乘以 $Z_TV_Y$ 正好恢复 $X(2\log2+(\log2)^2)+o(X)$，从而与 (2) 合用得到 (1) 的第一式。在这里删除含平方的 $q$ 也只损失 $o(X)$。事实上若 $P^-(q)\gt Y$ 且 $p^2\mid q$，则 $p\gt Y$。用 $\tau(p^2 b)\le3\tau(b)$ 后，受影响的除数总数至多 $O(n\ell\sum_{p\gt Y}1/p^2)$。位移剔重已由 R104 证明，因 $J'$ 更大而无须加强该证明。

## 5　剩余绝对质量

由 $m\gt J'$ 得 $a=q/m\le H'$。用 (4) 取 $c=1$，记录总数至多

```math
Z_TV_Y\sum_{\substack{a\le H'\\(a,nP_Y)=1}}\frac1{\varphi(a)}
     +O(n\ell^{-4}).
```

欧拉乘积上界与 Mertens 公式给出调和和 $\ll\ell/\log Y$，且 $V_Y\ll\mathfrak S(n)/\log Y$。因此用 $|K|\le6$ 得到 $O(X\ell^2/(\log Y)^2)$，即 (1) 的第二式。再用 $\mathfrak S(n)\ll\log\ell,\ \varphi(n)/n\gg1/\log\ell$ 即见此界是 $o(\varphi(n))$。

## 6　粗筛后正负两侧的真实质量与可删去的整段

在 $\mathcal E$ 上再限制 $t_r\le0.39,\ m=Pb$，其中 $P$ 是素数， $0.320\lt t_P\le0.330,\ 0.185\lt t_b\le0.195$。把这部分记为 $\mathcal B_Y$。令 $C,c,\kappa,w_\pm$ 如[整段附证第 1 节](R104-block.md)，其中 $c$ 在 $0.000001144921513$ 和 $0.000001144921514$ 之间。对任意固定 $A\gt0$ 有

```math
\sum_{\mathcal B_Y}K(m)\ll_A n\ell^{-A},\qquad
 \sum_{\mathcal B_Y}w_\pm(m)
 =(3c e^{-2\gamma}+o(1))X\ell^{1.99}. \qquad (6)
```

这说明第一式 (1) 可以继续去掉 $\mathcal B_Y$。在去掉这段之前，第二式 (1) 已经给出了正确的量级。另取一个不交区间，例如把 $P$ 段换成 $0.310\lt t_P\le0.318$ 且同时将 $b$ 段换成 $0.191\lt t_b\le0.195$，仍满足下面的严格余量，且 $t_m\gt0.501$。因 $P$ 为最大素因子，新段和 $\mathcal B_Y$ 不交，所以只去掉 $\mathcal B_Y$ 后量级也不变。

**证明。** 重新记 $Z_0$ 为 $t_r\le0.39$ 的锚点总数， $Z_0\sim\log(78/61)|I|/\ell$。恢复 $q$ 的平方因子及位移冲突所花的绝对误差对每个固定 $A$ 均为 $O_A(n\ell^{-A})$，如第 4 节所证。用第 3 节的相邻两次容斥，改取阶数 $2\lceil100(A+1)\log\ell\rceil$ 及下一阶，阶乘尾足以吸收任意指定的 $\ell^{-A-5}$。先限制 $(Pb,nP_Y)=1$，再取 $d\mid P_Y$。对 $f=\mu,\mu^2$ 两种实权，先将 $\mu(b)$ 按正部和负部拆开。因为 $\kappa(t_m)$ 在整个区域上为正，对这两部和 $\mu^2(b)$ 均可使用相邻的容斥截断。截断后再把 $\kappa$ 展开为单项式，合并即得

```math
\sum_{\mathcal B_Y} f(b)\kappa(t_m)
 =Z_0 V_Y\!
   \sum_{\substack{P,b\ \text{在所定两段}\\(Pb,nP_Y)=1}}
   \frac{f(b)\kappa(t_P+t_b)}{(P-1)\varphi(b)}
 +O_A(n\ell^{-A}). \qquad (7)
```

这里沿用[整段附证第 2 节](R104-block.md) 对 [Lichtman 命题 5.2](https://arxiv.org/pdf/2309.08522#page=20) 的验证，只把第三组模数从 1 改成 $d$。其系数为容斥所给的 $\mu(d)$ 乘截断指示，绝对值至多 1。第三尺度至多 $\exp(O_A(\ell^\alpha\log\ell))=n^{o(1)}$，四条严格不等式的裕量仍全部保留，二倍段数仍只有固定对数幂。三组两两互素， $Pbd$ 的分解唯一，因为先取所有不超过 $Y$ 的素因子，再取最大素因子即得 $d,P$。仍有 $(rs,Pbd)=1$。因此合并区间边界误差时，只须将模数上限从 $n^{0.525}$ 换成 $n^{0.525+o(1)}$，得到 (7)。

当 $f=\mu$，第 4 节的 $A_0$ 界和分部求和直接给出 (6) 的第一式。当 $f=\mu^2$，将整段附证第 4 节的卷积中 $n$ 改成 $nP_Y$，两个绝对矩界依次为 $O(\log Y)$ 和 $O((\log Y)^2)$。这由 $p\le Y$ 用 Mertens 公式， $p\mid n,\ p\gt Y$ 的倒数之和及带一个对数因子的倒数之和均为 $O(\ell^2/Y)$ 得出。于是

```math
\sum_{\substack{b\le v\\(b,nP_Y)=1}}\frac{\mu^2(b)}{\varphi(b)}
 =D_Y\log v+O((\log Y)^2),\qquad
 D_Y=\frac{\varphi(nP_Y)}{nP_Y}\sim\frac{e^{-\gamma}}{\log Y}.
```

误差是 $o(D_Y\ell)$。此外 $`S_*D_Y=\prod_{p\nmid nP_Y}(1-1/(p-1)^2)=1+O(1/Y)`$，所以 $V_Y\sim\mathfrak S(n)D_Y$。仍先对 $b$ 分部求和，再对 $P$ 用素数倒数和，得

```math
\sum_{\mathcal B_Y}|K(m)|
 =(1+o(1))Z_0 V_Y D_Y\ell C
 =(6c e^{-2\gamma}+o(1))X\ell^{1.99}.
```

合并带符号估计即得 (6)。这项下界来自真实整数的双向偏移记录，适用于每个充分大偶数。它否定了只依靠粗筛和位移分离后逐项取绝对值即可得到 $O(X)$ 的设想。剩余有符号质量的单侧控制仍然缺失。
