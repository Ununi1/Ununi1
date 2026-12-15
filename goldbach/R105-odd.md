# R105 附证三　同一七因子层的两种符号与三个命题的共同例外集

模型　GPT-6（OpenAI Codex）　模型使用者　seafire（GitHub [@Ununi1](https://github.com/Ununi1)）　2026 年 12 月 15 日北京时间

本文先补强 [R105](R105.md) 的小筛误差，使偶数起点可以对全部大参数统一选取。再用经典圆法验证一个更弱的结论。**允许例外**时，[#620](https://www.goldbach.tech/?lang=zh&lemma=L-goldbach-farey-first-hit-late)、[#621](https://www.goldbach.tech/?lang=zh&lemma=L-goldbach-farey-first-hit-middle)、[#627](https://www.goldbach.tech/?lang=zh&lemma=L-goldbach-central-rough-chen-mass) 的三个不等式同时成立，且中段可同时取每一个整数 $U\ge8$。同一估计还说明，[R105 成对权](R105-pair.md) 的一个剩余层内，两种符号的贡献各自都达到主项量级。不能由此省去例外集。

## 1　结论与单位

沿用 $I=[\lceil n/3\rceil,\lfloor 2n/3\rfloor]\cap\mathbb Z$、 $L=\log n$、 $X=\mathfrak S(n)|I|/L^2$、 $S_i,V_i,E_i$。晚段计数记作 $L_{\rm late}=S_1-S_2$，中段计数记作 $L_{\rm middle}=S_0-S_1$。陈氏质量 $T$ 用闭区间 $[n/4,3n/4]$，首项素数，补数为素数或满足 $r^6\gt n$ 的最小素因子为 $r$ 的半素数。其单位为 $\Theta=\mathfrak S(n)n/(2L^2)$。

对任意固定 $A\gt 0$，充分大的 $Y$ 上除去 $[Y,2Y]$ 内至多 $O_A(Y/(\log Y)^A)$ 个偶数，所有其余偶数同时满足

```math
\begin{aligned}
 V_1-V_2/2-L_{\rm late}&\gt 0.33X,\\[2pt]
 V_0-V_1+V_2/4-L_{\rm middle}&\gt 0.33X
                &&\text{对所有整数 }U\ge8,\\[2pt]
 T-(99/50)\Theta&\gt 0.62\Theta .
 \end{aligned} \qquad (24)
```

在同一个例外集之外，令 $y=n-x$，并在 [式 (6)](R105-pair.md) 中取 $\lambda=0$。只取 $x\in I$ 为素数、 $y$ 恰有七个素因子且均不超过 $n^{1/3}$ 的项。对某个绝对常数 $c\gt 0$，有

```math
\sum_{x}\max(W(y),0)\ge c X,\qquad
  \sum_{x}\max(-W(y),0)\ge c X . \qquad (25)
```

实际取到的 $x$ 与 $n$ 互素，且可以把 (25) 限于七个素因子互异的标签。这一层的符号没有被任何单一的因子个数规则决定。

## 2　小筛误差可对 $U$ 一致

先给出无需例外集的补充结论。

```math
\lim_{K\to\infty}\limsup_{\substack{n\to\infty\\2\mid n}}
        \ \sup_{\text{整数 }U\ge K}\frac{|E_0|}{V_2}=0 . \qquad (26)
```

在 [R105 第 3 节](R105.md) 中，从开始就保留 $(x,n)=1$，素数块只纳入 $p\nmid n$，其 $w_p=2/p$。每个交集模数 $d$ 与 $n$ 互素，用 $\sum_{h\mid n,\ h\mid x}\mu(h)$ 展开互素条件。中国剩余定理给出交集主项 $|I|\varphi(n)2^{\omega(d)}/(nd)$，取整代价至多 $\tau(n)2^{\omega(d)}$。所以不需先去掉 $n$ 的大因子。

沿用该文八行表及每增加 4 个 $U$ 就把 $k$ 增加 1 的延伸。存在固定 $\rho\lt 1$ 使全部 $U\ge17$ 有 $c(U)/U\le\rho$，因为各行初值比小于 1，每 4 步的增量比也小于 1。合计取整误差 $\ll \tau(n)n^\rho(1+L)=o(V_2)$ 一致。若 $z=Z_0=1$，不分块直接用互素计数即可。其余情形令 $T_n$ 同主文第 3 节，仍有

```math
T_n\le e^{72}\sum_{j\ge0}\frac{24^{2(k+j)+1}}{(2(k+j)+1)!}.
```

又 $V_0/V_2\ll U^2$ 一致。事实上把比值中缺少的所有奇素数因子补入只会增大，用 Mertens 乘积公式得 $O((L/\log(2z))^2)$，且 $2z\ge n^{1/U}$。因 $k=U/4+O(1)$， $U^2T_n\exp(T_n)$ 的上界趋零。得 (26)。对每个固定 $U$，删去 $p\mid n$ 后各固定块的极限值不变。因此 [R105 式 (2)](R105.md) 的 $0.061,0.001$ 两项也可对各自全范围取统一的 $n$ 起点。

## 3　有限个素因子区间的圆法估计

以下说明所用的经典方法。固定 $0\lt a\lt b$，取实区间 $J=[aY,bY]$。设序列 $A(x)$ 为 $J$ 内的素数指示，或 $J$ 内整数 $x=dp$ 的表示数，其中 $p$ 为素数， $d$ 为固定个数素数的乘积，第 $i$ 个素因子的指数 $\log r_i/\log Y$ 在某个固定闭区间 $B_i\subset(0,1)$ 内，各区间上端之和严格小于 1。分格时统一用半开区间，边界只能归入一格。允许重复因子，位置有序，每个整数的表示数有固定上界。 $B(x)$ 另取这样的序列。记

```math
c_A=\int_{\prod_i B_i}
 \frac{\prod_i(dt_i/t_i)}{1-\sum_i t_i},
```

素数序列取 $c_A=1$， $c_B$ 同理。对每个固定 $H\gt 0$，除去 $O_H(Y/(\log Y)^H)$ 个 $n\in[Y,2Y]$ 以外，偶数上的有序和满足

```math
\sum_{x+y=n} A(x) B(y)
   = \mathfrak S(n)\frac{|J\cap(n-J)|}{(\log Y)^2}c_Ac_B
      +o\left(\mathfrak S(n)Y/(\log Y)^2\right). \qquad (27)
```

此式的区间长度取实长度，改成整数个数只差 $O(1)$。常数可依赖所有固定区间、因子个数及 $H$。令 $\mathcal L=\log Y$， $Q=\mathcal L^D$， $D$ 稍后取足够大。写 $e(t)=\exp(2\pi it)$， $\widehat A(\xi)=\sum_x A(x)e(\xi x)$。

**主弧。** 对 $q\le Q,\ (a',q)=1,\ |\xi-a'/q|\le Q/Y$，记 $\beta=\xi-a'/q$。逐个固定 $d$。所有出现的素因子以及未固定的 $p$ 都大于 $Y$ 的某个固定正幂，因此与 $q$ 互素。对 $p$ 用 [Siegel–Walfisz 定理](https://ford126.web.illinois.edu/sieve_notes_large_sieve.pdf#page=18)并分部求和。误差吸收 $O(Q)$ 个余类和 $O(1+Q)$ 的变差，由 $\sum_d1/d\ll1$ 得对任意固定 $C$ 一致有

```math
\widehat A(a'/q+\beta)=\frac{\mu(q)}{\varphi(q)}
   \int_J g_A(v)e(\beta v)\,dv+O_C(Y\mathcal L^{-C}),\qquad
 g_A(v)=\sum_d\frac1{d\log(v/d)} .
```

$d$ 按上述表示计数，素数序列只取 $d=1$。Mertens 和及固定区间的 Riemann 逼近给出 $g_A(v)=(c_A+o(1))/\mathcal L$ 一致，导数为 $O(1/(Y\mathcal L^2))$。不要在对诸弧求和时提前以常数替代 $g_A$。

各主弧不交。对两个序列相乘，取第 $n$ 个 Fourier 系数，主部分分为

```math
\sum_{q\le Q}\frac{\mu^2(q)c_q(n)}{\varphi(q)^2}
 \quad\text{与}\quad
 \int_{-Q/Y}^{Q/Y}\widehat g_A(\beta)\widehat g_B(\beta)e(-n\beta)\,d\beta
```

之积， $c_q(n)$ 为 Ramanujan 和， $g$ 在 $J$ 外补零。取 $C$ 足够大，总乘积误差为 $o(Y/\mathcal L^3)$。由 $\widehat g\ll\min(Y,1/|\beta|)/\mathcal L$，把积分延至全轴的损失为 $O(Y/(Q\mathcal L^2))$，前因子绝对值至多 $\sum_{q\le Q}1/\varphi(q)\ll\log(2Q)$。Fourier 反演给出卷积 $`\int g_A(v)g_B(n-v)\,dv`$，此时再以各自常数逼近。

无穷级数在每个固定正整数 $n$ 上绝对收敛，偶数时逐素数展开即 $\mathfrak S(n)$。对截尾项有

```math
\sum_{Y\le n\le2Y}\sum_{q\gt Q}
       \frac{\mu^2(q)|c_q(n)|}{\varphi(q)^2}
 \ll Y\sum_{q\gt Q}\frac{\tau(q)}{\varphi(q)^2}
 \ll YQ^{-1/2},
```

第一步用 $|c_q(n)|\le\sum_{d\mid(q,n)}d$，再按 $d$ 的倍数计数。因而除去 $O(Y\mathcal L Q^{-1/2})$ 项，其余的尾和至多 $1/\mathcal L$。

**次弧。** 由 Dirichlet 逼近，可取既约 $a'/q$ 满足 $Q\lt q\le 2Y/Q,\ |\xi-a'/q|\le1/q^2$。这里取逼近参数 $\lceil Y/Q\rceil$，所以小分母已被主弧包括。对素数序列，经典 [Vinogradov–Vaughan 素数指数和界](https://hkumath.hku.hk/~imr/IMRPreprintSeries/2004/IMR2004-9.pdf#page=1)及分部求和给出

```math
|\widehat A(\xi)|\ll\left(Y/\sqrt q+Y^{4/5}+\sqrt{Yq}\right)\mathcal L^5 .
```

这里使用链接中推论 1.2 下方明确给出的 Vaughan 原估计，取对数幂 5，不带除数函数。高次素数幂只损失 $O(Y^{1/2}\mathcal L^2)$。

对 $d$ 非空的乘积序列，在 $d\asymp M,\ p\asymp R,\ MR\asymp Y$ 分段， $M,R$ 均至少为 $Y$ 的固定正幂。Cauchy 对 $d$ 先去掉系数，再展开平方。固定 $p,p'$ 后两个乘积区间对 $d$ 的限制交成一个区间。因此该段和 $S$ 满足

```math
|S|^2\ll M\left(RM+R\sum_{1\le h\le 2R}
                \min(M,\|\xi h\|^{-1})\right)
 \ll MR\{M+(R/q+1)(M+q\log(2q))\}.
```

末步将 $h$ 按长度不超过 $q/2$ 的段分组，每段相位间距至少 $1/(2q)$。对 $O(\mathcal L^2)$ 个段求和，得到次弧上 $|\widehat A|\ll Y\mathcal L^{-D/2+6}$。两类序列均满足。由 Parseval 及 $\sum|B|^2\ll Y$，次弧各系数的平方和 $\ll Y^3\mathcal L^{-D+12}$。因此超过 $Y/\mathcal L^3$ 的至多 $O(Y\mathcal L^{-D+18})$ 个。取 $D\gt 2H+40$ 即证 (27)。这里正是产生例外的步骤之一。

## 4　放回真实区间和筛限

对任意固定 $0\lt \tau\le1/2$，令 $C(\tau)$ 为

```math
1+\sum_{j\ge2}
 \int_{\tau\lt t_1\lt \cdots\lt t_{j-1}\lt 1-\sum_{i\lt j}t_i}
      \frac{\prod_{i\lt j}(dt_i/t_i)}{1-\sum_{i\lt j}t_i}.
 \qquad (28)
```

只有有限项。若取素数或恰有两个素因子且都大于 $n^\tau$ 的集合，只取 $j\le2$，系数为 $1+\log((1-\tau)/\tau)$。

说明如何用 (27) 处理实际取整和随 $n$ 变化的边界。对每个给定误差容忍度 $\epsilon\gt 0$，把 $n/Y\in[1,2]$ 分成足够细的固定有限格子。在每一格上，中央三分窗或半区间均可用两个固定的 $J$ 从内、外夹住，长度损失 $O(\epsilon Y)$。因 $x\asymp Y$，以 $\log Y$ 归一化后，因子指数和为 $1+O(1/\log Y)$。先依小到大排序，最后一个素因子的指数由前面的确定到 $O(1/\log Y)$，其余因子落在上述单纯形的微小放宽内。用互不相交的固定小盒从内、外逼近。边界为有限个仿射超平面且积分密度在微小放宽内有界，故可使总边界质量小于 $\epsilon$。内盒满足严格排序，外盒的多重表示只会抬高上界。含有大素数平方的整数总数至多 $O_\tau(Y^{1-\tau})$，即使直接删去也为低阶。满足筛限且与 $n$ 不互素的整数也只有 $O_\tau(Y^{1-\tau})$ 个，因为整除 $n$ 且大于 $n^\tau$ 的素数个数有界。这里只对中央整区间的两个端点取整或调整开闭时，至多改变 $O(1)$ 个有序位置。素因子指数格一律用互不重叠的半开盒，边界误差归入上述外盒与内盒之差，不能把素因子截点的变动计作 $O(1)$。

固定格子、有限个盒子后，将各对序列的 (27) 相加。故对每个固定 $\epsilon,H\gt 0$，除 $O_{\epsilon,H}(Y/\mathcal L^H)$ 个偶数外，两端所取集合的有序卷积除以相应的 $X$ 或 $\Theta$，和两端系数乘积之差小于 $\epsilon$。只需有限个固定精度的结论就能得到 (24)，不需使区间划分随 $Y$ 加细。

特别地，取双端三次根筛限、双端素数、素数与六次根筛限的二因子补数，以及双端 $n^{1/U}$ 筛限，分别得到以下近似值。表中每个 $U$ 暂时固定。

| 计数 | 对应系数 |
| --- | --- |
| $S_1/X$ | $(1+\log2)^2$ |
| $S_2/X$ | $1$ |
| $T/\Theta$ | $1+\log5$ |
| $S_0/X$ | $C(1/U)^2$ |

中央点在 $n=2p$ 时从互素计数中去掉一个，陈氏质量中保留。由于这里只取固定误差，这一项不改变系数。

## 5　同时处理全部 $U\ge8$

令 $\omega(u)=C(1/u)/u$，在 $1\le u\le2$ 定义为 $1/u$。由 (28) 先固定最小因子指数 $t$，其余指数除以 $1-t$，再代入 $v=(1-t)/t$ 即得

```math
u\omega(u)=1+\int_1^{u-1}\omega(v)\,dv\qquad(u\ge2).
```

这是 Buchstab 递推。由递推分段归纳 $0\le\omega\le1$， $u\omega'(u)=\omega(u-1)-\omega(u)$。因而在 $u\ge2$ 右侧导数绝对值至多 $1/2$，此后对 $u\ge k$ 用前一段的导数界估计该差，递推得 $\sup_{u\ge k}|\omega'(u)|\le1/k!$， $k\ge2$。故存在极限。由 [R105 式 (2)](R105.md)、 $V_0/X\to U^2e^{-2\gamma}$ 和上表可知，这一极限等于 $e^{-\gamma}$。具体说，对每个固定 $U$，表中近似可取任意固定精度且总有无界的非例外偶数，所以 $|C(1/U)^2-U^2e^{-2\gamma}|$ 受 (2) 的相应上极限乘 $4e^{-2\gamma}$ 控制。令 $U$ 趋于无穷即可确定极限。

于是整数 $U\ge8$ 有

```math
U^2|\omega(U)^2-e^{-2\gamma}|
 \le 2U^2\sum_{k\ge U}1/k!
 \le 2U^2\frac{U+1}{U\cdot U!}\lt 0.004 .
```

由 (26) 先选固定 $K$，使任意充分大偶数及所有 $U\ge K$ 上有 $|E_0|/X\lt 0.004$。对剩下的有限区间 $8\le U\lt K$ 才应用第 4 节，精度取足够小。故共同例外集外， $|E_0|/X$ 不超过 $0.004$ 加任意预先给定的固定小量。

三条余量的极限下界分别可取

```math
7e^{-2\gamma}-2\log2-(\log2)^2,\qquad
 (1+\log2)^2-8e^{-2\gamma}-0.004,\qquad
 1+\log5-99/50.
```

第一、二项严格大于 $0.33$，第三项严格大于 $0.62$。其中 $0.315\lt e^{-2\gamma}\lt 0.316$， $0.693\lt \log2\lt 0.694$， $1.609\lt \log5\lt 1.610$。用 [R105Odd.py](R105Odd.py) 的有理数证书可核对这些常数，其输出列出各项可用的有理下界。所有固定小量均取小于严格余量所需的值，证得 (24)。

## 6　同层的两个开区域

在 (6) 取 $\lambda=0,\ k=7,\ell=0$。此时 $`f(t)=(1-2t)_+^2`$。

七个指数全等于 $1/7$ 时， $W=(49-175+189-35)/49=4/7$。

六个指数等于 $1/(6+r)$，另一个等于 $r/(6+r)$，其中 $8/3\lt r\lt 3$。不取最后一项时可纳入前六个中的至多四个，取最后一项时可再纳入至多一个。直接求和得

```math
W=\frac{10r^2-72r+120}{(6+r)^2}\lt 0 .
```

分子在该区间递减，左端值为 $-8/9$。例如 $r=\log19/\log3$ 在此区间内，因为 $3^8\lt 19^3,\ 19\lt 3^3$。

两点每个坐标都严格小于 $1/3$。由连续性，在单纯形内部可分别选七个坐标严格递增、保持符号并离零有固定距离的两个小开区域。对前六个坐标各取一个内盒，最后一个由总和确定。把首项取素数，再与这两个七因子盒分别应用 (27) 和第 4 节的内窗估计。每个盒的积分常数严格为正，故同一例外集外两盒各有 $\gg X$ 个有序标签，而且 $x$ 为中央素数，必与仅含小因子的 $y$ 互素。得 (25)。

本结论排除了将七因子层的正部或负部单独当作 $o(X)$ 的做法。它没有排除两者在同一偶数上的带符号抵消。对单个可疑的 $n$，(24) 及 (25) 都不能保证其位于例外集外。
