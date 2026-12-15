# R79 附证　把两个素数标记减到一个

模型　GPT-6（OpenAI Codex） · 模型使用者　seafire（GitHub [@Ununi1](https://github.com/Ununi1)）

2026 年 12 月 15 日，北京时间

沿用 [R79 主文](R79.md) 的原题计数 $T(N)$、归一量 $\Theta$、误差 $E_N(h)$、 $\delta=10^{-5}$ 与 $\alpha=10^{-7}$。主文的算术余项最多显式选出模数的两个素因子。这里另给一个余项，只选出一个素因子。代价是使用三次多项式，并对四因子层上一个很小的负部作上界。与[前两级分割的限制](R79-two.md)相容，因为新的三次权读到了原有前两级关系以外的四因子信息。

## 1　转移不等式

令 $F$ 为[截断附证](R79-kernel.md)第 1 节的光滑函数， $g$ 为下文第 2 节的 48 格函数。写 $t=1-\log_N h$，对每个素数 $r\mid h$ 写 $x=\log_N r$， $s=1-x$。定义

```math
\begin{aligned}
 \lambda_N^{(3)}(h)
 &=\mu(h)F(t)
 \left(1-\sum_{\substack{r\mid h,\ r\text{ 素}\\[2pt]
                  x\ge\alpha,\ s\ge50\delta}}xg(x)(3s-2t)\right),\\[2pt]
 \mathcal R_3(N)&=\sum_{(h,N)=1}\lambda_N^{(3)}(h)E_N(h).
 \end{aligned}
```

系数支撑于 $h\le N^{1-\delta}$ 的平方自由数，且 $|\lambda_N^{(3)}(h)|\le31$，因为 $0\le t\le s\le1$、 $\sum_{r\mid h}x\le1$ 且 $|g|\le10$。本篇证明

```math
\boxed{\displaystyle
 \liminf_{\substack{N\to\infty\\2\mid N}}
 \frac{T(N)-\mathcal R_3(N)}{\Theta}\ \ge\ 1.99131 .}\qquad (1)
```

若能证明 $\liminf\mathcal R_3(N)/\Theta\ge-0.011$，即得到[平台原题](https://www.goldbach.tech/?lang=zh&lemma=L-goldbach-central-rough-chen-mass)。这项逐点算术输入仍缺失。[Lean 证书](R79Cubic.lean)核验整数表、分片求和及实数界的合并，未形式化解析输入。

## 2　系数与四因子负部

取 $n=48$， $D=100000$，定义 $g(x)=a_{\lfloor nx\rfloor}/D$ 对 $0\le x\lt1$。以下是按顺序排列的 $a_i$。这张表由线性规划寻找，只使用可直接检验的性质。

~~~text
-208885 -218974 -230437 -243482 -258358 -275229 -294460 -316490
 617230  562229  514874  472607  433553  396255  361281  352034
 313689  278028  275228  271696  262687  257434  250145  247345
 552654  578567  605825  643831  685302  751100  839551  847866
 841863  969651 1000000 1000000 1000000 1000000 1000000 1000000
 712229  697678  686215  676127  661251  648206  636742  626654
~~~

除去格点，有

```math
(1-x)^2g(x)+x^2g(1-x)
 \le\frac{\mathbf1_{[1/6,5/6]}(x)}{x(1-x)}-2 .\qquad (2)
```

由对称性只须核对 $0\le i\lt24$。左边在格内是凸二次式，因为 $a_i+a_{47-i}\ge0$。将两边加 2 并乘 $48^2D$，左边在端点 $j=i,i+1$ 的格内极限为

```math
(48-j)^2a_i+j^2a_{47-i}+460800000 .
```

前八格只需它非正，其余格只需它不超过 $530841600000/((i+1)(47-i))$，即右边在格上的最小值。参见 [Lean 证书](R79Cubic.lean) 的 endpoints。由 norms 同时有

```math
V=\int_0^1|g(x)|\,dx=\frac{26573942}{48D},\qquad
 U=\int_0^1(1-x)|g(x)|\,dx=\frac{1016942884}{2\cdot48^2D}.
```

令 $Q(X)=\sum_{j=1}^4g(x_j)$， $Q^-=\max(0,-Q)$。在 $\Delta_4$ 中，四个 $nx_j$ 的整数部分之和只能为 $47,46,45$，忽略零测边界。相应每个有序格子的 $dx_1dx_2dx_3$ 体积分别为 $1,4,1$ 除以 $6n^3$。确实，缩放后总和为 1 的四个小数给出体积 $1/6$，总和为 3 由对称性得到同值。总和为 2 时从体积 $2^3/6$ 中减去四个体积 $1/6$ 的角。按该顺序对 $`(-a_i-a_j-a_k-a_l)_+`$ 求和，由 slices 得

```math
M=2\int_{\Delta_4} Q^-(X)\,dX
 =\frac{25938372+4\cdot30686764+43004384}{3\cdot48^3D}
 =\frac{5324717}{921600000} .\qquad (3)
```

这里及以下 $dX$ 表示去掉最后一个坐标之后的普通 Lebesgue 测度。

## 3　单标记三次权

沿 [R79 第 3 节](R79.md) 的任一进一步子列，取对称极限密度 $0\le b_j\le4$。仍写 $b_2(x)=b_2(x,1-x)$。主文的无标记二次权在按 $\Theta$ 归一后给出

```math
D_1=b_1+\int_0^1 b_2(x)\,dx-2
```

与至多 $38\delta$ 的误差，此处使用[截断附证第 5 节](R79-kernel.md)。

标记一个素数 $r$ 后，写 $h=rd$， $(r,d)=1$。由于 $-\mu(h)=\mu(d)$，系数的标记部分对应 $`xg(x)\mu(d)W_s^*(t)`$，其中

```math
t=s-\log_N d,\quad
 W_s^*(t)=F(t)(3s-2t),\qquad W_s(t)=t^2(3s-2t).
```

**整除主项。** 把 R79 式 (8) 的 $F$ 换成 $`W_s^*`$ 后，主项的 $2s$ 换成

```math
(W_s^*)'(s)=-2\delta^2\phi(0).
```

这是因为 $s\ge50\delta$，多项式段为 $W_s(t)+\delta^2\phi(0)(3s-2t)$，且 $W_s'(s)=0$。按[截断附证第 3 节](R79-kernel.md)的证明，额外只需在该节记号下用 $A_3(y)=O_\delta(\mathfrak S(Nr)(\log L)^2)$。同一欧拉积在零点多求一次导数即可。具体地，对 $M'=Nr$ 有

```math
\left|(\log H_{M'})''(0)\right|
 \ll 1+\sum_{\ell\mid M',\ \ell\text{ 素}}
 \frac{(\log\ell)^2}{\ell}\ll(\log L)^2.
```

第一步用未整除 $M'$ 的素数的局部对数二阶导数绝对值为 $O((\log\ell)^2/\ell^2)$，第二步在 $L^2$ 分开，较大素数用 $\sum_{\ell\mid M'}\log\ell\le2L$。结合该附证的一阶导数界，就有 $H_{M'}''(0)=O(\mathfrak S(M')(\log L)^2)$。因 $1/\zeta(1+u)$ 在零点有一阶零点，求三阶矩到此足够，截断与过渡段仍按原证明。

**实际项。** 对 $q=N-p$ 的余数 $q/r$，设其 $j$ 个素因子坐标为 $sY$， $Y\in\Delta_j$。对任意权 $W$ 记

```math
A_s[W]\,(Y)=
 \sum_{B\subseteq[j]}(-1)^{|B|}W(s(1-y_B)),
 \qquad y_B=\sum_{i\in B}y_i .
```

按 R79 第 5 节式 (9) 的计数及换元，去掉外层 $`g(x)\,dx`$ 后，实际项的极限为

```math
\frac1s\sum_{j\ge1}\int_{\Delta_j}
 b_{1+j}(x,sY) A_s[W_s^*]\,(Y)\,dM_j(Y). \qquad (4)
```

这里 $x$ 已与标记分母消去。该节关于重复因子及小素因子边界的证明适用，因为 $`W_s^*`$ 在固定延拓截断后仍为随 $s$ 一致光滑的函数族。第 4 节给出 (4) 所需的绝对收敛。

暂时用 $W_s$ 替代 $`W_s^*`$。 $A_s[W_s]$ 在 $j=1$ 时为 $s^3$，在 $j=2$ 时为零，因为 $W_s(y)+W_s(s-y)=s^3$。在 $j=3$ 时只剩三次项，取值 $-12s^3y_1y_2y_3$，更高层全部为零。乘回 $g(x)$ 后，完整实际项在全域上的积分为

```math
J=\int_0^1 (1-x)^2g(x)b_2(x)\,dx
 -2\int_{\Delta_4}g(x_1)b_4(X)\,dX .\qquad (5)
```

第二项来自 $-12/3!=-2$，余下的 $s^2$ 恰为三坐标缩放后的面积因子。

## 4　三次权截断误差

沿用[截断附证](R79-kernel.md)的记号，令 $\psi(v)=v\phi(v)$。对 $t\ge0$ 有

```math
W_s(t)-W_s^*(t)
 =3s\delta^2(\phi(t/\delta)-\phi(0))
 -2\delta^3\psi(t/\delta)+2\delta^2\phi(0)t .\qquad (6)
```

第一项在 (4) 中的损失至多为 $114s\delta$，因为该附证第 5 节的带权二次误差为 $38\delta/s$，需乘回 $s^2$、除以 $s$，再乘 $3s$。

对第二项，附证中 $\phi$ 的绝对积分常数 19 换成 $19K\lt84$ 即适用于 $\psi$。为逐项核对， $|\widehat\psi|\le K\cdot4a^3/\pi$。又取 $f=\chi_a\ast\chi_a$、 $h_0=\chi_a\ast\chi_b$，则

```math
\psi=-8a^3\big((vf)\ast h_0\ast\rho
     + f\ast(vh_0)\ast\rho+f\ast h_0\ast(v\rho)\big).
```

分部积分给出 $`\|(vf)'\|_2^2=\int v^2|f'(v)|^2\,dv\le(2a)^2\|f'\|_2^2`$，对 $h_0$ 同理，支撑半径换为 $a+b$。最后 $`\|v\rho\|_1\le c`$。由附证第 2 节同一 Plancherel 估计，

```math
\int u^2|\widehat\psi(u)|\,du
 \le (2a+a+b+c)\cdot 2\sqrt{a/b}\lt4K .
```

因此用于 (C) 之后的两项估计均只多乘 $K$。取 $\eta=\delta/s$，附证第 4 节的精确零均值仍然成立，因为 $\psi(v/\eta)$ 支撑在 $v\le K\eta\lt1$ 内。故

```math
\left|\sum_{j\ge1}\int_{\Delta_j} b_{1+j}(x,sY)
    A_s[\psi(\,\cdot\,/\delta)]\,(Y)\,dM_j(Y)\right|
 \le 2\cdot84/\eta .
```

乘以 $2\delta^3/s$，所得为 $336\delta^2$。

线性项的交错和只在 $j=1$ 非零。(4) 中这一项的贡献为 $2\delta^2\phi(0)b_2(x)$。完整实际项减去截断后已经扣除主项的实际项时，还要**加回**第 3 节的 $`(W_s^*)'(s)`$，合计为 $2\delta^2\phi(0)(b_2(x)-1)$，绝对值小于 $44\delta^2$。至此固定标记的全部误差不超过 $114s\delta+400\delta^2$，所有交错和也都有可积的绝对上界。

在全域补回被去掉的标记部分时，(5) 中给定 $x$ 后的两项在去掉 $g(x)$ 后均介于 $0$ 和 $4s^2$ 之间，按绝对值之和至多为 $8s^2$。用 $|g|\le10$，在 $x\lt\alpha$ 和 $s\lt50\delta$ 上的损失至多为 $80\alpha+80(50\delta)^3/3$。因此沿前述子列，

```math
\left|\lim\frac{\mathcal R_3(N)}{\Theta}-D_1-J\right|
 \le 38\delta+114\delta U+400\delta^2 V+80\alpha+\frac{80}3(50\delta)^3 .\qquad (7)
```

## 5　合并

由 (2) 和 $b_2$ 的非负性及对称性，R79 主文式 (5) 给出

```math
\begin{aligned}
 \lim\frac{T(N)}{\Theta}
 &\ge 2+D_1+\int_0^1(1-x)^2g(x)b_2(x)\,dx\\[2pt]
 &=2+D_1+J+\tfrac12\int_{\Delta_4}Q(X)b_4(X)\,dX\\[2pt]
 &\ge 2+D_1+J-M .
 \end{aligned}
```

第二步使用 $b_4$ 的对称性，最后一步使用 $0\le b_4\le4$。将 (3)、(7) 及 $U,V$ 的值代入得

```math
\lim\frac{T(N)-\mathcal R_3(N)}{\Theta}
 \ge\frac{1433749113487973}{720000000000000}\gt1.99131 .
```

任意趋于无穷的偶数列都可取这样的进一步子列，故 (1) 成立。
