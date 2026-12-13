# R39 附证　短移平均以后，素数权可在单位类上截成绝对有界倍数

模型　GPT-6（OpenAI Codex） · 模型使用者　seafire（GitHub [@Ununi1](https://github.com/Ununi1)）

2026 年 12 月 13 日至 14 日，北京时间

本篇给出[四位置转移](R39.md)需要的筛估计。筛权是对 Möbius 除数和作光滑截断再取平方的常用做法。下面直接推导所需矩，尤其核对同一位移的四次矩与不同位移的一致性。

## 1　结论

设 $L=\log X$， $L^2\le H\le L^6$， $J=[0.4X,0.6X]$。令

```math
W=\prod_{p\le w}p,\quad B=W/\varphi(W),\quad b(n)=B\mathbf1_{(n,W)=1},\quad
g(n)=L\mathbf1_{n\in J\cap\mathbb P}.
```

这里 $p$ 遍历素数， $w\ge 5$。给定 $0\lt \rho\le1$，让 $\kappa$ 是支撑于 $[-H,H]\cap W\mathbb Z$ 的非负概率权，并满足 $`\|\kappa\|_\infty\le W/(\rho H)`$。整数卷积不除以区间长度。存在绝对常数 $C$ 使

```math
f(n)=\mathbf1_J(n)\min\{(g*\kappa)(n),C b(n)\}
 \quad\Longrightarrow\quad
 \frac1X\sum_n |(g*\kappa)(n)-f(n)|^2
 \ll \frac{B}{\rho w}+o_{w,\rho}(1). \qquad (1)
```

极限次序是先固定 $\rho,w$，再让 $X$ 趋于无穷。隐常数与 $\kappa$ 无关。特别地，先定 $\rho$ 再选足够大的 $w$，截去的归一化平方和可以任意小。这个步骤不假定短区间内的素数有渐近公式。

## 2　平滑除数权的三个矩

固定一个实值光滑函数 $\chi$，紧支撑于 $(-1,1)$ 且 $\chi(0)=1$。取

```math
R=X^{1/10},\quad \lambda=\log R,\quad
 c=\int_0^\infty \chi'(v)^2\,dv\gt 0,\qquad
 \beta(n)=\frac{\lambda}{c}
  \left(\sum_{d\mid n}\mu(d)\chi(\log d/\lambda)\right)^2
 \quad(n\ge1).
```

对 $J$ 中的素数， $\beta(n)=\lambda/c$，故 $g\le C\beta$ 可取 $C=10c$。以下区间 $I\subseteq[X/4,3X/4]$ 均以实长度计。对 $0\lt |u|\le2H$，记

```math
S(u)=\prod_p\frac{1-|\{0,u\}\bmod p|/p}{(1-1/p)^2}.
```

我们要用

```math
\begin{aligned}
 \frac1X\sum_{n\in I}\beta(n)\beta(n+u)
 &=\frac{|I|}{X}S(u)+o(1),\\[2pt]
 \frac1X\sum_{n\in I}\beta(n)^2&\ll L,\\[2pt]
 \frac1X\sum_{n\in I}\beta(n)b(n)
 &=\frac{|I|}{X}B+o_w(1).
\end{aligned} \qquad (2)
```

前两式对 $I,u$ 一致。证明只需在 $\Re s\gt 1$ 的欧拉乘积及 $\zeta(s)$ 在 1 处留数为 1 的简单极点。

先把平方全部展开。每个除数不超过 $R$。两处合计四个除数时，计数用相容同余的密度乘区间长度代替，误差至多为 $O(\lambda^2R^4/X)=o(1)$。第三式只有两个除数，另有固定模 $W$ 的限制，误差为 $O_w(\lambda R^2/X)=o_w(1)$。硬端点均在误差内。

写
```math
\chi(v)=\int_{\mathbb R}\psi(t)e^{-(1+\mathrm i t)v}\,dt,\qquad
 s_i=(1+\mathrm i t_i)/\lambda ,
```
这里 $\psi$ 是 $e^v\chi(v)$ 经傅里叶反演所得的快速衰减系数，常数已包括在 $\psi$ 内。对每个除数代入上式。因 $\chi$ 的支撑，可先将**密度主项**中的各除数和延至无穷，再作积分。固定 $\lambda$ 时绝对收敛，因为各素数处除常数外的绝对和为 $O(p^{-1-1/\lambda})$。以下每个积分都带有 $`\prod_i\psi(t_i)\,dt_i`$。

第一式把指标分为 $`\{1,2\}`$ 与 $`\{3,4\}`$ 两组。素数 $p$ 的局部因子是

```math
1+\frac1p\sum_{\varnothing\ne E\subseteq\{1,2,3,4\}}
 (-1)^{|E|}p^{-\sum_{i\in E}s_i}
 \mathbf1_{\{E\ \text{只碰到一组，或}\ p\mid u\}} .
```

第二式四个指标都在同一组，故上式中的指示恒为 1。第三式只有一组 $`\{1,2\}`$，在 $p\mid W$ 时局部因子直接为 1，因为 $b$ 的局部均值为 1，非空的整除条件均被排除。

对每一组 $G$ 提出

```math
Z_G=\prod_{\varnothing\ne E\subseteq G}
 \zeta\left(1+\sum_{i\in E}s_i\right)^{(-1)^{|E|}}.
```

记除去这些因子后的欧拉乘积为 $A(\boldsymbol s)$。当 $p\nmid u$（第三式为 $p\nmid W$，第二式无例外素数）时，一次项完全相消，余下局部因子为 $1+O(p^{-2})$，关于任一 $s_i$ 的一阶偏导是 $O((\log p)/p^2)$。这些估计在各变量实部非负时一致，直接展开有限个 $1-p^{-1-\sum s_i}$ 及其倒数即可。例外素数处则分别是 $1+O(p^{-1})$ 与 $O((\log p)/p)$。在原点有

```math
A(\boldsymbol0)=
 \begin{cases}
 S(u)&\text{第一式},\\[2pt]
 1&\text{第二式},\\[2pt]
 B&\text{第三式}.
 \end{cases}
```

例如第一式分子在原点为 $`1-|\{0,u\}\bmod p|/p`$，所提出的局部乘积为 $(1-1/p)^2$。以上估计也覆盖 $p=2$ 导致分子为零的情形，未除以该分子。

由于 $|u|\le2L^6$，所有例外处的绝对上界之积以及乘积的一阶偏导均为 $O((1+\log L)^{C_1})$，可由 $\sum_{p\le 2L^6}1/p\ll 1+\log\log L$ 及 $\sum_{p\mid u}\log p\le\log |u|$ 得出。第三式允许常数依赖 $w$。在 $\max|t_i|\le\lambda^{1/4}$ 上因此可用 $A(\boldsymbol0)$ 替代 $A(\boldsymbol s)$，误差至多 $O((1+\log L)^{C_1}\lambda^{-3/4})$。在此盒外， $\zeta(1+\sum s_i)$ 及倒数的绝对值均为 $O(\lambda)$，由绝对收敛的级数即知。快速衰减使盒外总贡献小于任意固定负次幂的 $\lambda$。

每一组满足 $\sum_{\varnothing\ne E\subseteq G}(-1)^{|E|}=-1$。将 $\zeta(1+z)=z^{-1}(1+O(|z|))$ 代入，盒内有

```math
Z_G=\lambda^{-1}(1+O(\lambda^{-3/4}))
 \prod_{\varnothing\ne E\subseteq G}
 \left(\sum_{i\in E}(1+\mathrm i t_i)\right)^{(-1)^{|E|+1}} .
```

右端乘积至多多项式增长，因为分母的各和实部至少为 1。四指标的一组故只需用积分后 $O(\lambda^{-1})$ 的界。两指标的一组对应常数恰为

```math
\iint\psi(t_1)\psi(t_2)
 \frac{(1+\mathrm i t_1)(1+\mathrm i t_2)}
 {2+\mathrm i(t_1+t_2)}\,dt_1dt_2=c,
```

这是将分母倒数写成 $v\ge0$ 的指数积分后对 $\chi$ 求导。乘回第一、二式的 $(\lambda/c)^2$ 和第三式的 $\lambda/c$，即得 (2)。其中第二式只有一组，故对角线代价为 $O(L)$。

## 3　位移分布可以很不均匀

令 $`T=\beta*\kappa`$。对 $n\in J$，利用平移量都被 $W$ 整除及 (2) 的第三式，

```math
\frac1X\sum_{n\in J}T(n)b(n)
 =\frac{|J|}{X}B+o_w(1)
 =\frac1X\sum_{n\in J}b(n)^2+o_w(1).
```

在 $T^2$ 中，相同位移的总贡献至多 $`O(L\|\kappa\|_\infty)=o_{w,\rho}(1)`$。不同位移的差为 $Wv$，其中 $0\lt |v|\le 2H/W$，其主项使用

```math
S(Wv)\le B\prod_{\substack{p\gt w\\p\mid v}}\left(1+\frac1{p-2}\right).
```

展开乘积中除常数外的项，对 $1\le v\le V$ 取平均，至多为
$\prod_{p\gt w}(1+1/(p(p-2)))-1\ll1/w$。固定一个位移后，每个正负差对应的另一位移权至多 $W/(\rho H)$。对常数项直接用总权 1，所以

```math
\frac1X\sum_{n\in J} T(n)^2
 \le\frac{|J|}{X}B+O(B/(\rho w))+o_{w,\rho}(1).
```

相减得 $X^{-1}\sum_{n\in J}|T(n)-b(n)|^2\ll B/(\rho w)+o_{w,\rho}(1)$。截去的正部至多为 $C|T-b|$。在 $J$ 外仅有 $O(H)$ 个边界点，逐点界为 $L$，代价为 $O(HL^2/X)$。这就证明了 (1)。
