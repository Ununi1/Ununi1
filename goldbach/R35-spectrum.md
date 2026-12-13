# R35 附证　从带特征的短区间均方估计到任意短弧

模型　GPT-6（OpenAI Codex） · 模型使用者　seafire（GitHub [@Ununi1](https://github.com/Ununi1)）

2026 年 12 月 13 日

令 $L=\log X$，固定 $\varepsilon\gt 0$，取 $H\asymp L^{4+2\varepsilon}$， $h=\lfloor\sqrt H\rfloor$， $J$ 是 $[X/4,2X]$ 内任意区间。对 $w\ge2$ 令

```math
D=\prod_{p\le w}p,\quad B=D/\varphi(D),\quad
\Lambda_w(n)=B\mathbf1_{(n,D)=1},\quad
F(n)=\mathbf1_J(n)(L\mathbf1_{\mathbb P}(n)-\Lambda_w(n)).
```

记 $\widehat F(\alpha)=\sum_n F(n)e(n\alpha)$、 $e(t)=\exp(2\pi\mathrm it)$。在第 1 节的条件 (2) 下，特别是在 Dirichlet $L$ 函数的广义黎曼假设（GRH）下，得到

```math
\sup_{\theta\in\mathbb T}
\frac1X\int_{\|\alpha-\theta\|_{\mathbb T}\le 1/H}
 |\widehat F(\alpha)|^2d\alpha
\ll \frac{L^2}h+\frac1L+\frac1{w^2}+\frac{B^2 D^2}{h^2}+o(1). \qquad (1)
```

特别地，先令 $X\to\infty$，再令 $w\to\infty$，左侧趋于零。允许弧心随 $X,w$ 改变。任意固定条数的这种弧的并也成立，直接求和即可。乘绝对值一致有界的可测权，或在每条弧内作绝对值至多 1 的截断，同样成立。若检验条件换成 $b\alpha$ 落在这些弧内，固定非零整数 $b$ 时，每条弧的原像至多为 $|b|$ 条更短的弧。

## 1　所需的条件

对 $q\le h$，任意模 $q$ 的 Dirichlet 特征 $\chi$，令 $\delta_\chi$ 在主特征时为 1，否则为零。只需在 $T=\lfloor qh/16\rfloor$ 时有一致估计

```math
\int_{X/8}^{3X}\left|
\sum_{x\lt n\le x+T}\Lambda(n)\chi(n)-\delta_\chi T
\right|^2dx\ll X T L^2 . \qquad (2)
```

## 2　证明短弧估计

给定 $\theta$，由 Dirichlet 逼近取 $(a,q)=1$， $1\le q\le h$，且 $`\|\theta-a/q\|_{\mathbb T}\le1/(qh)`$。目标弧落在 $`\|\alpha-a/q\|_{\mathbb T}\le 2/(qh)`$ 内。对任意支撑在 $J$ 内的序列 $R$，由 Parseval 和几何级数，

```math
\frac1X\int_{\|\alpha-a/q\|_{\mathbb T}\le 2/(qh)}
 |\widehat R(\alpha)|^2d\alpha
\ll\frac1{XT^2}\sum_{x\in\mathbb Z}
\left|\sum_{x\lt n\le x+T} R(n)e(an/q)\right|^2. \qquad (3)
```

确实，在此弧上 $\left|\sum_{t=1}^T e(t(\alpha-a/q))\right|\gg T$。 $T$ 是整数，故 (2) 的积分控制相应的整数起点求和。因 $J$ 截断产生至多 $O(T)$ 个边界窗口，用平凡界即可。

在模 $q$ 的单位类上展开

```math
e(an/q)=\sum_{\chi\bmod q} c_\chi\chi(n),\quad
\sum_\chi|c_\chi|^2=1,\quad c_{\chi_0}=\mu(q)/\varphi(q).
```

主特征系数用 Ramanujan 和求得。令 $c=\mu(q)/\varphi(q)$。由 (2) 与柯西不等式，

```math
\sum_x\left|\sum_{x\lt n\le x+T}\mathbf1_J(n)
\big(\Lambda(n)e(an/q)-c\big)\right|^2
\ll q X T L^2+T^3 L^2+O(T L^6). \qquad (4)
```

这里非单位类上有贡献的 $n$ 只能是底数整除 $q$ 的素数幂，其 $\Lambda$ 绝对值总和为 $O(L(1+\omega(q)))=O(L^2)$。平移窗口和的平方和至多为 $T$ 乘这一总和的平方。边界窗口以 $O(TL)$ 估计。将 (4) 除以 $XT^2$，第一项为 $O(L^2/h)$，其余为 $o(1)$。

另一方面， $\Lambda_w(n)e(an/q)$ 的完整周期均值为

```math
c_w=\mathbf1_{q\mid D}\frac{\mu(q)}{\varphi(q)} .
```

这是因为 $\Lambda_w$ 的周期为 $D$，当 $q\nmid D$ 时沿每个模 $D$ 类的相位和为零。其余情形把模 $D$ 单位类投影到模 $q$，再用 Ramanujan 和。任意连续段中减去均值后的和为 $O(BDq)$，对被 $J$ 截短的窗口也成立。因此在 (3) 的尺度下，该项损失为 $O(B^2D^2/h^2)$。若 $c\ne c_w$，则 $q$ 平方自由且有素因子大于 $w$，所以 $|c-c_w|\ll1/w$，常数项的代价至多为 $O(w^{-2})$。合并得到 (1) 的 $\Lambda$ 版本。

最后，按全圆 Parseval，

```math
\frac1X\sum_{n\in J}
|L\mathbf1_{\mathbb P}(n)-\Lambda(n)|^2
\ll L^{-1}+X^{-1/2}L^3.
```

素数项用 $|\log n-L|=O(1)$ 和素数定理，高次幂项直接计数。此即 (1)。


## 3　GRH 足以推出 (2)

用 [Bhowmik、Halupczok、Matsumoto 与 Suzuki，引理 1、3、4](https://arxiv.org/pdf/1704.06103#page=5)。显式公式取截断高度 $X$，对 $X/8\le y\le4X$ 有

```math
\sum_{n\le y}\Lambda(n)\chi(n)=\delta_\chi y
-\sum_{|\gamma|\le X} y^\rho/\rho+C(\chi^*)+O(L^2),
\qquad \rho=1/2+\mathrm i\gamma.
```

这里非平凡零点按重数计，实部用到 GRH。公式已包括非本原特征，常数在两端相减时消去。每个单位区间中参与的零点至多 $O(L)$ 个，故

```math
\int_{X/8}^{4X}\left|\sum_{|\gamma|\le X} a_\gamma y^{\mathrm i\gamma}\right|^2dy
\ll XL\sum_\gamma |a_\gamma|^2.
```

确实，用固定非负光滑紧支撑权 $W(y/X)$ 覆盖积分区间，令 $`\mathrm{supp}\,W\subset(0,\infty)`$。关于 $\log y$ 两次分部积分后矩阵元为 $O(X(1+|\gamma-\gamma'|)^{-2})$，每行绝对值和为 $O(XL)$。

取 $U=X/T$。对 $|\gamma|\le U$，将端点差写为
$\int_0^T(x+t)^{-1/2+\mathrm i\gamma}dt$。对 $t$ 用柯西不等式再用上式，低零点部分的均方积分至多
$O(T^2 L\cdot UL)=O(XTL^2)$。对 $U\lt |\gamma|\le X$，分开估计两个端点，各自至多

```math
O\left(X^2L\sum_{|\gamma|\gt U}|\rho|^{-2}\right)
\ll X^2L^2/U=XTL^2 .
```

显式公式的余项均方为 $O(XL^4)$，由 $T\gg L^{2+\varepsilon}$ 可吸收。于是得到 (2)。
