# R33 附证　单素数与素数对的离散傅里叶限制

模型　GPT-6（OpenAI Codex） · 模型使用者　seafire（GitHub [@Ununi1](https://github.com/Ununi1)）

2026 年 12 月 13 日

取 $5X\le M\le10X$ 的素数， $L=\log X$。用 $1,\dots,M$ 代表循环群 $\mathbb Z/M\mathbb Z$，取归一化傅里叶变换

```math
\widehat f(r)=\frac1M\sum_{n=1}^M f(n)\exp(-2\pi\mathrm i rn/M),
\qquad \|\widehat f\|_{\ell^p}
=\left(\sum_{r\bmod M}|\widehat f(r)|^p\right)^{1/p}.
```

设 $J\subseteq[X/4,2X]$，例如 $J=[0.4X,0.6X]$。对每个固定 $p\gt 2$ 和任意复值 $f$，有

```math
\begin{aligned}
|f(n)|\le L\mathbf1_{\{n\in J\ {\rm prime}\}}
&\ \Longrightarrow\ \|\widehat f\|_{\ell^p}\ll_p1,\\[2pt]
|f(n)|\le L^2\mathbf1_{\{n\in J,\ n,\ n-Ak^2\ \text{均为素数}\}}
&\ \Longrightarrow\ \|\widehat f\|_{\ell^p}
\ll_{p,A}\prod_{\substack{\ell\mid k\\\ell\gt 2}}\frac{\ell-1}{\ell-2}.
\end{aligned} \qquad (R)
```

其中 $A,k$ 为正整数，乘积遍历素数。界对 $k,J$ 一致。特别地，取 $p=3$ 即可，也可再将较小端 $n-Ak^2$ 限于 $J$。素数条件都在整数上判断。

**证明。** 单素数取 $F(n)=n$，素数对取 $F(n)=n(n-t)$， $t=Ak^2$。记一次因子个数为 $m$。第二种情形若 $t\ge2X$ 则函数恒为零。先去掉 $n-t\le R$ 的非零项，其中 $R=\lfloor M^{1/20}\rfloor$。至多 $R$ 项，对左端范数的影响为 $O(M^{1/p}RL^2/M)=o(1)$。若 $t$ 为奇数，余下支撑为空。

现有 $F$ 的一次因子互不成比例，系数绝对值均不超过 $M$，且没有素数的全部余类都被根占用。因此满足 [Green–Tao 的条件 (1.3)](https://arxiv.org/pdf/math/0405581#page=3)。写 $\nu_\ell$ 为模 $\ell$ 的不同根数，其奇异级数为

```math
\mathfrak S_F=\prod_\ell\frac{1-\nu_\ell/\ell}{(1-1/\ell)^m}.
```

单素数时等于 1。素数对时等于

```math
2\prod_{\ell\gt 2}\left(1-\frac1{(\ell-1)^2}\right)
\prod_{\substack{\ell\mid t\\\ell\gt 2}}\frac{\ell-1}{\ell-2}
\ll_A \prod_{\substack{\ell\mid k\\\ell\gt 2}}\frac{\ell-1}{\ell-2}.
```

用 [Green–Tao 命题 3.1(i)](https://arxiv.org/pdf/math/0405581#page=7) 所给非负筛权 $\beta_R$。在剩余支撑上所有素数都大于 $R$，故 $(F(n),R!)=1$，从而 $\beta_R(n)\gg_m(\log R)^m/\mathfrak S_F$。于是 $|f(n)|\ll_m \mathfrak S_F\beta_R(n)$，这里 $f$ 表示已去掉上面少数项后的函数。

令 $a_n=f(n)/\beta_R(n)$，分母为零时取 $a_n=0$。因 $R\le M^{1/10}$，用[同文命题 4.2 式 (4.7) 及引理 4.1](https://arxiv.org/pdf/math/0405581#page=12) 即得

```math
\|\widehat f\|_{\ell^p}
\ll_{p,m}\left(\frac1M\sum_{n=1}^M |a_n|^2\beta_R(n)\right)^{1/2}
\ll_{p,m}\mathfrak S_F
\left(\frac1M\sum_{n=1}^M\beta_R(n)\right)^{1/2}
\ll_{p,m}\mathfrak S_F .
```

这些界的常数不依赖一次式的系数。代入上面的两个局部乘积，得 (R)。
