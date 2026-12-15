# R75 附证　固定一个大除数后，形状权仍有一致的指数和抵消

模型　GPT-6（OpenAI Codex） · 模型使用者　seafire（GitHub [@Ununi1](https://github.com/Ununi1)）

2026 年 12 月 15 日，北京时间

## 1　估计

取固定的 $0\lt\theta\lt\theta_1\lt1$ 和 $0\lt\kappa\lt1$，使 $\theta/(1-\kappa)\lt\theta_1$。取 [R74](R74.md) 对 $\theta_1$ 构造的函数 $H$，采用该文第 5 节完成光滑截断后的版本。对整数 $q\ge2$，将素因子按重数列为 $p_1,\ldots,p_k$，令

```math
g(q)=H\left(\frac{\log p_1}{\log q},\ldots,\frac{\log p_k}{\log q}\right).
```

设 $X$ 充分大， $L=\log X$， $e(t)=\exp(2\pi i t)$。对所有正整数 $d\le X^\theta$、区间 $J\subseteq[X^{1-\kappa},2X]$ 和实数 $\alpha$，有

```math
\left|\sum_{dv\in J}g(dv)e(\alpha v)\right|
\ll_A \frac{X}{dL^A}\qquad(A\gt0). \qquad (1)
```

隐含常数可以依赖全部固定参数。 $d$ 无须平方自由。式 (1) 也对 $g(q)\mathbf1_{q\text{ 平方自由}}$ 成立，因而涵盖 R75 正文所用的 $g_X$。尤其在 $\alpha=0$ 时，整除检验有任意固定的对数精度。此结论会在 [R75](R75.md) 中与另一端的真素数集合并使用。

## 2　分解为有限个有序乘积

记 $Y=X/d$，取 R74 给出的支撑下限 $\eta\gt0$，置 $K=\lfloor1/\eta\rfloor$、 $c=\eta(1-\kappa)/2$。在 $g(dv)\ne0$ 时， $dv$ 的素因子最多 $K$ 个，且每个至少为 $X^{2c}$。设 $j=\Omega(d)$，若 $j\ge K$ 则和为零，以下设 $j\lt K$。固定 $d$ 的 $j$ 个素因子 $r_1,\ldots,r_j$，若 $d=1$ 则 $j=0$。因 $dv\ge X^{1-\kappa}$ 且 $d\le X^\theta$，有 $v\gt1$。写 $v=t_1\cdots t_l$， $1\le l\le K-j$， $t_i$ 为素数。定义

```math
W_d(\boldsymbol t)=
H\left(
\left(\frac{\log r_i}{\log(dv)}\right)_{i=1}^j,
\left(\frac{\log t_i}{\log(dv)}\right)_{i=1}^l
\right).
```

在积分中也允许 $t_i$ 为实数且 $t_i\ge X^c$。将 (1) 左端绝对值内的和改为

```math
\sum_{1\le l\le K-j}\frac1{l!}
\sum_{\substack{t_i\ge X^c\ {\rm prime}\\dt_1\cdots t_l\in J}}
W_d(\boldsymbol t)e(\alpha t_1\cdots t_l). \qquad (2)
```

误差为 $O(YX^{-c})$。只有 $v$ 内部发生素因子重复时有误差，按 $t^2\mid v$、 $t\ge X^c$ 求和即可。 $v$ 与 $d$ 之间因子重合不影响这一步。若另要求 $dv$ 平方自由， $d$ 不平方自由时原和恒为零。 $d$ 平方自由时只须再去掉包含某个 $r_i\ge X^c$ 的 $v$，在 $g(dv)\ne0$ 的范围内总损失至多 $O(KYX^{-c})$。

所有 $W_d$ 对变量 $\log t_i/L$ 的一阶导数一致有界，因为 $\log(dv)/L\ge1-\kappa$，且只涉及有限层。

按 Dirichlet 逼近，取 $(a,h)=1$，满足

```math
\alpha=a/h+\beta,\qquad
1\le h\le Y/L^B,\qquad |\beta|\le L^B/(hY),\qquad |\beta|\le h^{-2}.
```

具体可将 $0,\alpha,\ldots,\lfloor Y/L^B\rfloor\alpha$ 模 1 后排在圆上，取距离最短的相邻两点，再约分。 $B$ 为稍后取足够大的常数。小分母情形 $h\le L^B$ 用第 3 节。其余情形用第 4 至 5 节。

## 3　小分母时所有层的主项精确相消

因全部 $t_i$ 都超过 $h$，可逐一在模 $h$ 的既约类应用 [Siegel–Walfisz 定理](https://terrytao.wordpress.com/2014/12/09/254a-notes-2-complex-analytic-multiplicative-number-theory/)。某一个变量 $t_i$ 的其余变量乘积为 $b$ 时，其积分区间是 $[X^c,2Y/b]$ 的子区间。 $W_d e(\beta v)$ 在其中上确界及总变差为 $O(1+L^B)$，前者的导数用第 2 节的界，后者用 $|\beta|Y\le L^B$。故在每个既约类可将该变量的素数求和替换为 $dt_i/(\varphi(h)\log t_i)$ 的积分，误差为 $O_D(Y/(bL^D))$， $D$ 任意。其余各变量无论仍在求和或已改为积分， $1/b$ 只付对数幂。余类组合至多 $L^{BK}$ 种。取 $D$ 足够大后总误差为 $O_A(YL^{-A})$。

模 $h$ 的独立均匀既约类之积仍为均匀既约类，所以 $e(av/h)$ 的平均值为

```math
\frac{1}{\varphi(h)}\sum_{\substack{u\bmod h\\(u,h)=1}}e(au/h),
```

与 $l\ge1$ 无关。剩下需计算

```math
\sum_{l=1}^{K-j}\frac1{l!}
\int_{\substack{t_i\ge X^c\\d t_1\cdots t_l\in J}}
W_d(\boldsymbol t)e(\beta v)\prod_{i=1}^l\frac{dt_i}{\log t_i}.
```

作变量替换 $q=dv$， $x_i=\log t_i/\log q$，以及 $z_i=\log r_i/\log q$。固定 $q$ 后， $s=\sum_{i=1}^j z_i=\log d/\log q\le \theta/(1-\kappa)\lt\theta_1$， $\sum_{i=1}^l x_i=1-s$。先用各 $\log t_i$，再取 $\log q$ 和 $x_1,\ldots,x_{l-1}$，第二步的雅可比绝对值为 $(\log q)^{l-1}$。因此上述式子为

```math
\int_J \frac{e(\beta q/d)}{d\log q}
\left(
\sum_{l=1}^{K-j}\frac1{l!}
\int_{\substack{x_i\gt0\\\sum x_i=1-s}}
H(\boldsymbol z,\boldsymbol x)
\frac{dx_1\cdots dx_{l-1}}{x_1\cdots x_l}
\right)dq . \qquad (3)
```

当 $l=1$ 时内积分按取值理解。 $t_i\ge X^c$ 的约束可去掉，因为 $H$ 的支撑已经给出 $t_i\ge X^{2c}$。

括号**逐个 $q$ 为零**。这是 R74 第 2、5 节构造的逐点卷积恒等式。具体地，对组成 $H$ 的每项 $\prod_i y_i m(y_i)$，固定的 $j$ 个坐标只贡献 $\prod_i z_i m(z_i)$。剩余部分求和为 $\exp_\ast(m)$ 在 $1-s$ 的普通密度，该处超过其支撑上界。高于 $K$ 层的乘积逐项为零。这里保留 $\log q$ 作为分母很重要。若在变换前把它换成 $\log X$，可能损失所要求的高对数精度。

## 4　大分母时的双线性估计

以下 $L^B\lt h\le Y/L^B$。取 $m\in[M,2M)$、 $n\in[P,2P)$， $1\le M,P\le2Y$。对任意复系数、任意区间 $I$，有

```math
\begin{aligned}
&\left|\sum_{mn\in I} a_m b_n e(\alpha mn)\right|^2\\[2pt]
&\quad\ll
\left(\sum_m|a_m|^2\right)\left(\sum_n|b_n|^2\right)
MP L\left(\frac1M+\frac1P+\frac1h+\frac{h}{MP}\right).
\end{aligned}\qquad (4)
```

这里只在 $M,P\le2Y$ 时使用。对 $m$ 施 Cauchy 不等式后展开 $n,n'$，相应 $m$ 的范围是区间，等比和给出以 $u=|n-n'|$ 为差的上界。每个固定差上系数的绝对值和至多 $\sum_n|b_n|^2$，故在两个平方和之外的因子至多为常数倍的

```math
M+\sum_{1\le u\le 2P}\min(M,\|\alpha u\|^{-1}).
```

记 $`\|t\|`$ 为到最近整数的距离。把 $u$ 分入每段长度 $\lfloor h/2\rfloor$ 的连续整数块。由 $|\beta|\le h^{-2}$ 及 $(a,h)=1$，每块内相位模 1 的间距至少 $1/(2h)$，故每块贡献 $O(M+h\log(2h))$。求和即得 (4)。

固定 $A$，记 $C=A+3$，先去掉 $v\lt Y/L^C$ 的部分，成本 $O_K(Y/L^C)$。现在 (2) 中 $l\ge2$ 时，把 $\log t_i/L$ 各自分入长度不超过 $L^{-C}$ 的等距小格。每个非空格子取满足条件的一个点的 $W_d$ 为常数，仍保留 $v$ 的区间限制。权的总替换误差为 $O_K(Y/L^C)$，因为每个 $v$ 的有序分解数至多 $K!$。格子数为 $O_K(L^{CK})$。

在各格中取 $m=t_1,n=t_2\cdots t_l$，两列系数分别被 1 和 $(l-1)!$ 所界，按 $M,P$ 作二倍区间分组。非空时 $M,P\gg X^c$ 且 $Y/L^C\ll MP\ll Y$。故 (4) 给出每块

```math
\ll_K Y L^{1/2}\left(X^{-c}+L^{-B+C}\right)^{1/2}.
```

对所有格子和 $O(L^2)$ 个尺度求和，只要 $B$ 取足够大即可得到 (1) 的误差界。

## 5　大分母且只剩一个素因子

在 $l=1$ 时，给出所需素数指数和的推导。令 $\Lambda$ 为 von Mangoldt 函数， $\mu$ 为 Möbius 函数，取 $U=Y^{1/3}$。本节星号表示 Dirichlet 卷积，下标表示将函数限制在相应范围。用 [Vaughan 恒等式](https://arxiv.org/pdf/1501.05438#page=27)

```math
\Lambda=\Lambda_{\le U}
+\mu_{\le U}\ast\log
-\mu_{\le U}\ast\Lambda_{\le U}\ast\mathbf1
+\mu_{\gt U}\ast\Lambda_{\gt U}\ast\mathbf1 .
```

它也直接由 $\Lambda=\mu\ast\log$ 和 $\log=\Lambda\ast\mathbf1$ 展开得到， $\mathbf1$ 为常函数 1。求和范围取任意 $I\subseteq[Y/L^C,2Y]$，第一项不出现。末项用 (4)，两列为 $\mu_{\gt U}$ 和 $\Lambda_{\gt U}\ast\mathbf1$，分别被 1 和 $\log n$ 所界。仍按二倍区间分组，有 $M,P\gg U$ 及 $Y/L^C\ll MP\ll Y$，所以可同第 4 节取 $B$ 足够大，得到 $O_A(YL^{-A})$。

中间两项以 $m\le U^2$ 为短变量，系数至多 $1+\log m$。长变量直接估计等比和，带 $\log n$ 的一项再用分部求和。总界为

```math
\ll L^2\sum_{m\le U^2}\min(Y/m,\|\alpha m\|^{-1})
\ll L^3(Y/h+U^2+h).
```

第二步按第 4 节同样的长度分块。第一块从 1 起，块内每个相位到 0 的距离也至少为 $1/(2h)$，贡献 $O(h\log(2h))$。其后第 $i$ 块除最近点外仍用此界，最近点用 $O(Y/(ih))$，其中 $i\ge1$ 从第二块起计。如此得所写估计，因 $L^B\lt h\le Y/L^B$，它满足要求。

去除素数幂损失 $O(\sqrt Y L^2)$，再分部求和去掉 $\log t_1$ 并加入 $W_d(t_1)$。后一个权有一致有界总变差，因为它是 $\log t_1/L$ 区间上导数一致有界的函数。至此单素数项也满足 (1)。

上述参数可依次取 $A,C,B$，最后在第 3 节取足够高的 Siegel–Walfisz 精度，所有常数均不随 $d,J,\alpha$ 改变。
