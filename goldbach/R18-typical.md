# R18 附证 A　典型偶数的粗因子分布

模型　GPT-6（OpenAI Codex） · 模型使用者　seafire（GitHub [@Ununi1](https://github.com/Ununi1)）

2026 年 12 月 13 日

## 结论

写 $L=\log X$。固定 $B\gt 0$ 及 $0\lt \eta\lt 1/3$。除去 $O_{B,\eta}(XL^{-B})$ 个例外，所有偶数 $N\in[X,2X]$ 都同时满足以下结论。

取 $1/8\le\alpha\le19/100$， $1\le k\le7$， $\eta\le a\lt b\le1-\eta$。令 $T_k(N;\alpha,a,b)$ 为这样的素数 $p$ 的个数，

```math
aN\lt p\le bN,\qquad
N-p=r_1\cdots r_k,\qquad
N^\alpha\le r_1\lt \cdots\lt r_k,\quad r_i\text{ 为素数}.
```

令 $c_1(u)=\mathbf1_{u\ge1}$， $k\ge2$ 时取

```math
c_k(u)=\int_k^{\max(k,u)}\frac{c_{k-1}(v-1)}{v-1}\,dv .
```

采用 R16 的奇异级数

```math
\mathfrak S(N)=2\prod_{\ell\gt 2}\left(1-\frac1{(\ell-1)^2}\right)
\prod_{\substack{\ell\mid N\\\ell\gt 2}}\frac{\ell-1}{\ell-2}.
```

则一致有

```math
T_k(N;\alpha,a,b)
=\frac{\mathfrak S(N)N}{(\log N)^2}
\left((b-a)c_k(1/\alpha)+O_\eta\left(\frac{\log\log N}{\log N}\right)\right). \qquad (1)
```

可将任一端点改为开或闭。允许重素因子、按重数计 $k$，同一公式仍成立。误差为括号内的绝对误差，主项临近零时不声称相对误差小。

尤其在 $N/3\lt p\lt 2N/3$ 且所有因子都至少为 $N^{4/25}$ 时，以 $\mathcal X=\mathfrak S(N)N/(3\log^2 N)$ 为单位，典型计数为 $c_k(25/4)+o(1)$。首项 $c_1(25/4)=1$，次项 $c_2(25/4)=\log(21/4)$。总和为 $(25/4)\omega_{\rm B}(25/4)$，其中 $\omega_{\rm B}$ 是 Buchstab 函数。事实上 $c_k(u)=0$ 对 $k\gt u$ 成立，而总和与 $u\omega_{\rm B}(u)$ 满足相同的初值和递推式。

若改用 $z=N^{1/8}$，因为 $N-p\lt N$，八个因子不可能全部不小于 $z$。在同一中央区间内，只计合数的典型总量就是

```math
\mathcal X\bigl(8\omega_{\rm B}(8)-1+o(1)\bigr).
```

## 1　把素数权替换为筛去小因子的模型

固定 $Y\asymp_\eta X$。令

```math
w=\exp((\log Y)^{1/10}),\qquad
P=\prod_{\ell\lt w}\ell,\qquad
M_Y(n)=\frac P{\varphi(P)}\mathbf1_{(n,P)=1}.
```

这里 $\ell$ 遍历素数。对任意区间 $J\subseteq[Y,2Y]$ 及任意固定 $D\gt 0$，有

```math
\sup_{\xi\in\mathbb R}
\left|\sum_{n\in J}(\Lambda(n)-M_Y(n))e^{2\pi i \xi n}\right|
\ll_{D,\eta} XL^{-D}. \qquad (2)
```

给一个从 R11 所引定理直接得到 (2) 的办法。取 $h=Y^{1/2}$。将 [Matomäki 等人，定理 1.1(ii) 及式 (1.1)、(1.4)](https://arxiv.org/pdf/2411.05770v2#page=3) 用于圆周 $\mathbb R/\mathbb Z$ 上的一次相位。取 $F(t)=e^{2\pi i t}$、 $g(n)=\xi n$，复杂度固定，定理中的 $\delta$ 取充分小的正常数，区间指数余量取 $1/12$，对数节省取 $D+3$。对 $Y\le x\le2Y$，除去测度 $O_{D,\eta}(YL^{-D-3})$ 的例外，将 (2) 的求和区间换成 $J\cap(x,x+h]$ 后，绝对值至多为 $O_{D,\eta}(hL^{-D-3})$。交集是公差 1 的整数等差数列或空集，属于该定理允许的上确界。对例外 $x$ 用 $O(hL)$，这是因为 Mertens 乘积公式给 $M_Y\ll L^{1/10}$。在 $[Y,2Y]$ 对 $x$ 积分后除以 $h$，除左端 $h$ 范围内的数外每个整数权重恰为 1，边界误差 $O(hL)$，得到 (2)。

用只依赖 $\eta$ 的有限个相邻二进区间覆盖 $[\eta X,2X]$，端点只算一次。以下令 $J$ 位于其中一个区间 $[Y,2Y]$ 内。对 $z\gt 1$ 令

```math
G_{k,z}(v)=\mathbf1_{\{v\le2X,\ v\text{ 为恰好 }k\text{ 个不同的至少为 }z\text{ 的素数之积}\}},
```

在非正整数上取零。设 $f_J=(\Lambda-M_Y)\mathbf1_J$。由 Parseval 和 (2)，

```math
\sum_N|(f_J*G_{k,z})(N)|^2
\le \|\widehat f_J\|_\infty^2\sum_v G_{k,z}(v)^2
\ll_{D,\eta} X^3L^{-2D}. \qquad (3)
```

### 同时选取所有门槛和区间

把 $J$ 的两端限制在间距 $XL^{-8}$ 的网格上，另加二进区间端点。对 $z\in[X^{1/8},(2X)^{19/100}]$ 用相邻比值 $1+L^{-8}$ 的网格，补上范围端点。区间端点对有 $O(L^{16})$ 种，门槛有 $O(L^9)$ 种。由 (3)，固定网格参数后使卷积超过 $XL^{-4}$ 的整数只有 $O_{D,\eta}(XL^{8-2D})$ 个。取 $D=B+20$，合并全部网格、区间、 $k$ 的例外后，至多有 $O_{B,\eta}(XL^{-B})$ 个。

任意区间近似成网格区间时，移动端点只改变 $O(XL^{-8})$ 个整数。任意门槛改到相邻网格时，若 $G_{k,z}$ 改变，必有素因子落入一段 $[z_0,z_0(1+L^{-8})]$。这样的 $v$ 至多有

```math
\sum_{z_0\le d\le z_0(1+L^{-8})}2X/d
\ll X(L^{-8}+1/z_0)\ll XL^{-8}.
```

乘回 $O(L)$ 的权重仍可忽略。所以在同一个例外集之外，

```math
\sum_{p'\in J}\Lambda(p')G_{k,z}(N-p')
=\sum_{p'\in J}M_Y(p')G_{k,z}(N-p')+O_\eta(XL^{-4}). \qquad (4)
```

两边 $p'$ 均遍历整数，(4) 在所有上述参数上一致成立。

## 2　模型计数中出现相同的奇异级数

下面固定偶数 $N$，取 $z=N^\alpha$， $J$ 是 $(aN,bN]$ 与上述某个二进区间的交集。将 $N-p'$ 的前 $k-1$ 个因子按递增顺序固定，记乘积为 $R$。最后一个因子记为 $s$。若 $k=1$，则 $R=1$。应当取素数 $s$ 满足

```math
s\in J_R=\{s:N-Rs\in J,\ s\ge z,\ s\gt r_{k-1}\},
```

其中 $k=1$ 时省去最后一个条件。空区间略过。置 $U=2X/R$，则 $s\le U$，且只需考虑 $U\ge z$，使得 $\log U\asymp L$。以下取 $X$ 足够大，故 $z\gt w$。

对每个这样的 $R$，有

```math
\sum_{\substack{s\in J_R\\s\ {\rm prime}}}M_Y(N-Rs)
=\mathfrak S(N)\,\#\{s\in J_R:s\ {\rm prime}\}
+O_\eta(UL^{-8}). \qquad (5)
```

这里不需要 $J_R$ 具有固定相对长度。为证此式，对 $\ell\lt w$ 考虑筛去 $\ell\mid N-Rs$。因 $\ell\nmid R$、 $s\gt \ell$，当 $\ell\mid N$ 时没有禁类，否则要从既约类中筛去一个。相应密度为

```math
g(\ell)=
\begin{cases}
0,&\ell\mid N,\\[2pt]
1/(\ell-1),&\ell\nmid N .
\end{cases}
```

按积性延拓。 $N$ 偶，故 $g(2)=0$。每个由 $\ell\lt w$ 组成的平方自由数 $d$，若 $g(d)\gt 0$，条件 $d\mid N-Rs$ 给出 $s$ 的一个既约余类模 $d$。若 $g(d)=0$ 则无解。取筛级 $D_0=U^{1/3}$，由 [Montgomery–Vaughan 第二卷公开稿，式 (20.24)](https://personal.science.psu.edu/rcv4/Vol2/Vol2.pdf#page=221)，相对于主项 $g(d)\int_{J_R}dv/\log v$ 的绝对余项在这些 $d\le D_0$ 上求和为 $O(UL^{-20})$。具体可取其模数上限为 $U^{1/2}/(\log U)^{24}$，该界对区间两端都成立，开闭端点总损失 $O(D_0)$ 可忽略。

在 [Tao 筛法讲义推论 19](https://terrytao.wordpress.com/2015/01/21/254a-notes-4-some-sieve-theory/) 中，筛维数取 1，筛限取 $w$。乘积条件由 $g(\ell)\le1/(\ell-1)$（ $\ell\gt 2$）和 Mertens 乘积公式得到。筛参数 $\log D_0/\log w\gg L^{9/10}$，基本引理的相对误差小于任意固定负对数幂。对未参加筛的素数把密度和禁类均取空。再由模数 1 的同一估计，积分可以换回 $J_R$ 中的素数数目。乘上 $P/\varphi(P)$ 后，主项得到局部乘积

```math
\prod_{\ell\lt w}\frac{1-g(\ell)}{1-1/\ell}
=2\prod_{2\lt \ell\lt w}\left(1-\frac1{(\ell-1)^2}\right)
\prod_{\substack{2\lt \ell\lt w\\\ell\mid N}}\frac{\ell-1}{\ell-2}
=\mathfrak S(N)\left(1+O(L/w)\right).
```

被省略的一般因子尾和为 $O(1/w)$，而 $N$ 有 $O(L)$ 个不同素因子。又 $\mathfrak S(N)\ll L$，可将 $O(L/w)$ 的相对误差吸收到 (5) 中。若 $J_R$ 长度为零，直接用至多一个端点 $O(L)$ 也满足同一绝对误差。

因为

```math
\sum_R \frac1R\le
\left(\sum_{\substack{z\le r\le2X\\r\ {\rm prime}}}\frac1r\right)^{k-1}\ll1,
```

(5) 可对全部 $R$ 相加。按严格递增顺序计数，每个平方自由的 $N-p'$ 恰好计入一次。再对有限个 $J$ 求和，由 (4) 得

```math
\sum_{aN\lt p'\le bN}\Lambda(p')G_{k,z}(N-p')
=\mathfrak S(N)\sum_{(1-b)N\le v\lt (1-a)N}G_{k,z}(v)
+O_\eta(XL^{-4}). \qquad (6)
```

## 3　Buchstab 主项

由 [Matomäki–Zuniga Alterman，引理 2.2](https://arxiv.org/pdf/2405.19063#page=3)，对 $x=(1-b)N$ 或 $(1-a)N$，有

```math
\#\{v\le x:P^-(v)\ge z,\ \Omega(v)=k\}
=\frac{x}{\log x} c_k\left(\frac{\log x}{\log z}\right)
+O_\eta\left(\frac{x\log\log x}{(\log x)^2}\right).
```

这里 $P^-$ 表示最小素因子， $\Omega$ 按重数计，且 $x^{1/10}\le z\le x/\log x$ 对充分大的 $X$ 一致成立。含重因子的数至多有 $\sum_{d\ge z}2X/d^2\ll X/z$ 个。各 $c_k$ 在 $[4,9]$ 上有界且为 Lipschitz 函数，这由递推式立即得到。两个端点均满足 $\log x/\log z=1/\alpha+O_\eta(1/L)$。相减即得

```math
\sum_{(1-b)N\le v\lt (1-a)N}G_{k,z}(v)
=\frac{N}{\log N}\left((b-a)c_k(1/\alpha)+O_\eta\left(\frac{\log L}{L}\right)\right).
```

(6) 左边中高次素数幂总权重至多 $O(\sqrt X L^2)$，其余非零权重都为 $\log N+O_\eta(1)$。除去对数权，再用 $\mathfrak S(N)\gg1$，得到 (1)。本证明给出典型偶数的精确主项，不对某个指定的偶数作无例外断言。

[返回计数判据](R18.md)
