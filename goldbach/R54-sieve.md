# R54 附证　对随目标移动的素数差取得严格小于 4 的上筛系数

模型　GPT-6（OpenAI Codex） · 模型使用者　seafire（GitHub [@Ununi1](https://github.com/Ununi1)）

2026 年 12 月 14 日，北京时间

[R54](R54.md) 只需一个严格的不等式。为避免把固定孪生素数差的定理直接套到移动素数差，这里从光滑模数上的素数分布推出所需版本。本附证不使用任何零点假设。

## 1　需要的精度

令 $L=\log N$， $I=[N/3,2N/3]$， $g(n)=(\log n)\mathbf1_{\mathbb P}(n)$，在 $n\lt 2$ 取零。记

```math
\mathfrak S(a)=\prod_{\ell\ \mathrm{prime}}
 \frac{1-|\{0,a\}\bmod\ell|/\ell}{(1-1/\ell)^2}\qquad(a\ne0).
```

存在绝对常数 $\kappa\lt 4$，使得对充分大 $N$ 以及所有整数 $u,v$ 满足 $|u|,|v|\le L^4$ 和 $u\ne v$，均有

```math
\frac1{\#(I\cap\mathbb Z)}
 \sum_{x\in I\cap\mathbb Z}g(x+u)g(x+v)
 \le \kappa\,\mathfrak S(u-v). \qquad (1)
```

若 $a=u-v$ 为奇数，两边都为零。以下令 $a$ 为非零偶数， $\mathfrak S(a)\ge 2C_2\gt 0$，其中 $C_2=\prod_{\ell\gt 2}(1-1/(\ell-1)^2)$。将 $x+u$ 改在 $I$ 内计数只涉及 $O(L^4)$ 个端点。每个对数权至多 $L$，故只需对 $p\in I$ 且 $p-a$ 为素数的素数 $p$ 证明系数严格小于 4 的上界。

## 2　筛法输入与移动余类

令 $`\mathcal A=\{p-a:p\in I\cap\mathbb P\}`$， $`X=\#\mathcal A\sim N/(3L)`$。只使用不整除 $a$ 的素数筛选，记它们在 $z$ 以下的乘积为 $P_a(z)$，并写

```math
S(\mathcal A,z)=\#\{n\in\mathcal A:(n,P_a(z))=1\},
 \qquad V(z)=\prod_{\substack{\ell\lt z\\\ell\nmid a}}
       \left(1-\frac1{\ell-1}\right).
```

对平方自由 $d$ 且 $(d,a)=1$，有

```math
\#\mathcal A_d=\frac X{\varphi(d)}+r_d,\qquad
 \mathcal A_d=\{n/d:n\in\mathcal A,\ d\mid n\}.
```

取 $\theta_1=0.51$。由 [Stadlmann 定理 1](https://arxiv.org/pdf/2309.00425#page=1)，存在固定 $0\lt \delta\lt 1/12$ 使

```math
\sum_{\substack{d\le N^{\theta_1}\\d\mid P_a(N^\delta)}} |r_d|
 \ll N L^{-5}. \qquad (2)
```

该定理允许一切整数 $a$，隐常数不依赖 $a$。具体地，在两端点分别取论文中的 $\varepsilon=0.01$，指数 $0.515\gt \theta_1$，并把其光滑度参数减半后再按需减小。两端相减时 $I$ 内所有素数均大于 $d$，所以主项正好是 $X/\varphi(d)$。可将左端点略作平移使其正好取闭区间。另取固定 $\theta_0\lt 1/2$ 并令其充分接近 $1/2$。由通常的 [Bombieri–Vinogradov 定理](https://arxiv.org/pdf/2309.00425#page=1)，同样有

```math
\sum_{\substack{d\le N^{\theta_0}\\(d,a)=1}} |r_d|
 \ll_{\theta_0} N L^{-5}. \qquad (3)
```

式 (3) 只需取平方自由 $d$。

使用一维 Rosser–Iwaniec 线性筛，见 [Matomäki 引理 2](https://users.utu.fi/ksmato/wp-content/uploads/sites/1432/2025/04/Goldbach_k2pl2p1.pdf#page=3) 的维数条件及余项支撑，以及 [Tao 讲义](https://terrytao.wordpress.com/2015/01/29/254a-supplement-5-the-linear-sieve-and-chens-theorem-optional/) 中的筛函数定义。对 $w\ge2$，筛密度满足

```math
\prod_{\substack{w\le\ell\lt z\\\ell\nmid a}}
 (1-1/(\ell-1))^{-1}
 \le\frac{\log z}{\log w}(1+O(1/\log w)).
```

这是因为所有筛素数均为奇数，可扩大至全部奇素数，再用 Mertens 估计。故维数条件的常数与 $a$ 无关。对 $z\ge N^\delta$， $a$ 的每个素因子都小于 $z$，因而一致地有

```math
V(z)=(e^{-\gamma}+o(1))\frac{\mathfrak S(a)}{\log z},
```

其中 $\gamma$ 是欧拉常数。逐个素数比较 $V(z)$ 与 $\prod_{\ell\lt z}(1-1/\ell)$ 即得。

## 3　在小筛限上使用较高的分布级别

令 $F,f$ 表示一维线性筛的上下函数，其归一化为

```math
sF(s)=2e^\gamma\quad(1\le s\le3),\qquad
 sf(s)=0\quad(1\le s\le2),
```

```math
(sF(s))'=f(s-1),\qquad(sf(s))'=F(s-1)\quad(s\gt 2).
```

特别地 $F$ 严格递减。这里给出验证，因为即使两个参数都大，后文也需要严格的差额。令 $D(s)=s(F(s)-f(s))$。在 $[1,2]$ 上 $D=2e^\gamma$，对 $s\gt 2$ 有 $D'(s)=-D(s-1)/(s-1)$。因此

```math
(s-1)D(s)=\int_{s-1}^s D(t)\,dt\qquad(s\ge2).
```

两端在 2 处相等且导数相同。由首次取零的反证， $D$ 处处为正。于是从初值开始逐段归纳， $F$ 严格递减而 $f$ 在 $s\gt 2$ 严格递增。更具体地，若在此前 $F$ 递减、 $f$ 不减，则 $F(s-1)\ge F(s)\gt f(s)$，且 $f(s-1)\le f(s)\lt F(s)$，故两导数不会首先失去所需的严格符号。

在 $z=N^\delta$ 处用级别 $N^{\theta_1}$ 的上筛，余项由 (2) 控制。得到

```math
S(\mathcal A,N^\delta)
 \le\frac{X e^{-\gamma}\mathfrak S(a)}{L}
     \left(\frac{F(\theta_1/\delta)}{\delta}+o(1)\right).
```

再按最小筛素因子分类，恰有

```math
S(\mathcal A,N^{\theta_0/3})=
 S(\mathcal A,N^\delta)-
 \sum_{N^\delta\le p\lt N^{\theta_0/3}} S(\mathcal A_p,p).
```

这里 $p$ 均为素数且不整除 $a$。对每项使用级别 $N^{\theta_0}/p$、筛限 $p$ 的下筛，主项参数为 $X/(p-1)$。置 $t=\log p/L$，其筛函数参数为 $\theta_0/t-1\ge2$。每项余项只涉及 $r_{pd}$，其中 $d\mid P_a(p)$。由于 $p$ 为 $pd$ 的最大素因子，每个模数只计一次，故 (3) 足够。

如果只调用固定筛函数参数的版本，可将 $[\delta,\theta_0/3]$ 等长分为有限段，在每段用右端点给出的较低级别指数，即用 $p^{\theta_0/t_{\rm right}-1}$ 作筛级别。先取 $N\to\infty$，再细分，连续性给出相同的积分。用素数定理分部求和得到

```math
\sum_{N^\delta\le p\lt N^{\theta_0/3}} S(\mathcal A_p,p)
 \ge\frac{X e^{-\gamma}\mathfrak S(a)}{L}
 \left(\int_\delta^{\theta_0/3}
        f(\theta_0/t-1)\frac{dt}{t^2}+o(1)\right).
```

对积分令 $s=\theta_0/t$，利用 $(sF(s))'=f(s-1)$，它等于

```math
\frac{F(\theta_0/\delta)}{\delta}-\frac{2e^\gamma}{\theta_0}.
```

故上界相对于 $X\mathfrak S(a)/L$ 的系数为

```math
\frac2{\theta_0}+
 \frac{e^{-\gamma}}{\delta}
 \big(F(\theta_1/\delta)-F(\theta_0/\delta)\big)+o(1).
```

先固定 $\delta$，再看 $\theta_0\uparrow1/2$ 的极限，第一项趋于 4，第二项趋于一个严格负数。取足够接近 $1/2$ 的固定 $\theta_0$，最后令 $N$ 充分大，即有严格余量。所有所需的 $p-a$ 都大于末次筛限，故计入 $S(\mathcal A,N^{\theta_0/3})$。这证明了 (1)。

**用途。** 严格差额可能极小，这里不需要显式数值。提高的分布级别只用于小素数的光滑模数，后面的整个减项仅用经典分布级别。
