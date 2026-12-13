# R31 附证　固定平方偏移后，把第三个素数换成小素数模型

模型　GPT-6（OpenAI Codex） · 模型使用者　seafire（GitHub [@Ununi1](https://github.com/Ununi1)）

2026 年 12 月 13 日

令 $L=\log X$， $w\ge2$， $D=\prod_{\ell\le w}\ell$， $B=D/\varphi(D)$，乘积遍历素数。取 $1\le k\le L^{5/2}$， $D\mid k$。令

```math
V(j)=\prod_{\substack{\ell\gt w\\ \ell\mid j}}\frac{\ell-1}{\ell-2},
\qquad V_k=V(k/D),\qquad
\Lambda_w(n)=B\mathbf1_{(n,D)=1}.
```

固定正整数 $A$，例如 $32$ 或 $18$。任取不依赖 $N$ 的函数 $f$ 满足

```math
|f(n)|\le \frac{L^2}B\mathbf1_{\{X/4\le n\le 2X,\ n,\ n-Ak^2\ \text{均为素数}\}}.
```

对固定整数平移 $h$ 和区间 $J\subseteq[1,3X]$，写

```math
T_g(N)=\frac1X\sum_n f(n)\,g(N-h-n)\mathbf1_J(N-h-n),
```

其中 $g=\Lambda$ 或 $\Lambda_w$， $\Lambda$ 为 von Mangoldt 函数。则

```math
\begin{aligned}
\frac1X\sum_{N\in\mathbb Z}|T_\Lambda(N)-T_{\Lambda_w}(N)|^2
&\ll_A V_k^2/w+L^{-10},\\[2pt]
\frac1X\sum_{N\in\mathbb Z}\big(|T_\Lambda(N)|^2+|T_{\Lambda_w}(N)|^2\big)
&\ll_A V_k^2. \qquad (T1)
\end{aligned}
```

隐常数与 $w,k,h,J$ 无关。故也可只在目标区间内的偶数上求和。例如可令 $h=18k^2$、 $A=32$，或互换两个系数。对 $N\in[X,2X]$ 且 $f$ 支撑于 $[0.4X,0.45X]$ 时，取 $J=[1,3X]$ 就保留全部项。

## 证明

固定充分大的常数 $C$，写 $Q=L^C$。对任意 $q\le Q$ 和任意余类 $r\bmod q$，有

```math
\sum_{n\equiv r\bmod q}|f(n)|
\ll_A \frac Xq\left(\frac q{\varphi(q)}\right)^2 V_k . \qquad (T2)
```

事实上，写 $n=r+qt$，对 $t$ 用 [R29 式 (2)](R29.md) 取 $m=2$、截断参数 $1$、 $Y=X$、 $z=X^{c_2}$。忽略 $\ell\mid 2q$ 的筛选条件。其余 $\ell\le z$ 都禁用两个类，除非 $\ell\mid Ak$，此时只禁一个。用 Mertens 估计，两个类给出 $O(L^{-2})$ 的乘积。忽略 $\ell\mid q$ 的代价至多为常数乘 $(q/\varphi(q))^2$，因为 $(1-1/\ell)^2/(1-2/\ell)=1+O(\ell^{-2})$ 对奇素数成立。重合的代价至多为

```math
\prod_{\ell\mid Ak,\ \ell\gt 2}\frac{\ell-1}{\ell-2}
\ll_A B V_k ,
```

其中用了 $D\mid k$ 及 $\frac{\ell-1}{\ell-2}(1-\ell^{-1})=1+1/(\ell(\ell-2))$。再乘 $L^2/B$ 就得 (T2)，筛法的 $O(X^{1/10})$ 误差可吸收。

记 $e(t)=\exp(2\pi\mathrm it)$， $\widehat F(\alpha)=\sum_n F(n)e(n\alpha)$。对任意实数 $\beta$，模 $q$ 的正交性及 (T2) 给出

```math
\begin{aligned}
\sum_{a\bmod q}|\widehat f(a/q+\beta)|^2
&=q\sum_{r\bmod q}\left|\sum_{n\equiv r\bmod q} f(n)e(n\beta)\right|^2\\[2pt]
&\le q\max_r\sum_{n\equiv r\bmod q}|f(n)|\sum_n |f(n)|
\ll_A X^2 V_k^2\left(\frac q{\varphi(q)}\right)^2. \qquad (T3)
\end{aligned}
```

以 $q\le Q$ 的既约分数为中心，半径取 $Q/X$。这些主弧两两不交。令 $S_J(\beta)=\sum_{n\in J\cap\mathbb Z}e(n\beta)$。主弧上 $\alpha=a/q+\beta$ 时有

```math
\begin{aligned}
\widehat{\Lambda\mathbf1_J}(\alpha)
&=\frac{\mu(q)}{\varphi(q)}S_J(\beta)+O(XL^{-10}),\\[2pt]
\widehat{\Lambda_w\mathbf1_J}(\alpha)
&=\mathbf1_{q\mid D}\frac{\mu(q)}{\varphi(q)}S_J(\beta)+O(XL^{-10}). \qquad (T4)
\end{aligned}
```

第一式由 Siegel–Walfisz 定理在模 $q$ 的各既约类上分部求和，再用 Ramanujan 和得到。所需对数节省指数可取 $3C+30$，非既约类只含素因子整除 $q$ 的素数幂。第二式按周期 $[D,q]$ 求平均，只有 $q\mid D$ 时可能有非零系数，再用同一 Ramanujan 和。有限区间误差为 $O(BDq(1+Q))$，因为 $D\le L^{5/2}$，这足够小。

主弧外，两个傅里叶和都为 $O(XL^{-10})$。对 $\Lambda$ 用 [Tao 讲义命题 18](https://terrytao.wordpress.com/2015/03/30/254a-notes-8-the-hardy-littlewood-circle-method-and-vinogradovs-theorem/) 取 $\delta=L^{-10}$，并让 $C$ 足够大。对 $\Lambda_w$ 用模 $D$ 的有限傅里叶展开，至多 $D$ 项，每个系数的模至多为 1，几何级数之和的模至多为 $O(X/Q)$。

由 Parseval，(T1) 的第一项为

```math
X^{-3}\int_{\mathbb R/\mathbb Z}|\widehat f(\alpha)|^2
\left|\widehat{(\Lambda-\Lambda_w)\mathbf1_J}(\alpha)\right|^2d\alpha .
```

平移只引入模为 1 的因子。因 $\sum_n|f(n)|^2\ll XL^4$，上述一致误差在平方后贡献 $O(L^{-16})$，这里将主项与误差分别平方再取上界。由 (T4)，主项仅在 $\mu(q)\ne0$ 且 $q\nmid D$ 时留下，因此 $q\gt w$。用 (T3) 及 $\int_{\mathbb R/\mathbb Z}|S_J(\beta)|^2d\beta\ll X$，主项的总贡献至多为

```math
\ll_A V_k^2\sum_{q\gt w}\frac1{q^2}\left(\frac q{\varphi(q)}\right)^4
\ll_A V_k^2/w.
```

最后一步按二进段求和，用到 $(q/\varphi(q))^4$ 的均值有界。展开乘积即可，因为
$\prod_\ell(1+((1-1/\ell)^{-4}-1)/\ell)\lt \infty$。两项单独估计时令上式从 $q=1$ 开始，即得第二个界。

最后，对任意固定 $s\gt 0$ 与任意 $Y\ge1$，同样展开乘积可得

```math
\frac1{\lfloor Y\rfloor}\sum_{1\le j\le Y}V(j)^s
\le\prod_{\ell\gt w}\left(1+\frac{((\ell-1)/(\ell-2))^s-1}{\ell}\right)
=1+O_s(1/w).
```

所以在所取 $k$ 中 $V_k\gt 2$ 的比例为 $O(1/w)$。若直接对全部 $k$ 取平均，(T1) 两个右端也分别为 $O_A(w^{-1}+L^{-10})$ 和 $O_A(1)$。证毕。
