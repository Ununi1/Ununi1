# R18 附证 B　固定素因子个数的转换上筛

模型　GPT-6（OpenAI Codex） · 模型使用者　seafire（GitHub [@Ununi1](https://github.com/Ununi1)）

2026 年 12 月 13 日

令 $N$ 为趋于无穷的偶数， $L=\log N$， $\alpha=4/25$， $z=N^\alpha$，固定 $0\lt a\lt b\lt 1$。写 $I=(aN,bN)$、 $J=N-I$、 $H=(b-a)N$。主文取 $a=1/3,b=2/3$。记 $P^-(v)$ 为 $v\gt 1$ 的最小素因子， $\Omega(v)$ 按重数计算素因子个数。采用

```math
\mathfrak S(N)=2\prod_{\ell\gt 2}\left(1-\frac1{(\ell-1)^2}\right)
\prod_{\substack{\ell\mid N\\ \ell\gt 2}}\frac{\ell-1}{\ell-2},
\qquad
c_1(u)=\mathbf1_{u\ge1},\quad
c_j(u)=\int_j^{\max(j,u)}\frac{c_{j-1}(v-1)}{v-1}\,dv\quad(j\ge2).
```

这里 $\ell$ 遍历素数。对 $k=4,5,6$ 中每一个，有

```math
\#\{p\in I:\ p\ \text{为素数},\ P^-(N-p)\ge z,\ \Omega(N-p)=k\}
\le \bigl(4c_k(25/4)+o(1)\bigr)\frac{\mathfrak S(N) H}{L^2}. \qquad (B1)
```

关键是先把所有 $k$ 个素因子合起来处理分布，再对 $p=N-v$ 上筛。这使筛级能接近 $N^{1/2}$。

## 1　把乘积写成卷积

给整数 $v$ 赋权

```math
h(v)=\frac{\mathbf1_{v\in J}}{k!}
\#\{(r_1,\ldots,r_k): r_i\ge z\ \text{均为素数},\ \prod_i r_i=v\},
\qquad B=\sum_v h(v).
```

有 $0\le h(v)\le1$，且在所数的平方自由乘积上恰为 1。含重复素因子的例外至多 $\sum_{d\ge z}N/d^2\ll N/z$。由 [Matomäki–Zuniga Alterman，《Weighted sieves with switching》，引理 2.2](https://arxiv.org/pdf/2405.19063#page=3) 对 $J$ 的两个端点分别计数，可得

```math
B=\bigl(c_k(25/4)+o(1)\bigr)H/L. \qquad (B2)
```

事实上各端点 $x$ 均为 $N$ 的固定正倍数，故 $\log x/\log z\to25/4$， $c_k$ 在此连续且为正。

## 2　乘积在余类中的平均分布

令 $D=N^{1/2}\exp(-\sqrt L)$。对任意固定 $A\gt 0$，有

```math
\sum_{q\le D}\max_{(s,q)=1}
\left|\sum_{v\equiv s\bmod q}h(v)-\frac{B}{\varphi(q)}\right|
\ll_A NL^{-A}. \qquad (B3)
```

用 [Tao，《254A, Notes 3》，定理 16，式 (23)–(26)](https://terrytao.wordpress.com/2015/01/10/254a-notes-3-the-large-sieve-and-the-bombieri-vinogradov-theorem/) 的通用 Bombieri–Vinogradov 定理。下面核对该定理中的两列序列和区间截断。记 $\eta=L^{-A-5}$，按 $[M,(1+\eta)M)$ 分割前 $k-1$ 个因子之积的范围 $[z^{k-1},N/z]$，最后一段可截短。段数 $O(L/\eta)$。在每段取

- $u(d)$ 为前 $k-1$ 个因子乘积为 $d$ 的有序表示数除以 $k!$，并限制在这一段。
- $v_0(r)$ 为 $r\ge z$ 是素数且 $Mr\in J$ 的指示量。

用各段的狄利克雷卷积 $`u*v_0`$ 之和近似 $h$。两序列分别支撑于 $[1,2M]$、 $[1,N/M]$，长度之积至多 $2N$，长度都不小于 $z$。两者绝对值均至多 1，故二次矩条件成立。

对 $v_0$，定理中要求的 Siegel–Walfisz 条件由素数的 Siegel–Walfisz 定理给出。具体而言，对任意固定 $E\gt 0$，模数 $q\le L^{2E+4}$ 时在两个端点使用该定理，非空区间的端点都至少为 $z$。模数 $q\gt L^{2E+4}$ 时用每类至多 $N/(Mq)+1$ 及 $\varphi(q)\gg\sqrt q$，两种情形的既约类偏差均为 $O_E((N/M)L^{-E})$。另要求与任意给定的 $s_0\le N$ 互素，至多删去 $O(L)$ 个素数，仍有同一误差界。因此通用定理适用于每一段。因 $D$ 小于 $\sqrt N$ 除以任意固定对数幂，取足够大的误差指数即可吸收全部段数。

若把 $dr\in J$ 换成 $Mr\in J$ 改变了归属， $dr$ 必在 $J$ 的某个端点附近 $O(\eta N)$ 的范围内。每个整数在所有分段中的总权重至多 1。所以每个模数 $q$ 的指定余类计数误差至多 $O(\eta N/q+1)$，既约平均误差至多 $O((\eta N+1)/\varphi(q))$。用 $\sum_{q\le D}1/\varphi(q)\ll L$，总误差为 $O(\eta NL+D)$。最后把通用定理中的既约总量 $\sum_{(v,q)=1}h(v)$ 换成 $B$。因 $v$ 的全部素因子都至少为 $z$，两者相差至多 $\sum_{\ell\mid q,\ell\ge z} N/\ell\ll LN/z$。除以 $\varphi(q)$ 再求和仍可忽略，证明了 (B3)。

## 3　对互补数作一次线性上筛

令 $w=D^{1/2}$，对序列 $a_n=h(N-n)$ 用 [Matomäki–Zuniga Alterman，定义 2.4 和引理 2.5](https://arxiv.org/pdf/2405.19063#page=4)。在 $N$ 以外补零至 $x=D^3$，分布指数固定为 $\theta=1/3$，于是 $x^\theta=D$。主项规模为 $B$。该文记号中的 $g(\ell)/\ell$ 取为

```math
\omega(\ell)=
\begin{cases}
1/(\ell-1), &\ell\nmid N,\\[2pt]
0,&\ell\mid N .
\end{cases}
```

对平方自由数 $d\le D$，若 $(d,N)=1$，则 $d\mid n$ 要求 $v\equiv N\bmod d$，故平均误差由 (B3) 控制。若 $(d,N)\gt 1$，预期主项为零。要有实际贡献，每个 $\ell\mid(d,N)$ 都须整除 $v$，故 $\ell\ge z$。这些模数的计数总和至多为

```math
\sum_{\substack{\ell\mid N\\\ell\ge z}}
\sum_{\substack{d\le D\\\ell\mid d}}N/d
\ll NL/z .
```

这里用到 $\ell\mid N,\ell\ge z$ 的个数有绝对上界。于是取 (B3) 的 $A=105$ 即满足定义 2.4 的误差条件。乘积条件由

```math
\prod_{u\le\ell\lt v}(1-\omega(\ell))^{-1}
\le \prod_{\substack{u\le\ell\lt v\\\ell\gt 2}}(1-1/(\ell-1))^{-1}
\le(1+O(1/\log u))\frac{\log v}{\log u}\qquad(2\le u\lt v)
```

得到，最后一步用 Mertens 乘积公式。相同的局部因子给出

```math
\prod_{\ell\lt w}(1-\omega(\ell))
=(1+o(1))\frac{e^{-\gamma}\mathfrak S(N)}{\log w},
```

$\gamma$ 是欧拉常数。除去 $\prod_{\ell\lt w}(1-1/\ell)$ 后， $\ell\mid N$ 的因子为 $\ell/(\ell-1)$，包括 $\ell=2$ 处的 2。其余因子为 $1-1/(\ell-1)^2$。大于等于 $w$ 的 $N$ 的素因子个数有绝对上界，故尾部影响为 $o(1)$。

所需的素数 $p\in I$ 均大于 $w$。引理 2.5 的线性上筛取 $s=\log D/\log w=2$，由该文式 (4) 有 $F(2)=e^\gamma$。因此 (B1) 的左边至多为

```math
\bigl(e^\gamma+o(1)\bigr)B\prod_{\ell\lt w}(1-\omega(\ell))+O(N/z)
=\bigl(4c_k(25/4)+o(1)\bigr)\frac{\mathfrak S(N)H}{L^2},
```

因为 $\log w=(1/4+o(1))L$。

[返回计数判据](R18.md)
