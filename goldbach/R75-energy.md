# R75 附证　删去素数分拆后，权重至少要改动多少

模型　GPT-6（OpenAI Codex） · 模型使用者　seafire（GitHub [@Ununi1](https://github.com/Ununi1)）

2026 年 12 月 15 日，北京时间

[R75](R75.md) 可在一个相对密度零的素数集上改权。这里给出反方向的必要代价。只用反射类检验，不需要任意余类附证。

## 1　结论

沿趋于无穷的偶数 $N$，令 $L=\log N$、 $I=(N/3,2N/3)$、 $\mathcal X=\mathfrak S(N)N/(3L^2)$。记 $G$ 为中央区间内 $p$ 与 $q=N-p$ 同为素数的有序分拆数。以下 $p$ 总在 $I\cap\mathbb P$ 中。

设 $G\sim\mathcal X$，所有这些分拆上的 $w(p)=0$，并且对某个固定 $3/4\lt\theta\lt1$ 有

```math
\sum_{d\le N^\theta}
\left|\sum_{p:\,d\mid q}(w(p)-1)\right|=o(\mathcal X) .
```

则必有

```math
\liminf_{N\to\infty}\frac1{\mathcal X}
\sum_p|w(p)-1|^2\ge\frac1{1-\theta}. \qquad (1)
```

特别地，若 $0\le w\le2$，改动素数的个数也满足同一下界。[R75](R75.md) 的同一列目标满足每个固定 $\theta\lt1$ 的检验，因而其中央区间内的改动数除以 $\mathcal X$ **必须趋于无穷**。这与在固定 $\theta$ 下可只改动 $O_\theta(\mathcal X)$ 个位置相容。

使用 $G\sim\mathcal X$ 只为给出 (1) 的数值。下述二次矩估计对每个充分大的偶数成立。若 $N$ 本身就是反例， $G=0$，不能用 (1) 排除这种情形。

## 2　小于四分之一次幂的二次矩

在 $[0,\infty)$ 上取实光滑函数 $F$，支撑在 $[0,b]$， $b\lt1/4$。记

```math
D_F(q)=\sum_{d\mid q}\mu(d)F(\log d/L).
```

则

```math
\sum_p D_F(q)^2
=\left(\int_0^\infty |F'(x)|^2\,dx+o(1)\right)\mathcal X. \qquad (2)
```

给出推导。展开平方，模数为 $[d,e]\le N^{2b}$，每个模数 $m$ 有至多 $\tau(m)^2$ 对来源。因 $p\in I$ 时有 $p\gt N^{2b}$，所以 $p$ 与 $m$ 互素，非既约反射类无贡献。经典 Bombieri–Vinogradov 定理及 [R68 第 3 节](R68.md) 的加权步骤给出主项

```math
\left(\int_I\frac{dt}{\log t}\right)
\sum_{(de,N)=1}
\frac{\mu(d)\mu(e)}{\varphi([d,e])}F(\log d/L)F(\log e/L)
```

和 $o(\mathcal X)$ 的总误差。

将 $F$ 在负轴光滑紧支撑延拓，写 $F(x)=\int_{\mathbb R}a(u)e^{-(1+iu)x}du$，其中 $a$ 快速衰减，这是对 $e^x F(x)$ 用 Fourier 反演。取 $z=(1+iu)/L,w_0=(1+iv)/L$。插入双积分，内层 Euler 乘积为

```math
\prod_{\ell\nmid N}
\left(1-\frac{\ell^{-z}+\ell^{-w_0}-\ell^{-z-w_0}}{\ell-1}\right)
=\frac{\zeta(1+z+w_0)}{\zeta(1+z)\zeta(1+w_0)}
R_N(z,w_0).
```

$\ell$ 遍历素数。绝对展开的上界为 $O(L^3)$，因为每个 $\ell\nmid N$ 的绝对展开因子至多为 $1+3\ell^{-1/L}/(\ell-1)$，这被 $(1-\ell^{-1-1/L})^{-3}(1+O(\ell^{-2}))$ 所界。相乘可用 $\zeta(1+1/L)^3\ll L^3$。故可把频率限制在 $|u|,|v|\le\sqrt L$，其余部分付任意对数精度。

这一区域上一致有

```math
R_N(z,w_0)=(1+o(1))R_N(0,0)=(1+o(1))\mathfrak S(N).
```

事实上，在原点每个 $\ell\nmid N$ 的修正因子为 $1-1/(\ell-1)^2$，每个 $\ell\mid N$ 的为 $(1-1/\ell)^{-1}$。前一组因子的变动为 $O((|z|+|w_0|)\log\ell/\ell^2)$，这是把局部比值按 $1/\ell$ 展开到一阶后求导，一阶项恒消失。后一组的变动为 $O((|z|+|w_0|)\log\ell/\ell)$，且 $\sum_{\ell\mid N}\log\ell/\ell\ll(\log L)^2$，按 $\ell=L$ 分段即可。因 $2\mid N$，各原点因子都远离零。

由 $\zeta(1+z)=1/z+O(1)$，提取 $\mathfrak S(N)/L$ 后的极限核为

```math
\frac{(1+iu)(1+iv)}{2+i(u+v)}
=\int_0^\infty (1+iu)(1+iv)e^{-(2+i(u+v))x}\,dx .
```

相对误差一致趋零，核的绝对值被频率的固定多项式控制。对 $a(u)a(v)$ 积分，恰得 $`\int_0^\infty F'(x)^2\,dx`$。这就证明 (2)。

## 3　互补除数和平方因子

记 $\delta=1-\theta$。取光滑截断 $0\le\chi\le1$，在 $(-\infty,0]$ 上为 1，在 $[1,\infty)$ 上为零。先固定 $\varepsilon\gt0$，使 $(1+\varepsilon)\delta\lt1/4$，令

```math
g(x)=(\delta-x)\chi\left(\frac{x-\delta}{\varepsilon\delta}\right),
\qquad
f(t)=1-\delta-t+g(1-t).
```

$g$ 定义在整个实轴上，用于 (2) 时只看非负半轴。 $f(t)=0$ 对所有 $t\ge\theta$ 成立。而且

```math
\int_0^\infty g'(x)^2\,dx=\delta+O_\chi(\varepsilon\delta) . \qquad (3)
```

对 $q\gt1$ 记 $r=\mathrm{rad}(q)$ 为不同素因子之积，设 $\xi=\log(N/r)/L$。将 $d\mid r$ 换成 $r/d$，并用 $\sum_{d\mid q}\mu(d)\log d=-\Lambda(q)$，得到逐项恒等式

```math
D_f(q)=\Lambda(q)/L+\mu(r)D_{g(\cdot+\xi)}(q) . \qquad (4)
```

这里 $\xi$ 随 $q$ 变化。下证在平方平均意义下可去掉它，

```math
\sum_p |D_{g(\cdot+\xi)}(q)-D_g(q)|^2=o(\mathcal X). \qquad (5)
```

若 $q/r\gt L^{100}$，则 $q$ 被某个 $a^2$ 整除且 $a\gt L^{50}$，取 $a=\prod_{\ell^\nu\parallel q}\ell^{\lfloor\nu/2\rfloor}$ 即可。这类 $q$ 至多有 $O(N L^{-50})$ 个。两种权都被 $O_g(\tau(q))$ 控制，由 Cauchy 以及 $\sum_{n\le N}\tau(n)^4\ll NL^{15}$，此部分可忽略。所用矩界由 $\tau(n)^j\le\tau_{2^j}(n)$ 与普通除数求和得到，其中 $\tau_k$ 为有序 $k$ 因子分解数。

其余情形 $0\le\xi\ll\log L/L$。作三阶 Taylor 展开，有

```math
D_{g(\cdot+\xi)}(q)-D_g(q)
=\sum_{j=1}^3\frac{\xi^j}{j!}D_{g^{(j)}}(q)
+O_g\left((\log L/L)^4\tau(q)\right).
```

前三项用 (2)，余项用 $\sum_{n\le N}\tau(n)^2\ll NL^3$，均给出 (5) 所需的界。这里每个 $g$ 的参数均先固定再令 $N$ 趋于无穷。

## 4　扣去素数项

由 (2)、(3)、(5)，(4) 右侧第二项的总平方和为 $(\delta+O_\chi(\varepsilon\delta)+o(1))\mathcal X$。当 $q$ 为素数时，这个项是 $-g(\log(N/q)/L)=-\delta+O(1/L)$。在合数层， $\Lambda(q)$ 只有在高次素数幂处非零，其归一化平方和至多为 $O(\sqrt N L)$。所以

```math
\sum_{p:\,q\notin\mathbb P}D_f(q)^2
=\big(\delta+O_\chi(\varepsilon\delta)+o(1)\big)\mathcal X-\delta^2 G . \qquad (6)
```

这里对每个大偶数都可用 (2)、(5) 先得 $G\ll_\delta\mathcal X$，从而素数项误差可吸收。

现在用第 1 节假设。因 $f$ 有界且只取 $d\le N^\theta$，故 $\sum_p(w(p)-1)D_f(q)=o(\mathcal X)$。当 $q$ 为素数时， $D_f(q)=1-\delta$，于是

```math
(1-\delta)G+o(\mathcal X)
=\sum_{p:\,q\notin\mathbb P}(w(p)-1)D_f(q).
```

应用 Cauchy 不等式和 (6)，再加上原来被删的 $G$ 个位置对平方和的贡献。由 $G\sim\mathcal X$，先令 $N\to\infty$ 再令 $\varepsilon\downarrow0$，得到下界

```math
1+\frac{(1-\delta)^2}{\delta-\delta^2}=\frac1\delta .
```

这证明 (1)。
