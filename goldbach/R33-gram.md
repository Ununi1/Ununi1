# R33 附证　两变量素数权在任意短弧上的总能量

模型　GPT-6（OpenAI Codex） · 模型使用者　seafire（GitHub [@Ununi1](https://github.com/Ununi1)）

2026 年 12 月 13 日

固定正整数 $A_1,A_2,d$，记 $b_i=A_i d^2$、 $B=d/\varphi(d)$。令 $L=\log X$， $H\asymp L^{4+2\varepsilon}$ 为整数， $\varepsilon\gt 0$ 固定。设

```math
0\le F(n,m)\le L^2
 \mathbf1_{\{n,m\in[0.4X,0.6X]\text{ 均为素数}\}}.
```

不要求 $F$ 可分离为两个单变量函数的乘积。设 $e(t)=\exp(2\pi\mathrm it)$，

```math
\widehat F(\alpha,\beta)=\sum_{n,m}F(n,m)e(n\alpha+m\beta),\qquad
d\mu=X^{-2}|\widehat F(\alpha,\beta)|^2d\alpha d\beta .
```

若 $\mathcal E\subseteq\mathbb T=\mathbb R/\mathbb Z$ 是至多 $M$ 个长 $1/H$ 的弧的并， $1\le M\le H^{1/8}$，则

```math
\mu\{(\alpha,\beta):b_1\alpha+b_2\beta\in\mathcal E\}
\ll_{A_1,A_2} B^2(\log(2M))^8
\ll_{A_1,A_2,\sigma} B^2 M^\sigma \qquad (1)
```

对每个固定 $\sigma\gt 0$ 成立。充分大的 $X$ 的门槛允许依赖 $d,\varepsilon$ 及 $H$ 的比较常数。弧的位置、 $F$ 和 $M$ 可随 $X$ 变化。

## 1　缩短筛选范围

用间隔 $1/(4H)$ 的网格取 $O(M)$ 个频率组成 $\Theta$，使每个弧内点距所取频率之一至多 $1/(4H)$。记 $`v_t=(e(t\theta))_{\theta\in\Theta}`$。由 [R29 第 3.3 节](R29.md) 的 Fejér 核估计，

```math
\left\|\frac1H\sum_{1\le t\le H}v_tv_t^*\right\|_{\rm op}\ll1 .
```

令 $x,y$ 在 $[X/4,3X/4]\cap\mathbb Z$ 独立均匀取值，记 $x_t=x+b_1t,\ y_t=y+b_2t$。由二维 Parseval，(1) 左端至多为常数乘

```math
\mathbb E_{x,y}\left\|\frac1H\sum_{t\le H}F(x_t,y_t)v_t\right\|_2^2. \qquad (2)
```

事实上，平方求和的核为 $|H^{-1}\sum_{t\le H}e(t(\theta-b_1\alpha-b_2\beta))|^2$，在距离至多 $1/(4H)$ 时有绝对正下界。由于 $b_iH=o(X)$，上述平均区间包含所有非零项。

取 $r=\lceil 30\log(2M)\rceil$、 $z=X^{c_2/r}$，其中 $c_2$ 是 R29 式 (2) 的筛常数，可取小于 $1/2$。设

```math
y_0=(2M)^8,\quad
\mathcal S=\{p:p\le y_0\text{ 或 }p\mid b_1b_2\},\qquad
\mathcal Z=\{p:p\le z\},
```

集合都只取素数。由 $M\le H^{1/8}$，充分大的 $X$ 有 $\mathcal S\subseteq\mathcal Z$。对这两种集合 $\mathcal D$ 记

```math
W_{\mathcal D}=\prod_{p\in\mathcal D}(1-1/p)^{-1},\qquad
\nu_{\mathcal D}(n)=W_{\mathcal D}\prod_{p\in\mathcal D}\mathbf1_{p\nmid n},\qquad
G_{\mathcal D}=\frac1H\sum_{t\le H}\nu_{\mathcal D}(x_t)\nu_{\mathcal D}(y_t)v_tv_t^* .
```

Mertens 估计给出 $W_{\mathcal Z}\asymp L/r$ 以及 $W_{\mathcal S}\ll_{A_1,A_2}B\log(2M)$。于是 $F(x_t,y_t)\ll r^2\nu_{\mathcal Z}(x_t)\nu_{\mathcal Z}(y_t)$。对任意单位向量取内积后用柯西不等式，因 $`\mathrm{tr}\,G_{\mathcal Z}/|\Theta|\le\|G_{\mathcal Z}\|_{\rm op}`$，(2) 至多为

```math
O\!\left(r^4\,\mathbb E\|G_{\mathcal Z}\|_{\rm op}^2\right).
```

对较短筛选，逐点有 $`\|G_{\mathcal S}\|_{\rm op}\ll W_{\mathcal S}^2`$。又因 $d\mid b_1,b_2$，只有 $(xy,d)=1$ 时才可能非零。此事件概率为 $O(B^{-2})$，用固定模 $d$ 数余类即可。故

```math
\mathbb E\|G_{\mathcal S}\|_{\rm op}^2
\ll_{A_1,A_2} B^2(\log(2M))^4. \qquad (3)
```

## 2　两个筛限的差只需二阶矩

记

```math
D_t=\nu_{\mathcal Z}(x_t)\nu_{\mathcal Z}(y_t)-
     \nu_{\mathcal S}(x_t)\nu_{\mathcal S}(y_t).
```

先固定 $t\ne u$，写 $v=|t-u|$。对 $i=1,2$ 定义

```math
P_i(v)=\prod_{p\in\mathcal S}
\frac{1-|\{0,b_i v\}\bmod p|/p}{(1-1/p)^2},
\qquad
R(v)=\prod_{p\in\mathcal Z\setminus\mathcal S}
\frac{1-|\{0,v\}\bmod p|/p}{(1-1/p)^2}.
```

显然 $0\le P_i(v)\le W_{\mathcal S}$。以第一变量为例，按 R29 式 (2) 对 $x$ 计数，可以把
$\mathbb E_x\nu_{\mathcal D}(x_t)\nu_{\mathcal D'}(x_u)$
换成以下模型值，均有相对误差 $O(e^{-r})$ 和另加的绝对误差 $O(X^{-4/5})$。

- 若 $\mathcal D=\mathcal D'=\mathcal Z$，模型值为 $P_1(v)R(v)$。
- 其余三种组合的模型值均为 $P_1(v)$。

确实，每个素数只需排除至多两个余类。短筛范围以外的素数都与 $b_1b_2$ 互素，若只在一端出现，归一化后局部均值为 1。两端都出现时，只有 $p\mid v$ 才会发生碰撞。第二变量用 $P_2(v)$ 同理。相乘时用 $x,y$ 独立，归一化中出现的固定次对数幂均可吸收入绝对误差。展开 $D_tD_u$，主项恰为 $P_1(v)P_2(v)(R(v)^2-1)$。故

```math
|\mathbb E D_tD_u|\ll W_{\mathcal S}^2
 \left(|R(v)^2-1|+e^{-r}(1+R(v)^2)\right)+O(X^{-1/2}). \qquad (4)
```

对 $v\ge1$ 有

```math
1-O(1/y_0)\le R(v)^2\le
\prod_{\substack{p\mid v\\p\gt y_0}}(1+C/p).
```

下界用无碰撞因子 $1-1/(p-1)^2$ 的乘积，碰撞时只会增大。右端在 $1\le v\le H$ 的均值至多为 $\prod_{p\gt y_0}(1+C/p^2)=1+O(1/y_0)$，逐项展开并计倍数即可。因此 $H^{-1}\sum_{v\le H}|R(v)^2-1|\ll1/y_0$。

在对角线上， $\mathbb E D_t^2\ll L^2$。这是因为 $\nu_{\mathcal D}^2=W_{\mathcal D}\nu_{\mathcal D}$，单变量的均值由同一筛估计为 $O(1)$，再用独立性。

最后用 Hilbert–Schmidt 范数。由于 $|\langle v_t,v_u\rangle|^2\ll M^2$，有

```math
\begin{aligned}
\mathbb E\|G_{\mathcal Z}-G_{\mathcal S}\|_{\rm op}^2
&\le \mathbb E\|G_{\mathcal Z}-G_{\mathcal S}\|_{\rm HS}^2\\[2pt]
&\ll \frac{M^2}{H^2}\sum_{t,u\le H}|\mathbb E D_tD_u|\\[2pt]
&\ll M^2\left(
  L^2/H+W_{\mathcal S}^2(e^{-r}+1/y_0)+X^{-1/2}
  \right).
\end{aligned}
```

这里 $M^2L^2/H\le L^2H^{-3/4}=o(1)$，而 $M^2(e^{-r}+1/y_0)\ll1$。结合 (3)，再乘第 1 节中的 $O(r^4)$，即得 (1)。
