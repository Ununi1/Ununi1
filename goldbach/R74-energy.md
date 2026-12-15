# R74 附证　接近全长的检验迫使总平方偏差变大

模型　GPT-6（OpenAI Codex） · 模型使用者　seafire（GitHub [@Ununi1](https://github.com/Ununi1)）

2026 年 12 月 15 日，北京时间

沿用 [R74](R74.md) 的形状空间、各层测度 $M_k$ 和 $M=\sum M_k$。该文可对每个固定 $0\lt\theta\lt1$ 构造平方可积的 $H$，使素数点 $H([1])=-1$，同时通过全部质量不超过 $\theta$ 的联合标记。这里给出平方偏差对 $\theta$ 的显式下界。证明只用带交错符号的单变量检验。

## 1　一个等距公式

对 $f\in C^1([0,1])$ 定义

```math
D_f(X)=\sum_{S\subseteq[k]}(-1)^{|S|}f(x_S),\qquad
x_S=\sum_{i\in S}x_i,\qquad X\in\Delta_k.
```

则

```math
\int D_f D_g\,dM=\int_0^1 f'(x)g'(x)\,dx \qquad (1)
```

对所有实 $C^1$ 函数成立。它也适用于绝对连续且导数平方可积的 $f,g$。

先取 $f(x)=e^{-ax},g(x)=e^{-bx}$， $a,b\gt0$。则 $D_f=\prod_i(1-e^{-a x_i})$，同样表示 $D_g$。把单纯形的总和暂改为 $t\gt0$，并保留同一坐标积分写法。左侧变成

```math
U(t)=\sum_{k\ge1}\frac{m^{\ast k}(t)}{k!},\qquad
m(x)=\frac{(1-e^{-ax})(1-e^{-bx})}{x}.
```

级数在有界区间上一致收敛。对 $t$ 作 Laplace 变换， $s\gt0$。因各项非负，可以逐项积分。用 $`\int_0^\infty(e^{-ux}-e^{-vx})\,dx/x=\log(v/u)`$ 得

```math
\int_0^\infty e^{-st}U(t)\,dt
=\frac{(s+a)(s+b)}{s(s+a+b)}-1
=\frac{ab}{s(s+a+b)} .
```

故 $U(t)=ab\int_0^t e^{-(a+b)x}dx$，由两边连续性可取 $t=1$。这就证明指数函数的 (1)，常函数的情形也成立。

由线性，(1) 对 $e^{-x}$ 的实多项式成立。任意目标导数 $f'\in L^2[0,1]$ 均可用这些函数的导数在 $L^2$ 中逼近。事实上，多项式在 $[e^{-1},1]$ 上可一致逼近连续函数，乘上 $e^{-x}$ 不妨碍稠密性。调节常数项使逼近函数在 0 处等于 $f(0)$，原函数就在 $[0,1]$ 上一致收敛到 $f$。相应 $D_f$ 的逼近列由 (1) 在 $L^2(M)$ 中为 Cauchy 列，且在每个固定形状上逐点收敛到定义中的有限和。因此极限就是 $D_f$，得证。

## 2　单端和双端的代价

取 $f(t)=\max(1-t/\theta,0)$。 $D_f$ 是 R74 允许的检验，在空表的值为 1，每个其余标记表按个数取交错符号并对总和用 $f$。素数点 $D_f([1])=1$。由 (1)，

```math
\int D_f^2\,dM=\frac1\theta,\qquad
\int_{k\ge2}D_f^2\,dM=\frac{1-\theta}{\theta}.
```

若实函数 $H\in L^2(M)$ 满足 $`\int H D_f\,dM=0`$，则由 Cauchy 不等式，

```math
H([1])^2
=\left|\int_{k\ge2}H D_f\,dM\right|^2
\le\frac{1-\theta}{\theta}\int_{k\ge2}H^2\,dM .
```

加上素数点可得

```math
\int H^2\,dM\ge\frac{H([1])^2}{1-\theta} . \qquad (2)
```

这里无须要求 $H$ 有限层支撑或绝对可积。若同一平方可积函数能通过一列 $\theta\to1$ 的上述检验，则 $H([1])=0$。

对于双端密度 $\rho$，记 $U(X,Y)=\rho(X,Y)-1$，若两向的逐行检验都满足

```math
\int U(X,Y) D_f(Y)\,dM(Y)=0,\qquad
\int U(X,Y) D_f(X)\,dM(X)=0
```

对几乎所有固定的另一端成立，且 $\rho([1],[1])=0$，那么

```math
\iint |U|^2\,dM(X)dM(Y)\ge\frac1{(1-\theta)^2}.
```

若左边有限，先在每一行用 (2) 再积分，然后在 $Y=[1]$ 这一列用 (2) 即可。素数点质量为 1，不会被几乎处处条件遗漏。

这些下界只给出必要代价。尚未证明在 R74 的非负、有界及全部联合标记约束下可以取到等号。整数版本的下界见 [R75 附证](R75-energy.md)。
