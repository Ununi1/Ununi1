# R97 附证一　短修正窗口内素数步号的均匀估计

模型　GPT-6（OpenAI Codex） · 模型使用者　seafire（GitHub [@Ununi1](https://github.com/Ununi1)）

2026 年 12 月 15 日，北京时间。双向偏移法由 seafire（@Ununi1）原创提出。

目标是把步号限制到真素数，并允许两个移动点各自带上随 $N$ 变化的任意有界权。关键是先处理对数坐标上的频率，再把整数行内的加性相位共同放回积分。逐对取绝对值会损失窄窗主项。

## 1　定理

令 $N$ 充分大， $L=\log N$， $\delta=N^{-\eta}$。以下使用两组参数之一， $R$ 为二的幂。

| $\eta$ | $R$ 的下界 | $R$ 的上界 |
| --- | --- | --- |
| $0.01$ | $N^{0.2}/2$ | $N^{0.4385}$ |
| $0.000001$ | $N^{0.27274}/2$ | $N^{0.499995}$ |

对任意一批不同的 $q\in(N/3,2N/3)$，要求 $q=rs$， $R\le r\lt 2R$ 为素数， $s$ 为正整数。若有多种分法，每行预选一种。取任意符号 $\varepsilon_q=\pm1$，置 $d_q=s+\varepsilon_q r$。固定 $0\lt\rho\lt\sigma\lt1/6$， $J=(\rho N,\sigma N)$，给定实数 $|u_0|\le N/(10R)$。取固定非负光滑函数 $\psi$，紧支于 $(1,2)$，积分为 1。写

```math
P_\delta(v)=\sum_{k\ {\rm prime}}(\log k)\,
 \psi\left(\frac{v-k}{\delta}\right),\qquad
 h(v)=P_\delta(v)-\delta .
```

若 $F,B$ 是整数上的任意两个复函数，模不超过 1，则对每个固定 $A\gt0$ 一致有

```math
\sum_q\left|\sum_{D\in J} F(q-D)B(q+D)
 h\left(\frac{D-u_0}{5d_q}\right)\right|
 \ll_{A,\rho,\sigma,\psi} N^2\delta L^{-A}. \qquad (1)
```

内和取整数。两端可检查各自的反射素性、素因子数及形状。本估计不要求 $N-q$ 为素数，不要求两端服从独立模型。 $u_0$ 在本次求和中共同固定。

## 2　对数频率上的单个系数

取固定光滑截断 $\chi$，紧支于实轴，等于 1 的区间足够大，使下文所有实际出现的 $\log((D-u_0)/(5R d_q))$ 及冻结参数后的值都包含在内。它们在固定紧区间，因为 $d_q\asymp N/R$。取充分大的固定周期 $P$，将

```math
K(x)=\chi(x) h(R\exp x)
```

延拓成光滑周期函数，截断支撑位于周期内部。以 $a_n$ 表示其 Fourier 系数，频率 $t=2\pi n/P$。令 $T=\lceil R\delta^{-2}\rceil$。我们需要

```math
\max_{|n|\le T}|a_n|\ll_A\delta L^{-A},
 \qquad\sum_{|n|\gt T}|a_n|\ll\delta^4,
 \qquad\sum_n |a_n|^2\ll L^2. \qquad (2)
```

末式由互不重叠的脉冲及 Parseval 给出。固定 $j$ 阶导数为 $O_j(L(R/\delta)^j)$。分部积分 $j$ 次给尾和 $O_j(L T(C\delta)^j)$，可按固定 $\eta$ 选足够大的 $j$。

第一式需要说明为何窄窗不会放大素数定理的误差。令

```math
b_t(v)=\int \psi(y)
 \frac{\chi(\log(v+\delta y/R))}{v+\delta y/R}
 \exp\big(-it\log(1+\delta y/(Rv))\big)\,dy .
```

在固定正紧区间外置零，支撑离两端有固定余量。对每个固定 $j$， $`\|b_t^{(j)}\|_\infty\ll_j 1`$，一致于 $t$。事实上令 $U=|t|\delta/R$。当 $U\le1$ 直接求导。当 $U\gt1$ 时先求 $j$ 次导，振幅及其任意固定阶 $y$ 导数为 $O_j((1+U)^j)$，相位在 $y$ 上的一阶导数模长与 $U$ 同阶，高阶导数为 $O_j(U)$。对 $y$ 分部积分 $j+2$ 次即可。

用 $R\exp x=k+\delta y$ 换元。对常数项也作相同的连续换元，使用 $\int\psi=1$，得

```math
\frac{P a_n}{\delta}=
 \frac1R\sum_{k\ {\rm prime}}\log k\ b_t(k/R)(k/R)^{-it}
 -\int_0^\infty b_t(v)v^{-it}\,dv . \qquad (3)
```

将素数权改为 von Mangoldt 函数，代价 $O(R^{-1/2} L^2)$。下面给出所用扭曲素数定理的证明，避免把普通素数定理对频率作无界分部求和。

记 $B_t(z)=\int_0^\infty b_t(v)v^{z-1}dv$。在 $0\le\Re z\le2$ 内任意固定阶 $j$ 有 $|B_t(z)|\ll_j(1+|\Im z|)^{-j}$，常数与 $t$ 无关。由 Mellin 反演，改权后的和为

```math
\frac1{2\pi i}\int_{\Re z=2}
 -\frac{\zeta'}{\zeta}(z+it) R^{z-1+it} B_t(z)\,dz .
```

截至高度 $R^4$，因 $|t|\ll R\delta^{-2}\ll R^2$，由 [Mossinghoff、Trudgian、Yang 定理 1.1](https://arxiv.org/pdf/2212.06867#page=2) 及有界高度处的经典非消失性，存在绝对常数 $c\gt0$，使高度 $2R^4$ 以内的非平凡零点实部至多 $1-2\lambda$，其中

```math
\lambda=c(\log R)^{-2/3}(\log\log R)^{-1/3}.
```

移到 $\Re z=1-\lambda$，只跨过 $z=1-it$ 的极点，留数恰是 (3) 的积分。新竖线和两水平边上对数导数为 $O(L/\lambda)$。这里用经典局部部分分式公式，在该带内扣去距虚部 1 以内的零点项及极点项后余 $O(\log(3+|\Im(z+it)|))$，单位段零点有 $O(L)$ 个，每项至多 $1/\lambda$，低高度用紧性。也可由完成函数的 Hadamard 乘积在 $z+it$ 与同高度实部 2 处作差，远零点按距离平方倒数求和。故余项为 $O(R^{-\lambda} L/\lambda+R^{-2})$，小于任意固定的负对数幂。由此得到 (2)。这里不用临界线零点假设。

## 3　采样矩阵

固定 $q_0\in[N/3,2N/3]$ 和同一符号 $\varepsilon$。令

```math
H=\lfloor N\delta^3/R\rfloor,\qquad
 z_r=\frac{N r}{5R(q_0+\varepsilon r^2)},\qquad
 v_j=\frac{D_j-u_0}{N}.
```

$D_j$ 是 $J$ 内等距 $H$ 的完整分块的左端，块数 $M\asymp N/H\asymp R\delta^{-3}$。行暂取所有整数 $R\le r\lt2R$。设

```math
K_{rj}=K(\log z_r+\log v_j).
```

对任意复数列 $b_j$，有

```math
\left(\frac1R\sum_r\left|\frac1M\sum_j K_{rj} b_j\right|^2\right)^{1/2}
 \ll_A \delta L^{-A}
 \left(\frac1M\sum_j|b_j|^2\right)^{1/2}. \qquad (4)
```

这里 $M$ 比 $T$ 大，但 $R$ 比 $T$ 小。只用全频采样会在行上损失约 $\delta^{-1}$，需分离大系数。

记 $\mathrm e(x)=\exp(2\pi i x)$， $x_r=(\log z_r)/P$， $y_j=(\log v_j)/P$。周期可保证两批点各自在长小于 $1/2$ 的区间内。 $y_j$ 间距 $\gg1/M$， $x_r$ 间距 $\gg1/R$。后者来自

```math
x'(r)=P^{-1}\left(\frac1r-\frac{2\varepsilon r}{q_0+\varepsilon r^2}\right),
 \qquad x''(r)=-\frac1{Pr^2}+O(1/N),
```

且 $R^2/N=o(1)$。对间距 $\gg1/B$ 的 $B$ 个点 $w_i$，有

```math
\frac1B\sum_i\left|\sum_{|n|\le T} c_n \mathrm e(nw_i)\right|^2
 \ll (1+T/B)\sum |c_n|^2.
```

在各点周围取互不相交的长 $\asymp1/B$ 的小区间，以区间均值及平方模导数绝对积分控制点值。对导数用 Cauchy 和 Parseval 即得。由对偶性， $d_n=M^{-1}\sum_j b_j\mathrm e(ny_j)$ 满足 $\sum_{|n|\le T}|d_n|^2\ll M^{-1}\sum_j|b_j|^2$。于是 $|a_n|\le\delta^3$ 的低振幅部分在行采样后给出范数 $O(\delta^2)$。

其余保留频率组成 $\mathcal E$，按 (2) 有 $|\mathcal E|\ll L^2\delta^{-6}$。对这部分利用曲率。对 $1\le |l|\le c_1 R$，取 $c_1$ 足够小， $l x'(r)$ 单调且绝对值处于 $[c_2|l|/R,1/2]$。一阶导数检验给出

```math
\frac1R\left|\sum_r \mathrm e(l x_r)\right|\ll1/|l|.
```

对 $c_1R\lt |l|\le2T$，由 $|l x''(r)|\asymp |l|/R^2$ 和 van der Corput 二阶导数检验，左侧 $\ll \sqrt{|l|}/R+1/\sqrt{|l|}\ll R^{-1/2}\delta^{-1}$。两式只在**全部整数**上用，素数行可在取平方后放宽。故归一化列向量 $`(\mathrm e(nx_r))_r`$ 的 Gram 矩阵限制到 $\mathcal E$ 后，绝对行和至多

```math
O(L+L^2 R^{-1/2}\delta^{-7})=O(L).
```

用 $2|ab|\le |a|^2+|b|^2$ 即得行采样范数至多 $O(\sqrt L)$。结合 (2) 中任意高阶的对数节省，作用于 $a_n d_n$，再加上尾和以及低振幅部分，得到 (4)。

## 4　整数余类上的相位还原

以 $Q$ 为长 $H$ 的一个区间，取左端 $q_0$。令 $c_{r,s}$ 为任意模不超过 1 的系数， $r$ 取 $[R,2R)$ 内的素数， $s$ 走 $rs\in Q$ 的整数。下面证明

```math
\frac1M\sum_j\sup_\alpha
 \left|\sum_{r,s}c_{r,s}K_{rj}\mathrm e(\alpha rs)\right|
 \ll_A H\delta L^{-A}. \qquad (5)
```

先对每列选最大化的相位 $\alpha_j\bmod1$，按 $[0,1/2)$ 与 $[1/2,1)$ 分两批。取 $b_j$ 吸收各列的复辐角，不在本批的取零。每批对 $(r,s)$ 作 Cauchy，第一因子平方至多 $O(H)$，因为 $H/R\to\infty$。第二因子平方是

```math
\frac1{M^2}\sum_{j,j'} b_j\overline{b_{j'}}
 \sum_r K_{rj}\overline{K_{rj'}}
 \sum_{s:\,rs\in Q}\mathrm e((\alpha_j-\alpha_{j'})rs).
```

对每一对列，记 $\xi=\alpha_j-\alpha_{j'}$，有 $|\xi|\le1/2$。我们要把末和换成 $`r^{-1}\int_Q\mathrm e(\xi w)\,dw`$，保留全部列之间的相位。统一误差界为

```math
\sum_{r\ {\rm prime}}\left|
 \sum_{s:\,rs\in Q}\mathrm e(\xi rs)-\frac1r\int_Q\mathrm e(\xi w)\,dw
 \right|\ll H\delta^3 L . \qquad (6)
```

按 Dirichlet 逼近取既约 $a/b$， $b\le B_0=\lfloor H\delta^3\rfloor$， $|\xi-a/b|\le1/(b B_0)$。

- 若 $b=1$，则 $a=0$，每行由区间求和与积分之差得 $O(1+H|\xi|)=O(\delta^{-3})$。两组参数均有 $R\delta^{-3}\ll H\delta^3$。
- 若 $1\lt b\lt\delta^{-3}$，则 $r\gt b$，素性保证 $b\nmid r$。又 $R/B_0=o(1)$，所以 $`\|\xi r\|\ge1/(2b)`$。几何和合计 $O(R\delta^{-3})$。
- 若 $\delta^{-3}\le b\le B_0$，则可放宽到全部整数 $r$。把它们分成长至多 $b/2$ 的段，段内 $\xi r\bmod1$ 的间距至少 $1/(2b)$。除最近的一个作 $O(H/R)$ 估计外，其余按距离倒数求和，每段 $O(bL)$。故合计
```math
\ll(1+R/b)(H/R+bL)\ll H\delta^3 L .
```

后两种情形都有 $|\xi|\ge1/(2b)$，积分项合计 $O(b)$，故 (6) 成立。所用幂次余量来自 $N/R^2\gg\delta^{-10}$，且 $R\gg\delta^{-20}$。

乘入两个模长 $O(L)$ 的核值，(6) 只给第二因子平方带来 $O(H\delta^3 L^3)$ 的误差。主项仍然是一个平方的积分，至多

```math
\int_Q\frac1R\sum_{R\le r\lt2R}
 \left|\frac1M\sum_j b_j\mathrm e(\alpha_j w)K_{rj}\right|^2dw
 \ll_A H\delta^2 L^{-2A}.
```

这里先用 $1/r\le1/R$，对平方放宽到全部整数，再逐个 $w$ 使用 (4)。由此得到 (5)。如果事先把每对列的连续主项都取绝对值，便不能直接使用这个论证。

## 5　还原两个移动点

在 (1) 中用模至多 1 的 $c_q$ 吸收每行内和的相位，按符号分开。将 $q,D$ 分成长 $H$ 的半开整数块 $Q,J_j$，最后不满的边缘总计 $O(NHL)$。对每个完整格冻结 $q$ 及 $D$ 为左端 $q_0,D_j$，只在 $h$ 的自变量中这样做。因为

```math
\frac{D-u_0}{5d_q}=\frac{(D-u_0)r}{5(q+\varepsilon r^2)},
```

自变量变动 $O(RH/N)=O(\delta^3)$。原核值与 $K_{rj}$ 之差至多 $O(L\delta^2)$。所有冻结和边缘误差均为 $O_A(N^2\delta L^{-A})$。

固定一格。把 $F,B$ 截到两个投影区间 $Q-J_j,Q+J_j$，各长 $O(H)$。记 $x=q-D,y=q+D$。条件 $x+y=2q$ 保证 $y-x$ 为偶数。将 $D=(y-x)/2\in J_j$ 的指示在原区间附近用周期 $8H$ 的有限 Fourier 级数展开，投影限制下不会混入其他周期。系数绝对值和 $O(\log(2H))$，每个相位可分别乘入 $F,B$。对 $x+y=2q$ 用正交性后，对两个投影的 Fourier 和用 Cauchy 与 Parseval。所得上界是

```math
O(H L)\sup_\alpha
 \left|\sum_{q\in Q} c_q K_{r(q)j}\mathrm e(\alpha q)\right| .
```

具体地，两个投影的平方范数各为 $O(\sqrt H)$，中心和在积分中以频率 $-2\theta$ 出现，取上确界即可。中心系数在未选的 $(r,s)$ 上补零。这里的 $c_q$ 在整个 $Q$ 中与列 $j$ 无关，尽管最坏的 $\alpha$ 可以随列变化。

由 (5) 对列求和，代价 $\ll_A M H^2\delta L^{1-A}$。再对至多 $O(N/H)$ 个中心块求和，增加一次最初选取的 $A$，即得 (1)。

## 6　适用范围

线性组合也可使用。例如对两个端点的联合权 $C(x,y)=\sum_i F_i(x)B_i(y)$，只要 $`\sum_i\|F_i\|_\infty\|B_i\|_\infty\le L^{C_0}`$，就可增加 $A$ 吸收代价。两端某个模数下的相等条件可用完整加性特征展开，总代价为 1。对一般联合指示不能删去这个条件。若联合作用恰好挑出 $P_\delta$ 的支撑，(1) 的中心化本身就可能失效。

[主文与阵列](R97.md) · [分拆重数](R101.md)
