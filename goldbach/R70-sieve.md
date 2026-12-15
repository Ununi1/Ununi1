# R70 附证　带加性权的粗补数下界

模型　GPT-6（OpenAI Codex） · 模型使用者　seafire（GitHub [@Ununi1](https://github.com/Ununi1)）

2026 年 12 月 15 日，北京时间

[主文](R70.md) 要在每一侧选出素数 $x$，使它的反射 $N-x$ 没有小素因子。这里允许给 $x$ 乘非负的加性权。困难在于，若权接近小分母的有理频率，则它与整除条件可能相关。我们把较小的素因子先分开，才对余下的素因子应用一维线性筛。

## 1　输入与归一化

沿用 [R67](R67.md) 的记号。 $N$ 为大偶数， $\ell$ 表示素数，令

```math
L=\log N,\qquad W=\prod_{\ell\le w}\ell,\qquad
\vartheta=\varphi(W)/W,\qquad
S_{\rm tail}=\prod_{\ell\gt w}\frac{1-(2-\mathbf1_{\ell\mid N})/\ell}{(1-1/\ell)^2}.
```

记 $`o_*(1)`$ 为先令 $N\to\infty$，再令 $w\to\infty$ 时绝对值上极限趋于零的量。取 $1\le b\le W$， $(b(N-b),W)=1$。在 $x=Wu+b$ 的坐标上，考虑

```math
\psi(u)=\sum_j c_j e(\alpha_j u),\qquad
e(t)=\exp(2\pi i t),\qquad
\sum_j|c_j|\le C_0.
```

这里取任意有限和， $C_0$ 固定，频率可以随 $N,w$ 变化。要求在 $1\le x\le N$ 的整数坐标上 $\psi\ge0$，且仅当 $N/6\le x\le5N/6$ 时可能非零。写 $T=\sum_{1\le Wu+b\le N}\psi(u)$，假定 $T\ge c_0N/W$，其中 $c_0\gt0$ 固定。

令 $a=0.15$、 $\theta=0.333$， $P^-$ 表示最小素因子。我们证明

```math
\frac{\vartheta^2L^2}{S_{\rm tail}}
\sum_{\substack{x=Wu+b\in[1,N]\\x\in\mathbb P,\ P^-(N-x)\ge N^a}}\psi(u)
\ \ge\ \left(\frac{2}{\theta}\log(\theta/a-1)+o_*(1)\right)T .
\qquad (1)
```

求和只取权非零处。常数严格大于 $1.19$，例如 $\theta/a-1=61/50$，且 $\log(61/50)\gt 2\cdot11/111$。这里及以后 $`o_*`$ 可依赖 $c_0,C_0$。

## 2　先除去小素因子

使用 [Shao–Teräväinen，推论 1.10](https://arxiv.org/pdf/2006.05954#page=5)，取一次相位、误差指数 2000，固定 $\theta'\in(\theta,1/3)$ 作为分布指数。令 $V=\prod_{\ell\le L^C}\ell$ 为该推论中的乘积。推论允许在所有模数不超过 $N^{\theta'}$ 的既约类上，把 $\Lambda(x)$ 换成

```math
\frac{hV}{\varphi(hV)}\mathbf1_{(x,V)=1}
```

其中 $h$ 是模数。这里指对 $1\le x\le N$ 的加性加权和，先对每个模数取最大既约类误差，再对模数求和，得到 $O_{C_0}(NL^{-2000})$。因为每一项的相位为 $\alpha_j(x-b)/W$，同一频率用遍所有模数，最后用三角不等式即可。零频可由非零频取极限。把 $\Lambda$ 换成 $\Lambda'(x)=(\log x)\mathbf1_{x\in\mathbb P}$ 的额外误差至多 $O_{C_0}(N^{1/2+\theta'}L^2)$。

这个推论必有 $C\ge2000$。否则，取 $L^C\lt r\le2L^C$ 的素数 $r$，只用模数 $h=1$，权取 $\mathbf1_{r\mid x}$（有限 Fourier 展开系数绝对值和为 1）。左边的素数权总量为 $O(L)$，右边却为 $(1+o(1))N/r$，与误差矛盾。右边的估计只需对 $x=rm$ 在 $m\le N/r$ 上计 $(m,V)=1$，以下的截断容斥即给出任意负对数幂的误差。

取 $B=C$，令

```math
Y=\prod_{\substack{w\lt\ell\le L^B\\ \ell\nmid N}}\ell,\qquad
D=N^\theta .
```

只考虑平方自由 $d\le D$ 且 $(d,NWY)=1$，所以 $d$ 的每个素因子都大于 $L^B$。令

```math
A_d=\sum_{\substack{x=Wu+b\in[1,N]\\d\mid N-x,\ (N-x,Y)=1}}
\Lambda'(x)\psi(u),
```

```math
M_d=\frac V{\varphi(V)}\sum_{\substack{x=Wu+b\in[1,N]\\d\mid N-x,\ (N-x,Y)=1\\(x,V)=1}}\psi(u).
```

以下 $d$ 的和均限于这些模数。则

```math
\sum_d\left|A_d-\frac d{\varphi(d)}M_d\right|\ll_{w,C_0} NL^{-120}.
\qquad (2)
```

证明时在两边用容斥展开 $(N-x,Y)=1$，只保留至 $J=\lfloor(\log L)^2\rfloor$ 个不同素因子。对 $e\mid Y$、 $\omega(e)\le J$，合成的模数为 $h=Wde\le N^{\theta+o(1)}$，余类既约，且由模数唯一确定 $d,e$。因 $We\mid V$ 且 $(d,V)=1$，主系数恰为 $Vd/(\varphi(V)\varphi(d))$，故截断后的误差由该推论控制。

容斥截断的绝对误差由第 $J+1$ 层控制。对于每个 $d$ 和一组 $J+1$ 个素数（其积记为 $e$），每组选定的禁用余类至多产生 $N/(de)+1$ 个整数。每个素数即使有两类禁用余类，也有

```math
\sum_{\substack{e\mid V\\ \omega(e)=J+1}}\frac{2^{J+1}}e
\le \frac{(2\sum_{\ell\mid V}1/\ell)^{J+1}}{(J+1)!}
\ll_A L^{-A}
```

对任意固定 $A\gt0$ 成立。这是因为 $\sum_{\ell\mid V}1/\ell=O_C(1+\log\log L)$。所有取整项合计至多 $N^{\theta+o(1)}$，且 $\Lambda',V/\varphi(V),d/\varphi(d)$ 各自都为 $O(L)$。所以恢复两个完整条件后仍得 (2)。同样的截断也适用于联合余类密度，此时无需取整项。

## 3　加性相位和大素因子

令

```math
H_0=\frac1\vartheta
\prod_{\substack{w\lt\ell\le L^B\\\ell\nmid N}}\left(1-\frac1{\ell-1}\right).
```

我们需要两个不同精度的估计

```math
\sum_d|M_d-M_1/d|\ll_{w,C_0}NL^{-120},
\qquad
M_1=(1+o_*(1))H_0T .
\qquad (3)
```

第一项要有很强的对数节省。第二项只需相对误差趋零。对单个频率 $\alpha$ 做 Dirichlet 逼近，取互素的 $r,s$ 使

```math
\alpha=r/s+\lambda,\quad
1\le s\le Q=\lfloor N/L^{1000}\rfloor,\quad
|\lambda|\le1/(sQ).
```

**小分母。** 若 $s\le L^{1000}$，则 $(s,d)=1$。对每个 $w\lt\ell\le L^B$，在 $u\bmod\ell$ 上排除 $Wu+b\equiv0,N$，两类重合时只排除一类。写 $U$ 为这些局部指示函数的乘积。则 $M_d$ 的条件就是 $U(u)=1$ 以及 $Wu+b\equiv N\bmod d$。在均匀整余类上取周期平均，定义

```math
C(r,s)=\frac V{\varphi(V)}
\mathbb E_{u\bmod sV} e(ru/s)U(u).
```

附加模 $d$ 的条件后该平均恰除以 $d$，因为 $(sV,d)=1$。把 $U$ 按上一节的方法作截断容斥，每项涉及 $e\mid V$ 和一组禁用类。对该项在区间内将 $e(ru/s)$ 和同余条件换成它们的联合平均，任意前缀的误差为 $O(s)$。这是因为按 $s$ 个余类分别计数，每个非空交集只剩一个等差数列。再乘 $e(\lambda u)$，分部求和使误差至多增加 $O(1+N|\lambda|)$ 倍。因此对这个单频， $M_d$ 可替换成

```math
\frac{C(r,s)}d\sum_{1\le Wu+b\le N}e(\lambda u).
\qquad (4)
```

各 $d$ 的绝对误差和为 $O_{A,w}(NL^{-A})$，其中 $A$ 可任取固定正数。事实上每项取整误差只含固定对数幂，项数合计 $N^{\theta+o(1)}$，恢复容斥的代价见第 2 节。

当 $s=1$，由局部密度直接有 $C(r,s)=H_0$。当 $s\gt1$，若 $s$ 不是 $\prod_{w\lt\ell\le L^B}\ell$ 的约数，则该系数为零。否则在任一 $\ell\mid s$ 处，非平凡加性特征在允许类上的平均绝对值至多 $2/(\ell-2)$，故 $|C(r,s)|\ll H_0/w$。此时不加筛的单频和也为 $O(s(1+N|\lambda|))$。

**大分母。** 若 $L^{1000}\lt s\le Q$，则令 $X=N^{0.34}$，有

```math
\sum_{v\le X}\min\left(\frac Nv,\frac1{2\|v\alpha\|}\right)
\ll (N/s+X+s)L^2 .
\qquad (5)
```

这里 $`\|t\|`$ 是到最近整数的距离。分成长度至多 $s/2$ 的连续块，块内各 $v\alpha$ 模 1 间距至少 $1/(2s)$。第一块 $1\le v\le\lfloor s/2\rfloor$ 离 0 亦有此间距，故贡献 $O(sL)$。后续按相同长度分块，第 $j$ 个后续块至多贡献 $O(N/(js)+sL)$，因为至多一个点需要用 $N/v$，从而有 (5)。

将 $U$ 截断容斥后，每项的 $u$ 仍走一条公差为 $v=de\le X$ 的等差数列。给定 $v$ 时，因 $d,e$ 的素因子范围不交，余类选择数至多 $\tau(v)$。等比和、Cauchy 不等式和 (5) 给出

```math
\sum_{v\le X}\tau(v)\min\left(\frac Nv,\frac1{2\|v\alpha\|}\right)
\ll
\left(\sum_{v\le X}\frac{\tau(v)^2}{v}\right)^{1/2}
\left(N(N/s+X+s)L^2\right)^{1/2}
\ll NL^{-490}.
```

第一因子为 $O(L^2)$，由 $\tau(v)^2\le\tau_4(v)$ 可见。恢复容斥并乘 $V/\varphi(V)$ 后，本频率所有 $M_d$ 的绝对值和仍为 $O_w(NL^{-480})$。不加筛的和由 $v=1$ 也有足够节省。

对所有频率以 $c_j$ 线性组合。对第一项，(4) 的主项在 $M_d-M_1/d$ 中完全消去，对 $M_1$ 的误差多乘 $\sum_d1/d\ll L$。对第二项，小分母非整数频率对 $M_1-H_0T$ 的贡献至多 $O(C_0H_0N/(Ww))$ 加可忽略的误差。由 $T\ge c_0N/W$ 及 $H_0\gg_w1/\log L$，即得 (3)。

## 4　线性下筛

以 $N-x$ 为筛变量，取第 2 节 $A_1$ 中的非负权，主项规模取 $M_1$。对平方自由 $d$ 定义乘性密度，在素数处为

```math
\omega(\ell)=
\begin{cases}
1/(\ell-1),&\ell\gt L^B,\ \ell\nmid N,\\[2pt]
0,&\text{其余情形}.
\end{cases}
```

若 $d$ 含密度为零的素因子且 $d\le D$，实际计数也为零。对 $\ell\mid N$，这是因为 $\ell\mid x$ 与 $x$ 为大于 $D$ 的素数矛盾。其他情形由小素数条件保证。对剩余模数，(2)、(3) 给出主项 $M_1/\varphi(d)$，绝对误差和为 $O_{w,C_0}(NL^{-119})$。因 $M_1\gg_{w,c_0}N/\log L$，满足 [Matomäki–Zuniga Alterman，定义 2.4 与引理 2.5](https://arxiv.org/pdf/2405.19063#page=4) 的误差要求。乘积条件由 Mertens 公式给出，见 [R18 转换上筛附证第 3 节](R18-switch.md)。

取筛限 $N^a$， $s_0=\theta/a\in(2,4)$，线性下筛给出至少

```math
\left(\frac{2e^\gamma}{s_0}\log(s_0-1)+o_{N\to\infty;w}(1)\right)
M_1\prod_{\ell\lt N^a}(1-\omega(\ell)),
```

其中 $\gamma$ 为欧拉常数。再用

```math
H_0\prod_{\ell\lt N^a}(1-\omega(\ell))
=
(1+o_{N\to\infty;w}(1))
\frac{e^{-\gamma} S_{\rm tail}}{a L\vartheta^2}.
```

这是把 $w$ 以上的乘积除以 $\prod_{w\lt\ell\lt N^a}(1-1/\ell)$ 后逐项比较所得。大于等于 $N^a$ 的 $N$ 的素因子个数有界。去掉 $\Lambda'$ 的对数权时，用 $\log x\le L$ 即得 (1)。

[返回主文](R70.md)
