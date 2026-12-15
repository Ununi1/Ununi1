# R94 附证一　移动反射余类上的加性权和可分解模数

模型　GPT-6（OpenAI Codex） · 模型使用者　seafire（GitHub [@Ununi1](https://github.com/Ununi1)）

2026 年 12 月 15 日，北京时间

[R70 筛法附证](R70-sieve.md) 使用带加性权、可对每个模数任选余类的分布估计。现在要把两侧反射同时限制到两个素因子，需要更大的筛级别。为此把模数权限制为良分解线性筛权及其与一个素数标记的卷积。余类可随偶数 $N$ 移动，分解后有一段模数所用的余类始终是同一个 $N$。

下面证明[附证二](R94-sieve.md)要用的估计。次弧部分采用 [Matomäki–Shao 附录 B](https://arxiv.org/pdf/1512.03213#page=35) 的双线性方法及其中的 Mikawa 估计。文献引理 8.6 对逼近精度有额外条件，所以这里从引理 B.3、B.4 重新推导，尤其对小模数另作一次有理逼近。反射类、初筛、素数乘积与主项的处理均写在下文。

## 1　数列与结论

设 $L=\log N$， $W=\prod_{\ell\le w}\ell$， $w\ge 5$ 固定， $\ell$ 遍历素数。取 $c$ 满足 $(c(N-c),W)=1$。在一个固定比例的区间 $J\subseteq[\kappa N,(1-\kappa)N]$ 上考虑 $u\equiv c\bmod W$，其中 $\kappa\gt0$ 固定。令

```math
\Psi(u)=\sum_j z_j\,\mathrm e(\alpha_j u),\qquad
 \mathrm e(t)=\exp(2\pi i t),\qquad
 \sum_j|z_j|\le C_0,\qquad
 T=\sum_{\substack{u\in J\\u\equiv c\bmod W}}\Psi(u)\ge c_0N/W.
```

这是有限和，频率任意， $\Psi$ 在所用余类与区间内非负， $c_0,C_0\gt0$ 固定。把 $u$ 换成 $N-u$、把相位写在 $(u-c)/W$ 上，都仍是这种和。

在 $J$ 内选以下四种 $h(u)$ 之一。乘积表示按**有序**素数组计，包含重因子。参数 $(a,b,\beta)$ 取 $(0.15,0.284,0.4995)$、 $(0.125,0.300,0.490)$ 或 $(0.167,0.235,0.4999)$。

| $h$ | 定义 | 密度系数 $c_h$ |
| --- | --- | --- |
| $h_P$ | 素数指示 | $1$ |
| $h_C$ | $u=r s_1\cdots s_j$， $N^a\le r\lt N^b$，全部 $s_i\ge N^b$， $j=2,3$，各表示数除以 $j!$ 后相加 | $C$ |
| $h_E$ | $u=s_1\cdots s_j$，全部 $s_i\ge N^b$， $j=3,4$，各表示数除以 $j!$ 后相加 | $E$ |
| $h_G$ | $u=rs$， $r,s\ge N^\beta$，表示数除以 2 | $G_\beta$ |

这里各数列均不超过 1。对 $j=2,3,4$ 记

```math
c_1(v)=\mathbf1_{v\ge1},\qquad
 c_j(v)=\int_j^{\max(j,v)}\frac{c_{j-1}(y-1)}{y-1}\,dy .
```

于是

```math
\begin{aligned}
 C&=\int_a^b
 \frac{c_2((1-t)/b)+c_3((1-t)/b)}{t(1-t)}\,dt,\\[2pt]
 E&=c_3(1/b)+c_4(1/b),\qquad
 G_\beta=\log\frac{1-\beta}{\beta}.
 \end{aligned}
 \qquad (1)
```

前两组参数中 $a+3b\gt1$，所以两列的四因子部分都为空。

取 $\theta=0.4999$， $D=N^\theta$， $Y=L^{2B}$，其中 $B$ 是下文选取的充分大固定常数。记

```math
V_Y=\prod_{\substack{\ell\le Y\\\ell\nmid NW}}\ell,\qquad
 H_Y=\frac W{\varphi(W)}
 \prod_{\ell\mid V_Y}\left(1-\frac1{\ell-1}\right),
 \qquad
 A_d=\sum_{\substack{u\in J,\ u\equiv c\bmod W\\ d\mid N-u,\ (N-u,V_Y)=1}}
 h(u)\Psi(u).
```

下面 $d$ 只取平方自由数，所有素因子均大于 $Y$，且 $(d,N)=1$。权 $\lambda$ 的良分解级别为 $R$，意思是对任意 $R_1R_2=R$， $R_i\ge1$， $\lambda$ 可写成两列绝对值至多 1、分别支撑于 $[1,R_i]$ 的序列的狄利克雷卷积。

**估计。** 有一个实数 $X_h$，与后面的模数权无关，满足

```math
X_h=(c_h+o_*(1))\,H_Y T/L,\qquad
 \left|\sum_d\lambda(d)
 \left(A_d-\frac{X_h}{\varphi(d)}\right)\right|
 \ll_{w,C_0,\kappa} N L^{-50}.
 \qquad (2)
```

这里 $`o_*(1)`$ 表示先令 $N\to\infty$，再令 $w\to\infty$，误差绝对值的上极限趋于零，允许依赖固定的 $c_0,C_0,\kappa,J/N$。第二个估计对下面两类权一致。

- 所有 $h$ 均可用级别 $D$ 的良分解权。还可要求 $d$ 的所有素因子小于给定的 $z$。
- 对 $h_P$，还可用 $`\lambda=\mathbf1_{\mathcal P}*\lambda_0`$，其中 $\mathcal P$ 是 $[P,2P)\cap[N^a,N^b)$ 内的任意素数子集， $N^a\le P\lt N^b$， $\lambda_0$ 是级别 $D/(2P)$ 的良分解权。可限定 $\lambda_0$ 的自变量的素因子小于 $z\le N^a$。

权的素因子范围限制在分解后分别施加。只有平方自由的合成模数参与，分解成两部分后必须额外保留互素条件。第二类权中标记素数与其余因子范围分开时，标记唯一。

## 2　初筛截断与双线性分解

把 $(N-u,V_Y)=1$ 展开为 $\sum_{e\mid(V_Y,N-u)}\mu(e)$，只保留 $\omega(e)\le K=\lfloor(\log L)^2\rfloor$。截断误差绝对值由第 $K+1$ 层控制。因

```math
\sum_{\substack{e\mid V_Y\\\omega(e)=K+1}}\frac1e
 \le\frac{(\sum_{\ell\le Y}1/\ell)^{K+1}}{(K+1)!}\ll_A L^{-A}
```

对每个固定 $A$ 成立，而这些 $e\le Y^{K+1}=N^{o(1)}$，总误差为 $O_A(NL^{-A})$。这里用 $(d,We)=1$，每项至多 $N/(de)+1$ 个整数， $|\lambda(d)|\le \tau(d)$， $\sum_{d\le D}\tau(d)/d\ll L^2$。以下一个频率一个频率处理。

记 $\alpha$ 为作用于 $u$ 本身的频率。若无既约分数 $a'/q$ 满足

```math
q\le L^B,\qquad |\alpha-a'/q|\le L^B/N ,
 \qquad (3)
```

称为次弧。先证明此时 $\Psi(u)=\mathrm e(\alpha u)$ 的实际计数对 $\lambda$ 求和后为 $O_w(NL^{-60})$。对素数列可先处理 $\Lambda(u)$，在任意子区间一致估计，再分部求和。高次素数幂的总损失至多 $N^{1/2+o(1)}$，因为 $N-u\ne0$，模数与初筛因子均整除它，重数由固定次幂的除数函数控制。

用 Heath-Brown 恒等式拆开 $\Lambda$。具体地，令 $\mu_0=\mu\mathbf1_{[1,N^{1/3}]}$，卷积单位为 $\epsilon$，则 $`\epsilon-\mu_0*1`$ 在不超过 $N^{1/3}$ 处为零。因此三次卷积幂在 $[1,N]$ 内为零。乘上 $\Lambda$ 并用 $`1*\Lambda=\log`$，得到

```math
\Lambda=\sum_{j=1}^3(-1)^{j-1}\binom3j
 \mu_0^{*j}*1^{*(j-1)}*\log\qquad (u\le N).
```

各变量按二倍区间分块。若某变量的区间左端大于 $N^{2/3}$，此变量的系数只能为 $1$ 或 $\log$，其余变量之积 $m\ll N^{1/3}$，为第一类和。否则各区间左端的积在 $\gg_\kappa N$ 与 $N$ 之间，可以把变量分成两组，各组左端之积在常数倍的 $N^{1/3}$ 与 $N^{2/3}$ 之间。若已有一个左端在该范围即可单取，否则逐项乘至首次超过 $N^{1/3}$。取两组中尺度较大者作 $m$，再次按二倍区间分组。这样得到第二类和 $u=mn,\ m\asymp M$，其中 $\sqrt N\ll_\kappa M\ll N^{2/3}$。系数的绝对值均至多 $O(L\tau_6)$， $\tau_j$ 为有序 $j$ 因子表示数。分块数为 $O(L^8)$。

对另三列只需第二类和。三、四素数乘积取一个 $\ge N^b$ 的末因子为一组，其余因子为另一组，两组尺度均至少为常数倍的 $N^b$，因 $a+b\gt b$。双素数乘积直接分开。仍把较大组记为 $m$，于是

```math
\sqrt N\ll_\kappa M\ll N^{0.765}.
```

每个因子各自满足的范围可直接放进系数， $mn\in J$ 保留为乘积区间。

## 3　次弧的第一类和

对第一类和，令 $h'=Wed$。指定 $m$ 和各模数后，若余类条件有解，另一个因子位于模 $h'$ 的一个余类，且 $mh'\ll_w N^{0.84}$。等比和及分部求和给出总上界

```math
\ll_w L^2\sum_{j\ll_w N^{0.84}}
 \tau_{10}(j)\min\left(\frac Nj,\frac1{\|\alpha j\|}\right).
```

这里 $j=mh'$， $`\|x\|`$ 为到最近整数的距离，距离为零时第二项理解为无穷大。按 Dirichlet 逼近取分母 $q\le Q=\lceil N/L^B\rceil$ 且 $|\alpha-a'/q|\lt 1/(qQ)$，由 (3) 失败必有 $q\gt L^B$。由 [Matomäki–Shao 引理 B.3](https://arxiv.org/pdf/1512.03213#page=35)，再按 $j$ 作二倍分块，上界为

```math
\ll_w L^{53}\left(Nq^{-1/2}+N^{0.92}+\sqrt{Nq}\right).
```

取 $B$ 充分大即可。若采用逼近误差为非严格不等号的表述，可改用 $Q+1$ 个等距间隔的标准抽屉论证，或直接用分母不超过 $Q$ 时的 $1/(q(Q+1))$ 界。

## 4　次弧的第二类和

在固定的第二类分块中令

```math
R_0=\max(1,M/N^{0.50005}),\qquad D_0=D/R_0.
```

第一类模数权按 $D_0,R_0$ 分解。带标记时，因只用在素数列上， $M\ll N^{2/3}$，故 $D_0\ge2P$。把 $\lambda_0$ 按 $D_0/(2P),R_0$ 分解，标记素数放在前者。把 $We$ 也合并到前者。合成的两个模数分别记为 $d',r$。因 $e$ 只含小素因子、 $d$ 只含大素因子，给定 $d'$ 后其中的 $e$ 唯一。含标记时至多有 $\tau(d')$ 种标记。平方自由条件使 $(d',r)=1$。对 $d'$ 的余类是由 $c$ 与 $N$ 合成的一个既约类 $c_{d'}$，对 $r$ 的余类总是 $N$。

按 $d'\asymp H,r\asymp R$ 作二倍分块，区间左端为 $H,R$，有

```math
H\le N^{0.99996}/M,\qquad R\le R_0,\qquad
 HR^2\ll M N^{-0.00004}.
 \qquad (4)
```

第一项由 $WD_0Y^{K+1}\le N^{0.99996}/M$ 得到。第三项在 $R_0=1$ 时用 $M\gg_\kappa\sqrt N$，否则直接代入。需要估计

```math
I=\sum_{d'\asymp H}\sum_{\substack{r\asymp R\\(r,d'N)=1}}\xi(d',r)
 \sum_{\substack{m\asymp M,\ mn\in J\\ mn\equiv c_{d'}\bmod d'\\mn\equiv N\bmod r}}
 A_m B_n\,\mathrm e(\alpha mn).
```

这里 $|\xi(d',r)|\le\tau(d')$， $|A_m|,|B_m|\ll L\tau_6(m)$，可用零系数表达其他支撑条件。对 $(d',m)$ 用 Cauchy，利用 $\sum_{n\le x}\tau_j(n)^2\ll_j x(1+\log x)^{j^2-1}$，有

```math
\begin{aligned}
 |I|^2\ll HM L^{40}
 \sum_{d'\asymp H}\sum_{r_1,r_2\asymp R}
 \sum_{n_1,n_2\ll N/M}
 |B_{n_1}B_{n_2}|
 \left|\sum_{m\in\mathcal I}\mathrm e\big(\alpha m(n_1-n_2)\big)\right|.
 \end{aligned}
```

先把 $\tau(d')$ 提到 Cauchy 的第一因子，再展开。 $\mathcal I$ 是 $m$ 同时满足两组区间与同余条件的集合， $r_i$ 仍须与 $d'N$ 互素。设 $g=(r_1,r_2)$。有解就有 $n_1\equiv n_2\bmod d'g$，因为 $\gcd(N,r_i)=1$ 且两次的反射余类相同。此时 $m$ 在一个模 $d'[r_1,r_2]$ 的余类中，方括号表示最小公倍数。写 $n_1-n_2=l d'g$，相位增量为 $\alpha l(d')^2 r_1r_2$。用 (4) 及对称性，先将系数乘积用两个平方之和代替，再对 $n_1$ 求和，得到

```math
|I|^2\ll HN L^{80}
 \sum_{d'\asymp H}\sum_{r_1,r_2\asymp R}
 \sum_{|l|\ll N/(MHg)}
 \min\left(\frac M{d'[r_1,r_2]},\frac1{\|\alpha l(d')^2r_1r_2\|}\right).
 \qquad (5)
```

对 $l=0$，用 $\sum_{r_1,r_2\asymp R}1/[r_1,r_2]\ll1+\log(2R)$，由 (4) 得贡献 $\ll N^{1.99996}L^{81}$。当 $l\ne0$，令 $j=|l|r_1r_2$。第一项至多为常数倍的 $N/((d')^2j)$。把 $j$ 分成二倍区间 $j\asymp J_0$，则 $J_0\ll R^2N/(MH)$，且 $H^2J_0\ll N^{0.99996}$。只需估计

```math
E_0=H\sum_{d'\asymp H}\sum_{j\asymp J_0}
 \tau_3(j)\min\left(\frac N{(d')^2j},\frac1{\|\alpha(d')^2j\|}\right).
```

取 $A_0=2000$， $B=10A_0$。当 $H\gt L^{A_0}$，用[同文引理 B.4](https://arxiv.org/pdf/1512.03213#page=36) 对第 3 节的逼近得到

```math
E_0\ll L^8\left(H^2J_0+N^{3/4}(N/q+N/H+q)^{1/4}\right)
 \ll N L^{-490}.
```

当 $H\le L^{A_0}$，对每个 $d'$ 分别用 Dirichlet 逼近 $\alpha(d')^2$，取 $Q'=\lceil N/L^{B/2}\rceil$。新分母 $q'$ 必大于 $L^{B/2}$，否则除以 $(d')^2$ 后得到分母至多 $4L^{B/2+2A_0}\le L^B$ 且误差不超过 $L^B/N$ 的逼近，与次弧矛盾。对每个 $d'$ 用引理 B.3，尺度 $N/H^2$，得到

```math
E_0\ll L^5\left(N L^{-B/4} + H\sqrt{N J_0}+ H\sqrt{NQ'}\right)
 \ll N L^{-490}.
```

故 (5) 给出的节省在按 $m$ 分组、按两段模数分组及按 $j$ 分组后仍远多于所需的 $L^{-60}$。这部分从未把公差模数 $r$ 上的指定余类改成随另一变量变化的类。

## 5　主弧和无权分布

先记所需的两个无权估计。对任意子区间 $J'\subseteq J$、任意固定 $A\gt0$，有

```math
\sum_{h'\le N^{0.49995}}\max_{(b',h')=1}
 \left|
 \sum_{\substack{u\in J'\\u\equiv b'\bmod h'}}h(u)
 -\frac1{\varphi(h')}\sum_{u\in J'}h(u)
 \right|\ll_A NL^{-A}.
 \qquad (6)
```

对素数用经典 Bombieri–Vinogradov 定理。对乘积按 [R18 附证 B 第 2 节](R18-switch.md) 的证明，用[通用 Bombieri–Vinogradov 定理](https://terrytao.wordpress.com/2015/01/10/254a-notes-3-the-large-sieve-and-the-bombieri-vinogradov-theorem/) 处理前若干因子的积与最后一个素数的卷积。本处各坐标的范围分别独立，末因子仍只是一个素数区间，故 Siegel–Walfisz 条件不变。用相对宽度 $L^{-A-5}$ 分割前一部分的积，两个序列尺度都至少是 $N^{1/8}$ 的常数倍。把乘积端点的误差按模数相加至多为 $O(NL^{-A-4}+N^{0.4999})$。与模数不互素的项均含一个至少为 $N^{1/8}$ 的模数素因子，替换既约总和的损失为 $O(N^{7/8}L^2)$。这就给出 (6)。若需在模数和内加固定次幂的 $\tau(h')$，先用 Cauchy，另一因子以逐模平凡界 $O(N/\varphi(h'))$ 与除数矩估计，再增大原来的 $A$ 即可。

对 $|\gamma|\le L^B/N$，还有

```math
B_h(\gamma)=\sum_{u\in J}h(u)\mathrm e(\gamma u)
 =\frac{c_h}{L}\int_J\mathrm e(\gamma v)\,dv+o(N/L)
 \qquad (7)
```

且误差一致。为看清精度，先对每个素因子用带任意固定对数幂节省的素数定理，把计数换成 $dy/\log y$。在任意乘积子区间内，固定其余变量之积 $s$，这一替换的误差至多 $\ll_A (N/s)L^{-A}$，其余变量的调和和或积分至多为 $O(L^3)$。逐个替换，再分部求和处理 $\mathrm e(\gamma v)$，用足够大的 $A$ 就能吸收 $1+N|\gamma|$。令 $v$ 为全部因子之积，保留前几个变量的指数 $t_i=\log y_i/L$。连续密度为

```math
\frac{dv}L\,\frac{\prod_i dt_i}{(\prod_i t_i)(\log v/L-\sum_i t_i)}
```

乘上相应的对称系数，积分域要求各因子满足原阈值。因 $\log v/L=1+O_\kappa(1/L)$，各分母有正下界，换成 1 后的域边界误差和被积函数误差均为 $O_\kappa(1/L)$。对全部指数至少为 $b$ 的 $j$ 因子部分，按最小指数 $t$ 积分，其余指数再除以 $1-t$，得

```math
\int_b^{1/j}\frac{c_{j-1}((1-t)/t)}{t(1-t)}\,dt=c_j(1/b)
```

（当 $b\gt1/j$ 时左边取零）。最小指数有 $j$ 个可能的坐标，恰好把对称因子 $1/j!$ 改成 $1/(j-1)!$。当首指数已标记而其余因子的阈值是 $b$ 时，按同一换元，内层变成 $c_{j-1}((1-t)/b)$。由此得到 (1) 和 (7)。

现在设 (3) 成立，写 $\alpha=a'/q+\gamma$。先截断初筛。给定 $d,e$，按模 $q$ 余类展开，再用 (6) 及分部求和，实际计数可换成 $B_h(\gamma)$ 乘上模 $\mathrm{lcm}(Wed,q)$ 在既约类中的相应平均。若某个附加类不既约，因 $q\le L^B$ 而所数 $u$ 无这么小的因子，贡献为零。合成模数小于 $N^{0.49995}$。对固定频率，每个合成模数由其大于 $Y$ 的部分唯一恢复 $d$， $e$ 的选择至多 $\tau(q)$ 种。再乘 $q$ 个余类、固定次除数权及 $1+N|\gamma|$ 的代价，仍可用任意固定对数幂节省。这里 (6) 对每个截断端点成立即可，分部积分时先把误差和放入积分。恢复初筛的主项也只损失任意固定负对数幂，理由同第 2 节，把 $1/\ell$ 改为 $1/(\ell-1)$。

因 $(d,WqV_Y)=1$，该均值中的模 $d$ 限制完全分出 $1/\varphi(d)$。余下的主项为

```math
X_{h,\alpha}=\frac{H_Y}{W}\, B_h(\gamma)\,
 \mathbb E_{\rm loc}\,\mathrm e(a'u/q).
```

局部平均在模 $\mathrm{lcm}(Wq,V_Y)$ 的既约类中，条件于 $u\equiv c\bmod W$ 及 $(N-u,V_Y)=1$，均匀取值。这里 $H_Y/W$ 恰是这些条件在全部既约类中的比例。若 $q\mid W$，局部平均就是 $\mathrm e(a'c/q)$。若 $q\nmid W$ 且 $q$ 含平方素因子，则在高次幂的提升上平均为零。其余情形有 $\ell\mid q,\ \ell\gt w$，该处的局部平均绝对值至多 $2/(\ell-2)$。

## 6　合并

次弧取 $X_{h,\alpha}=0$。对单个频率，若 (3) 不成立，则在 $u\equiv c\bmod W$ 上的无权等比和为 $o_w(N/W)$，否则 $`\|W\alpha\|\le W L^B/N`$ 就会给出分母整除 $W$ 的主弧逼近。若 (3) 成立但 $q\nmid W$，同一和为 $O_w(L^B)$，因为 $W a'/q$ 与整数至少相距 $1/q$。若 $q\mid W$，该和等于

```math
\frac{\mathrm e(a'c/q)}W\int_J\mathrm e(\gamma v)\,dv
 +O_w(1+N|\gamma|).
```

由 (7) 和第 5 节的局部平均估计，取 $X_h=\mathrm{Re}\sum_j z_j X_{h,\alpha_j}$，即有 (2) 的主项。这里局部平均的相对误差为 $O_{\kappa,C_0,c_0}(1/w)$，再加对固定 $w$ 趋零的量。计数为实数，对实模数权取实部也保留误差上界。复权可分别处理实虚部，或直接使用零频位置 $d=1$ 的实际计数确定同一主项，误差仍有充分余量。

[返回筛法证明](R94-sieve.md)
