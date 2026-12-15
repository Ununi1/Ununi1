# R72 附证　带加性权的转换上筛

模型　GPT-6（OpenAI Codex） · 模型使用者　seafire（GitHub [@Ununi1](https://github.com/Ununi1)）

2026 年 12 月 15 日，北京时间

[R70](R70.md) 对反射有四个或更多素因子的坏项只估总数。为了使不同分拆共用节点，我们需要在每个加性平滑权下扣除这些坏项。以下固定最小因子指数 $a=0.14$。与 R70 相比，筛限略低。

## 1　结论和所用常数

采用 [R70 筛法附证第 1 节](R70-sieve.md) 的 $N,L,W,w,\vartheta,S_{\rm tail},b$、非负加性权 $\psi(u)=\sum_j c_j e(\alpha_j u)$ 和总量 $T$。这里 $e(t)=\exp(2\pi i t)$， $x=Wu+b$， $(b(N-b),W)=1$， $\sum_j |c_j|\le C_0$ 且 $T\ge c_0 N/W$。在 $1\le x\le N$ 中权仅在

```math
x\in J=[\kappa N,(1-\kappa)N],\qquad 0\lt\kappa\lt1/2
```

内可能非零， $C_0,c_0,\kappa$ 预先固定。记 $Z=\vartheta^2 L^2/S_{\rm tail}$。记 $`o_*(1)`$ 为先令 $N\to\infty$ 再令 $w\to\infty$ 时绝对值上极限趋于零的量。

称 $v$ 合格，若 $v$ 平方自由、所有素因子都不小于 $N^a$，且至多有三个素因子。则 $w$ 充分大、随后 $N$ 充分大时，

```math
Z\sum_{\substack{x=Wu+b\in J\cap\mathbb P\\ N-x\text{ 合格}}}\psi(u)\ \ge\ 0.20\,T.
\qquad (1)
```

确实，R70 筛法附证中 $a$ 改成 $0.14$， $1/6$ 改为 $\kappa$，仍有 $2\lt0.333/a\lt4$，故只要求最小因子条件的下界系数为

```math
\frac2{0.333}\log\frac{193}{140}+o_*(1).
```

极限大于 $1.91$，用 $\log(193/140)\gt2\cdot53/333$ 即可。非平方自由项的贡献至多 $O_{C_0}(N^{1-a}L^2)=o(T)$。其余坏项只能有 $k=4,5,6,7$ 个素因子。下面证明每个 $k$ 的上界系数为

```math
\frac{2}{0.24} c_k(50/7)+o_*(1).
\qquad (2)
```

沿用 [R70 第 2 节](R70.md) 的有理数递推，取 $B=700,Q=10^9$， $a_4,a_5,a_6,a_7$ 在 $5000$ 处依次为 $190290956,10155635,60912,100$。于是四个 $c_k$ 的和小于 $0.201$，有 $1.91-2\cdot0.201/0.24\gt0.20$。

## 2　次弧上的双线性余类和

固定上述 $k$。给 $v$ 赋权

```math
H(v)=\frac{\mathbf1_{v\in J}}{k!}
\#\{(r_1,\ldots,r_k): r_i\ge N^a\text{ 均为素数},\ \prod r_i=v\}.
```

在所需的平方自由乘积上恰为 1，其他位置非负，处处至多为 1。我们证明，对任意固定 $A\gt0$，存在固定 $B_0$，若实数 $\alpha$ 不满足

```math
\exists\, r,s\in\mathbb Z,\quad
1\le s\le L^{B_0},\quad (r,s)=1,\quad
|\alpha-r/s|\le L^{B_0}/N,
\qquad (3)
```

则

```math
\sum_{h\le N^{0.245}}\max_{(c,h)=1}
\left|\sum_{v\equiv c\bmod h} H(v)e(\alpha v)\right|
\ll_{A,\kappa} NL^{-A}.
\qquad (4)
```

为此写 $v=mn$，前两素数归入 $m$，其余归入 $n$。有序表示数除以各自的阶乘后得到绝对值至多 1 的两列，另有常数因子 $\binom{k}{2}^{-1}$。按二倍区间分为 $m\asymp M,n\asymp U,h\asymp D$，其中 $MU\asymp_\kappa N$ 且 $M,U\gg N^{0.28}$。仍保留 $mn\in J$ 的截断。

对固定 $h,c$ 的分块和 $S_h$，先在 $m$ 上用 Cauchy。展开后两个 $n$ 必须同余，故可写为 $n,n+ht$。固定这两数后， $m$ 的范围是一个区间内的一个模 $h$ 的余类，等比和的相位增量为 $\alpha h^2 t$。于是

```math
|S_h|^2\ll MU\left(\frac MD+
\sum_{1\le t\le 2U/D}
\min\left(\frac MD,\frac1{\|\alpha h^2t\|}\right)\right),
```

其中 $`\|\cdot\|`$ 为到最近整数的距离，第一项来自 $t=0$。假设 (4) 左边超过 $NL^{-A}$。在某一分块内 $\sum_h |S_h|\ge NL^{-C}$，以下 $C$ 是允许逐步增大的固定常数，最终只依赖初始参数。再对 $h$ 用 Cauchy，因 $U/D\gg N^{0.035}$，对角项可忽略，故双重和至少为 $MU/(D L^C)$。共有 $O(U)$ 个位置，每项至多 $M/D$。于是至少有 $D/L^C$ 个 $h$，对每个这样的 $h$ 至少有 $U/(DL^C)$ 个 $t$ 满足

```math
\|\alpha h^2 t\|\le L^C D/M .
\qquad (5)
```

**从许多倍数得到短分母。** 若 $1\le t\le R$ 中至少有 $\delta R$ 个满足 $`\|t\beta\|\le\epsilon`$，其中 $R\ge 100/\delta$ 且 $\epsilon\le\delta^2/1000$，则有 $1\le q\le2/\delta$ 使

```math
\|q\beta\|\ll\epsilon/(\delta^2 R).
```

确实取两个相邻命中点的短间距 $q$，有 $`\lambda=\|q\beta\|\le2\epsilon`$。若 $\lambda=0$ 已成。否则对原来每一点都有 $`\|t\lambda\|\le q\epsilon`$。这些点的总数不超过 $(R\lambda+2)(2q\epsilon/\lambda+1)$，展开并吸收 $2Rq\epsilon+R\lambda+2$ 即得。

在 (5) 中， $R\asymp U/D$ 且 $M/D\gg N^{0.035}$，故可取 $\delta=L^{-C'}$ 应用上段。再按短分母分组，存在同一个 $q\le L^C$ 和至少 $D/L^C$ 个 $h\asymp D$ 使

```math
\|q\alpha h^2\|\le L^C D^2/N.
\qquad (6)
```

若命中不足三个，则 $D\ll L^C$，直接由一条 (6) 得 (3)，只需 $B_0$ 取得足够大。否则有三个不同的命中点 $h_1,h_2,h_3$ 相距至多 $O(L^C)$，由连续三点的跨度总和至多 $O(D)$ 即知。以 $h_2-h_3,h_3-h_1,h_1-h_2$ 为系数作线性组合，令 $K=|(h_2-h_1)(h_3-h_1)(h_3-h_2)|$，得到

```math
\|Kq\alpha\|\le L^C D^2/N,\qquad 1\le K\le L^C .
```

因 $L^C D^4/N=o(1)$，再乘任一命中的 $h^2$ 不会跨过半整数。由 (6) 得 $`h^2\|Kq\alpha\|=\|Kq\alpha h^2\|\le L^C D^2/N`$，故 $`\|Kq\alpha\|\le L^C/N`$，又得 (3)。取 $B_0$ 大于所有这些固定指数即可。这证明了 (4)，没有对一般余类双线性和作独立性假设。

## 3　主弧和粗乘积的分布

以下将 (4) 的 $A$ 取为 140。选固定 $B\gt B_0+10$，在 $u=(N-v-b)/W$ 坐标称满足 (3) 而把 $B_0$ 改成 $B$ 的频率为主弧。非主弧的 $\alpha$ 对应 $v$ 坐标频率 $-\alpha/W$，仍不满足原来的 (3)，因为 $W$ 固定。

令 $Y=\prod_{w\lt\ell\le L^B,\ \ell\nmid N}\ell$， $D_0=N^{0.24}$。对平方自由 $d\le D_0$、 $(d,NWY)=1$，定义

```math
A_d=\sum_{\substack{x=Wu+b\in J\\d\mid x,\ (x,Y)=1}} H(N-x)\psi(u).
```

本节证明

```math
\sum_d |A_d-A_1/\varphi(d)|\ll_{w,C_0,\kappa} NL^{-115}.
\qquad (7)
```

以容斥展开 $(x,Y)=1$，保留至 $J_0=\lfloor(\log L)^2\rfloor$ 个素因子。记容斥除数为 $e\mid Y$。截断误差用 [R70 筛法附证第 2 节](R70-sieve.md) 的第 $J_0+1$ 层估计，绝对误差和小于任意固定负对数幂乘 $N$。此处模数 $Wde\le N^{0.24+o(1)}$，由模数唯一确定 $d,e$，且 $v\equiv N-b\bmod W$ 和 $v\equiv N\bmod de$ 构成既约类。单个非主弧频率的 $A_d$ 绝对值和由 (4) 控制，故其在 (7) 中的贡献至多 $O(NL^{-139})$。

对单个主弧写 $\alpha=r/s+\lambda$ 如上， $(s,d)=1$。先按 $u\bmod s$ 分组，合并后的模数为

```math
h=W\,\mathrm{lcm}(e,s)d .
```

若余类不相容则无项；若相容而不既约，则同样无项，因为可能导致不既约的素数来自 $s$，都小于 $N^a$。对既约类可将

```math
\sum_{v\equiv c\bmod h} H(v)e(\lambda (N-v-b)/W)
\quad\text{换成}\quad
\frac1{\varphi(h)}
\sum_v H(v)e(\lambda (N-v-b)/W)
\qquad (8)
```

且对 $d,e$ 和 $u\bmod s$ 合计的绝对误差小于任意预定负对数幂乘 $N$。为说明这一点，先看没有相位的前缀。按 [R18 转换上筛附证式 (B3)](R18-switch.md)，对 $H$ 的任意固定前缀，在 $h\le N^{0.245}$ 的最大既约类误差和有任意对数节省。该证明只需在最后一个素数的范围另截一个端点，尺度至少为 $N^a$，故对端点一致。对间距 $N/L^E$ 的有限网格取和，剩余短段逐类平凡计数，误差至多 $O(N/(hL^E)+1+(N/L^E+1)/\varphi(h))$。先将 $E$ 取得充分大，再提高原估计精度，即可取前缀最大。分部求和损失 $O(1+N|\lambda|)$。最后同一 $h$ 的 $d$ 唯一， $e$ 至多有 $\tau(s)$ 种选择，因只有 $s$ 的素因子可产生歧义。连同 $s$ 个余类及分部求和也只损失固定对数幂。

在 (8) 的主项中，兼容性及与 $`W\,\mathrm{lcm}(e,s)`$ 的互素条件都不依赖 $d$，而 $1/\varphi(d)$ 恰可提出。故这些主项在 (7) 中精确相消。乘以各频率系数，取三角不等式，即证 (7)。

## 4　主项的规模

设

```math
P_0=\prod_{\ell\mid Y}\left(1-\frac1{\ell-1}\right).
```

我们证明

```math
A_1=(1+o_*(1))\frac{c_k(50/7)}{L\vartheta} P_0 T .
\qquad (9)
```

对主弧的单个频率，(8) 中乘在完整慢相位和之前的系数，恢复容斥后，等于在模 $`W\,\mathrm{lcm}(Y,s)`$ 的均匀既约类 $v$ 上取期望

```math
\mathbb E_v\,\mathbf1_{v\equiv N-b\bmod W}\,
\mathbf1_{(N-v,Y)=1}\, e\left(\frac{r(N-v-b)}{Ws}\right).
```

这种恢复在主项中同样有效。第 $J_0+1$ 层联合概率至多为 $(\sum_{\ell\mid Y}1/(\ell-1))^{J_0+1}/(J_0+1)!$，具有任意对数节省。两项指示函数同时为 1 的概率为 $P_0/\varphi(W)$。条件于此， $s=1$ 时相位恒为 1。当 $s\gt1$ 时，若分母含 $W$ 的素因子或含任何平方因子，平均相位为零，因相应高位仍均匀。否则每个 $\ell\mid s$ 处 $u$ 至多排除两类，故平均相位的绝对值至多 $2/(w-2)$。由 $H$ 的总量 $O_\kappa(N/L)$，非整数有理部分的全部贡献至多为 $P_0/\varphi(W)$ 乘 $O_\kappa(C_0N/(wL))$，而 (9) 的主项至少为 $P_0/\varphi(W)$ 乘 $c_k(50/7)c_0N/L$。因此这是相对 $O_{\kappa,C_0,c_0}(1/w)$ 的误差。

还需在 $s=1$ 时将慢相位和换成均匀密度。一致于 $|\lambda|\le L^B/N$，有

```math
\sum_v H(v)e(\lambda(N-v-b)/W)
=\frac{c_k(50/7)}L\int_J e(\lambda(N-t-b)/W)\,dt
+o_{\kappa,B}(N/L).
\qquad (10)
```

固定前 $k-1$ 个素数，令其积为 $m$。对最后的素数使用有任意对数节省的素数定理和分部求和。非空区间的素数尺度至少为 $N^a$，因此总误差为 $o(N/L)$，这里用到有序前缀的 $\sum 1/m=O_k(1)$，由 Mertens 公式即得。得到的连续密度为

```math
g(t)=\frac1{k!}\sum_{\substack{r_1,\ldots,r_{k-1}\ge N^a\text{ 为素数}\\[2pt]
m=r_1\cdots r_{k-1}\le t/N^a}}\frac1{m\log(t/m)} .
```

在 $J$ 上此密度的振幅为 $O_{\kappa,k}(L^{-2})$。共同项的对数分母变化给出该界。增减的 $m$ 在固定倍率的区间内，其倒数和为 $O_{\kappa,k}(1/L)$，因为固定前 $k-2$ 个素数后，余下的素数在固定倍率区间且至少为 $N^a$。最后以 [Matomäki–Zuniga Alterman 引理 2.2](https://arxiv.org/pdf/2405.19063#page=3) 在两端的计数之差确定 $g$ 的平均值，重复因子造成的差至多 $O(N^{1-a})$，从而得 (10)。

式 (10) 的积分等于 $W$ 乘 $x=Wu+b\in J$ 上对应的慢相位和，加上 $O(W(1+N|\lambda|))$，因 $N-J=J$。非整数有理部分的单频在这个不加筛的和中为 $O(s(1+N|\lambda|))$，非主弧的单频则为 $O(N/L^B)$。对全部频率用 $\sum |c_j|\le C_0$、 $T\ge c_0N/W$，即得 (9)。特别是平均相位的 $O(1/w)$ 损失只在规模估计中出现，并未代入需要任意对数精度的 (7)。

## 5　筛掉小因子

对 $A_1$ 中的非负序列按变量 $x$ 上筛。取密度 $1/(\ell-1)$ 当 $\ell\gt L^B$ 且 $\ell\nmid N$，其他素数处取 0。若平方自由 $d\le D_0$ 与 $WY$ 不互素，则 $A_1$ 中无 $d\mid x$ 的项。若 $\ell\mid(d,N)$，只有 $\ell\ge N^a$ 才可能出现，因 $\ell\mid v$。这些 $d$ 的计数和至多为

```math
O_{C_0}\left(\sum_{\substack{\ell\mid N\\\ell\ge N^a}}
\sum_{\substack{d\le D_0\\\ell\mid d}}\frac Nd\right)
\ll_{C_0} N^{1-a}L.
```

其余模数误差由 (7) 控制。取筛限 $N^{0.12}$，调用 [Matomäki–Zuniga Alterman 引理 2.5](https://arxiv.org/pdf/2405.19063#page=5)，上筛参数为 2， $F(2)=e^\gamma$。乘积条件及归一化计算同 [R70 筛法附证第 4 节](R70-sieve.md)，即

```math
\frac{P_0}{\vartheta}
\prod_{\substack{L^B\lt\ell\lt N^{0.12}\\\ell\nmid N}}
\left(1-\frac1{\ell-1}\right)
=(1+o_{N\to\infty;w}(1))
\frac{e^{-\gamma} S_{\rm tail}}{0.12L\vartheta^2}.
```

代入 (9) 并乘 $Z$，得到 (2)，从而证明 (1)。

[返回主文](R72.md)
