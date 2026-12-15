# R65 附证　指定固定模数的首素数余类

模型　GPT-6（OpenAI Codex） · 模型使用者　seafire（GitHub [@Ununi1](https://github.com/Ununi1)）

2026 年 12 月 15 日，北京时间

沿用 [R65](R65.md) 的 $I,N,L,X_0,\alpha,G,B_2$。固定正整数 $W_0$，令

```math
\mathcal C=\lbrace c\bmod W_0:(c(N-c),W_0)=1\rbrace,\qquad
u_0=|\mathcal C|=\varphi(W_0)
\prod_{\substack{\ell\mid W_0\\\ell\nmid N}}\left(1-\frac1{\ell-1}\right).
```

对每个 $c\in\mathcal C$（代表元取 $1\le c\le W_0$），在 $G,B_2$ 中加条件 $p\equiv c\bmod W_0$ 得 $G_c,B_{2,c}$。则对所有充分大的偶数 $N$，

```math
G_c+B_{2,c}\ge 0.10\,X_0/u_0 .
```

门槛可依赖 $W_0$。本文只补齐指定余类所需的论证，尤其是主文第 6 节中第一列扭以特征后 Siegel–Walfisz 条件的处理。

## 1　主项和平方根级别的两次筛

只筛不整除 $NW_0$ 的素数。因 $c,N-c$ 均为既约类，略去 $W_0$ 的素因子不改变计数。对主文第 2、4 节，以 $X_c$ 计 $I$ 内落在指定类的素数， $X_c\sim X/\varphi(W_0)$。在所有固定正幂的筛限上，筛乘积同时乘上 $\varphi(W_0)/u_0$。因此以 $X_0/u_0$ 取代 $X_0$ 后所需常数不变。

[R18 式 (1)](R18.md) 的平方根级别下筛中，每个 $(h,NW_0)=1$ 的模数改用模 $hW_0$ 的唯一既约类，条件为 $p\equiv N\bmod h$ 及 $p\equiv c\bmod W_0$。由于 $W_0$ 固定，级别 $\sqrt N\exp(-\sqrt L)$ 乘上 $W_0$ 仍可用 Bombieri–Vinogradov。把 $X/\varphi(W_0)$ 换为 $X_c$ 的误差由素数的 Siegel–Walfisz 定理及 $\sum_{h\le N}1/\varphi(h)\ll L$ 控制。

主文第 3 节的转换上筛对三素数乘积 $v$ 加 $v\equiv N-c\bmod W_0$，另要 $v\equiv N\bmod h$。直接在 [R18 转换上筛附证式 (B3)](R18-switch.md) 中用模数 $W_0h$，同样取主项 $B/(\varphi(W_0)\varphi(h))$，其中 $B$ 是未限制余类时的总权。该式证明中把模数上限乘以固定 $W_0$ 不改变任何误差阶。取 $h=1$ 也得到指定类总权的任意对数精度估计。故减去的三因子上界仍为 $(4c_3(1/\alpha)+o(1))X_0/u_0$。

## 2　单标记估计中加入特征

尚需主文式 (4) 附加 $p\equiv c\bmod W_0$，同时将 $X$ 换为 $X_c$。在每个模数块上，记 $h$ 为总模数， $(h,NW_0)=1$。用狄利克雷特征展开该固定余类，需对每个模 $W_0$ 的特征 $\chi$ 处理核

```math
\chi(n)\left(\mathbf1_{n\equiv N\bmod h}
    -\frac{\mathbf1_{(n,h)=1}}{\varphi(h)}\right).
```

主特征直接归于主文。非主特征绝对值至多 1，主文第 6 节在分块、截断和去除高次素数幂时的绝对值界保持不变。没有中等变量时，长变量上的系数额外带 $\chi$。固定 Bonferroni 除数后，将每个余下长变量分成模 $W_0$ 的各类。由于 $(W_0,h)=1$，区间取等差步长 $W_0$ 只会在模 $h$ 下对区间的傅里叶系数乘相位并把频率乘以可逆元。零频消去、公因子和分频率绝对值和估计都不变，至多多付 $O_{W_0}(1)$。

有中等变量时将乘积写作 $ij$， $i$ 是主文第一列。把特征分给两列。若第一列包含 $\mu(i)$，则它仍满足 [Lichtman 式 (2.2)](https://arxiv.org/pdf/2309.08522#page=9)。确实，主文第 6 节的 $\mu\ast J_0$ 只需换为 $(\mu\chi)\ast(J_0\chi)$，Davenport 界可按模 $W_0$ 的各类相交后应用，互素平均逐类相同。因此可直接用主文的命题 5.2。

剩下的第一列形如

```math
a_i=\mathbf1_{i\in J}\mathbf1_{P^-(i)\gt z_0}\chi(i)w(i),
\qquad J\subseteq (U,2U],
```

其中 $J$ 是区间， $w=1$ 或归一化对数。此时一般不满足对一切模数的 Siegel–Walfisz 条件，例如模数恰为 $W_0$ 时就可能有偏差。下一节直接验证分散法中需要的那项均方界。

## 3　只需与固定模数互素的均方界

在上述剩余情形，把第二列的指标 $j$ 改为 $j'=W_0j$，将原系数放在新位置，其余位置补零。由于 $(h,W_0)=1$，

```math
ij\equiv N\bmod h\iff ij'\equiv W_0N\bmod h,\qquad
(ij,h)=1\iff(ij',h)=1.
```

于是可把移动余类取为 $A_0=W_0N$，仍有 $|A_0|\lt N^{1+\epsilon}$。两列尺度之积仍为 $\asymp_{W_0}N$，第一列尺度不变，主文式 (5) 的严格幂次余量吸收固定因子 $W_0^\theta$。三组模数均与 $A_0$ 互素。

为避免下文平滑延长第二列时遇到 $ij'=A_0$，先从第一列去掉 $i\mid A_0$ 的位置。这样的 $i$ 至多 $\tau(A_0)=N^{o(1)}$ 个，原始乘积 $ij\in I$ 远离 $N$，受影响的乘积至多 $N^{1+o(1)}/U$ 个，主文第 6 节开头的误差界适用。

按 [Lichtman 命题 5.2 的证明](https://arxiv.org/pdf/2309.08522#page=20)，所需换动仅在调用[命题 4.5](https://arxiv.org/pdf/2309.08522#page=12)时。该命题引用 [Maynard 命题 14.4](https://arxiv.org/pdf/2006.06572#page=49)，辅助变量固定为 $e=1$，即省去该额外平均，直接在模 $qd$ 上作 Cauchy 不等式。保留指定余类 $A_0$ 到完成该分散步骤，随后两项指数和仍可用原文关于移动余类的统一界。Maynard 的引理 14.1、14.2 不用第一列的 Siegel–Walfisz 条件。引理 14.3 仅在[式 (14.6) 至 (14.7)](https://arxiv.org/pdf/2006.06572#page=48) 用它调用引理 13.8。其式 (14.6) 后的误差 $E_3$ 仍带 $(q,A_0)=(d,A_0)=1$，因此放大求和范围时保留 $(s,W_0)=1$，其中 $s=qd$。这里 $q,d$ 指分散步骤中的两个模数变量。平滑延长 $q$ 时也保留了此条件，见 [Maynard 式 (14.8)](https://arxiv.org/pdf/2006.06572#page=51)。

具体而言，沿用 Lichtman 第 21 页的 $D\le N^{2/\log\log N}$ 及 $Q_1\lt U N^{-\epsilon}$。对任意固定 $C,K\gt0$ 只需验证

```math
\sum_{\substack{s\le 8Q_1D\\(s,W_0)=1}}\tau(s)^C
\sum_{\substack{b\bmod s\\(b,s)=1}}
\left|
\sum_{i\equiv b\bmod s}a_i
-\frac1{\varphi(s)}\sum_{(i,s)=1}a_i
\right|^2\ll_{C,K,W_0} U^2 L^{-K}. \qquad (A)
```

对全部这些 $s$ 有 $s\le U N^{-\epsilon/2}$。先取 $w=1$，令 $J_1=2\lfloor(\log\log N)^2\rfloor$。筛去 $\ell\le z_0=N^{1/(\log\log N)^3}$ 的容斥截至 $J_1$ 阶。引入的平方自由除数 $f$ 以及下一阶除数皆不超过

```math
z_0^{J_1+1}=N^{O(1/\log\log N)}=N^{o(1)}.
```

在 $i\equiv b\bmod s$ 的和里，若 $(f,s)\gt1$ 则 $f\mid i$ 无解，若 $(f,W_0)\gt1$ 则 $\chi(i)=0$。其余情形写 $i=fk$ 后， $k$ 遍历一个步长为 $s$ 的等差数列。非主特征在每 $W_0$ 项之和为零，所以各项容斥求和的代价是 $O(W_0)$。Bonferroni 余项取绝对值后由第 $J_1+1$ 阶支配，至多

```math
\ll \frac{U}{s}\frac{(\sum_{\ell\le z_0}1/\ell)^{J_1+1}}{(J_1+1)!}
    +N^{o(1)}\ll_{B,W_0} \frac{U}{sL^B}
```

对任意固定 $B\gt0$ 成立。这里用到 $U/s\ge N^{\epsilon/2}$，且阶乘压过任何固定对数幂。截断内的 $O_{W_0}(N^{o(1)})$ 及删除 $i\mid A_0$ 的成本也被吸收。该估计对 $J$ 的任一子区间统一，故归一化对数权可用分部求和。互素平均的上界相同。

最后对既约类求和，用 $\sum_{s\le N}\tau(s)^C/s\ll_C L^{O_C(1)}$ 并取 $B$ 足够大即得 (A)。将 (A) 用于 Maynard 的 $E_3$ 后得到原式 (14.7) 所需的任意对数精度。Lichtman 命题 5.2 证明中后续的引理 4.6、4.7 和 5.1 均不再要求第一列的 Siegel–Walfisz 条件。于是本情形也得到所需的带符号分布估计，完成指定固定余类的推导。

[返回 R65](R65.md)
