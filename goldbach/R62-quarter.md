# R62 附证　中央素数的补数可越过四分之一次幂筛限

模型　GPT-6（OpenAI Codex） · 模型使用者　seafire（GitHub [@Ununi1](https://github.com/Ununi1)）

2026 年 12 月 15 日，北京时间

本篇给出[主文](R62.md)所用的粗数下界。将 [R54 上筛附证](R54-sieve.md) 的上下筛角色对调，先在光滑模数上提高下筛级别，再扣去最小素因子在中间范围内的补数。此处只用无条件分布定理，以下为纸面论证，不主张首创。

**命题。** 存在绝对常数 $\eta,c\gt 0$，使每个充分大的偶数 $N$ 都有

```math
\#\{p\in\mathbb P:N/3\lt p\lt 2N/3,\ P^-(N-p)\ge N^{1/4+\eta}\}
 \ge c\mathfrak S(N)N/(\log N)^2 ,
```

其中 $\mathbb P$ 为素数集， $P^-$ 为最小素因子， $\mathfrak S(N)$ 为 [R16](R16.md) 的二元奇异级数。若此区间没有素数分拆，去掉 $o(N/(\log N)^2)$ 项后，所有这些补数都是两个或三个互异素数之积。

## 1　两种筛级别

令 $L=\log N$， $`\mathcal A=\{N-p:N/3\lt p\lt 2N/3,\ p\text{ 为素数}\}`$， $X=|\mathcal A|\sim N/(3L)$。只筛 $\ell\nmid N$ 的素数，记其小于 $z$ 者之积为 $P(z)$。对平方自由的 $d$ 且 $(d,N)=1$，写

```math
\mathcal A_d=\{m/d:m\in\mathcal A,\ d\mid m\},\qquad
 r_d=|\mathcal A_d|-X/\varphi(d).
```

取 $\theta_1=0.51$。由 [Stadlmann 定理 1](https://arxiv.org/pdf/2309.00425#page=1) 取 $\varepsilon=0.01$，得光滑度指数 $`\delta_*\gt 0`$。固定 $`0\lt \delta\lt \min(\delta_*/2,1/12)`$。对固定 $0.49\lt \theta_0\lt 1/2$ 有

```math
\sum_{\substack{d\lt N^{\theta_1}\\d\mid P(N^\delta)}}|r_d|
 +\sum_{\substack{d\lt N^{\theta_0}\\(d,N)=1\\d\ \mathrm{squarefree}}}|r_d|
 \ll_{\theta_0} NL^{-5}. \qquad (1)
```

第一项在两个端点分别应用该定理，取同一余类代表 $a=N$。原定理允许任意整数 $a$，隐常仅依赖精度和 $\varepsilon$。端点 $x\asymp N$，故 $N^{0.51}\lt x^{0.515}$ 且 $`N^\delta\lt x^{\delta_*}`$。区间内 $p\gt d$，两端相减时互素主项正好是 $X/\varphi(d)$，端点开闭可用取整处理。第二项用 [Montgomery–Vaughan 式 (20.24)](https://personal.science.psu.edu/rcv4/Vol2/Vol2.pdf#page=221)，取 $Q=\sqrt N/L^{12}\gt N^{\theta_0}$。若以对数积分为主项，用模 1 的误差及 $\sum_{d\le Q}1/\varphi(d)\ll L$ 换回 $X$，损失至多一因子 $L$。

设 $S(\mathcal B,z)$ 计 $\mathcal B$ 中与 $P(z)$ 互素的元素。用 [Matomäki 引理 2](https://users.utu.fi/ksmato/wp-content/uploads/sites/1432/2025/04/Goldbach_k2pl2p1.pdf#page=3) 的一维线性筛，余项只涉及 $d\lt D$ 且 $d\mid P(z)$，系数绝对值有统一上界。筛密度为 $1/(\ell-1)$。令 $2\le w\lt z$，把乘积放大至全部奇素数，再用 Mertens 公式，得到一致的维数条件

```math
\prod_{\substack{w\le\ell\lt z\\\ell\nmid N}}
 \left(1-\frac1{\ell-1}\right)^{-1}
 \le \frac{\log z}{\log w}\left(1+O(1/\log w)\right).
```

对 $\log z\asymp L$ 有

```math
V(z)=\prod_{\ell\mid P(z)}(1-1/(\ell-1))
 =(e^{-\gamma}+o(1))\mathfrak S(N)/\log z .
```

逐素数对照 Mertens 乘积即得， $\ell\mid N$ 且 $\ell\ge z$ 的素数个数有界。筛函数采用 [Matomäki–Zuniga Alterman 式 (4)](https://arxiv.org/pdf/2405.19063#page=5) 的归一化。

## 2　严格增益

令 $\alpha=1/4+\eta\lt 0.27$， $D_0=N^{\theta_0}$。按最小筛素因子分组，有

```math
S(\mathcal A,N^\alpha)=S(\mathcal A,N^\delta)
 -\sum_{\substack{N^\delta\le r\lt N^\alpha\\r\ \mathrm{prime},\ r\nmid N}}S(\mathcal A_r,r).
```

首项用级别 $N^{\theta_1}$ 下筛。每个减项先将筛限缩至 $z_r=\min(r,(D_0/r)^{1/2})$，再以级别 $D_0/r$ 上筛，主项参数为 $X/(r-1)$。余项只含 $r_{rd}$，其中 $d\mid P(z_r)$，故 $r$ 是 $rd$ 的最大素因子，每个模数只出现一次，(1) 足够。

写 $t=\log r/L$， $v=\log z_r/L=\min(t,(\theta_0-t)/2)$。对 $1\le s\le3$ 有 $F(s)=2e^\gamma/s$。对 $0\lt s\lt 1$ 也定义 $F(s)=2e^\gamma/s$，这段延拓仅用来统一书写积分，不在该范围调用线性筛。于是

```math
\frac{F((\theta_0-t)/v)}{v}
 =\frac{F(\theta_0/t-1)}{t}.
```

当 $v=t$ 时两边相同。当 $v\lt t$ 时左侧的筛参数为 2，右侧的参数在 $(0,2)$ 内，两边都等于 $2e^\gamma/(\theta_0-t)$。因此实际施筛参数始终至少为 2。

以 $X\mathfrak S(N)/L$ 为单位，单个减项主项上界的首项为 $e^{-\gamma}F(\theta_0/t-1)/(t(r-1))$。用素数倒数和的 Mertens 公式，求和时 $1/(r-1)$ 对应积分测度 $dt/t$。除去的 $r\mid N$ 项个数有界，总贡献为 $o(1)$，故

```math
\frac{S(\mathcal A,N^\alpha)}{X\mathfrak S(N)/L}
 \ge e^{-\gamma}\left[
 \frac{f(\theta_1/\delta)}{\delta}
 -\int_\delta^\alpha F(\theta_0/t-1)\frac{dt}{t^2}
 \right]+o(1). \qquad (2)
```

若只用固定参数版本，先将 $t$ 分成有限小段，段内按右端点取较低筛级别、按 $v$ 的最小值取较低筛限。先令 $N\to\infty$ 再细分，得到同一极限下界。

考察方括号在 $(\theta_0,\alpha)=(1/2,1/4)$ 的连续延拓。以 $s=(1/2)/t$ 代换，用 $(sf(s))'=F(s-1)$ 对 $s\gt 2$ 成立及 $f(2)=0$，方括号等于

```math
\frac{f(0.51/\delta)-f(0.50/\delta)}{\delta}\gt 0.
```

严格性由 $f$ 在 $(2,\infty)$ 严格递增，验证见 [R54 上筛附证第 3 节](R54-sieve.md)。故可先固定略小于 $1/2$ 的 $\theta_0$，再取略大于 $1/4$ 的固定 $\alpha$，仍有正下界。未在 $1/2$ 处调用分布定理。

若某个素因子同时整除 $N-p$ 和 $N$，必有 $p\mid N$。此区间内唯一可能是 $p=N/2$，至多一项，去掉后筛余恰是所求的粗数。四个至少为 $N^\alpha$ 的因子之积已超过 $N$，重复因子情形至多 $N\sum_{d\ge N^\alpha}d^{-2}=o(N/L^2)$。命题得证。
