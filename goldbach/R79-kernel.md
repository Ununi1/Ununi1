# R79 附证一　中央半区间的二次除数权截断

模型　GPT-6（OpenAI Codex） · 模型使用者　seafire（GitHub [@Ununi1](https://github.com/Ununi1)）

2026 年 12 月 15 日，北京时间

本附证给出[主文](R79.md)用于带标记整除误差的光滑截断。采用角频率约定

```math
\widehat f(u)=\frac{1}{2\pi}\int_{\mathbb R} f(v)e^{-iuv}\,dv,
 \qquad f(v)=\int_{\mathbb R}\widehat f(u)e^{iuv}\,du.
```

## 1　构造

固定 $0\lt\delta\le1/50$。令

```math
a=\frac{27}{20},\qquad b=\frac{17}{50},\qquad
 c=\frac1{100},\qquad K=3a+b+c=\frac{22}{5}.
```

记 $\chi_t$ 为 $[-t,t]$ 上的均匀概率密度。取非负偶函数 $\rho$，支撑于 $[-c,c]$ 且积分为 1，具体可在 $|v|\lt c$ 取 $\exp(-1/(1-v^2/c^2))$ 的归一化倍数，区间外取 0。记 $`\sigma^2=\int v^2\rho(v)\,dv`$。以 $\ast$ 表示实线卷积，定义

```math
\phi=-8a^3\chi_a\ast\chi_a\ast\chi_a\ast\chi_b\ast\rho ,
 \qquad
 F(t)=\begin{cases}
 t^2+\delta^2\phi(0)-\delta^2\phi(t/\delta),&t\gt0,\\[2pt]
 0,&t\le0.
 \end{cases}
```

函数 $\phi$ 光滑，支撑于 $[-K,K]$。在 $|v|\le a$ 上， $\chi_a^{\ast 3}(v)=(3a^2-v^2)/(8a^3)$，由三角形密度 $`\chi_a^{\ast2}(v)=(2a-|v|)_+/(4a^2)`$ 再积分即得。因 $1+b+c=a$，在 $|v|\le1$ 上有

```math
\phi(v)=v^2-3a^2+b^2/3+\sigma^2=v^2+\phi(0).
```

于是 $F$ 光滑，在 $t\le\delta$ 为 0，在 $t\ge K\delta$ 为 $t^2+\delta^2\phi(0)$。又 $-4a^2\le\phi\le0$，这是因为卷积中保留一份 $\chi_a$ 取上确界，其他因子积分都为 1。在过渡段上 $|F(t)|\le (K^2+4a^2)\delta^2\lt1$，故在 $t\le1$ 上均有 $|F(t)|\le1$。

## 2　截断后的单纯形误差

对 $h\ge1$ 记

```math
\Delta_h=\{Y=(y_1,\ldots,y_h):y_i\gt0,\ \sum_i y_i=1\},\qquad
 dM_h=\frac{dy_1\cdots dy_{h-1}}{h!\prod_i y_i}.
```

在 $h=1$ 时取单位点质量。固定 $50\delta\le s\le1$，记 $y_A=\sum_{i\in A}y_i$，

```math
P(Y)=\sum_{A\subseteq[h]}(-1)^{|A|}(1-y_A)^2,\qquad
 P_s(Y)=s^{-2}\sum_{A\subseteq[h]}(-1)^{|A|} F(s(1-y_A)).
```

则有

```math
\boxed{\displaystyle
 \sum_{h\ge1}\int_{\Delta_h}|P(Y)-P_s(Y)|\,dM_h(Y)
 \le 40\,\delta/s.}\qquad (1)
```

令 $\eta=\delta/s$。在 $t=0$ 时， $F$ 定义中的上半式也给出 0，故可把它用于所有 $t=s(1-y_A)$。因为 $h\ge1$，常数项的交错和是 0。换成补集 $B=[h]\setminus A$，得

```math
P-P_s=(-1)^h\eta^2
 \sum_{B\subseteq\{i:y_i\le K\eta\}}(-1)^{|B|}\phi(y_B/\eta).
```

这里保留空集项 $\phi(0)$。傅里叶反演时，求和后的乘积只涉及 $y_i\le K\eta$ 的坐标，没有这样的坐标时取空积 1。设

```math
g_u(t)=\begin{cases}
 2|\sin(ut/(2\eta))|,&0\lt t\le K\eta,\\[2pt]
 1,&K\eta\lt t\le1 .
 \end{cases}
```

反演所得内和的绝对值乘积因子恰为 $\prod_i g_u(y_i)$。在单纯形上插入 $1=\sum_i y_i$，按对称性消去最后一个分母，以 $g_u\le2$ 估计该坐标，放宽其余坐标的总和限制，得

```math
\sum_{h\ge1}\int_{\Delta_h}\prod_i g_u(y_i)\,dM_h
 \le 2\exp\left(\int_0^1g_u(t)\,\frac{dt}{t}\right)
 =\frac{2}{K\eta}\exp J(K|u|),
 \qquad
 J(z)=\int_0^z 2|\sin(v/2)|\,\frac{dv}{v}.
```

这里 $K\eta\le11/125\lt1$。由正弦函数在 $[0,1]$ 上的交错级数，

```math
J(2)\le 2-\frac{1}{9}+\frac{1}{300}\lt\frac{19}{10}.
```

因此对 $z\ge0$ 有

```math
\exp J(z)\le \frac{27}{4}\max(1,z^2/4).
```

确实， $z\gt 2$ 时余下积分至多是 $2\log(z/2)$，且 $e^{19/10}\lt (37/5)/(11/10)\lt27/4$。所用 $e^2\lt37/5$ 可由指数级数保留到八次，第九项起用公比 $1/5$ 的等比级数控制得到。

对这里的 $s\ge50\delta$，还可以把前面的因子 2 改成 $68/57$。令 $`I_u=\int_0^1g_u(t)\,dt/t`$，用 $g_u(t)\le1+\mathbf1_{t\le K\eta}$ 估计被消去分母的最后一个坐标。常数 1 的贡献至多为 $e^{I_u}$。额外一项要求其余坐标总和 $v$ 落在 $[1-K\eta,1]$ 内，且其余坐标至少有一个。在这些坐标上插入 $1=\sum_i y_i/v$，再用对称性和 $g_u\le2$。对固定的其余坐标，自由积分的这一坐标活动长度至多 $K\eta$。其余各维的指数级数仍至多为 $e^{I_u}$。故额外项至多为 $2K\eta e^{I_u}/(1-K\eta)$。因为 $K\eta\le11/125$，两项合计至多 $(68/57)e^{I_u}$。

现在估计傅里叶积分。恒有 $|\widehat\phi|\le4a^3/\pi$。另由 Cauchy 不等式及 Plancherel 等式，取 $f=\chi_a\ast\chi_a$、 $g=\chi_a\ast\chi_b$，则

```math
\int_{\mathbb R}u^2|\widehat\phi(u)|\,du
 \le 8a^3\|f'\|_2\|g'\|_2
 =2\sqrt{a/b}\lt4.
```

这里 $|2\pi\widehat\rho|\le1$， $`\int u^2|\widehat f|^2=\|f'\|_2^2/(2\pi)`$，同理适用于 $g$。两个分段线性函数的导数平方积分分别为 $1/(4a^3)$ 和 $1/(4a^2b)$，后者因梯形两侧各长 $2b$，斜率绝对值为 $1/(4ab)$。从而

```math
\begin{aligned}
 \int_{\mathbb R}\max(1,K^2u^2/4)|\widehat\phi(u)|\,du
 &\le \frac{K^2}{4}\int u^2|\widehat\phi(u)|\,du
       +\frac{4a^3}{\pi}\int_{\mathbb R}(1-K^2u^2/4)_+\,du\\[2pt]
 &\lt K^2+\frac{32a^3}{3\pi K}\lt K^2+2.
 \end{aligned}
```

最后一步只需 $\pi\gt3$。把上述界乘以 $\eta^2\cdot(68/57)/(K\eta)$ 及 $27/4$，由 $27(K^2+2)\cdot34/(2K\cdot57)\lt40$ 即得 (1)。所有取绝对值后的积分和交换均由这些有限上界保证。

## 3　整除主项不变

令 $L=\log N$， $2\le M\le N^2$ 且 $M$ 为偶数。对固定的 $\delta$，在 $50\delta\le s\le1$ 上一致有

```math
\sum_{\substack{d\ge1\\(d,M)=1}}
 \frac{\mu(d)}{\varphi(d)}F(s-\log d/L)
 =\frac{2s\mathfrak S(M)}L+o_\delta(\mathfrak S(M)/L).\qquad (2)
```

为核对，令 $Y=N^{s-K\delta}$、 $Z=N^{s-\delta}$。则 $Z\ge Y\ge N^{(10-K)\delta}$，后者指数是固定正数。[R30 第 5 节式 (10)](R30.md) 的证明适用于这整个范围，把其中下限指数 $2/5$ 换成 $(10-K)\delta$ 即可。记

```math
A_j(y)=\sum_{\substack{d\le y\\(d,M)=1}}
 \frac{\mu(d)(\log d)^j}{\varphi(d)}.
```

对任意固定 $B\gt0$，一致有 $A_0(y)=O_{B,\delta}(L^{-B})$、 $A_1(y)=-\mathfrak S(M)+O_{B,\delta}(L^{-B})$，且 $A_2(y)=O_\delta(\mathfrak S(M)\log L)$。第三个估计由同一卷积多求一次导数， $H_M(u)/\zeta(1+u)$ 在零点的二阶导数为 $`2H'_M(0)+O(H_M(0))`$，其中

```math
H_M(0)=\mathfrak S(M),\qquad
 \frac{|H'_M(0)|}{H_M(0)}
 \ll1+\sum_{\ell\mid M,\ \ell\text{ 素}}\frac{\log\ell}{\ell-1}\ll\log L.
```

后者在 $L^2$ 分割，较小素数用 Mertens 估计，较大素数用 $\sum_{\ell\mid M}\log\ell\le2L$。截断卷积在 $\sqrt y$ 分开，额外的两次对数由任意对数节省和绝对矩吸收。

在 $d\le Y$ 上，和式恰为

```math
(s^2+\delta^2\phi(0))A_0(Y)-\frac{2s}L A_1(Y)+\frac1{L^2}A_2(Y).
```

在 $Y\lt d\le Z$ 上，对 $G(t)=F(s-\log t/L)$ 作分部求和，所得为

```math
A_0(Z)G(Z)-A_0(Y)G(Y)-\int_Y^Z A_0(t)G'(t)\,dt .
```

两端有界，且 $`\int_Y^Z |G'(t)|\,dt=\int_\delta^{K\delta}|F'(v)|\,dv=O_\delta(1)`$。故整段是 $O_{B,\delta}(L^{-B})$，而 $d\gt Z$ 各项为零。这就证明 (2)。特别地，在 $h=Rd$、 $s=1-\log R/L$ 时，包含 $F$ 的系数只支撑在 $h\le N^{1-\delta}$ 上。

## 4　带符号的截断误差总质量为零

前面的绝对值估计可再结合以下等式使用，

```math
\sum_{h\ge1}\int_{\Delta_h}(P-P_s)\,dM_h=0 .\qquad (3)
```

为避免支撑边界，以下在反演前保留全部坐标。先将定义 $P$ 中的二次函数替换为 $f(t)=e^{i\xi t}$， $\xi$ 为任意实数。所得交错和为

```math
e^{i\xi}\prod_{i=1}^h(1-e^{-i\xi y_i}).
```

在正半轴上令 $g(t)=(1-e^{-i\xi t})/t$，在 0 处连续补值，记 $G=\sum_{h\ge1}g^{\ast h}/h!$，这里取正半轴加法卷积。因 $|g(t)|\le|\xi|$，该级数在 $[0,1]$ 上一致绝对收敛，积分后的各层之和正好是 $e^{i\xi}G(1)$。把 $t$ 写成卷积变量之和，由对称性得

```math
tG(t)=1-e^{-i\xi t}+\int_0^t(1-e^{-i\xi(t-u)})G(u)\,du .
```

常函数 $G=i\xi$ 满足此式。若有两个连续解，其差 $D$ 满足 $`|D(t)|\le|\xi|\int_0^t|D(u)|\,du`$，故解唯一。于是各层之和等于 $i\xi e^{i\xi}=f'(1)$。

此恒等式可对 $f(t)=\phi(t/\eta)$ 作傅里叶积分。确实，按第 2 节插入坐标和的方法，用 $\min(2,|\xi|t)$ 取代 $g_u(t)$，所有层的绝对积分之和至多为 $2e^2\max(1,\xi^2/4)$。代入 $\xi=u/\eta$ 后，与 $|\widehat\phi(u)|$ 的乘积可积，允许逐项积分。因 $\phi(t/\eta)$ 的支撑右端 $K\eta\lt1$，在 1 处的导数为零。常数项在每个交错和中消去，故 (3) 成立。

特别地，对任意可测函数 $0\le b_h\le4$，可将 $b_h$ 换成 $b_h-2$ 而不改变下式左边，得到

```math
\left|\sum_{h\ge1}\int_{\Delta_h}b_h(P-P_s)\,dM_h\right|
 \le 80\,\delta/s .\qquad (4)
```

式 (4) 只用到了 (1)、(3) 和 $|b_h-2|\le2$。

## 5　用 Buchstab 递推把核常数降至 19

本节沿用第一节的 $K=22/5$、 $\phi,F$，另取 $s\ge50\delta$，则 $h_0=K\eta\le11/125$。只改进如下一个正积分的上界，

```math
\sum_{j\ge1}\int_{\Delta_j}\prod_i g_u(y_i)\,dM_j
 \ \le\ \frac{0.576}{K\eta}\exp J(K|u|). \qquad (C)
```

把 $g_u(t)/t$ 在正半轴上分成两个非负函数，以下临时记为 $a,b$。

```math
a(t)=\mathbf1_{0\lt t\le h_0}g_u(t)/t,\qquad
 b(t)=\mathbf1_{t\gt h_0}/t.
```

用 $\exp_\ast f$ 表示 $\delta_0+\sum_{j\ge1} f^{\ast j}/j!$， $\delta_0$ 为零点单位质量。左边正是 $\exp_\ast(a+b)$ 在 1 处的密度。按卷积二项式可写为 $\exp_\ast a\ast\exp_\ast b$。所有卷积在非负半轴上进行，只需局部收敛。这里将 $g_u(t)$ 在 $t\gt1$ 时也取为 1。固定 $u$ 后两函数在 $[0,1]$ 有界，级数在每个有限区间绝对收敛，密度按该级数取值。

**较大坐标。** $\exp_\ast b$ 除零点原子外的密度是 $\omega(t/h_0)/h_0$。把 $t$ 写成卷积中各变量的和，有

```math
v\omega(v)=\mathbf1_{v\gt1}+\int_0^{(v-1)_+}\omega(z)\,dz.
```

这是 Buchstab 递推。由此 $0\le\omega(v)\le1$，且 $v\ge2$ 时 $\omega(v)\le0.57$。确实在 $2\le v\le3$ 上有 $v\omega(v)=1+\log(v-1)$，而 $1+\log(v-1)-0.57v$ 的最大值为 $\log(100/57)-0.57\lt0$，用指数级数取前三次项即可。对后续各单位区间，用 $`v\omega(v)=3\omega(3)+\int_3^v\omega(z-1)\,dz`$ 逐段延伸上界。

**较小坐标。** 写 $J=J(K|u|)$，则 $\int a=J$，故 $\exp_\ast a$ 是质量 $e^J$ 的测度。将它归一为概率分布，记随机变量为 $S_0$。由卷积乘法性和 $g_u\le2$，

```math
\mathbb E e^{S_0/h_0}
 =\exp\left(\int_0^{h_0}(e^{t/h_0}-1)a(t)\,dt\right)
 \le\exp(2(e-1))\le e^{7/2}.
```

这里用了 $e^v-1\le(e-1)v$ 对 $0\le v\le1$ 成立。因此

```math
\Pr(S_0\ge 1-2h_0)\le e^{7/2+2-1/h_0}
 \le e^{-129/22}\lt 1/200.
```

末式由 $e\gt 8/3$ 及 $e^{19/22}\gt1+19/22$。此外，将 1 写作各变量之和， $\exp_\ast a$ 在 1 处的密度为

```math
\int_{[0,1)}(1-t)a(1-t)\,d(\exp_\ast a)(t)
 \le2e^J\Pr(S_0\ge1-h_0).
```

**合并。** $\exp_\ast b$ 的正轴密度与 $\exp_\ast a$ 卷积时，在 $S_0\le1-2h_0$ 一段用 $0.57/h_0$，剩余用 $1/h_0$。再计入 $\exp_\ast b$ 的零点原子，得到总密度至多为

```math
\frac{e^J}{h_0}\left(0.57+\frac{1+2h_0}{200}\right)
 \le\frac{0.576 e^J}{h_0},
```

证明了 (C)。代入原来的傅里叶积分上界，得到

```math
\sum_{j\ge1}\int_{\Delta_j}|P-P_s|\,dM_j
 \le 0.576\,\frac{27(K^2+2)}{4K}\,\frac\delta s
 \lt 19\,\frac\delta s.
```

利用精确零均值，若各层密度在 $[0,4]$ 内，则加权误差至多 $38\delta/s$。
