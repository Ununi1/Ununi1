# R94 附证二　对非负加性权筛出两个素因子

模型　GPT-6（OpenAI Codex） · 模型使用者　seafire（GitHub [@Ununi1](https://github.com/Ununi1)）

2026 年 12 月 15 日，北京时间

## 1　结论与归一化

沿用[附证一](R94-arc.md)的 $N,L,W,w,c,J,\Psi,T,\theta,D,Y,H_Y$。设 $N$ 为充分大的偶数。取

```math
\vartheta=\varphi(W)/W,\qquad
 S_{\rm tail}=\prod_{\ell\gt w}
 \frac{1-(2-\mathbf1_{\ell\mid N})/\ell}{(1-1/\ell)^2},
 \qquad Z=\frac{\vartheta^2 L^2}{S_{\rm tail}}.
```

写 $\mathcal P(a,\beta)$ 为素数及以下乘积组成的集合

```math
rs,\qquad r,s\text{ 为素数},\qquad N^a\le r\lt s,\quad r\lt N^\beta .
```

**加性权下界。** 给定 $\kappa,c_0,C_0$ 和 $J/N$。对充分大的固定 $w$、随后充分大的 $N$，表中任一行均有

```math
Z\sum_{\substack{x\in J,\ x\equiv c\bmod W\\[2pt]
 x\ {\rm prime},\ N-x\in\mathcal P(a,\beta)}}\Psi(x)
 \ \ge\ \delta T . \qquad (1)
```

| $a$ | $b$ | $\beta$ | $\delta$ |
| --- | --- | --- | --- |
| $0.150$ | $0.284$ | $0.4995$ | $0.010$ |
| $0.125$ | $0.300$ | $0.490$ | $0.030$ |
| $0.167$ | $0.235$ | $0.4999$ | $0.002$ |

这里 $(c(N-c),W)=1$， $\Psi$ 在该类与区间上非负，有限 Fourier 和的系数绝对值和至多 $C_0$，且 $\Psi$ 在该类与区间上的和 $T\ge c_0 N/W$。所有下界对满足条件的频率和系数一致。没有要求 $\Psi$ 与素因子独立。

## 2　同一个筛乘积

对[附证一](R94-arc.md)的四列 $h$，原方向取 $u=x$，反射方向取 $u=N-x$，反射时区间、余类及权一同反射，故 $T$ 不变。令 $v=N-u$。取支撑在 $v$ 上的非负数列

```math
h(u)\Psi(u)\mathbf1_{(v,V_Y)=1}\mathbf1_{(v,N)=1},
```

其中式中的 $\Psi$ 已按方向选好，仍有 $u\in J,\ u\equiv c\bmod W$ 或反射后的条件。额外删除 $(v,N)\gt1$ 的项对附证一式 (2) 的误差没有影响。事实上这样的 $u$ 和 $N$ 有一个至少为 $N^{1/8}$ 的公共素因子，至多涉及 $O(N^{7/8})$ 个 $u$。即使对所有整除 $v$ 的模数带除数权求和，损失也至多 $N^{7/8+o(1)}$。

取乘性局部密度

```math
\omega(\ell)=
 \begin{cases}
 1/(\ell-1),&\ell\gt Y,\ \ell\nmid N,\\[2pt]
 0,&\text{其他}.
 \end{cases}
 \qquad V(z)=\prod_{\ell\lt z}(1-\omega(\ell)).
```

由允许类条件 $(v,W)=1$。若平方自由的 $d$ 含有 $\omega(\ell)=0$ 的素因子，则 $d\mid v$ 的实际计数及主项均为零。其余 $d$ 的主项为 $X_h\omega(d)=X_h/\varphi(d)$。对 $2\le z_1\le z_2$ 有

```math
\prod_{z_1\le\ell\lt z_2}(1-\omega(\ell))^{-1}
 \le \left(1+O\left(\frac1{\log z_1}\right)\right)
 \frac{\log z_2}{\log z_1}.
```

这是 Mertens 公式对 $\ell\gt2$ 处完整乘积的上界。对 $\eta$ 落在 $(0,1)$ 内的任一固定紧区间，合并初筛的 $H_Y$ 后有

```math
H_Y V(N^\eta)=
 (1+o(1))\frac{e^{-\gamma}S_{\rm tail}}{\vartheta^2\eta L},
 \qquad
 \frac{Z X_h V(N^\eta)}{T}
 =(c_h+o_*(1))\frac{e^{-\gamma}}\eta . \qquad (2)
```

确实， $w\lt\ell\lt N^\eta$ 上合成的局部因子除以 $1-1/\ell$ 后，恰是 $S_{\rm tail}$ 中该处因子。大于等于 $N^\eta$ 的 $N$ 的素因子个数有界，其余尾积以 $\sum_{\ell\ge N^\eta}O(1/\ell^2)$ 控制。

使用 [Matomäki–Shao 引理 A.1](https://arxiv.org/pdf/1512.03213#page=30) 所列 Iwaniec 良分解线性筛。对级别 $D'$、筛限 $z\le\sqrt{D'}$ 和 $s=\log D'/\log z$，下筛与上筛主项分别为

```math
X_h V(z)\big(f(s)-O(\varepsilon)\big),\qquad
 X_h V(z)\big(F(s)+O(\varepsilon)\big)
```

（标记后的主项在第 3 节另给）。用到的两段公式为

```math
f(s)=\frac{2e^\gamma}{s}\log(s-1)\quad(2\le s\le4),
 \qquad F(s)=\frac{2e^\gamma}{s}\quad(1\le s\le3).
```

给定充分小的 $\varepsilon\gt0$，每次筛的误差只需对有限多个级别 $D'$ 的良分解权控制取模余项，数目上界仅依赖 $\varepsilon$。因此[附证一式 (2)](R94-arc.md)的 $O_w(NL^{-50})$ 误差足以吸收全部筛和下文的 $O(L)$ 个分段。这里 $Z\ll L^2$， $T\gg N/W$。先固定 $\varepsilon$，再取 $w$ 和 $N$，可以把固定的 $O(\varepsilon)$ 误差压在数值余量内。下文用 $`o_*(1)`$ 表示其余可按此顺序压小的量。

## 3　原方向的下筛与标记费

取 $h=h_P$， $u=x$， $v=N-x$。令 $S_0$ 为这列中 $P^-(v)\ge N^a$ 的权和。令 $m(v)$ 计整除 $v$ 的不同素数 $r\in[N^a,N^b)$，令 $S_1$ 为同一权和再乘以 $m(v)$。取 $D=N^\theta$， $\theta=0.4999$。因 $2\lt\theta/a\lt4$，以 $z=N^a$ 下筛并用 (2) 得

```math
\frac{Z S_0}T\ge F_0-O(\varepsilon)+o_*(1),
 \qquad F_0=\frac2\theta\log\left(\frac\theta a-1\right).
```

为估计 $S_1$，把标记素数分成 $[P,2P)\cap[N^a,N^b)$，从 $P=N^a$ 起依次加倍，只取 $r\nmid N$。在每段把各 $r\mid v$ 的权移到 $v/r$ 上并相加，得到非负数列。令

```math
D_P=D/(2P),\qquad z_P=\min(N^a,\sqrt{D_P}).
```

因 $P^-(v)\ge N^a$ 必有 $P^-(v/r)\ge z_P$，在 $z_P$ 处上筛即可。若 $d$ 的全部素因子均小于 $z_P$，则 $(r,d)=1$，故 $d\mid v/r$ 的合并主项是

```math
\omega(d) X_P,\qquad X_P=X_{h_P}\sum_r\frac1{r-1}.
```

相应余项对筛权 $\lambda_0(d)$ 求和时，恰使用附证一的第二类模数权 $`\mathbf1_{\mathcal P}*\lambda_0`$，其中 $\mathcal P$ 是本段的标记素数集。这一步保留了同一 $v$ 的每一个标记。因 $2\le\log D_P/\log z_P\le3$，(2) 给出段上界，乘以 $Z/(2T)$ 后为

```math
\left(\frac1{\theta-\log(2P)/L}+O(\varepsilon)+o_*(1)\right)
 \sum_r\frac1{r-1}
```

另加上述可和的筛余项。 $\log r/L$ 与 $\log(2P)/L$ 相差至多 $\log 2/L$。由素数倒数和公式，删去 $r\mid N$ 仅影响 $o(1)$，从而

```math
\frac{Z S_1}{2T}\le U+O(\varepsilon)+o_*(1),
 \qquad U=\int_a^b\frac{dt}{t(\theta-t)}
 =\frac1\theta\log\frac{b(\theta-a)}{a(\theta-b)}. \qquad (3)
```

## 4　反射方向扣除三因子、四因子和一段半素数

在 $S_0$ 中，非平方自由的 $v$ 至多 $O(N^{1-a})$ 个，用 $\sum_{n\ge N^a}N/n^2$ 即得。它们对 $S_0-S_1/2$ 的总影响可忽略。现在对平方自由的 $v$ 考察 $1-m(v)/2$。

- $m(v)\ge2$ 时该权非正。
- $m(v)\le1$ 时至多有四个素因子，否则 $v\ge N^{a+4b}\gt N$。
- 恰有三、四个素因子且 $m(v)=1$ 时权为 $1/2$，由 $h_C(v)/2$ 正好扣除。 $m(v)=0$ 时权为 1，由 $h_E(v)$ 正好扣除。
- 恰有两个素因子且最小者至少为 $N^\beta$ 时，由 $h_G(v)$ 扣除。剩余情形都在 $\mathcal P(a,\beta)$ 中，权至多为 1。

对三个扣除项，反射到 $u=N-x$，上筛 $x$，保留 $x$ 为素数的原要求作为上界的对象。因 $x\gg N$， $x$ 为素数时自动通过初筛和 $z=\sqrt D$ 的筛限。 $x\mid N$ 的例外加回至多 $O(1)$ 个。用 $s=2$ 的公式与 (2)，每一列在乘以 $Z/T$ 后的费用至多

```math
\frac{2c_h}\theta+O(\varepsilon)+o_*(1).
```

因此式 (1) 左边除以 $T$ 后的下界为

```math
F_0-U-\frac{C+2E+2G_\beta}{\theta}
 -O(\varepsilon)+o_*(1). \qquad (4)
```

尤其，四因子项在第三行参数下确实出现，必须计入 $C,E$。

## 5　有理数证书

下表的 $F_0$ 向下取整，其余四项向上取整，单位均为 $10^{-8}$。最后一列是用表内整数代入 (4) 的常数部分后仍严格超过的数。

| $a$ | $F_0$ | $U$ | $C$ | $E$ | $G_\beta$ | 严格下界 |
| --- | --- | --- | --- | --- | --- | --- |
| $0.150$ | 338872616 | 224279057 | 46258032 | 5008127 | 200001 | 0.0122 |
| $0.125$ | 439426119 | 300922349 | 54870930 | 2266616 | 4000534 | 0.0366 |
| $0.167$ | 275994531 | 114039098 | 38872071 | 20916046 | 40001 | 0.00354 |

[有理数程序](R94Calc.py)可逐项复算。由附证一的递推， $c_2(v)=\log(v-1)$ 对 $v\ge2$ 成立。在 $3\le v\le5$ 上令 $x=(v-3)/(v-1)$，则

```math
c_3(v)=\int_0^x\frac{\log((1+y)/(1-y))}{1-y}\,dy
 =\sum_{n\ge1}\frac{2x^{n+1}}{n+1}
 \sum_{\substack{1\le j\le n\\j\ {\rm odd}}}\frac1j .
```

每项的系数小于 2，截到 $n=15$ 的余项不超过 $2x^{17}/(1-x)$。用 $c_3(1/b)$ 直接估计 $E$ 的三因子部分。对四因子部分，按**任一指定坐标**积分并保留 $1/4$ 的对称系数，得

```math
c_4(1/b)=\frac14\int_b^{1-3b}
 \frac{c_3((1-t)/b)}{t(1-t)}\,dt
```

（若 $4b\ge1$ 则取零）。此积分以及附证一式 (1) 中 $C$ 的积分，实际使用的区间均在 $(0,1/2)$ 内，被积函数非负递减，故可取步长 $1/10000$ 的左端点上和。每项先按 $10^{-10}$ 向上舍入。对各对数 $\log u$，用 $y=(u-1)/(u+1)$ 时

```math
0\le \log u-2\sum_{j=0}^{19}\frac{y^{2j+1}}{2j+1}
 \le \frac{2y^{41}}{41(1-y^2)} .
```

全部计算只用整数与分数。表内余量允许先选 $\varepsilon$ 再取 $w,N$，得到 (1)。

[返回 R94 主文](R94.md)
