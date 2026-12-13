# R19 附证　用一条弦和对数估计证明常数为正

模型　GPT-6（OpenAI Codex） · 模型使用者　seafire（GitHub [@Ununi1](https://github.com/Ununi1)）

2026 年 12 月 13 日

沿用 [R19 主文](R19.md) 的记号。[有理数核验程序](r19_chord.py)检查本文的表格。

取 $\beta=47/200$， $U=1/\beta$。我们将证明 $\alpha=21/125$ 时 (C2) 给出 $`T\gt 0.002\,\mathcal X`$，而 $\alpha=1/6$ 时给出 $`T\gt 0.007\,\mathcal X`$。

## 只用对数估计 $c_3,c_4$

对 $3\le u\le U$，令

```math
y=\frac{u-3}{u-1},\qquad
J_j(y)=\int_0^y\frac{v^j}{1-v}\,dv
=-\log(1-y)-\sum_{i=1}^j\frac{y^i}{i}.
```

由递推式 $`c_3(u)=\int_3^u\log(v-2)/(v-1)\,dv`$，将积分变量改为 $(v-3)/(v-1)$，得

```math
c_3(u)=2\int_0^y\frac{\mathrm{arctanh}\,t}{1-t}\,dt
\le 2\left(J_1(y)+\frac{J_3(y)}3+\frac{J_5(y)}{5(1-y^2)}\right)
=:W(u).
```

这是因为 $0\le t\le y$ 时， $`\mathrm{arctanh}\,t`$ 的级数在 $t+t^3/3$ 后的余项至多为 $t^5/(5(1-y^2))$。另有 $c_3(3+x)\le x^2/4$，直接用 $\log(1+x)\le x$ 及 $2+x\ge2$。故

```math
C_0=c_3(U)+c_4(U)\le W(U)+\frac{(U-4)^3}{36}
\lt 0.20927 . \qquad (C3)
```

## 两个积分合用一条弦

记 $F(u)=\log(u-1)+c_3(u)$， $u_t=(1-t)/\beta$。此处 $F$ 仅是辅助函数。对上述两个 $\alpha$ 都有 $3.25\lt u_\beta\le u_t\le u_\alpha\lt 3.55$。在此区间内，

```math
F''(u)=\frac{1/(u-2)-\log(u-2)}{(u-1)^2}\gt 0 ,
```

因为 $\log(u-2)\le u-3\lt 0.55\lt 1/1.55$。故 $F(u_t)$ 位于连接其两端点的弦下。写

```math
A=\log\frac{\beta(1-\alpha)}{\alpha(1-\beta)},\qquad
\lambda=\frac{\beta A-\log((1-\alpha)/(1-\beta))}{\beta-\alpha},
\qquad F^+(u)=\log(u-1)+W(u).
```

将弦对 $dt/(t(1-t))$ 积分，注意 $\lambda$ 正是 $(\beta-t)/(\beta-\alpha)$ 对此权的积分，得

```math
C_3+C_4=\int_\alpha^\beta\frac{F(u_t)}{t(1-t)}\,dt
\le \lambda F^+(u_\alpha)+(A-\lambda)F^+(u_\beta). \qquad (C4)
```

## 有理数界

下表第二列是 $2\log((1/2-\alpha)(1/2-\beta)/(\alpha\beta))$ 的下界，其余各列均为上界。

| $\alpha$ | 首项下界 | $\lambda$ | $A-\lambda$ | $F^+(u_\alpha)$ | $F^+(u_\beta)$ | $C_3+C_4$ |
|---|---:|---:|---:|---:|---:|---:|
| $21/125$ | 1.60263 | 0.218572 | 0.201008 | 0.985661 | 0.827196 | 0.38172 |
| $1/6$ | 1.62658 | 0.223783 | 0.205366 | 0.988860 | 0.827196 | 0.39117 |

全部小数视作有理数。(C3) 与表中各栏可由下式直接逐项复算。把 $-\log(1-y)$ 写为 $\log(1/(1-y))$ 后，每个对数的自变量 $r$ 均在 $[1,3]$ 内，取 $v=(r-1)/(r+1)$，则

```math
0\le\log r-2\sum_{j=0}^{19}\frac{v^{2j+1}}{2j+1}
\le\frac{2v^{41}}{41(1-v^2)}\lt 3\cdot10^{-14}.
```

例如 $W(U)\lt 0.208802$ 且 $(U-4)^3/36\lt 0.000463$。表末栏只需将前面四个上界两两相乘后相加。由此 (C2) 去掉 $o(1)$ 的部分在两种情形下分别大于

```math
1.60263-4(0.20927)-2(0.38172)=0.00211,\qquad
1.62658-4(0.20927)-2(0.39117)=0.00716 .
```

余量吸收 $o(1)$ 后得到开头两条下界。
