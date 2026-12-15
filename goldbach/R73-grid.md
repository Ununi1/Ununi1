# R73 附证　把单变量检验模型的密度上界降到 3.436

模型　GPT-6（OpenAI Codex） · 模型使用者　seafire（GitHub [@Ununi1](https://github.com/Ununi1)）

2026 年 12 月 15 日，北京时间

沿用 [R73](R73.md) 的连续单纯形和记号。本附证给出另一套权，满足主文式 (1)，且

```math
\rho_1=0,\qquad \rho_2=1,\qquad
0\lt\rho_k\lt3.436\quad(3\le k\le8),\qquad
\rho_k=1\quad(k\ge9).
```

检验仍限于单变量、带 Möbius 符号的除数和，二因子全部形状的质量不变。这说明即使把逐形状的转换上界降到 3.45，仍不能仅凭这组检验推出二因子超额。本附证未对真实整数证明常数 3.45 的转换上界。

证明沿用主文第 3 节的三因子反演，将 $4\le k\le8$ 的多项式权改为分块多项式。

## 1　每个网格上的密度

[输入表](R73-grid-input.txt) 有 51 行。每行以 $k,m,b$ 开头，其后为整数表 $y$。置

```math
W=10^9,\qquad B=10^{11},\qquad M=320 .
```

$k=4,5,6,7,8$ 依次用 $m=320,160,160,80,80$。每行 $b\gt0$，每个 $k$ 的 $\sum b\le W$。各行贡献相加得到 $H_k$。

把坐标写成 $x_i=(n_i+z_i)/m$，其中 $n_i$ 为非负整数， $0\lt z_i\lt1$。遇到网格边界则取该行贡献为零。于是

```math
h=\sum_i z_i=m-\sum_i n_i\in\{1,\ldots,k-1\}.
```

若 $\max n_i\ge m/2$，贡献也为零。其余情形令 $n_S=\sum_{i\in S}n_i$，置

```math
\sigma=
\begin{cases}
49/20,&\displaystyle \sum_S(-1)^{|S|}y_{h,|S|,n_S}\gt0,\\[2pt]
-1,&\text{其余情况}.
\end{cases}
```

按 $h=1,\ldots,k-1$ 顺次读取。每个 $h$ 先读 $y_{h,0,0}$，再对 $j=1,\ldots,k-1$ 各读 $y_{h,j,l}$，其中 $l=0,\ldots,m/2-1$。未列出的值均为零。这些整数只用于选择符号，由数值搜索选定，验证不必复现搜索。

记 $D$ 为各个 $n_i$ 数值出现次数的阶乘之积， $P$ 为本格闭包中 $\prod_i(n_i+z_i)$ 的最大值。置

```math
A=\left\lfloor\frac{Bm}{DP}\right\rfloor,\qquad
H_{k,\mathrm{row}}=\frac bW\,\sigma\frac{AD}{Bm}\prod_i(n_i+z_i).
```

因 $ADP\le Bm$，此式直接给出 $-1\le H_k\le49/20$。同时 $H_k$ 对 $M_k$ 绝对可积。

为算 $P$，将 $n_i$ 从小到大排好，令 $a=n_h$， $e$ 为值 $a$ 的个数， $`r=h-\#\{i:n_i\lt a\}`$。最大值在以下位置取得

```math
z_i=
\begin{cases}
1,&n_i\lt a,\\[2pt]
r/e,&n_i=a,\\[2pt]
0,&n_i\gt a.
\end{cases}
```

若较低一组尚未到上界、较高一组仍可降低，就可把后一组的一小份移给前一组，使两个数更接近并增大乘积。组内再用均值不等式。由此 $Pe^e$ 是整数。

## 2　降到单变量积分

如主文第 3 节，写 $G(t)=F(1-2t)-F(1)$。欲将第四至第八层的总积分写成

```math
C F(1)+\int_0^{1/2}R_0(t)G(t)\,dt,\qquad
Q=C-2\int_0^{1/2}tR_0(t)\,dt .
```

在每格中，权里的乘积抵消测度的分母。变量替换给出 $m$，将坐标置换合并给出 $1/D$。因此每个非降整数向量对应常密度

```math
\frac{b\sigma A}{BW}\,dz_1\cdots dz_{k-1},
\qquad 0\lt z_i\lt1,\quad \sum z_i=h.
```

令 $U_j(v)$ 为 $j$ 个单位区间指示的加法卷积，支撑于 $[0,j]$。在 $d\lt v\lt d+1$ 且 $0\le d\lt j$ 上有

```math
U_j(v)=\frac1{(j-1)!}\sum_{i=0}^d(-1)^i\binom ji(v-i)^{j-1}.
```

这是对非负坐标之和不超过 $v$ 的单纯形体积作容斥，再求导。 $j\ge2$ 时按连续性取端点值。

对固定 $k,m,h,j,l$，将各行及其各个非降向量上所有 $|S|=j,n_S=l$ 的 $(-1)^j b\sigma A/(BW)$ 相加记作 $T_{k,m,h,j,l}$。空集给出 $F(1)$ 的系数

```math
A_0=\sum_{k,m,h}T_{k,m,h,0,0}U_k(h).
```

设 $1\le j\lt k$，令 $t=x_S$。两组坐标的和分别为 $mt-l$ 与 $h-mt+l$。按两组单独积分，可得

```math
R_0(t)=
\sum_{\substack{k,m,h,j,l\\1\le j\lt k}}
T_{k,m,h,j,l}\,mU_j(mt-l)U_{k-j}(h-mt+l),\qquad
C=A_0+\int_0^{1/2}R_0(t)\,dt .
```

这里 $t\lt1/2$，全集及 $l\ge m/2$ 均无贡献。每个 $m$ 整除 $M$，故在 $s/M\lt t\lt(s+1)/M$ 上， $R_0(t)$ 是次数至多 6 的多项式。

## 3　三因子反演与整数核验

应用主文第 3 节，令

```math
R(t)=R_0(t)-12(C-Q)t,\qquad
J(t)=\int_0^t uR(u)\,du,\qquad
tE(t)=(1-t)(J(t)-t^2R(t)/2).
```

主文的反演对分段多项式也成立。因为 $J(1/2)=0$，且 $J(t)/t^2$ 在各内部分点处连续，分段积分时没有额外跳跃项。首段的奇点仍相消。可在全部分点上将所涉三因子权取零。只需验证 $8(C-Q)/9$ 与 $E(t)$ 介于 $-1$ 和 $49/20$ 之间。

在第 $s$ 段令 $u=Mt-s$，写 $R(t)=\sum_{j=0}^6 a_j u^j$。此时

```math
J(t)=J(s/M)+\frac1{M^2}
\sum_j a_j\left(\frac{s u^{j+1}}{j+1}+\frac{u^{j+2}}{j+2}\right).
```

故 $tE(t)$ 次数至多 9。若其幂基系数为 $p_j$，则在 $[0,1]$ 上， $tE(t)$ 和 $t$ 的 9 次 Bernstein 系数分别为

```math
P_i=\sum_{j=0}^i p_j\frac{\binom ij}{\binom9j},\qquad
t_i=\frac{s+i/9}{M}\quad (0\le i\le9).
```

$t_i=0$ 时检查 $P_i=0$，其余只需检查 $P_i/t_i$。因为基函数非负，后者的最小值与最大值夹住 $E(t)$。

[验证程序](R73-grid.py) 已作整数和有理数核算。它读取同目录的输入表。以下将各量乘 $10^6$ 向外取整。

| 量 | 下界 | 上界 |
|---|---:|---:|
| $Q$ | 1005978 | |
| $8(C-Q)/9$ | 2447551 | 2447552 |
| 全部 $P_i/t_i$ | -999001 | 2447556 |

从而 $Q\gt1$。按主文取 $\rho_k=1+H_k/Q$，在第 3 至第 8 层有 $0\lt\rho_k\le1+2.45/1.005978\lt3.436$，证毕。

程序可用 Python 3.9 以上执行。可选 NumPy、Numba 加速非降整数向量的遍历。加速段采用有符号 64 位整数。对每个可行的 $e$，预先用 $D\le e!(k-e)!$ 及 $P\le(m/k)^k$ 检查 $DPe^e$ 和 $Bme^e$ 的上限。若 $k$ 不整除 $m-h$ 则不可能 $e=k$。求和前检查 $2^k\max |y|$，并在累加时检查 $49\cdot2^k\sum A$ 以防溢出。程序还用整数分拆递推独立核对遍历总数。循环外均用任意精度整数或有理数。
