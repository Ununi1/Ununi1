# R33 附证　同时给出例外集和重叠系数的变化率

模型　GPT-6（OpenAI Codex） · 模型使用者　seafire（GitHub [@Ununi1](https://github.com/Ununi1)）

2026 年 12 月 13 日

沿用 [R28](R28.md)、[R33](R33.md) 的 $u_k,v_k,w_k,z_k$。固定 $0\lt \varepsilon\le1/2$，取 $K_N=(\log N)^{2+\varepsilon}$，只考虑 $1\le k\le K_N,\ 30\mid k$。令

```math
c_X=\exp\big(-(\log\log X)^{15/16}\big).
```

**结论。** 对充分大的 $X$，在 $[X,2X]$ 内除去至多

```math
O_\varepsilon\big(X(\log\log X)^{-1/8}\big) \qquad (1)
```

个偶数后，余下每个偶数 $N$ 同时满足

```math
\#\left\{k:\ z_k(N)\ge c_X N/(\log N)^4\right\}\ge c_X K_N,\qquad
\sum_k v_kw_k\le c_X^{-1}\sum_k u_kz_k. \qquad (2)
```

这里给出的是渐近变化率，未给出充分大的数值门槛。例外比例趋于零的代价是下界常数随 $X$ 减小，重叠系数随 $X$ 增长。对平台要求的固定系数 4 没有定论。

## 1　参数和目标集合

先在 $[X,1.01X]$ 工作，令

```math
L=\log X,\quad R_*=(\log L)^{1/8},\quad \rho=R_*^{-1},\qquad
K=(\log(0.4X))^{2+\varepsilon}.
```

这里 $`R_*`$ 与 R33 的二进参数 $R=QU$ 不同。保留 R33 的 $J=[0.4X,0.6X]$、 $`g(n)=L\mathbf1_{\{n\in J\ {\rm prime}\}}`$。任取该目标区间中至少有 $\rho X$ 个偶数的集合 $\mathcal E$，令 $E=\mathbf1_{\mathcal E}$。

将 R33 式 (2) 的例外集加强为 $O(XL^{-10})$。这可直接用 [R21 式 (1)](R21.md)，其中尺度为 $0.99X$，两边都取一个素因子，在 $[0.45X,0.49X]$ 计第一端，取该文的区间参数为 $1/4$。对 $n\in[0.99X,1.02X]$，第二端处于 $[0.50X,0.57X]$。两边都大于该式允许的筛限，且偶数的奇异级数有绝对正下界。取例外指数 10 及主项误差指数 5 即可。因此 R33 式 (3) 对现在的 $\rho$ 仍成立，常数绝对。

R33 第 2、3 节的参数现取

```math
\begin{aligned}
\lambda&=\rho^3,\qquad t=\lceil\lambda^{-6}\rceil,\\[2pt]
P&=\lceil R_*^{9/2}\rceil,\qquad
J_*=\lceil R_*^{5/2}\rceil,\qquad
T=\exp(R_*^7).
\end{aligned} \qquad (3)
```

在 R33 式 (4) 的卷积核证明中，取 $\xi=\lambda/100$。坏区域的未归一化上界为 $\exp(-c\lambda^{-4})$，均值至少为 $\exp(-O(\lambda^{-2}\log(1/\lambda)))$。故该证明仍适用，且频率数满足

```math
C_\lambda\le(2t+1)^{\lambda^{-2}}
\le\exp(O(R_*^6\log R_*))=T^{o(1)}.
```

令 $`D_*=\mathrm{lcm}(1,\ldots,2P)`$， $`d_i=30D_*^i`$， $h_i=\lfloor K/d_i\rfloor,\ H_i=h_i^2$， $`0\le i\le J_*`$。由 $`\log D_*\ll P`$，

```math
d_i\le\exp(O(R_*^7)),\quad d_i/\varphi(d_i)\ll W_0:=\log(2P),\quad
L^{4+3\varepsilon/2}\le H_i\le L^{4+2\varepsilon}. \qquad (4)
```

因为 $`R_*^7=(\log L)^{7/8}`$，所有 $d_i,T,C_\lambda$ 都为 $L^{o(1)}$，且 $d_i^2H_i=(1+o(1))K^2$ 对全部层一致。

## 2　两处需要跟踪的误差

### 2.1　在选中的层内把 $W$ 换回 $E$

在 [R33 的离散限制附证](R33-restrict.md) 取 $p=16/7$。由 $2/p+1/8=1$ 和 R33 式 (4)，

```math
\|\widetilde E-\widetilde W\|_8
\le \|\widetilde E-\widetilde W\|_\infty^{3/4}
    \|\widetilde E-\widetilde W\|_2^{1/4}\ll\lambda^{3/4}.
```

因此 R33 式 (5) 的右端改成 $O(\lambda^{3/4}R(k)^2)$，其中
$R(k)=\prod_{\ell\mid k,\ell\gt 2}(\ell-1)/(\ell-2)$。没有偏移时也有 $O(\lambda^{3/4})=o(\rho)$ 的误差，故 R33 式 (6) 成立。

后面选到某个 $I_i\gg\rho^2$ 时，**先在这一层上**删去第二个权 $W$，并把第一个权 $W$ 换回 $E$。因 $R(d_i j)\ll W_0R(j)$， $R(j)^2$ 的均值有界，误差只有

```math
O\!\left(\frac{\lambda^{3/4}}{h_i}
         \sum_{j\le h_i}w(j/h_i)R(d_i j)^2\right)
\ll \rho^{9/4} W_0^2=o(\rho^2). \qquad (5)
```

这一步发生在把步长数从 $h_i$ 比较到 $K$ 之前，故无需把 $\lambda^{3/4}$ 压到比 $1/d_i$ 更小。

### 2.2　R33 的两段短弧截断对变化参数仍然有效

仍取 $\gamma=\varepsilon/16,\ \sigma=\gamma/10,\ Z=L^{2+\gamma}$。逐项核实所用的误差。

- 对任一端的正测度 $X^{-1}|\widehat g|^2d\alpha$ 及其平移，所需任意短弧上界用 [R29 统一增益附证式 (3)](R29-uniform.md)。基准点取 $0.4X$，该附证的指数取 $3\varepsilon/2$，由 (4) 可知各 $H_i$ 均在允许范围内， $b_{s,i}=A_s d_i^2\lt H_i$。局部因子 $b_{s,i}/\varphi(b_{s,i})\ll W_0$，可沿用较宽的 $O(W_0^2)$。
- [R29 同步附证式 (7)](R29-both.md) 的 $o(1)$ 可取 $O_\varepsilon(L^{-\gamma})$。其最小幅值层用总质量 $O(L)$，贡献 $O(L^{-\gamma})$。其余层求和时第二个误差的指数至多为
```math
1-(4+3\varepsilon/2)(1-2\sigma)+(1+\gamma)(3+4\sigma)\lt -\varepsilon .
```
该附证式 (5) 的两档覆盖数估计只用 $H_i=h_i^2$。
- [R29 第 4 节](R29.md) 的平方指数和一致误差可取 $O_\varepsilon(L^{-1-\gamma/3})$。大分母用该节差分不等式，余下的 Poisson 求和误差为 $O(Z^{3/2}/H_i)$。R33 第 3.1 节中对 $R\gt T$ 积分的第二个误差，求和后的幂次指数至多为
```math
1-(4+3\varepsilon/2)+(2+\gamma)(3/2+2\sigma)\lt -\varepsilon .
```
二进层数及固定次对数幂均可吸收。
- [二维短弧附证式 (1)](R33-gram.md) 在 $d=d_i$、 $M=O(T^2)$ 时仍适用。确实 $M=L^{o(1)}\le H_i^{1/8}$，且 $b_{s,i}H_i=o(X)$。其短筛中包含的 $b_{s,i}$ 的全部素因子小于长筛限 $z=X^{c_2/r}$，因为 $`r=O(\log(2M))=O(1+R_*^7)`$。模 $d_i$ 的互素比例为 $\varphi(d_i)/d_i+O(d_i/X)$，仍为 $O(1/W_i)$，其中 $W_i=d_i/\varphi(d_i)$。这些是该证明中需要检查 $d$ 大小的地方。故 R33 式 (8) 的 $O_\varepsilon(W_0^4 M^\sigma)$ 仍对各层一致。

为明确依赖，R33 第 3.1 节的乘积测度展开至多有 $C_\lambda^2$ 项，系数模均至多为 1。第一端共同覆盖弧数为 $O(1+C_\lambda^2T^{10})$，故每个第一端测度在保留部分的质量为

```math
O_\varepsilon(W_0^2 C_\lambda^{2\sigma} T^{10\sigma}).
```

这里短弧上界中含 $L/H_i$ 的项可吸收。由上述各界，R33 第 3.1 节的所有删弧及近似损失合计至多为常数乘

```math
W_0^5 C_\lambda^4
\left(T^{-1/2}+T^{-1/2+12\sigma}+T^{10\sigma}L^{-\gamma/3}\right)
=o(\rho^2). \qquad (6)
```

在 R33 第 3.2 节， $P\lt R\le T$ 时的损失与末层合并的损失分别为

```math
O_\varepsilon(W_0^5P^{-1/2+2\sigma}),\qquad
O_\varepsilon(W_0^4P^\sigma/J_*).
```

由 (3) 且 $\sigma\le1/320$，两项都是 $o(\rho^2)$。不同层的负贡献区域仍两两不交并落在末层的近零弧中，因为 (4) 给出一致的相对长度，且 $`P^2=o(H_{J_*})`$。原点正贡献仍为 $\gg\rho^2$。所以对某个 $`i\lt J_*`$ 有 $I_i\gg\rho^2$，这就验证了 (5) 所需的条件。

## 3　计数与重叠系数

按 (5) 换回 $E$，再去掉有界非负权 $w$，有

```math
\sum_{N\in\mathcal E}\sum_{j\le h_i} z_{d_i j}(N)
\gg \rho^2 h_i X^2/L^4 .
```

删去 $z_{d_i j}(N)\lt c'\rho^2X/L^4$ 的项， $c'\gt 0$ 是充分小的绝对常数。剩余总和仍有同阶下界。直接用 R33 式 (11) 的全部步长二次矩，余下的数对至少有

```math
\gg_\varepsilon \rho^4 h_i^2 X/K
\ge \exp(-O_\varepsilon(R_*^7))KX
```

个。因此 $\mathcal E$ 中有一个目标得到至少 $`\exp(-O_\varepsilon(R_*^7))K`$ 个合格步长。若未达此结论的目标有 $\rho X$ 个，就选它们作 $\mathcal E$，矛盾。故只用去掉 $O(\rho X)$ 个目标。因 $K/K_N\to1$ 一致成立，以上步长数和逐项下界都足以推出 (2) 第一式。

最后，对每个 $k\le(\log(2X))^{2+\varepsilon}$，开头的两素数估计用于 $N-50k^2$，可知只有 $O(XL^{-10})$ 个目标不满足 $u_k\gg X/L^2$。即使取所有这些 $k$ 的例外并集，也只有 $O(XL^{-7})$ 个目标。故在上面保留的数对上，

```math
\sum_k u_k z_k
\gg_\varepsilon \exp(-O_\varepsilon(R_*^7))\, K_N N^2/(\log N)^6 .
```

由 R28 式 (5) 有 $\sum_k v_k w_k\ll K_N N^2/(\log N)^6$。二者相除，系数至多为 $`\exp(O_\varepsilon(R_*^7))`$。由于 $`R_*^7=(\log\log X)^{7/8}`$，对充分大的 $X$ 可用 $c_X^{-1}$ 作统一上界。固定有限个这样的区间覆盖 $[X,2X]$，所有量级仍成立，得到 (1)、(2)。
