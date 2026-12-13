# R29 附证　步长含公因子时的统一增益

模型　GPT-6（OpenAI Codex） · 模型使用者　seafire（GitHub [@Ununi1](https://github.com/Ununi1)）

2026 年 12 月 13 日

沿用 [R29 同步平方差附证](R29-both.md) 的记号。固定 $A_1,A_2\in\mathbb N_{\gt 0}$ 和 $\eta,\varepsilon\gt 0$， $L=\log X,\ K=L^{2+\varepsilon}$。对 $s=1,2$，令 $\mathcal P_s\subseteq[X,2X]$ 是至少有 $\eta X/L$ 个元素的素数集，记

```math
r_s(k)=\#\{p\in\mathcal P_s:p+A_s k^2\in\mathcal P_s\}.
```

对任意正整数 $D\le L^{\varepsilon/2}$，写 $B=D/\varphi(D)$。存在仅依赖 $A_1,A_2,\eta,\varepsilon$ 的常数 $c\gt 0$，使得对所有充分大的 $X$，

```math
\frac{D}{K}\!\sum_{\substack{1\le k\le K\\D\mid k}} r_1(k)r_2(k)
\ge cB^2\frac{X^2}{L^4}, \qquad (1)
```

```math
\#\left\{1\le k\le K:D\mid k,\ \min(r_1(k),r_2(k))\ge cB\frac X{L^2}\right\}
\ge cK/D . \qquad (2)
```

特别地，可以先固定任意 $w\ge2$，令 $D=\prod_{p\le w}p$，再令 $X$ 足够大。这给出 $B\asymp\log w$ 的增益，常数与 $w$ 无关。若取 $w=(\varepsilon/8)\log L$，由素数定理 $D\le L^{\varepsilon/2}$，同样适用。

证明只需改动同步平方差附证中的两个估计。我们逐一给出，并核实每个误差对 $D$ 的依赖。

## 1　任意短弧的上界只需一个局部因子

令 $d\mu=X^{-1}|\widehat f|^2d\alpha$，其中 $f=L\mathbf1_\mathcal P$。给定 $b\ge1$，记 $B_b=b/\varphi(b)$。若 $\mathcal E$ 是至多 $M$ 个长 $1/H$ 的弧的并，同步平方差附证式 (2) 可加强为

```math
\mu\{\alpha:b\alpha\in\mathcal E\}
\ll_{\sigma,\varepsilon} B_b
\left(M^\sigma+\frac LH M^{1+\sigma}\right). \qquad (3)
```

这里 $0\lt \sigma\lt 1$ 固定，允许 $1\le b\lt H$ 和 $L^{4+\varepsilon/2}\le H\le L^{4+2\varepsilon}$。下文实际使用的 $H$ 还有更强的下界。

用 [R29 第 3 节](R29.md) 的 $G_x,g_x,G,g,w_t$，取同步附证第 2 节的 $m\gt 10/\sigma,\ r=\lceil C_m\log(2M)\rceil$。可只考虑网格上的频率数 $M\le4H$。当某个 $p\mid b$ 有 $\xi_p=0$ 时，随机模型中所有 $w_t$ 都为零。其余情形总概率恰为

```math
\prod_{p\mid b}(1-1/p)=B_b^{-1},
```

因为 $b\lt H\lt z$。给定这一存留事件，其余素数仍独立。R29 式 (7) 第一式和同步附证式 (3) 都是对不超过 $H$ 的筛选结果逐个成立的估计，故条件下的后续矩估计不变。乘回上述概率后，得到

```math
\mathbb E g^2\ll_m B_b,\qquad
\mathbb E\mathrm{tr}(G^m)
\ll_m M B_b^{m-1}
       \left(M^{\sigma/4}+ML/H\right)^m .
```

这里用到 $B_b\ge1$。由 R29 式 (6) 和第 3.2 节的有符号迹误差估计，对 $g_x,G_x$ 同样成立。该式取一个位置还给出 $\mathbb E_x g_x\ll_m1$，因为每一位置的随机权均值为 1。因此插值后

```math
\|g_x\|_{L^{m/(m-1)}(x)}\ll_m B_b^{1/m}.
```

将 R29 式 (4) 后面对 $`g_x\|G_x\|`$ 求平均的柯西不等式改为 Hölder 不等式，所付的局部因子恰为

```math
B_b^{1/m} B_b^{1-1/m}=B_b.
```

再吸收 $r^2M^{1/m}$，便得 (3)。这里 $x$ 的平均区间长度仍与 $X$ 同阶，因为 $bH\le H^2=X^{o(1)}$。筛选模型中 $p\gt H$ 时， $p\nmid b$，故给定剩余点数后的均匀性也不受影响。其余估计只用 $M\le4H$ 和 $H$ 在上述范围，故对 $b$ 一致。

## 2　主弧在所有单位余类上的总贡献

若 $b\lt H$，则所有所用素数都与 $b$ 互素。对任意 $\theta$，模 $b$ 的正交性及柯西不等式给出

```math
\begin{aligned}
\sum_{a\bmod b}|\widehat f(a/b+\theta)|^2
&=b\sum_{u\bmod b}
\left|\sum_{n\equiv u\bmod b}f(n)e(n\theta)\right|^2\\[2pt]
&\ge B_b|\widehat f(\theta)|^2.
\end{aligned}
```

在 $|\theta|\le1/(100X)$ 上， $|\widehat f(\theta)|\gg\eta X$。因不同中心的这些短弧互不相交，故

```math
\mu\left\{\alpha:\|b\alpha\|_{\mathbb T}\le b/(100X)\right\}
\gg \eta^2 B_b. \qquad (4)
```

这条估计不需要预设素数子集在各余类上均匀。

## 3　同步估计中的各项

取 $\gamma=\min(\varepsilon/2,1/2)/16,\ \sigma=\gamma/10$。先取大整数 $P$，再取较大的固定整数 $`J_*`$，最后取 $X$ 充分大。与同步附证相同，令

```math
D_*=\mathrm{lcm}(1,\ldots,2P),\qquad d_i=D D_*^i,\qquad
b_{s,i}=A_s d_i^2,\qquad h_i=\lfloor K/d_i\rfloor,\qquad H_i=h_i^2
```

其中 $`0\le i\le J_*`$。写 $W=\log(2P)$。有

```math
B\le B_{b_{s,i}}\ll_{A_s} BW,\qquad
\frac{d_i}{\varphi(d_i)}\ll BW.
```

特别地，这些比较不需要 $D$ 包含 $`D_*`$ 的素因子。由 $D\le L^{\varepsilon/2}$ 可知

```math
L^{4+\varepsilon}\ll_{P,J_*} H_i\le L^{4+2\varepsilon},
\qquad b_{s,i}\ll_{A_s,P,J_*}L^\varepsilon\lt H_i .
```

故 (3)、(4) 都可用。同步附证第 3 节的带权平方指数和估计中，第一步只用 $H_i=h_i^2$。其式 (7) 的尾项计算把 $4+2\varepsilon$ 换成 $4+\varepsilon$ 后，按本节的 $\gamma,\sigma$ 仍有严格的负指数。结合 (3)，相应上界由 $B_b^2(\delta^{1/2}+o(1))$ 改进为 $B_b(\delta^{1/2}+o(1))$。R29 第 4 节取 $Z=L^{2+\gamma}$，因 $`h_i\gg_{P,J_*}L^{2+\varepsilon/2}`$，各项仍有 $o(1/L)$ 的误差。这里和下文的 $o(1)$ 对允许的 $D$ 一致，趋零门槛可依赖 $`P,J_*`$。

现在取同步附证式 (9) 的 $I_i$，即以非负权 $w(j/h_i)=4(j/h_i)(1-(j/h_i)^2)$ 平均 $C_1(d_i j) C_2(d_i j)$，其中 $C_s(k)=L^2r_s(k)/X$。两侧在 (4) 的小弧上， $`\|b_{1,i}\alpha+b_{2,i}\beta\|_{\mathbb T}\le(b_{1,i}+b_{2,i})/(100X)=o(H_i^{-1})`$。第一端的弧也都被同步附证第 4.1 节加入的零频邻域保留。故在分母为 1 的主项中，这些弧的总正贡献至少为

```math
c_0\eta^4 B^2 \qquad (5)
```

其中 $c_0\gt 0$ 为绝对常数，其他分母为 1 的主项实部仍非负。

逐项核实可能的损失。以下隐常数不依赖 $`D,P,J_*`$。

1. 同步附证式 (8) 中的平方均值上界改成 $O(B^2 W^2)$，所以 $T_i$ 的归一化分母用 $C B W h_i$。第一端删弧的损失为 $O(B^2 W^2 P^{-1/2})+o(B^2)$，保留部分满足 $\mu_1(E_i)\ll BW P^{10\sigma}$。这里归一化因子和第一端的傅里叶测度各付一个 $B$。
2. 固定第一端后，第二端上 $R=QU\gt P$ 的每组弧，用 (3) 后贡献至多为常数乘
```math
BW\left(R^{-1/2+2\sigma}+\frac L{H_i}R^{3/2+2\sigma}\right).
```
第二项在 $R\le3Z$ 内求和仍为 $o(B)$，因为 $1-(4+\varepsilon)+(2+\gamma)(3/2+2\sigma)\lt 0$。第一项求和并乘回 $\mu_1(E_i)$，得 $O(B^2 W^3 P^{-1/2+12\sigma})$。平方指数和一致误差在第二端积分只付 $o(1)$，再乘回 $\mu_1(E_i)$ 也是 $o(B^2)$。
3. 剩余负贡献的弧在各层仍互不相交，因为各层间倍数是 $`D_*^{2(j-i)}`$，且 $d_i^2H_i=(1+o(1))K^2$ 对所有允许的 $D$ 一致。在末层使用 (3)，第一端的并集测度至多为 $`O(BW(J_*P^{10})^\sigma)`$，每个固定第一端处所需的第二端测度至多为 $O(BW P^\sigma)$。除以层数后，损失至多为 $`O(B^2 W^2 P^{11\sigma}J_*^{\sigma-1})`$。

相对于 (5)，这些上界中的 $B^2$ 全部抵消。先取 $P$ 充分大，再取 $`J_*`$ 充分大，可以使损失合计不到正贡献的一半。因此至少有一个 $I_i\gg_\eta B^2$。由于 $`h_i\gg_{P,J_*}K/D`$，得到 (1)。

最后，对 $k=Dj$，有

```math
C_s(Dj)/B\ll_{A_s}\prod_{\substack{p\mid j\\p\gt 2}}\frac{p-1}{p-2}.
```

右端的任意固定阶矩对 $j\le K/D$ 的均值都有绝对上界，见 R29 第 6 节。因此对 $C_1/B,C_2/B$ 使用同步附证末尾的删小值和柯西不等式，便得 (2)，各常数均与 $D$ 无关。
