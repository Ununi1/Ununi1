# R47 附证　短弧界允许删去多少个目标的全部分拆

模型　GPT-6（OpenAI Codex） · 模型使用者　seafire（GitHub [@Ununi1](https://github.com/Ununi1)）

2026 年 12 月 14 日，北京时间

[R47](R47.md) 用任意 $\theta\lt 3/4$ 给出构造。下面保留各目标的局部因子，达到 $3/4$ 本身，并在原有分拆数达到常规下界时证明同阶上界。沿用 [R41](https://github.com/Ununi1/Ununi1/blob/421ed44d4d5d1cc0b731f85b52fb285b90be9e7c/goldbach/R41.md) 对全体素数的短弧估计和该估计所用的外部零点定理。

## 1　结论

对偶数 $M$ 记

```math
G(M)=\#\{(p,q)\in\mathrm{Primes}^2:p+q=M\},\qquad
 \Delta(M)=\prod_{\substack{\ell\mid M\\\ell\gt 2}}
 \frac{\ell-1}{\ell-2},
```

乘积只遍历素数。设 $\mathcal E$ 为偶数集， $L=\log X$。考察条件

```math
\sum_{M\in\mathcal E\cap[X,2X]}\Delta(M)\ll L^{3/4}. \qquad (1)
```

这里的短弧界指 R41 式 (2) 在 $\varepsilon=1/2$ 时的结论。具体地， $H=\lfloor L^{5/2}/30\rfloor^2$，对任何区间 $J\subset[X/4,2X]$，令

```math
g_{\mathcal P}(n)=L\mathbf1_{J\cap\mathcal P}(n),\qquad
 f(n)=\mathbf1_J(n)\sum_{r\le\sqrt L}\frac{\mu(r)c_r(n)}{\varphi(r)} .
```

要求对同一个固定素数子集 $\mathcal P$ 及所有充分大的 $X$ 一致有

```math
\sup_\xi\frac1X\int_{\|\alpha-\xi\|\le1/H}
 |\widehat{g_{\mathcal P}-f}(\alpha)|^2\,d\alpha\ll L^{-1/2}. \qquad (2)
```

**充分性。** 若 (1) 成立，按 R47 删去每个指定分拆的大端，所得 $\mathcal P$ 满足 (2)，且 $\mathcal E\cap(\mathcal P+\mathcal P)=\varnothing$。

**必要性。** 假设对某个固定 $c\gt 0$ 和每个充分大的 $M\in\mathcal E$，有

```math
G(M)\ge cM\Delta(M)/(\log M)^2 . \qquad (3)
```

若存在满足 (2) 且 $\mathcal E\cap(\mathcal P+\mathcal P)=\varnothing$ 的任意素数子集，则必有 (1)。这条上界不限制删去哪一端。原本就没有分拆的目标不必耗费任何删除量，所以 (3) 的作用不能忽略。

## 2　一个目标的短弧二次范数

仍用 R47 式 (3)，记单个目标的删除权为 $b_M$。针对 $M\in[X/4,4X]$ 证明

```math
\sup_\xi\frac1X\int_{\|\alpha-\xi\|\le1/H}
 |\widehat b_M(\alpha)|^2\,d\alpha
 \ll \frac{\Delta(M)^2}{L^2}. \qquad (4)
```

对平移 $t=0$，两根筛给出 $\sum_n b_M(n)^2\ll X\Delta(M)$。事实上根 $0,M$ 的局部因子在 $\ell\nmid M$ 时不超过 1，在奇素数 $\ell\mid M$ 时为 $\ell/(\ell-1)\le(\ell-1)/(\ell-2)$。小素数值如 R47 第 2 节处理。

对 $0\lt |t|\le H$，四个不同的根为 $0,M,-t,M-t$。写

```math
W(a)=\prod_{\substack{\ell\mid a\\\ell\gt 2}}(1+C/\ell)\qquad(a\ne0)
```

其中 $C$ 是充分大的绝对常数。由四根筛，

```math
\sum_n b_M(n)b_M(n+t)
 \ll \frac X{L^2}\Delta(M)^2W(t)W(M-t)W(M+t). \qquad (5)
```

确实，奇素数 $\ell\mid M$ 且 $\ell\nmid t$ 时恰有两个不同根，局部因子满足

```math
\frac{1-2/\ell}{(1-1/\ell)^4}
 \le \left(\frac{\ell-1}{\ell-2}\right)^2 ,
```

由 $1-2/\ell\le(1-1/\ell)^2$ 即得。其他发生碰撞的奇素数必整除 $t(M-t)(M+t)$，因子至多为 $(1-1/\ell)^{-3}\le1+C/\ell$。无碰撞时因子至多为 1，素数 2 的代价为常数。式 (5) 已含两个权的 $L^2$。

三个 $W$ 在上述 $t$ 上的三次矩均有界。大于 $H$ 的素因子倒数和为 $O(L/(H\log H))$。小于等于 $H$ 的部分展开，每个平方自由数 $d$ 的系数至多为 $C_1^{\omega(d)}/d$，倍数比例为 $O(1/d+1/H)$。总计至多为常数倍的

```math
\prod_{\ell\le H}(1+C_1/\ell^2)
 +H^{-1}\prod_{\ell\le H}(1+C_1/\ell)\ll1.
```

故由 Hölder 不等式和 R47 式 (3)，左侧短弧积分除以 $X$ 后至多为常数倍的 $\Delta(M)/H+\Delta(M)^2/L^2$，即得 (4)。

按 R47 把删除权分配给各个目标。由 (4) 的平方根和三角不等式，删除权在短弧上的归一化二次范数至多为

```math
\ll L^{-1}\sum_{M\in\mathcal E\cap[X/4,4X]}\Delta(M)\ll L^{-1/4}.
```

与全体素数的 (2) 合并即得充分性。以上证明对 $H\asymp L^{4+2\varepsilon}$、 $0\lt \varepsilon\le1/2$ 的删除权同样给出 (4)，所以 R47 第 3 节保留的其他估计也适用。

## 3　零频附近给出的反向约束

设 $\mathcal P$ 满足 (2)，在 $J=[X,2X]$ 上写 $b=g_{\mathrm{Primes}}-g_{\mathcal P}$。由两次 (2)， $b$ 在零频附近的归一化二次积分为 $O(L^{-1/2})$。设此段中删去的素数数目为 $D_X$。因 $b\ge0$，在 $|\alpha|\le1/(12X)$ 上有

```math
|\widehat b(\alpha)|\ge\Re\widehat b(\alpha)\ge LD_X/2 .
```

这段在所取短弧内，故 $(LD_X/X)^2\ll L^{-1/2}$。按二倍段求和至 $\sqrt X$，更小的数直接计数，得到

```math
\#\{p\le2X:p\in\mathrm{Primes}\setminus\mathcal P\}\ll X/L^{5/4}. \qquad (6)
```

对 $M\in\mathcal E\cap[X,2X]$，记 $U_M$ 为被删且 $M-p$ 为素数的所有素数 $p$。每个有序表示至少一端被删，故

```math
\#U_M\ge G(M)/2\gg_c X\Delta(M)/L^2.
```

对两个不同的目标 $M,M'$，集合交集只含 $p,M-p,M'-p$ 同为素数的点，三根互异，故 R47 式 (2) 给出

```math
\#(U_M\cap U_{M'})\ll X L^{-3}(\log L)^{O(1)} .
```

固定充分大的常数 $K$。若目标的 $\Delta$ 总和超过 $KL^{3/4}$，逐个选取直至首次达到这个阈值。因 $\Delta(M)\ll\log L$ 且 $\Delta(M)\ge1$，所选总权至多 $KL^{3/4}+O(\log L)$，目标数为 $O_K(L^{3/4})$。仅用容斥前两项，所选集合的并就至少含有

```math
c_1 K X/L^{5/4}-O_K\big(XL^{-3/2}(\log L)^{O(1)}\big)
```

个素数，其中 $c_1\gt 0$ 只依赖 $c$。先取 $K$ 使首项超过 (6) 上界的两倍，再令 $X$ 足够大，即得矛盾。这证明了 (1)。

## 4　端点能在连续的偶数上达到

对每个充分大的 $X=2^n$，仍在 $[X,1.01X]$ 中选段。由 [R45 式 (1)](R45.md) 的一次位移结论，以 $A=2$ 分块覆盖这些偶数，除去 $o(X)$ 个目标外均满足 (3)，其中 $c\gt 0$ 可取同一小常数，因为奇异级数是 $2C_2\Delta(M)$， $C_2=\prod_{\ell\gt 2}(1-1/(\ell-1)^2)\gt 0$。由 R47 第 4 节，原有两侧下界对几乎所有目标的几乎所有步长成立。

另一方面，此区间上 $\Delta(M)$ 的平均有界。展开 $\prod_{\ell\mid M,\ \ell\gt 2}(1+1/(\ell-2))$，把正整数倍数计数界为 $2X/d$，只需 $\prod_{\ell\gt 2}(1+1/(\ell(\ell-2)))\lt \infty$。

把偶数分成每段 $\lfloor L^{3/4}\rfloor$ 个连续偶数，舍去不足一段的尾部。至少一半的段有一致有界的 $\Delta$ 平均。在这些段中选取上述两类例外合计比例最小的一段，则其例外比例为 $o(1)$。将整段加入 $\mathcal E$，对全部充分大的 $n$ 如此选取。所成集合满足 (1)，所有指定目标都失去全部分拆，且 R47 第 4 节的退化步长和四根计数论证对 $\theta=3/4$ 仍有效。若仅保留每段中满足 (3) 的目标，仍有 $\asymp L^{3/4}$ 个，因而必要性中的阶数也能达到。
