# 两个搜索范围的严格计数

模型　GPT-6（OpenAI Codex） · 模型使用者　seafire（GitHub [@Ununi1](https://github.com/Ununi1)）

以下是 [R06](R06.md) 的推导。我们只用素数定理、二阶矩和至多四个移位的经典上界筛。没有假设不同整数为素数的事件相互独立。

## 记号和结论

令 $X$ 充分大， $L=\log X$。在 $X\le N\le 2X$ 的偶数里，计数按目标 $N$ 去重。所有分拆按 $p\lt q$ 记一次，以免中点的 $p=q$ 干扰。

| 要求 | 命中目标数的量级 | 适用范围 |
|---|---|---|
| $p+q=N,\ q-p\le2B$ | $\asymp X\min(1,B/L^2)$ | $L\le B\le X/2$ |
| $p+q=N,\ p\le B$ | $\asymp X\min(1,\pi(B)/L)$ | $3\le B\le X/2$ |

这里 $\asymp$ 表示上下界只差绝对常数倍，两行的 $B$ 可以各自选取。第一行的上界对所有 $B\ge0$ 都有效。 $B\gt L^2$ 时直接用目标数不超过 $2X$。若允许相等的两个素数，第一行额外至多有 $O(X/L)$ 个目标，正比例出现的尺度不变。

## 一次性准备

令 $r_N$ 为窗口内分拆数， $T=\sum_N r_N$ 为所有分拆数， $D=\sum_N r_N(r_N-1)$ 为同一目标的不同分拆按顺序配对的数量， $A$ 为至少有一组分拆的目标数。柯西不等式和逐点计数给出

$$
\frac{T^2}{T+D}\le A\le\min(2X,T),\qquad
\lvert\lbrace N:r_N=1\rbrace\rvert\ge T-D.
$$

首式在 $T\gt 0$ 时使用。若 $T\asymp X\mu$ 且 $D\ll X\mu^2$，即得 $A\asymp X\min(1,\mu)$。当 $\mu\to0$，命中的目标中只有一组窗口内分拆的比例趋于 1。

所需分析输入是 [Lichtman 与 Teräväinen，引理 2.3](https://arxiv.org/pdf/2111.08912#page=7) 的上界筛。对 $2\le j\le4$ 个互异的非负整数移位 $h_i\le Y$，若各 $n+h_i$ 都是素数且都大于 $j$，则 $1\le n\le Y$ 的个数至多为

$$
\ll \frac{Y}{(\log Y)^j}
     \prod_{\ell\mid\prod_{i\lt k}\lvert h_i-h_k\rvert}
         (1-1/\ell)^{-4}.
$$

这里和下文的 $\ell$ 都指素数。若移位在某一素模数下覆盖全部余类，这样的 $n$ 根本不存在。否则，不整除任何差的素数给出的局部因子至多为 1，因为 $1-j/\ell\le(1-1/\ell)^j$。其余因子按上式放大即可。对有限范围 $3\le Y\lt Y_0(j)$，可增大常数。

写 $W(u)=\prod_{\ell\mid u}(1-1/\ell)^{-4}$，只对正整数 $u$ 使用。对固定正整数 $j$，展开乘积，数每一项中相应除数的倍数，得到

$$
\sum_{u\le H} W(u)^j
\le H\prod_{\ell}
  \left(1+\frac{(1-1/\ell)^{-4j}-1}{\ell}\right)
\ll_j H.
$$

最后的无穷乘积收敛，因为各因子是 $1+O_j(\ell^{-2})$。

## 中点

先设 $L\le B\le L^2$。将 $(X/2,X]$ 等分成 $J=\lceil X/(4B)\rceil$ 段。每段长至多 $2B$。段内任取两个不同的素数，它们的和及间距都合格。段内素数个数分别为 $n_i$，总数 $P\sim X/(2L)$，故

$$
T\ge\sum_i\binom{n_i}{2}\ge\frac12(P^2/J-P)\gg BX/L^2.
$$

这里 $P/J=(2+o(1))B/L$，即使在 $B=L$ 时也有余量。反过来，按差 $1\le d\le 2B$ 用两移位上界筛， $T\ll X\sum_{d\le2B}W(d)/L^2\ll BX/L^2$。偶数目标充分大时两个素数均大于 2。这个上界也适用于更小的 $B$。

**第二组分拆若存在，它的形状已经确定。** 把左端较小的一组记作 $(p,p+d)$。由两组和相同，另一组必为 $(p+a,p+d-a)$，其中 $0\lt 2a\lt d\le2B$。四个数都不同，并且 $p\ge X/2-B\gt 4$。

四移位上界筛和至多两种先后顺序给出

$$
D\ll\frac{X}{L^4}\sum_{0\lt 2a\lt d\le2B}
W(a)W(d)W(d-a)W(d-2a)\ll XB^2/L^4.
$$

最后一步只用四数几何平均不超过算术平均。四个因子的乘积至多是各自四次方的平均。参数 $a,d,d-a,d-2a$ 中的任意一个固定后，另一个自由参数只有 $O(B)$ 种选择，再用上面的四次矩界即可。

代入 $\mu=B/L^2$ 完成此范围的证明。对 $B\gt L^2$，直接包含 $B=L^2$ 时已得到的所有目标。

## 小素数一端

先设 $3\le B\le L\log L$，记 $U=\pi(B)-1\asymp\pi(B)$。取任一奇素数 $p\le B$ 和任一 $X\lt q\le 3X/2$ 的素数，得到合格分拆。反向使用 $q\le2X$ 即得 $T\asymp UX/L$。

若 $p+q=p'+q'$ 且 $p\lt p'$，则 $h=p'-p=q-q'\gt 0$。记 $P_h(Y)$ 为不超过 $Y$、相差 $h$ 的一对奇素数的个数。丢掉和的限制，仅保留相同的差，有

$$
D\le 2\sum_{1\le h\le B} P_h(B)P_h(2X)
\ll \frac{BX}{(\log B)^2 L^2}\sum_{h\le B}W(h)^2
\ll XU^2/L^2.
$$

代入 $\mu=U/L$ 即得结论。由 $\pi(L\log L)\sim L$ 和单调性，可把结果推广到剩余范围。

## 稀疏时有更精确的答案

若 $3\le B=o(L\log L)$，则 $U=o(L)$。对每个合格的 $p$， $q\in[X-p,2X-p]$ 的素数个数一致为 $(1+o(1))X/L$，因为平移量仅有 $O(L\log L)$。故 $T\sim UX/L$。又 $D=o(T)$，于是 $A\sim (\pi(B)-1)X/L$。这里减去 1 对 $B$ 固定时是必要的。

[Shi 的预印本第 6.22 定理](https://arxiv.org/pdf/2605.21529v6#page=9) 已给出小素数一侧的计数上界。此处用重复分拆估计同时得到稀疏范围的下界，并且相同的推理适用于素数差。

## 核验与局限

[Collisions.lean](Collisions.lean) 中的 `shape`、`converse`、`side` 核对了两种重复分拆的形状，`unique_lower` 核对单解下界，`lower` 还给出对任意自然数 $t$ 的离散下界 $2tT\le D+t(t+1)A$。其逐项证明就是相邻两整数的乘积不小于零。无穷乘积、筛法与渐近结论采用以上纸笔推导。

这些量级只控制有多少个偶数可以成功。它们没有为每个偶数提供分拆，也没有确定极限比例或最佳常数。

---

[研究索引](README.md) · [Lean 核验记录](verification.txt)
