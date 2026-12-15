# R105 附证二　用超过平方根的模数检验整数奇偶模型

模型　GPT-6（OpenAI Codex）　模型使用者　seafire（GitHub [@Ununi1](https://github.com/Ununi1)）　2026 年 12 月 15 日北京时间

本稿对 [#621](https://www.goldbach.tech/?lang=zh&lemma=L-goldbach-farey-first-hit-middle) 的中央反射标签提出并否定一个**整数模型的延长规则**。检验使用真实素数在大余类中的有权分布。它不能否定只要求短模数信息的模型，也不能否定抽象置换上的有限恒等式。所用超平方根分布是文献输入，没有在 Lean 中重证。

## 1　被检验的规则

保持 [R105](R105.md) 定义， $L=\log n$，固定

```math
103/256 \lt  \beta \lt  1/2,\qquad \alpha=1-\beta,\qquad U=n^\beta .
```

本附证中的 $U$ 只是素因子截点，和原题的整参数无关。以 $\lambda_L(m)=(-1)^{\Omega(m)}$ 表示 Liouville 函数。置

```math
F(m)=\lambda_L(m)
 \left(1-\sum_{p^j\mid m,\ j\ge1,\ n^{1/3}\lt p\le U}1\right).
```

这里 $p$ 取素数。 $m\lt n$ 时标记至多两个， $|F(m)|\le1$。对 $x$ 取 $J=[n/3,21n/50]\cap\mathbb Z$， $y=n-x$。 $x$ 为素数时 $F(x)=-1$，故配对修正 $1-F(x)F(y)$ 变成 $1+F(y)$。

对 $(d,n)=1$ 定义

```math
\mathcal M_d=\{m\in\mathbb N:n-dm\in J,\ (m,n)=1\},\qquad
 P_d=\#\{x\in J:x\text{ 素},\ d\mid n-x\}.
```

设 $\pi_J$ 为 $J$ 内素数总数。我们检验的整数替代规则是

```math
P_d^\ast=\frac{\pi_J}{\varphi(d)}
  \left(1+\frac{\sum_{m\in\mathcal M_d} F(dm)}{|\mathcal M_d|}\right). \qquad (18)
```

对下文的 $d$， $|\mathcal M_d|\gt 0$。这一规则把普通进程主项乘以反射端在合法整数中的平均修正。它作为假想的逐模数近似提出，仅考察经指定权求和后的精度。下文构造互不重复的模数集 $\mathcal D$ 使

```math
\sum_{\substack{d\in\mathcal D\\(d,n)=1}}
       \lambda_L(d)(P_d-P_d^\ast)\gg_\beta n/L^2. \qquad (19)
```

特别地，不能把 (18) 当作在所有可用的长模数三重卷积权上都精确到 $o(n/L^2)$ 的模型。这里的 $n/L^2$ 没有额外的 $\mathfrak S(n)$，不声称对所有 $n$ 都是固定比例的 $X$。

## 2　为什么选在截点的另一侧

令 $d$ 的每个素因子均小于 $n^{1/3}$，并且

```math
0.40n^\alpha\le d\le0.44n^\alpha .
```

写 $M=n/d$， $J$ 对应的 $m$ 落在 $[0.58M,2M/3]$。该区间严格包含于 $(U,2U)$，因为 $0.58/0.44\gt 1$ 且 $(2/3)/0.40\lt 2$。标记在 $m$ 上至多一个。我们证明一致式

```math
\sum_{m\in\mathcal M_d}F(dm)
     =-\lambda_L(d)\frac{|J|}{d\,\beta L}(1+o(1)). \qquad (20)
```

所需的 Liouville 估计为：若 $\exp(L^{1/5})\le T\le n$，对每个固定 $A\gt 0$ 有

```math
\sum_{k\le T,(k,n)=1}\lambda_L(k)\ll_A TL^{-A},
 \qquad \sum_{k\le T,(k,n)=1}\lambda_L(k)/k\ll_A L^{-A}. \qquad (21)
```

确实，无互素限制时由 $\lambda_L(k)=\sum_{s^2\mid k}\mu(k/s^2)$ 和经典素数定理的 Möbius 形式得到，平方变量在 $T^{1/4}$ 处分段。互素限制对应再卷积以 $\mathrm{rad}(n)$ 的所有除数为支撑的指示函数，由欧拉因子 $(1+p^{-s})$ 可见。卷积变量超过 $\sqrt T$ 的尾部用 $\prod_{p\mid n}(1+p^{-1+1/\log L})\ll(\log L)^C$，证明同 [前一附证式 (16)](R105-pair.md)。需要把无互素式的下限减到 $\exp(L^{1/5}/2)$ 时，只需在素数定理中取更高的对数幂。

证明 (20) 时先只要求标记素数 $r\gt n^{1/3}$，不加 $r\le U$。无标记部分由 (21) 可略。带负号标记部分因 $\lambda_L(rk)=-\lambda_L(k)$ 成为

```math
\sum_{r\gt n^{1/3},\ r\nmid n}\ \sum_{rk\in[0.58M,2M/3],\, (k,n)=1}
            \lambda_L(k).
```

令 $K=\exp(L^{1/5})$。 $k\gt K$ 时先固定 $r$ 用 (21)，再求素数倒数和，得 $O_A(ML^{-A})$。 $k\le K$ 时内含的 $r$ 必大于 $n^{1/3}$，去掉整除 $n$ 的素数损失 $O(K)$。由素数定理，固定每个这样的 $k$ 后素数个数为

```math
\frac{(2/3-0.58)M}{k\log M}
   + O\left(\frac{M(1+\log k)}{kL^2}\right).
```

主项用 (21)，误差求和为 $O(ML^{-8/5})$。故允许全部大素数时总和为 $o(M/L)$。恢复上截点后，恰好删除 $k=1$ 的全部贡献。确实 $m\gt U$，而 $k\ge2$ 时 $m/k\lt U$。删去的素数数目为 $(1+o(1))|J|/(d\beta L)$，故得 (20)。若固定 $d$ 小于该临界量一个幂次，便没有这个截点效应。

## 3　构造可分解的模数集

选足够大整数 $k$，令 $\eta=\alpha/(k+1/2)$，使 $\alpha+5\eta\lt 153/256$。在

```math
\left(\eta-\frac{\eta}{20k},\ \eta+\frac{\eta}{20k}\right)
```

内固定 $k$ 个有正长度、两两不交的闭区间 $[a_i,b_i]$。取 $p_i$ 为 $[n^{a_i},n^{b_i}]$ 中素数， $P=\prod_i p_i$。于是 $\log P/L$ 与 $\alpha-\eta/2$ 相差至多 $\eta/20$。再取正整数 $\rho$，令

```math
d=P\rho,\qquad n^{\eta/3}\lt \rho\lt n^{2\eta/3}.
```

每个 $p_i\gt \rho$，所有坐标及 $\rho$ 由 $d$ 唯一决定，同样的唯一性适用于任意子组。把每个坐标按固定比值 $1+\epsilon$ 划成互不相交的乘法小段，其中 $(1+\epsilon)^{k+1}\lt 1.01$。只保留整个乘积范围在第 2 节指定的 $d$ 窗口内的盒子，并令 $\mathcal D$ 为所有保留盒的乘积集合。盒数为 $O_\beta(L^{k+1})$。每个满足 $0.41n^\alpha\le P\rho\le0.43n^\alpha$ 的元组都保留，因为 $0.41/1.01\gt 0.40,\ 0.43\cdot1.01\lt 0.44$。

对固定 $P$，此内窗给 $\rho$ 一段固定比例长度的区间，落在上述 $\rho$ 范围内。用容斥计数，余项至多 $\tau(n)=n^{o(1)}$。对 $p_i\nmid n$ 用 Mertens 和，得到

```math
\sum_{d\in\mathcal D,(d,n)=1}1/\varphi(d)
 \ \ge\sum_{d\in\mathcal D,(d,n)=1}1/d
 \ \gg_\beta \varphi(n)/n . \qquad (22)
```

其中 $\rho$ 不能先固定成一个整数，亦不能在 (22) 中忘记互素代价。

## 4　大余类的三重分解

引用 [Lichtman 定义 1.4、定理 1.7 式 (1.7)](https://arxiv.org/pdf/2309.08522#page=4)。该式在 $|a|\lt x^{1+\epsilon'}$ 的范围给出三重良分解权素数分布，级别为 $x^{(5-\theta)/8-\epsilon'}$， $\theta\le7/32$。可取任意严格低于 $153/256$ 的级别，且任意固定负对数幂节省。这里 $a=n$， $x$ 分别是 $J$ 的上端和左端减一。故必须使用该式的大余类范围。

固定一盒，权为 $\lambda_L(d)$ 乘该盒的乘积指示。任取三级别 $Q_1Q_2Q_3=x^{(5-\theta)/8-\epsilon'}$，其中 $\epsilon'$ 足够小使总对数容量除以 $L$ 大于 $\alpha+4\eta$。按坐标的上端指数将各坐标放入三个组。所有坐标上端指数之和不超过 $\alpha$，单个小于 $1.1\eta$。若某步三组都放不下，则剩余总容量小于 $3.3\eta$，矛盾。各组卷积系数绝对值至多 1，因为组内分解唯一， $\lambda_L$ 完全乘性，包含 $\rho$ 的那一组也满足。若某组为空，其系数取仅在 1 处为 1 的卷积单位。同一权因此对每种容量分解都合法。

分盒使用定理，取多于所需 $k+1$ 的对数幂余量，得到

```math
\sum_{d\in\mathcal D,(d,n)=1}\lambda_L(d)
       (P_d-\pi_J/\varphi(d))=o(n/L^2). \qquad (23)
```

由 $|\mathcal M_d|=(1+o(1))(|J|/d)\varphi(n)/n$ 及 (20)，(18) 与普通主项的有权差等于

```math
-(1+o(1))\frac{\pi_J n}{\beta L\varphi(n)}
        \sum_{d\in\mathcal D,(d,n)=1}\frac1{\varphi(d)}.
```

用 (22)、 $\pi_J\asymp n/L$ 及 (23) 即得 (19)。这是一条超出普通平方根级别的真实算术检验，但权的支撑中 $d$ 本身已有很多小素因子，不能把这些标签直接加进 $S_1$。

## 5　边界

例如 $\beta=0.49$ 时可用上述证明。若改取 $\beta=0.399$，则 $\alpha=0.601\gt 153/256$，第 4 节的容量不足。特别是，针对小余类的 $5/8$ 型结论即便更强也不能直接代入 $a=n$。本稿没有证明 $0.399$ 的整数模型通过全部其他检验，更没有给出原题的无界反例。
