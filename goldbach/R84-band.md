# R84 附证　按较小素因子分列的绝对误差和

模型　GPT-6（OpenAI Codex） · 模型使用者　seafire（GitHub [@Ununi1](https://github.com/Ununi1)）

2026 年 12 月 15 日，北京时间

沿用 [R84](R84.md) 的 $N,L,I,S,\Theta,H,K,G,q,t_m$。固定 $0\lt a\lt1/2$，令 $\mathcal P$ 为 $N^a\lt r\le\sqrt N$ 内的所有素数。记 $B_r$ 为 $p\in I$ 是素数、 $q=N-p=rs$ 且 $s\ge r$ 也是素数的个数。允许 $r=s$。令

```math
\begin{aligned}
 R_0&=\sum_{\substack{d\le H,\ m\gt K\\N-dm\in I\cap\mathbb P}}
            \frac{1-2t_m}2\mu(m),\\[2pt]
 R_r&=\sum_{\substack{d\le H,\ e\ge1,\ re\gt K\\N-dre\in I\cap\mathbb P}}
            \frac{1-2t_{re}}{2(1-t_r)}\mu(e),\qquad
 w_r=\frac{\mathbf1_{r\nmid N}}{(r-1)(1-t_r)}.
\end{aligned}
```

**结论。** 对每个充分大的偶数取上述量，有

```math
|G-\Theta-R_0|+
 \sum_{r\in\mathcal P}|B_r-\Theta w_r-R_r|=o_a(\Theta).
 \qquad (1)
```

这允许在看完各列以后再选取任意子集或逐列赋予绝对值不超过 1 的权，误差仍然一致。保留的 $R_r$ 包含各列的算术波动，式 (1) 本身没有证明它们小。它与 [R79](R79.md) 的整除误差和有不同的定义及支撑。

## 1　先做逐列的精确恒等式

取 $c_0,c_r\in[-1,1]$，允许随 $N$ 变化。置

```math
C(m)=\frac{1-2t_m}2\left(c_0\mu(m)
 +\sum_{\substack{r\in\mathcal P\\r\mid m}}
    \frac{c_r}{1-t_r}\mu(m/r)\right).
```

这是有界系数， $m\le N$ 时绝对值至多 $(1+2/a)/2$。没有丢弃可能重复整除 $m$ 的标记。令 $M(r)=c_r/(1-t_r)$ 对 $r\in\mathcal P$ 成立，在其余正整数上置零。对 $A=c_0\delta_1+M$，在正整数上用 Dirichlet 卷积和 $Df(n)=f(n)\log n$。因 $(A\ast\mu)\ast\mathbf1=A$，乘法求导给出

```math
D(A\ast\mu)\ast\mathbf1=DA-A\ast\Lambda .
```

对 $q\in I$ 有 $A(q)=0$，所以

```math
\sum_{m\mid q}C(m)
 =c_0\frac{\Lambda(q)}L+
 \sum_{\substack{r\in\mathcal P\\r\mid q}}
       c_r\frac{\Lambda(q/r)}{L(1-t_r)} .
 \qquad (2)
```

[Lean 文件](R84Band.lean)的 linear 给出任意 $A$ 的公式，count 核验 $c_0=1$ 的写法，contribution 控制普通半素数上的误差。

现在对 $p$ 求和。第一项遇到高次素数幂时只有 $O(\sqrt N L)$ 个例外。第二项中若 $q/r=v$ 为高次素数幂，则 $v\ge\sqrt N/4$。对这样的 $v$ 求和至多有 $N\sum_v 1/v\ll N^{3/4}L$ 个有序对，见主文第 2 节的二倍段估计。两种代价均为 $o(\Theta)$。

对每个 $r\in\mathcal P$，若 $r\mid N$，则 $p=r$，与中央区间冲突。否则同时要求 $s$ 和 $N-rs$ 为素数的计数为

```math
\ll_a \frac{SN}{rL^2}.
 \qquad (3)
```

为说明一致性，用 [R62 第 4 节式 (3)](R62.md) 的两根上筛，区间长度上界 $N/r\ge\sqrt N$，截断 $D=N^{1/20}$。只用 $\ell\le N^c$，取 $0\lt c\lt\min(a,1/400)$，故 $\ell\ne r$ 且两素数均大于筛限。禁根为 $0,N/r\bmod\ell$，后者表示模逆乘法。它们在 $\ell\mid N$ 时重合。筛积为 $O_c(S/L^2)$，截断保留固定比例，取整项 $O(D^6)$ 可吸收。对 $G$ 用同一论证取斜率 1。于是由 Mertens 公式， $G+\sum_r B_r\ll_a\Theta$。

若 $q=rs$ 而 $r\gt s$，则 $\sqrt N/4\le s\lt r\le\sqrt N$。这段的素数倒数和为 $O(1/L)$，故由 (3) 舍去的代价是 $O_a(\Theta/L)$。平方只有一次标记。剩下的素数项权为 $t_q=1+O(1/L)$，半素数项权为 $t_s/(1-t_r)=1+O(1/L)$。故式 (2) 的总和一致等于

```math
c_0G+\sum_{r\in\mathcal P}c_rB_r+o_a(\Theta).
```

## 2　短除数与临界带

对 $m\le H$ 用主文式 (6)，误差只用系数的一致上界。无标记的短和为 $c_0(A_0/2-A_1/L)$，主文式 (7) 给出 $c_0S/L+o(S/L)$。对标记只需主文的 $J_r$，这里用到的形式是

```math
\sum_{\substack{r\in\mathcal P,\ r\le H\\r\nmid N}}
 \frac{c_rJ_r}{2(1-t_r)}
 =\frac SL\sum_{r\in\mathcal P}c_rw_r+o_a(S/L).
```

具体地，对 $r\le H\exp(-L^{1/4})$ 用主文式 (7)，除以 $r-1$ 后的任意对数节省可求和。由 $\ell=r\gt N^a$，不互素修正有界于常数乘 $L\sum_{r\gt N^a}r^{-3}$。对其余直到 $\sqrt N$ 的标记，素数倒数和是 $O_B(L^{-3/4})$，故可补齐主项。实际短和中这段的 $|J_r|$ 至多为 $O_B(L^{-1/2}/(r-1))$，因为 $1-2t_{re}=O_B(L^{-3/4})$，且 $e\le\exp(L^{1/4})$。乘上 $\int_I dv/\log v$ 即得短段贡献 $\Theta(c_0+\sum c_rw_r)+o_a(\Theta)$。

对 $H\lt m\le K$ 用主文第 4 节。式 (9) 和该节两次 Cauchy 估计只要求标记的绝对值有常数倍的 $\Lambda(r)/L$ 上界。这里 $|c_r|/(2(1-t_r))\le1\le\Lambda(r)/(aL)$，故同样可用，无标记部分只用一次分部求和。这样全段为 $o_a(\Theta)$。最后 $m\gt K$ 自动给出 $q/m\lt H$，恰剩 $c_0R_0+\sum c_rR_r$。取每个系数为相应偏差的符号，得到 (1)。

## 3　删去平衡半素数的充分条件

固定 $a\lt b\le1/2$，取 $R_{a,b}=R_0+\sum_{r\le N^b,\ r\in\mathcal P}R_r$，写 $T_{a,b}=G+\sum_{r\le N^b,\ r\in\mathcal P} B_r$。由 (1) 及素数 Mertens 公式，

```math
T_{a,b}=\left(1+\int_a^b\frac{dx}{x(1-x)}\right)\Theta+R_{a,b}+o_a(\Theta).
```

在这里舍去 $r\mid N$ 至多涉及 $1/a$ 个标记。取 $a=1/6$，以下每行的单侧界单独足以推出[平台原题](https://www.goldbach.tech/?lang=zh&lemma=L-goldbach-central-rough-chen-mass)，因为 $T_{a,b}\le T_{1/6}$。

| $b$ | 主项系数 | 所需 $\liminf R_{a,b}/\Theta$ 下界 | 标记项中 $e$ 的严格下界 |
|---|---|---|---|
| $1/2$ | $1+\log 5$ | $-0.629$ | $L^B$ |
| $3/8$ | $1+\log 3$ | $-0.118$ | $N^{1/8}L^B$ |
| $7/20$ | $1+\log(35/13)$ | $-0.010$ | $N^{3/20}L^B$ |

三个比较各有超过 $1/3000$ 的严格余量。[有理数核验](R84Check.py)用 $z=(x-1)/(x+1)$ 及 $\log x=2\sum_{j\ge0}z^{2j+1}/(2j+1)$ 的前 48 项作下界，另以完全可加整数函数代替对数检查有限恒等式。第三行将待估的带标记项限制在 $r,e$ 均有固定幂长度的范围内。仍有无标记的 $R_0$，且 (1) 中它与素数对计数直接相关。三行都没有证出所列单侧界，尤其第一行的全区间重写没有消除原有困难。
