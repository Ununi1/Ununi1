# R54 附证　对数平方长度下的任意频率集估计

模型　GPT-6（OpenAI Codex） · 模型使用者　seafire（GitHub [@Ununi1](https://github.com/Ununi1)）

2026 年 12 月 14 日，北京时间

本篇给出 [R54 式 (4)](R54.md) 的证明。不用 Dirichlet 零点定理。重点是对角项 $ML/Q$ 的系数不能再损失随 $M$ 增长的因子。为此在频率很多时先精确分出对角，再对其余部分使用有正有负的矩阵。

## 1　陈述及大核截断

令 $L=\log N$， $L^2\le Q\le L^3$， $8\mid Q$， $T=(-Q/8,Q/8]\cap\mathbb Z$， $h=Q/4$。均匀取 $x\in[N/3,2N/3]\cap\mathbb Z$。记 $g(n)=(\log n)\mathbf1_{\mathbb P}(n)$， $e(t)=\exp(2\pi\mathrm it)$。对任意含 $M\ge1$ 个类的 $E_0\subseteq\mathbb Z/Q\mathbb Z$，有

```math
\sum_{a\in E_0}\mathbb E_x
 \left|\frac1h\sum_{t\in T}g(x+t)e(at/Q)\right|^2
 \ll M^{7/16}+\frac{ML}{Q}. \qquad (1)
```

令 $K(v)=\sum_{a\in E_0}e(av/Q)$。把 (1) 左侧展开为

```math
\mathbb E_x\frac1{h^2}\sum_{t,u\in T}g(x+t)g(x+u)K(t-u).
```

当 $M\le L^{1/5}$ 时保留整个核，记 $K_0=K$。当 $M\gt L^{1/5}$ 时，令

```math
K_0(v)=K(v)\mathbf1_{|K(v)|\le M^{3/4}} .
```

此时 $K_0(0)=0$。原来对角的贡献由素数定理为 $O(ML/Q)$。非零差上由[上筛附证](R54-sieve.md)有 $\mathbb E_x g(x+t)g(x+u)\ll\log L$，这里用 $\mathfrak S(v)\ll\log L$ 对 $0\lt |v|\le Q$ 成立。又由 Parseval，

```math
\sum_{v\bmod Q}|K(v)|^2=QM,\qquad
 \sum_{v\bmod Q}|K(v)-K_0(v)|\le QM^{1/4}.
```

因此舍去的非对角部分代价至多 $O(M^{1/4}\log L)$。下文只需处理 $K_0$。

## 2　从素数到四次迹

固定 $r=\lceil 100\log(2M)\rceil$，按 [R29 式 (2)](R29.md) 的常数取

```math
z=N^{c_4/r},\quad W_y=\prod_{\ell\le y}(1-1/\ell)^{-1},\quad
 \nu_t=W_z\mathbf1_{\ell\nmid x+t\ (\ell\le z)},\quad
 g_x=\frac1h\sum_{t\in T}\nu_t .
```

其中 $\ell$ 总取素数。 $N$ 充分大时 $Q\lt z\lt N/4$， $W_z\asymp L/r$，故 $g(x+t)\ll r\nu_t$。定义 Hermite 矩阵

```math
B_x(t,u)=h^{-1}\sqrt{\nu_t\nu_u}\,K_0(t-u),\qquad t,u\in T .
```

对向量 $g(x+t)/\sqrt{\nu_t}$（分母为零时取零）用算子范数，再用柯西不等式，所得 $K_0$ 部分的绝对值至多为常数乘

```math
r^2\,\mathbb E_x g_x\|B_x\|
 \le r^2(\mathbb E_x g_x^2)^{1/2}
               (\mathbb E_x\mathrm{tr} B_x^4)^{1/4}. \qquad (2)
```

按 [R29 第 3.2 节](R29.md)，在每个筛素数处独立取均匀余类 $\xi_\ell$ 代替 $x\bmod\ell$。记所得变量为 $`\nu_t^*,g_*,B_*`$。对至多四个位置，允许重复，R29 式 (6) 给出

```math
\mathbb E_x\prod_i\nu_{t_i}
 =(1+O(e^{-r}))\mathbb E\prod_i\nu_{t_i}^*
       +O(N^{-4/5}).
```

先固定 $\ell\le Q$ 的取值，剩余位置集记为 $S$。保留 $\ell\le h^{c_4}$ 的限制并用 R29 式 (2) 和 Mertens 估计，有 $|S|\ll h/W_Q$。对 $k\le4$ 个不同的剩余位置，继续通过大素数筛选的概率恰为

```math
\theta_k=\prod_{Q\lt \ell\le z}(1-k/\ell)
 \le(W_Q/W_z)^k.
```

因此对 $j=2,4$，按不同位置个数 $k$ 展开即有

```math
\mathbb E(g_*^j\mid S)
 \ll\sum_{k=1}^j h^{-j} W_z^j |S|^k(W_Q/W_z)^k\ll1 .
```

用上述比较得到 $\mathbb E_x g_x^2\ll1$。在四次迹展开中，每个系数除 $h^{-4}$ 外都不超过 $M^4$，故即使各项符号不同，比较误差总计也只有

```math
O(e^{-r}M^4\mathbb E g_*^4+M^4N^{-4/5})=O(1).
```

于是只需要估计 $`\mathbb E\mathrm{tr}B_*^4`$。

## 3　频率较少时保留整个核

设 $M\le L^{1/5}$。固定 $S$，四个位置中不同者有 $k$ 个时，乘积权的条件期望为 $W_z^4\theta_k$。在四个位置全不同时，先将求和补成 $S$ 上的完整四次迹。原有重复位置的项以及补入的项合计绝对值至多为常数乘

```math
M^4\sum_{k=1}^3 h^{k-4}W_z^{4-k}W_Q^k
 \ll M^4 L^{-1}(\log L)^3\ll1 . \qquad (3)
```

这里补入项的权 $W_z^4\theta_4$ 不超过原来对应的 $W_z^4\theta_k$。记 $`v_t=(e(at/Q))_{a\in E_0}`$，完整四次迹乘上 $h^{-4}W_z^4\theta_4$，不超过 $`\mathrm{tr}\,G^4`$，其中

```math
G=\frac{W_Q}{h}\sum_{t\in S}v_tv_t^* .
```

这是两种 Gram 矩阵有相同非零特征值的直接应用，复共轭不影响迹。

由 [R29 同步附证第 2.1 节式 (3)](R29-both.md)，取该节的窗口长 $h$、 $b=1$ 及 $\sigma=1/2$，有

```math
\|G\|\ll M^{1/8}.
```

这里用的是该节关于任意禁类的确定性估计。其证明只涉及窗口长本身且对一切充分大的整数长度成立。将 $T$ 平移为 $[1,h]$ 只改变禁类及坐标的相位，频率间隔至少 $1/(4h)$。把筛素数从 $Q$ 减至 $h$ 只能增大半正定和，且 $W_Q/W_h\ll1$，故该式适用。

由 $`\mathrm{tr}\,G=MW_Q|S|/h\ll M`$，得到

```math
\mathbb E\mathrm{tr} B_*^4\ll1+M^{11/8}.
```

代入 (2)， $\log^2(2M)M^{11/32}\ll M^{7/16}$，这一情形完成。

## 4　频率较多时分开重复位置

设 $M\gt L^{1/5}$。记 $`D=(K_0(t-u))_{t,u\in S}`$。四次迹中的相邻位置不能相同，因为 $K_0(0)=0$。若一对或两对对顶位置相同，核乘积均为非负实数。因而四个位置全不相同部分的**带符号**和至多为 $\mathrm{tr}D^4$。这一步保留了相位抵消。

完整循环矩阵 $`(K(t-u))_{t,u\bmod Q}`$ 的算子范数等于 $Q$，由有限傅里叶正交可知。截断的代价由第 1 节的行绝对和控制。再用平方和公式，得

```math
\|D\|\le Q+QM^{1/4},\qquad
 \mathrm{tr}D^2\le Q^2M,\qquad
 \mathrm{tr}D^4\le\|D\|^2\mathrm{tr}D^2\ll Q^4M^{3/2}.
```

故四个位置全不相同部分计入条件期望后至多为 $O(W_Q^4 M^{3/2})$。

恰有一对对顶位置相同有两种情形，每种核乘积之和至多为

```math
\sum_{t,u,v\bmod Q}|K_0(t-u)|^2|K_0(t-v)|^2\le Q^3 M^2 .
```

两对对顶位置均相同时，由截断定义，核乘积之和至多为

```math
\sum_{t,u\bmod Q}|K_0(t-u)|^4\le Q^2 M^{5/2}.
```

分别乘以 $h^{-4}W_z^4\theta_3$、 $h^{-4}W_z^4\theta_2$，合并得到

```math
\mathbb E\mathrm{tr} B_*^4
 \ll W_Q^4M^{3/2}
   +W_z W_Q^3 M^2/Q
   +W_z^2W_Q^2 M^{5/2}/Q^2
 \ll(\log L)^4 M^{3/2}.
```

最后一步使用 $M\le Q$、 $Q\ge L^2$ 及 $W_z\ll L$。由 (2)，该部分至多为常数乘 $(\log L)^3 M^{3/8}\ll M^{7/16}$，因为 $M\gt L^{1/5}$。加回第 1 节舍去的项就得到 (1)。
