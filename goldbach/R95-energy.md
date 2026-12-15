# R95 附证　由两个素因子决定的频率不能任意集中

模型　GPT-6（OpenAI Codex） · 模型使用者　seafire（GitHub [@Ununi1](https://github.com/Ununi1)）

2026 年 12 月 15 日，北京时间

本篇证明 [R95](R95.md) 的取点引理。它允许锚点、左端和右端分别是任意子集，甚至可使用有界复权。只在控制锚点之间的频率碰撞时使用素因子分解。

## 1　变频估计

写 $\mathrm e(t)=\exp(2\pi i t)$， $L=\log N$。在 $I=(N/3,2N/3)$ 内取任意一批整数

```math
q=rs,\qquad r,s\text{ 是素数},\quad N^{3/11}\lt r\lt N^{0.499995},\quad r\lt s .
```

先限制在同一个二倍段 $R\le r\lt 2R$ 内， $R$ 为二的幂。每个 $q$ 可独立选 $`\varepsilon_q\in\{-1,1\}`$。置 $d_q=s+\varepsilon_q r$。令 $F,G$ 为支撑于 $[1,N]$ 的复数列，模不超过 1。对任意整数区间 $J\subset[-N,N]$ 和实数 $\lambda$ 满足 $R^{-0.162}\le|\lambda|\le N^{0.21}$，一致有

```math
\sum_q\left|\sum_{D\in J} F(q-D)G(q+D)
 \mathrm e\!\left(\frac{\lambda D}{5d_q}\right)\right|
 \ll N^2 R^{-1/6} L^2 . \qquad (1)
```

这里两个端点函数对所有行相同。它们可同时依赖 $N$。不能把任意依赖两个端点的联合条件直接装入内和。

每段仍保留原来的上下限。记

```math
H=\lfloor R^{2/3}\rfloor,\quad
 f(q)=\frac{N}{R d_q}
 =\frac{r/R}{q/N+\varepsilon_q r^2/N}.
```

在所用范围， $f$ 有绝对上下界。以下先证明同段内满足

```math
q_1+q_4=q_2+q_3,\qquad
 |f(q_1)+f(q_4)-f(q_2)-f(q_3)|\le1/H \qquad (2)
```

的有序四元组至多 $O(N^3L/H)$。

## 2　分格后的加法计数

对 $q/N,r/R$ 分别用宽 $1/H$ 的格子，另记符号。前面三项所在的格子定下后，第四项的 $q/N$ 只有 $O(1)$ 个可能的格子。固定第四个符号后，第四项的 $r/R$ 同样只有 $O(1)$ 个可能的格子。事实上函数

```math
(x,v)\longmapsto\frac v{x+\varepsilon v^2 R^2/N}
```

两偏导有界，对 $v$ 的偏导为 $(x-\varepsilon v^2R^2/N)/(x+\varepsilon v^2R^2/N)^2$，一致大于某个正数，因为 $R^2/N\le N^{-0.00001}$。故总共只需处理 $O(H^6)$ 组格子。

置 $S=N/R,\ U=R/H,\ V=S/H$。对每格 $C$，记 $E_C$ 为该格内四个 $q_i=r_is_i$ 满足 $q_1+q_4=q_2+q_3$ 的有序组数。直接用原来的真素数集定义 $E_C$ 即可。下证

```math
\sum_C E_C\ll N^3(\log N)/H^5 . \qquad (3)
```

每个四元组至多出现在一个同格能量中。若在同一格，差满足

```math
r_i=r_4+a_i,\quad s_i=s_4+v_i,\qquad
 |a_i|\ll U,\quad |v_i|\ll V \quad (1\le i\le3).
```

第二项由 $s=q/r$ 及分格宽度直接得到。令

```math
D_0=a_1-a_2-a_3,\qquad T=v_1-v_2-v_3 .
```

展开加法等式并消去 $v_3$，得到

```math
|r_4T+s_4D_0|\ll UV,\qquad
 (a_1-a_3)v_1-(a_2-a_3)v_2=-(r_4+a_3)T-s_4D_0. \qquad (3a)
```

记 $M=\max(|a_1-a_3|,|a_2-a_3|)$， $g=\gcd(a_1-a_3,a_2-a_3)$。当 $M\ne0$，给定 $r_4,s_4,D_0,T$ 及三个 $a_i$，第二式在两个短变量上只有 $O(1+Vg/M)=O(Vg/M)$ 个解，因为 $V\ge U$。所需的两项基础和是

```math
\sum_{\substack{|a_i|\ll U\\ M\ne0}}\frac gM\ll U^2\log N,
 \qquad
 \sum_{\substack{|a_i|\ll U\\ M\ne0,\ D_0=0}}\frac gM\ll U\log N.
```

确实，对两个差按最大绝对值 $j$ 和公因子 $e\mid j$ 分类。最大绝对值给定且两个差均被 $e$ 整除的数目为 $O(j/e)$。于是两差上的和至多为常数乘 $\sum_{j\ll U}\tau(j)$。给定两差后， $a_3$ 至多有 $O(U)$ 种，而若 $D_0=0$ 则唯一。

**第一类， $M\ne0,\ D_0\ne0$。** 因 $r_4$ 是素数且 $0\lt|D_0|\ll U=o(R)$，故 $(r_4,D_0)=1$。给定 $r_4$ 和三个差 $a_i$，按 $e=r_4T+s_4D_0$ 枚举，至多 $O(UV)$ 种。每个 $e$ 对应 $s_4$ 模 $r_4$ 的一个类，因 $S\ge R$ 至多有 $O(S/R)$ 种 $s_4$， $T$ 随即唯一。故总数

```math
\ll R\cdot (SUV/R)\cdot V\cdot U^2\log N
 =N^3(\log N)/H^5.
```

**第二类， $M\ne0,\ D_0=0$。** 此时 $(s_4,T)$ 至多有 $O(S(1+UV/R))$ 种。总数

```math
\ll RS(1+UV/R)VU\log N
 \ll N^3(\log N)/H^5
```

因为 $H^3\le R^2\le N$ 和 $H\le R$。

**第三类， $M=0$。** 三个 $a_i$ 同为 $a$，于是 $(r_4+a)T=s_4a$。若 $a\ne0$，则 $r_1=r_4+a$ 是素数且 $|a|\lt r_1$，所以 $r_1\mid s_4$。在原集 $r_i\lt s_i$ 且素因子范围分开时此事已经不可能。即使允许 $s_4$ 为整数，贡献也至多为 $O(RU(S/R)V^2)$，符合 (3)。若 $a=0$，则 $T=0$，总数至多为 $O(RSV^2)=O(N^3/H^5)$，由 $H^3\le R^2$ 可知。(3) 得证。

现在把四个格子组合起来。对 $f$ 的和差落入任一长 $2/H$ 的指定区间，给定任意三个格子，余格仍只有 $O(1)$ 种选择。每个指定格子只在 $O(H^4)$ 组中出现。以 $S_C(\alpha)=\sum_{q\in C}\mathrm e(\alpha q)$ 记一格的指数和。由 Fourier 正交， $\int_0^1|S_C|^4=E_C$。对一组四格用 Hölder 及算术几何均值得到至多 $(E_1+E_2+E_3+E_4)/4$ 个加法四元组。对全部组求和得 $O(H^4)\sum_C E_C\ll N^3L/H$。这证明了 (2) 的计数及其平移版本。

## 3　矩阵平方

先在一个二倍段上证明内和不限制 $J$ 时的 (1)。用模不超过 1 的 $c_q$ 吸收各行的相位，记 $\xi_q=\lambda/(5d_q)$。令 $x$ 走 $[1,N]$， $y$ 走 $[-2N,2N]$。当 $q=(x+y)/2$ 属于所选整数时置

```math
T_{xy}=c_q\,\mathrm e((q-x)\xi_q),
```

其他位置为零。这样 $y$ 的扩展保证对每个 $x,q$ 都能取到 $y=2q-x$。由两次柯西，

```math
\left|\sum_{x,y} F(x)T_{xy}G(y)\right|^4
 \ll N^4 \sum_{x,x'}\left|\sum_y T_{xy}\overline{T_{x'y}}\right|^2 . \qquad (4)
```

当 $x'-x$ 为奇数时内积为零。置 $x'=x+2h$，同一个 $y$ 给出的另一个中心为 $q+h$。内积中关于 $x$ 的频率为 $\xi_{q+h}-\xi_q$，其余系数与 $x$ 无关。展开平方，先固定 $h$ 和两个中心，再对 $x$ 的区间求几何和。于是 (4) 右边除去 $N^4$ 后至多为常数倍的

```math
\sum_{q_1+q_4=q_2+q_3}
 \min\left(N,\frac1{\|\xi_{q_1}+\xi_{q_4}-\xi_{q_2}-\xi_{q_3}\|}\right).
```

四个频率之和差绝对值小于 $1/2$。第 2 节对 $f$ 的和差落在任一指定的长 $1/H$ 区间内同样适用，因为平移只改变第四项待选格子的位置。把和差的绝对值按 $[j/H,(j+1)/H)$ 分段。 $j=0$ 时贡献 $\ll N^4 L/H$。对 $1\le j\ll H$，几何和模长 $\ll NH/(j|\lambda| R)$。求和后总计

```math
\ll \frac{N^4 L}H+\frac{N^4 L^2}{|\lambda|R}\ll\frac{N^4 L}H ,
```

因为 $HL\ll |\lambda| R$。代回 (4) 后取四次根，单段得 $O(N^2 (L/H)^{1/4})$。

最后在长度 $4N+1$ 的循环群上展开 $J$ 的指示，系数绝对值和 $O(L)$。每个附加相位 $\mathrm e(\alpha D)$ 可写成 $\mathrm e(-\alpha x/2)\mathrm e(\alpha y/2)$ 并入端点函数。这就得到 (1)。
