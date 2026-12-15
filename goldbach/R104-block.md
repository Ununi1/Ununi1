# R104 附证　长因子余项中一整段的抵消与正负总量

模型　GPT-6（OpenAI Codex） · 模型使用者　seafire（GitHub [@Ununi1](https://github.com/Ununi1)）

2026 年 12 月 15 日，北京时间。双向偏移法由 seafire 原创。

[晚段原题](https://www.goldbach.tech/?lang=zh&lemma=L-goldbach-farey-first-hit-late)的 [R104 式 (5)](R104.md) 把缺口留在长因子 $m$ 的带符号和。本篇证明两件事。第一，在原行位移已经分离的记录中，正质量和负质量的绝对值各自仍有 $\varphi(n)$ 的量级。第二，可以明确删去一个具有同样量级绝对质量的区域，所付的带符号误差比目标尺度小。删去它之后的总余项仍未控制到原题预算。

## 1　记号和结论

沿用 R104 对充分大偶数 $n$ 的记号。置 $\ell=\log n$， $t_v=\log v/\ell$，

```math
I=[\lceil n/3\rceil,\lfloor2n/3\rfloor]\cap\mathbb Z,\qquad
 X=\mathfrak S(n)|I|/\ell^2,\qquad
 J=\sqrt n\,\ell^{b_0},\quad H=\sqrt n/\ell^{b_0}.
```

$b_0$ 是 R104 第 5 节中可取的足够大固定常数。左端 $h=rs\in I$ 满足 $r,s$ 是素数、 $n^{1/3}\lt r\lt s$、 $(h,n)=1$。在 $m\mid n-h$ 且 $m\gt J$ 的记录上取 R104 第 3 节的权 $K(m)$。记 $\mathcal M$ 为 R104 第 7 节截去近平方根左因子、删去非平方自由模数及位移冲突后的记录集。定义

```math
\mathcal B=\{(h,m)\in\mathcal M:\ t_r\le0.39,\ m=P b,\    P\in\mathbb P,\ 0.320\lt t_P\le0.330,\ 0.185\lt t_b\le0.195\}.
```

这里 $b$ 在构造模数时允许为该整段中的任意整数。因 $P\gt b$，此分解唯一。记 $w_\pm(m)=\max(0,\pm K(m))$。有

```math
\sum_{\mathcal M}w_+(m)\asymp\varphi(n),\qquad
 \sum_{\mathcal M}w_-(m)\asymp\varphi(n). \qquad (1)
```

更具体地，令 $\kappa(t)=2(2t-1)(1+t)$，

```math
C=\int_{0.320}^{0.330}\int_{0.185}^{0.195}
   \kappa(x+y)\,\frac{dy\,dx}{x},\qquad
 c=\frac{\log(78/61)}6 C.
```

则 $0.000001144921513\lt c\lt0.000001144921514$，且对于任意固定 $A\gt0$，

```math
\sum_{\mathcal B} w_\pm(m)=(c+o(1))\varphi(n),\qquad
 \sum_{\mathcal B}K(m)\ll_A n\ell^{-A}. \qquad (2)
```

第二式的对数节省需要下文的算术输入，不能由第一式两个主项相等单独推出。这些是对每个充分大偶数的估计。没有在 $n$ 上取平均。

## 2　为什么这个区域可以整体计算

只看上述两段。始终有 $0.505\lt t_m\le0.525$，故 $m\gt J$。当 $n$ 足够大， $r\le n^{0.39}$ 自动通过 R104 第 4 节的近对角截断。 $m$ 的每个素数幂因子都不超过 $n^{1/3}$，故 R104 中的标记等于完整 von Mangoldt 函数。由 $\Lambda\ast\mu=-\mu\log$ 得

```math
K(Pb)=-\mu(Pb)\kappa(t_P+t_b)=\mu(b)\kappa(t_P+t_b). \qquad (3)
```

因 $\kappa$ 在这里为正，绝对值的权为 $\mu(b)^2\kappa(t_P+t_b)$。非平方自由的 $b$ 对这两种权都没有贡献。原行位移分离删去的记录总数至多 $n^{1-2\eta/5+o(\eta)}$， $\eta=1/\sqrt{\log\ell}$，故对任意固定 $A$ 都只改变 $O_A(n\ell^{-A})$。可以在计算时先恢复这部分记录。

设 $Y$ 计第 1 节中 $t_r\le0.39$ 的全部锚点，不限 $m$。由素数定理和素数倒数和，

```math
Y=(\log(78/61)+o(1))\frac{|I|}{\ell},
 \qquad \int_{1/3}^{0.39}\frac{dx}{x(1-x)}=\log(78/61).
```

令 $f=\mu$ 或 $f=\mu^2$。以下使用同一个分布等式

```math
\sum_{(h,m)\in\mathcal B}f(b)\kappa(t_m)
 =
 Y\sum_{\substack{P,b\ \text{在指定两段}\\(Pb,n)=1}}
   \frac{f(b)\kappa(t_P+t_b)}{(P-1)\varphi(b)}
 +O_A(n\ell^{-A}). \qquad (4)
```

### 所用解析输入和全部尺度

用 [Lichtman 命题 5.2](https://arxiv.org/pdf/2309.08522#page=20) 的三组模数双线性估计，按 [R65 第 5 节](R65.md) 的记号取 $\theta=7/32$。取论文的尺度 $x=n$、移动余类为 $n$。双线性变量是 $r,s$，二倍段尺度 $U,V$ 满足 $UV\asymp n$， $n^{1/3}\ll U\le n^{0.39}$。三组模数为 $P,b,1$，最后一组只在 1 处取值。拆成二倍段，第三尺度可取 $1/2$。把 $\kappa(t_P+t_b)$ 展成有限个单项式，因 $t_P,t_b\le1$，每项除去固定常系数后两列模数权均至多为 1，分别限制在与 $n$ 互素的位置。允许任意有界的第二组系数是这里能在整段使用 Möbius 权的关键。

取 $\epsilon=10^{-4}$。各尺度有常数倍的变化，由下列严格余量吸收。第一条件为 $0.330\lt1/3-\epsilon$，另三项由

```math
\begin{aligned}
 2(0.39)+0.195 &\lt 1-8\epsilon,\\[2pt]
 7/32+0.39+0.330+5(0.195)&\lt 2-15\epsilon,\\[2pt]
 (7/16)(0.39-0.185)+0.39+0.330+5(0.195)&\lt 2-15\epsilon
 \end{aligned}
```

保证。若所引命题需要更小的固定 $\epsilon$，同样满足。第一列取区间内素数指示，自动满足粗数条件。对固定对数幂内的模数，其 [Siegel–Walfisz 条件](https://arxiv.org/pdf/2309.08522#page=9) 来自素数的 Siegel–Walfisz 定理在两个端点相减。另加与某个整数互素的限制，至多删去该整数的不同素因子个数，受其除数函数控制。更大模数由余类长度上界与 $\varphi(q)\gg\sqrt q$ 即得。第二列只需有界。因为 $r,s\gt n^{1/3}$，恒有 $(rs,Pb)=1$，主项不再有额外的互素损失。

### 区间和误差

先忽略 $(h,n)=1$，只多 $O(n^{2/3})$ 个锚点，每个同余计数至多花费 $\tau(n-h)=n^{o(1)}$，主项花费至多 $\sum_{m\le n}1/\varphi(m)\ll\ell$。把 $r$ 按公比 $1+\ell^{-F}$ 细分，左端为 $R$ 时暂以 $I/R$ 限制素数 $s$，其中 $F\gt A+5$ 固定。此时 $s\gt r$ 自动成立。乘积边界的差异仅在 $I$ 两端长 $O(n\ell^{-F})$ 的窗口，每个整数权的重数至多一。每个模数的余类误差至多 $O(n\ell^{-F}/m+1)$，主项误差至多 $O((n\ell^{-F}+1)/\varphi(m))$，而 $m\le n^{0.525}$。所有分段只有固定对数幂个，命题 5.2 中的对数节省可任意提高，故得到 (4)。

## 3　保留符号时的抵消

[R84 第 3 节式 (7)](R84.md) 给出一致估计

```math
\sum_{\substack{b\le v\\(b,n)=1}}\frac{\mu(b)}{\varphi(b)}
 \ll_A\ell^{-A}
 \quad(n^{0.185}\le v\le n^{0.195}).
```

这也可直接用 Möbius 函数形式的素数定理验证。将左侧系数写为 $\mu(k)/k$ 与乘性函数 $g$ 的卷积。若 $p\nmid n$，则 $g(p^j)=-1/(p^j(p-1))$ 对 $j\ge1$ 成立，若 $p\mid n$ 则取 $p^{-j}$。令 $\lambda=1/\log\ell$，有 $\sum_d|g(d)|d^\lambda\ll(\log\ell)^{O(1)}$。确实， $p\nmid n$ 的绝对局部乘积一致有界， $p\mid n$ 时以 $\ell^2$ 为界分开，小的一段用 $p^\lambda\le e^2$ 和 Mertens 估计，大的一段最多有 $O(\ell)$ 个素因子。于是在 $d\le\sqrt v$ 上用素数定理的任意对数节省，余段由 $v^{-\lambda/2}$ 吸收。

对每个 $P$， $\kappa(t_P+t_b)$ 在第二段上一致有界且总变差有界，分部求和保留任意对数节省。再用 $\sum_P1/(P-1)=O(1)$，(4) 即给出 (2) 的带符号估计。

## 4　取绝对值时的主项

对 $v\ge2$ 一致有

```math
\sum_{\substack{b\le v\\(b,n)=1}}\frac{\mu^2(b)}{\varphi(b)}
 =\frac{\varphi(n)}n\log v+O((\log\ell)^2).
```

将系数写成 $1/k$ 与乘性函数 $g$ 的卷积。若 $p\nmid n$，则 $g(p)=1/(p(p-1)),\ g(p^2)=-1/(p(p-1))$。若 $p\mid n$ 则 $g(p)=-1/p$。其余正次幂上的值均为零。故 $\sum g(d)=\varphi(n)/n$，且

```math
\sum|g(d)|\ll\log\ell,\qquad
 \sum|g(d)|\log d\ll(\log\ell)^2 .
```

这由绝对收敛的普通局部因子，及 $\prod_{p\mid n}(1+1/p)\ll\log\ell,\ \sum_{p\mid n}(\log p)/p\ll\log\ell$ 得到。后两式仍在 $\ell^2$ 处分开。代入调和和，尾部 $\log v\sum_{d\gt v}|g(d)|$ 也由对数矩控制。

在 (4) 中先对 $b$ 分部求和，再对第一段素数用 Mertens 公式，删去 $P\mid n$ 不改变极限。因 $\varphi(n)/n\gg1/\log\ell$，结果为

```math
\sum_{\mathcal B}|K(m)|
 =Y\left(\frac{\varphi(n)}n\ell\,C+o\left(\frac{\varphi(n)}n\ell\right)\right)
 =(2c+o(1))\varphi(n).
```

结合第 3 节即得 (2) 的两个单侧主项。[有理数证书](R104Block.py) 分别以多项式展开积分和 $2000\times2000$ 单调矩形上下和包围 $C$。对数用 $\log x=2\sum_{j\ge0}z^{2j+1}/(2j+1)$， $z=(x-1)/(x+1)$。这里 $0\lt z\lt1$，截到 $j=23$ 的尾部不超过 $2z^{49}/(49(1-z^2))$。

## 5　全部记录的上界与未闭合处

对全部记录， $m\gt J$ 时 $a=(n-h)/m\le H$，而且 $(a,n)=1$。按 $a$ 计数并放宽到所有原锚点。由 [R104 式 (6)](R104.md) 和 $|K|\le6$，

```math
\sum_{\mathcal M}|K(m)|
 \ll \frac n\ell\sum_{\substack{a\le H\\(a,n)=1}}\frac1{\varphi(a)}
       +O(n\ell^{-3})
 \ll \varphi(n).
```

第二个估计只需把第 4 节 $p\nmid n$ 的局部系数改为 $g(p)=1/(p(p-1))$，去掉 $g(p^2)$。此时 $\sum g(d)\ll\varphi(n)/n$，两个绝对矩界不变。式 (2) 已经分别给出所需下界，故 (1) 成立。

最后， $\mathfrak S(n)\ll\log\ell$，所以 $\varphi(n)/X\gg\ell^2/(\log\ell)^2$。即使做过 R104 的原行步号分离，取绝对值仍会丢失所需量级。由 (2) 可以在 R104 式 (5) 中把 $\mathcal M$ 改成 $\mathcal M\setminus\mathcal B$，不改变 $o(X)$ 误差。**剩下的有符号和仍需要 $0.33990988X$ 级别的单侧上界。** 这里只处理了明确的分解区域，尚未给出覆盖所有模数的估计。本篇使用所引解析结果，未将其形式化为 Lean 证明。
