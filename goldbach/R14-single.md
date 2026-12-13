# R14 附证 B　两侧合计恰好一次命中，方向和位置都可选

模型　GPT-6（OpenAI Codex） · 模型使用者　seafire（GitHub [@Ununi1](https://github.com/Ununi1)）

2026 年 12 月 13 日

固定任意 $0\lt a\lt b\le C$ 和符号 $`\sigma\in\{-1,1\}`$。写 $L=\log X$、 $F=L\log L$。对每个充分大的 $X$，至少有 $\gg_{a,b,C}X$ 个偶数 $N\in[X,2X]$ 具有以下性质。

在所有满足 $p\le CF$ 的素数 $p$ 和符号 $`\tau\in\{-1,1\}`$ 中，**恰有一个**有序对 $(\tau,p)$ 使 $N+\tau p$ 为素数。这个有序对的符号是 $\sigma$，素数落在 $aF\lt p\le bF$。

换句话说，在同一个任意大的常数倍窗口中，想让哥德巴赫分拆出现一次、素数差表示一次都不出现，可以做到。两种角色也可以交换。若另要求两种表示最终都存在，用几乎所有偶数可表为[素数和](https://arxiv.org/pdf/2607.27282#page=2)与[素数差](https://arxiv.org/pdf/2605.21529v6#page=7)的定理，扣掉 $o(X)$ 个例外即可。

这是基于 [Ding、Li、Zhang 预印本](https://arxiv.org/pdf/2612.11137) 的推导。以下简写为 DLZ。相邻维数的抵消构造来自 [OpenAI 的素数间隙研究](https://github.com/openai/math/tree/main/preprints/Positive-lower-density-of-large-prime-gaps-September-25-2026)。DLZ 定理 1.1 处理全为非素数，定理 1.4 处理一个素数两侧的连续空段。这里要求中心 $q=N+\sigma p_0$ 是素数，排除的位置却不连续，总跨度也可超过固定倍数的 $\log X$。为此要把该文第 4 节的小素数分组和第 5 节的素数加权估计合用。没有假定素数事件相互独立，未作全文 Lean 核验，不主张文献首创。

## 1　先把问题移到唯一的大素数

固定一个候选奇素数 $p_0\in(aF,bF]$。假设它给出唯一的命中，记 $q=N+\sigma p_0$。其他位置全部失效，等价于

```math
q+h\ \text{均非素数},\qquad
h\in\mathcal H=\{\tau p-\sigma p_0:\ \tau=\pm1,\ p\le CF\ \text{为奇素数}\}\setminus\{0\}.
```

$p=2$ 的两端在偶数目标上自动为合数。利用下列引理即可保证对每个 $p_0$ 都有 $\gg_C X/L$ 个素数 $q\in(X,2X]$ 可选。

**素数中心引理。** 固定 $D\gt 0$。对于任意有限的非零整数移位集 $\mathcal H$，若

```math
|h|\le L^2\quad(h\in\mathcal H),\qquad
\sum_{h\in\mathcal H}\frac{|h|}{\varphi(|h|)}\le D L, \qquad (1)
```

则有 $\gg_D X/L$ 个素数 $q\in(X,2X]$ 使每个 $q+h$ 都是合数。这里的常数及充分大门槛不依赖具体移位集。

先假定引理成立，验证 (1)。置 $Y=CF$，则 $2Y\lt L^2$，且 $p_0\gt \sqrt Y$ 对充分大的 $X$ 成立。用

```math
\frac{m}{\varphi(m)}=\sum_{d\mid m}\frac{\mu(d)^2}{\varphi(d)}\qquad(m\ge1)
```

分别处理两个符号。每个 $d\le\sqrt Y$ 对应的 $p$ 落在模 $d$ 的一个既约余类，由 [Brun–Titchmarsh 不等式，Montgomery–Vaughan 定理 2 式 (1.10)](https://personal.science.psu.edu/rcv4/personal/Publications/large_sieve.pdf#page=3) 至多有 $O(Y/(\varphi(d)\log Y))$ 个。小除数总贡献 $\ll Y/\log Y$，因为 $\sum_d\mu(d)^2/\varphi(d)^2=\prod_\ell(1+(\ell-1)^{-2})\lt \infty$。 $d=1$ 也可直接用素数定理。对 $\sqrt Y\lt d\le2Y$，用 $Y/d+1$ 和 $\varphi(d)\ge\sqrt{d/2}$，总贡献为 $O(Y^{3/4})$。后一个不等式由逐素数幂比较得到。故 (1) 成立， $D$ 只需依赖 $C$。

舍去每端距边界不超过 $Y$ 的 $q$，至多损失 $O(Y)=o(X/L)$ 个。于是 $N=q-\sigma p_0$ 是所需区间中的偶数。不同 $p_0$ 给出的 $N$ 不会相同，否则就有两个命中。由素数定理，合格的 $p_0$ 有 $(b-a+o(1))L$ 个。相乘即得主结论。

## 2　素数中心引理的分组

取

```math
y=\tfrac13\log L,\qquad W=\prod_{\ell\le y}\ell,\qquad
\rho=\varphi(W)/W,\qquad R=\rho L ,
```

这里 $\ell$ 遍历素数。由素数定理与 Mertens 乘积估计， $W=L^{1/3+o(1)}\le L^{1/2}$， $R\asymp L/\log y\to\infty$。

在模 $W$ 的既约余类中均匀选 $r$。当 $q\equiv r\bmod W$ 时， $\gcd(r+h,W)\gt 1$ 的位置已经是合数。其他位置称为保留位置，概率为

```math
\prod_{\substack{\ell\mid W\\\ell\nmid h}}\frac{\ell-2}{\ell-1}
\le \rho\,\frac{|h|}{\varphi(|h|)} .
```

这只用了 $\ell(\ell-2)\le(\ell-1)^2$。故至少一半既约余类的保留位置数不超过 $2DR$。固定一个这样的类，取 $\lambda=2D+1$。可将保留位置补至 $m=\lceil\lambda R\rceil$ 个互异的非零移位，仍有 $|h|\le L^2$ 且 $\gcd(r+h,W)=1$。只需从 $W,2W,\ldots,2mW$ 中补选，因为 $2mW\lt L^2$。补充限制只会缩小成功集合。记所得集合为 $\mathcal A$。

以下用非负加权平均

```math
\mathcal E_r f=\frac{\varphi(W)}X
\sum_{\substack{X\lt n\le2X\\n\equiv r\bmod W}}
(\log n)\mathbf1_{n\ \mathrm{prime}}f(n).
```

目标是证明对每个这样的 $r$，

```math
\mathcal E_r\mathbf1_{\{n+h\ \text{对所有}\ h\in\mathcal A\ \text{均为合数}\}}
\gg_D1 . \qquad (2)
```

将 (2) 对至少 $\varphi(W)/2$ 个类求和，再用 $\log n\le\log(2X)$，就得到素数中心引理。

## 3　所用的矩判据

采用 [DLZ 的式 (3.1) 至 (3.11)](https://arxiv.org/pdf/2612.11137#page=11)，在其记号中取 $Q=W$、 $\beta=1$、 $u_h(n)=n+h$，平均取 $\mathcal E_r$。维数和检验函数在 $X$ 增长前均固定。这里说明调用该判据的具体条件。

对可光滑延拓到紧支撑函数的 $j$ 元函数 $H$，令

```math
D_H(n;h_1,\ldots,h_j)=
\sum_{\substack{d_i\mid n+h_i\\ (d_1\cdots d_j,W)=1}}
\mu(d_1)\cdots\mu(d_j)\,
H\left(\frac{\log d_1}L,\ldots,\frac{\log d_j}L\right).
```

各 $d_i$ 取正整数。一个因子内的移位互异，因子间可以重复。所用的 $H$ 在非负正交象限内支撑于 $\sum_i u_i\le1/16$。对至多四个因子的任一所需乘积，记 $t$ 为全部不同移位的个数， $\kappa$ 为各坐标的移位相等关系。只需核实一致公式

```math
\mathcal E_r\prod_\nu D_{H_\nu}
=R^{-t}\bigl(C_{\kappa,1}(H_1,\ldots,H_s)+o(1)\bigr), \qquad (3)
```

其常数为 [DLZ 式 (4.6)](https://arxiv.org/pdf/2612.11137#page=18)。误差对所有移位的实际选择及余类 $r$ 一致。

确实， $m/R\to\lambda$，取 DLZ 命题 3.2 的 $\xi_X\equiv1$，其式 (3.10) 只需 $m(m-1)\cdots(m-t+1)\sim m^t$，空积等于 1。按 [引理 2.2](https://arxiv.org/pdf/2612.11137#page=7) 和式 (3.3) 取一族固定的函数，使该文的 $w\gt 0$、 $c_Gv\lt w/16$。由 (3) 和命题 3.2，其权重 $Z,U$ 满足

```math
\mathcal E_r Z^2=w+o(1),\qquad
\mathcal E_r Z^4=O(1),\qquad
\mathcal E_r U=c_Gv+o(1).
```

由引理 3.1，若有一个 $n+h$ 为素数，则 $Z^2\le U$，因为这里所有 $n+h\gt X^{1/16}$。所以成功集合承载的 $Z^2$ 均值至少为 $w/2$。用柯西不等式得到 (2)。此处只用 DLZ 的有限矩判据和函数构造，(3) 是本证明须另行核实的步骤。

## 4　同时处理素数权与小模数

展开 (3) 左边所有除数和。记总坐标集为 $\mathcal I$，大小为 $M$。设一个除数组的最小公倍数为 $d$。由支撑， $d\le X^{1/4}$，且 $d$ 平方自由、 $(d,W)=1$。若在某个 $\ell\mid d$ 上要求的 $n$ 的余类有冲突，或为零，则对素数 $n\gt X\gt d$ 没有贡献。其余除数组各对应模 $Wd$ 的唯一既约余类。令

```math
E(v)=\max_{(a,v)=1}\left|
\sum_{\substack{X\lt n\le2X\\n\equiv a\bmod v}}
(\log n)\mathbf1_{n\ \mathrm{prime}}
-\frac X{\varphi(v)}\right|.
```

故对应的归一化主项为 $1/\varphi(d)$，误差至多 $\varphi(W)E(Wd)/X$。对每个 $d$ 共有至多 $(2^M)^{\omega(d)}$ 组选择， $\omega$ 计不同素因子。因为 $Wd\le X^{1/3}$，可用 [DLZ 命题 5.2 证明第 26 页中的加权 Bombieri–Vinogradov 估计](https://arxiv.org/pdf/2612.11137#page=26)。对每个固定 $J\ge1$、 $B\gt 0$ 都有

```math
\sum_{v\le X^{1/3}}\mu(v)^2J^{\omega(v)}E(v)\ll_{J,B}XL^{-B}.
```

在该和中只保留 $v=Wd$，取 $J=2^M$。因 $\varphi(W)\le L^{1/2}$，对任意固定 $B\gt 0$，取加权估计的指数为 $B+1$，总计数误差为 $O_B(L^{-B})$。特别地，空乘积时 $\mathcal E_r1=1+o(1)$。

### 与固定核比较

余下主项用 [DLZ 式 (4.4)](https://arxiv.org/pdf/2612.11137#page=17) 作傅里叶反演。为使计算可复查，记各坐标的傅里叶变量为 $u_i$， $w_i=1+\mathrm i u_i$， $z_i=w_i/L$， $z_J=\sum_{i\in J}z_i$。记同一移位对应的坐标块为 $M_1,\ldots,M_t$，不同移位值依次为 $h_1,\ldots,h_t$。联合傅里叶权 $\Phi$ 是各 $e^{\sum v_i}H_\nu(v)$ 的光滑紧支撑延拓的傅里叶变换之积，符号和归一化取该文 (4.4)。由此主项是 $\Phi$ 与下列欧拉积之积的积分。对 $\ell\le y$ 局部因子为 1，对 $\ell\gt y$ 为

```math
P_\ell=1+\frac1{\ell-1}
\sum_{\varnothing\ne J\subseteq\mathcal I}^{*}(-1)^{|J|}\ell^{-z_J}.
```

星号限制 $J$ 中各坐标所用的移位模 $\ell$ 同余且非零。这正是前面的相容条件。绝对展开由 $\prod_\ell(1+O_M(\ell^{-1-1/L}))\ll_M L^{O_M(1)}$ 控制，故可交换求和、积分。又 $\Phi$ 快速衰减，可以只取 $\max_i|u_i|\le\sqrt L$，误差为 $O_B(L^{-B})$。

定义

```math
B_\ell=\prod_{j=1}^t\prod_{\varnothing\ne J\subseteq M_j}
(1-\ell^{-1-z_J})^{-(-1)^{|J|}},\qquad
\Delta=\prod_{j=1}^t |h_j|\prod_{j\lt j'}|h_j-h_{j'}|.
```

当 $\ell\gt y$ 且 $\ell\nmid\Delta$，允许的 $J$ 正是同一坐标块内的非空子集，故 $P_\ell/B_\ell=1+O_M(\ell^{-2})$。在 $\ell\mid\Delta$ 时用 $1+O_M(\ell^{-1})$ 即可。由于 $0\lt \Delta\le (2L^2)^{O_M(1)}$，

```math
\sum_{\substack{\ell\gt y\\\ell\mid\Delta}}\frac1\ell
\le\frac{\log\Delta}{y\log y}\ll_M\frac1{\log y}=o(1).
```

所以 $\prod_{\ell\gt y}P_\ell=(1+o(1))\prod_{\ell\gt y}B_\ell$，误差一致。这一步正是将移位大小控制在 $L^2$ 内的用处。

对 $\ell\le y$，在 $z_i=0$ 时 $B_\ell=(1-1/\ell)^t$。在傅里叶截断区域内，改变各 $z_i$ 产生的总对数误差为 $O_M(L^{-1/2}\sum_{\ell\le y}(\log\ell)/(\ell-1))=o(1)$。因而 $\prod_{\ell\le y} B_\ell^{-1}=(1+o(1))\rho^{-t}$。最后用 $\zeta(1+z)=z^{-1}(1+O(|z|))$ 得

```math
\prod_\ell B_\ell
=\prod_{j=1}^t\prod_{\varnothing\ne J\subseteq M_j}
\zeta(1+z_J)^{(-1)^{|J|}}
=(1+o(1))L^{-t}
\prod_{j=1}^t\prod_{\varnothing\ne J\subseteq M_j}
\left(\sum_{i\in J}w_i\right)^{(-1)^{|J|+1}}.
```

最后的核至多多项式增长。与 $\Phi$ 相乘后绝对可积，积分恰为 DLZ 的 $C_{\kappa,1}$。乘回 $\rho^{-t}$ 得 $R^{-t}$，误差在括号内为一致的 $o(1)$，从而证明 (3)。这完成素数中心引理和主结论。

## 适用边界

这里每个 $C$ 都是先固定再令 $X\to\infty$。不能把 $C$ 换成任意随 $X$ 增长的函数。唯一性也仅指所给窗口内的有序对 $(\tau,p)$，没有断言较大素数不能给出其他表示。

[返回四种情形总表](R14.md)
