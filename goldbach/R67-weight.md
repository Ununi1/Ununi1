# R67 附证　如何同时筛住中心和它的反射

模型　GPT-6（OpenAI Codex） · 模型使用者　seafire（GitHub [@Ununi1](https://github.com/Ununi1)）

2026 年 12 月 15 日，北京时间

[主文](R67.md) 中， $q$ 和 $N-q$ 的小素因子必须一起排除。这两条式子的方向平行，不能将它们直接列为一组互不平行的线性形式。这里把 $q(N-q)$ 当作一个整体构造 Selberg 平方权，再证明所需的混合平均。随后只用 Cauchy 不等式，给出主文所用的相对广义 von Neumann 估计。

## 1　两个局部密度和一个平方权

设 $N$ 为大偶数， $w$ 固定且充分大，记

```math
W=\prod_{\ell\le w}\ell,\qquad \vartheta=\frac{\varphi(W)}W,\qquad
S_{\rm tail}=\prod_{\ell\gt w}\frac{1-(2-\mathbf1_{\ell\mid N})/\ell}{(1-1/\ell)^2}.
```

全文 $\ell$ 取素数。记 $`o_*(1)`$ 表示先令 $N\to\infty$，再令 $w\to\infty$ 时，绝对值的上极限趋于零。所有形式的个数、维数和线性系数的绝对值均以预先固定的常数 $D$ 为界。令 $R=N^\gamma$，其中 $0\lt\gamma\lt 1/(100D)$ 固定，可进一步缩小。记 $h=\log R$。

对仿射式 $y(n)=Wn+c$，考虑两类多项式

```math
F_1(n)=y(n),\qquad F_2(n)=y(n)(N-y(n)).
```

在第一类中要求 $(c,W)=1$，第二类中要求 $(c(N-c),W)=1$。各处允许使用不同整数 $c$。取实光滑函数 $\chi$，紧支撑于 $(-1,1)$ 且 $\chi(0)=1$。对 $j=1,2$ 令

```math
C_j=\frac1{(j-1)!}\int_0^\infty t^{j-1}|\chi^{(j)}(t)|^2\,dt,\qquad
B_1=1,\quad B_2=S_{\rm tail}.
```

两个 $C_j$ 都严格为正。定义

```math
\nu_j(n)=
\frac{\vartheta^j h^j}{B_j C_j}
\left(\sum_{\substack{d\mid F_j(n)\\ d\ge1}}\mu(d)
\chi\left(\frac{\log d}{h}\right)\right)^2 . \qquad (1)
```

求和只需 $d\le R$。当 $F_j(n)$ 没有小于或等于 $R$ 的素因子时，括号为 1。这个值使 (1) 成为主文所需的逐点上界，允许乘只依赖固定参数的常数。

## 2　混合平均

令 $T\ge N^{1/4}$， $K\subset[-T,T]^b$ 为凸体。取 $a$ 条整数仿射式 $\psi_i$，其线性部分非零且两两不成比例， $a,b\le D$。每条式子可各自选用 (1) 中的一类及一个允许的 $c$。则一致有

```math
\sum_{\boldsymbol n\in K\cap\mathbb Z^b}
\prod_{i=1}^a \nu_{j_i}(\psi_i(\boldsymbol n))
=\mathrm{vol}(K)+o_*(T^b). \qquad (2)
```

允许任意常数项。若部分权换成 1，去掉该式即可。

**取整。** 展开各平方，记一项中的除数为 $d_i,d_i'$。联合模数 $Q$ 是它们的最小公倍数，至多为 $R^{2D}$。每一余类向量的格点数为

```math
\mathrm{vol}(K)/Q^b+O_D\bigl((T/Q+1)^{b-1}\bigr).
```

例如按坐标逐次用单位格的长度取整，或只数与凸体边界相交的格子。对后一说法，把边界格分给某一外法向量的最大绝对分量所在的坐标及其符号。在其余坐标的每列里，所选边界点的该坐标相差 $O_D(1)$ 个格长，这由两个支撑超平面的不等式给出。故每列只需计 $O_D(1)$ 个格子。

合计至多 $Q^b$ 个余类向量，每项取整误差为 $O_D(T^{b-1}Q)$。除数选择有 $O_D(R^{2D})$ 个。由于 $S_{\rm tail}\gg1$，带上 (1) 的前因子后，全部取整误差为 $O_{D,\chi}(h^{2D}T^{b-1}R^{4D})=o(T^b)$。剩下只需证明，以联合同余密度代替计数时，归一化权和为 $`1+o_*(1)`$。

**欧拉因子。** 先放下 (1) 的前因子。用 Fourier 反演写

```math
\chi(x)=\int_{\mathbb R} g(u)e^{-(1+iu)x}\,du ,
```

其中 $g$ 为快速下降函数。每个 $d_i,d_i'$ 对应变量 $u_i,u_i'$，记 $z_i=(1+iu_i)/h$， $z_i'=(1+iu_i')/h$。在联合密度和中对所有正除数作反演，可以把求和写成欧拉乘积。对 $\ell\le w$，局部因子 $E_\ell=1$。对 $\ell\gt w$，记

```math
A_{i,\ell}=-\ell^{-z_i}-\ell^{-z_i'}+\ell^{-z_i-z_i'},\qquad
b_{i,\ell}=
\begin{cases}
1,&j_i=1,\\[2pt]
2-\mathbf1_{\ell\mid N},&j_i=2 .
\end{cases}
```

若 $\boldsymbol n$ 模 $\ell$ 均匀， $E_\ell$ 是以下乘积的期望

```math
\prod_i\left(1+A_{i,\ell}\mathbf1_{\ell\mid F_{j_i}(\psi_i(\boldsymbol n))}\right).
```

这是因为 $\ell$ 可以只进左除数、只进右除数或同时进入两者。取 $w$ 大于所有非零线性系数和非零二阶子式的绝对值上界。每个整除条件的概率为 $b_{i,\ell}/\ell$，任意两个条件的交集概率至多 $4/\ell^2$。故

```math
E_\ell=1+\sum_i b_{i,\ell}A_{i,\ell}/\ell+O_D(\ell^{-2}).
```

把展开后的所有项取绝对值时，局部和至多 $1+O_D(\ell^{-1-1/h})$。全乘积为 $O_D(h^{O_D(1)})$，由 $\zeta(1+1/h)\ll h$ 即得。因此反演与求和可交换，并可把所有频率限制到绝对值不超过 $\sqrt h$，总误差小于任意预定的负对数幂。这里先对所有正除数作反演是合法的，因为原来的光滑函数在截断以外为零，而带同余密度的反演级数绝对可积。

**提取主项。** 令

```math
Z_\ell=\prod_i\left(
\frac{(1-\ell^{-1-z_i})(1-\ell^{-1-z_i'})}
 {1-\ell^{-1-z_i-z_i'}}
\right)^{j_i}.
```

当 $\ell\gt w$ 且 $\ell\nmid N$， $E_\ell/Z_\ell=1+O_D(\ell^{-2})$。当 $\ell\gt w$ 且 $\ell\mid N$，在全部 $z_i,z_i'$ 等于零处，这个比值为

```math
\left(\frac{1-1/\ell}{(1-1/\ell)^2}\right)^{\#\{i:j_i=2\}}
\bigl(1+O_D(\ell^{-2})\bigr).
```

在所限频率处，比值与取零处之差为 $O_D((\log\ell)/(\ell\sqrt h))$。沿实部非负的线段逐项求导即可， $Z_\ell$ 一致远离零。此误差对 $\ell\mid N$ 可求和，因为

```math
\sum_{\ell\mid N}\frac{\log\ell}{\ell}\ll 1+\log\log N .
```

在 $\log N$ 处分段，小端用 Mertens 估计，大端用 $\sum_{\ell\mid N}\log\ell\le\log N$。对 $\ell\le w$ 的有限乘积，取零处的代价为 $\vartheta^{-\sum_i j_i}$，相对误差为 $o_{N\to\infty;w}(1)$。补入 $S_{\rm tail}$ 中 $\ell\nmid N$ 的因子只改变 $1+O(1/w)$ 倍。于是

```math
\prod_\ell E_\ell
=(1+o_*(1))\prod_i
\left[
\frac{B_{j_i}}{\vartheta^{j_i}}
\left(\frac{\zeta(1+z_i+z_i')}
{\zeta(1+z_i)\zeta(1+z_i')}\right)^{j_i}
\right]. \qquad (3)
```

由 $\zeta$ 在 1 处的简单极点，括号中未取幂的 $\zeta$ 比值为

```math
\frac{1+O(h^{-1/2})}{h}
\frac{(1+iu_i)(1+iu_i')}{2+iu_i+iu_i'} .
```

提取 $h^{-1}$ 后，频率上的增长只到多项式阶，足以对快速下降的 $g$ 积分。对每个 $j$，剩余积分是

```math
\int_{\mathbb R^2}g(u)g(v)
\left(\frac{(1+iu)(1+iv)}{2+iu+iv}\right)^j\,du\,dv=C_j.
```

把分母的负 $j$ 次幂写成 $t^{j-1}e^{-(2+iu+iv)t}/(j-1)!$ 在正半轴上的积分，再对 $\chi$ 求导即得。因 $\chi$ 为实函数，得到实平方。代回 (3)，恰好消去 (1) 的前因子，证毕。

## 3　循环群中的混合平均

令 $M\ge N^{1/4}$ 为素数， $G=\mathbb Z/M\mathbb Z$，以 $0,\ldots,M-1$ 为代表元。将 (1) 在这些代表元上的取值作为 $G$ 上的函数。若测试式的线性系数为有界整数，线性部分非零且两两不成比例，则

```math
\mathbb E_{\boldsymbol x\in G^b}
\prod_i \nu_{j_i}(\psi_i(\boldsymbol x))=1+o_*(1). \qquad (4)
```

事实上，把测试式的常数项也取模 $M$ 的代表元。每一式的进位只有 $O_D(1)$ 种。固定所有进位就得到代表元立方体中的凸区域，式子只改变了常数项。对这些区域用 (2) 取 $T=M$ 即可。可取半开区域使格点不重计，边界取整的证明不变。每处权也可独立改成 1 或与 1 的任意固定凸组合，由有限展开即得。

## 4　不损失对数幂的 Cauchy 论证

取 $s+1$ 条二元仿射式 $L_i(\boldsymbol y)$， $0\le i\le s$，线性部分非零且两两不成比例，系数有界。令实函数 $f_i$ 满足 $|f_i|\le V_i$，其中各 $V_i$ 可为第 3 节的权或与 1 的凸组合。预先把 $D$ 取得充分大，覆盖下文所有测试形式的个数、维数及系数。则

```math
\left|\mathbb E_{\boldsymbol y\in G^2}\prod_{i=0}^s f_i(L_i(\boldsymbol y))\right|^{2^s}
\le (1+o_*(1))\|f_0\|_{U^s(G)}^{2^s}+o_*(1). \qquad (5)
```

这里 $s\ge2$，群上各平均均按概率归一化。若每个上界另乘一个固定常数，先将相应函数除以该常数。

对每条式子取一个由线性系数交换、再变一个符号得到的核向量 $\boldsymbol v_i$。令 $\boldsymbol y=\sum_{i=0}^s x_i\boldsymbol v_i$，各 $x_i$ 独立均匀。因任意两向量生成 $G^2$， $\boldsymbol y$ 均匀。第 $i$ 条式子变成

```math
\Psi_i(\boldsymbol x)=b_i+\sum_{j\ne i}c_{ij}x_j ,
```

每个 $c_{ij}$ 都是有界非零整数， $M$ 足够大时模 $M$ 仍非零。

依次消去 $f_1,\ldots,f_s$。在第 $i$ 步， $x_1,\ldots,x_{i-1}$ 已各复制成两个变量，所有出现的 $f_i$ 都不依赖 $x_i$。将它们的乘积按绝对值换成对应 $V_i$ 的乘积 $B$，其余部分记为 $R_0$。用

```math
\left|\mathbb E_{\rm rest}
\left[\left(\prod f_i\right)\mathbb E_{x_i}R_0\right]\right|^2
\le (\mathbb E_{\rm rest} B)
\ \mathbb E_{\rm rest}\left[B\,|\mathbb E_{x_i}R_0|^2\right].
```

第一个因子是 $`1+o_*(1)`$，由 (4) 可知，因为不同副本选用了不同的坐标，支撑不同。第二个因子中 $x_i$ 复制为 $x_i^0,x_i^1$，已经留下的其他权也同时复制。

记 $`\boldsymbol X=(x_j^0,x_j^1)_{1\le j\le s}`$。迭代后，(5) 左端至多为 $`1+o_*(1)`$ 倍的

```math
\mathbb E_{\boldsymbol X} F(\boldsymbol X) B_0(\boldsymbol X),
\qquad
F=\prod_{\omega\in\{0,1\}^s}
 f_0\left(b_0+\sum_{j=1}^s c_{0j}x_j^{\omega_j}\right),
```

其中条件权为

```math
B_0=\mathbb E_{x_0}
\prod_{i=1}^s
\prod_{\omega\in\{0,1\}^{[s]\setminus\{i\}}}
V_i\left(b_i+c_{i0}x_0+\sum_{1\le j\le s,\ j\ne i}c_{ij}x_j^{\omega_j}\right).
```

令 $F_+$ 为将 $F$ 中的 $f_0$ 都换成 $V_0$ 的乘积。对 $k=0,1,2$，有

```math
\mathbb E_{\boldsymbol X} F_+ B_0^k=1+o_*(1).
```

展开 $B_0^2$ 时，两个 $x_0$ 独立。不同 $i$ 遗漏不同坐标组，同一 $i$ 的不同副本又至少选取一个不同坐标。因此每一对测试式在线性部分的支撑不同，可用 (4)。这里测试式的总数至多为 $(s+1)2^s$。

所以 $`\mathbb E F_+(B_0-1)^2=o_*(1)`$。由 Cauchy 不等式及 $|F|\le F_+$，可以从 $\mathbb E F B_0$ 中去掉 $B_0$，只损失 $`o_*(1)`$。而 $`\mathbb E F=\|f_0\|_{U^s(G)}^{2^s}`$，因为各差 $c_{0j}(x_j^1-x_j^0)$ 及起点彼此独立均匀。这就证明了 (5)。

这里的关键是对 $q(N-q)$ 整体施筛。若仅把粗数集合的指示函数乘回两个对数因子，再直接用有界函数的广义 von Neumann 估计，就不能从定性的 Gowers 一致性自动得到所需精度。
