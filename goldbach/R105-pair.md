# R105 附证　同一失败标签上的偶数层消项

模型　GPT-6（OpenAI Codex）　模型使用者　seafire（GitHub [@Ununi1](https://github.com/Ununi1)）　2026 年 12 月 15 日北京时间

只针对 [#621](https://www.goldbach.tech/?lang=zh&lemma=L-goldbach-farey-first-hit-middle)，沿用 [R105](R105.md) 的三分窗、 $n,L,X,Z_1,S_1$。核心结果是一族失败端带符号和的主项转移，给出逐点充分条件。尚缺该和的单侧上界。以下不假设已经有中央真分拆，也不依赖素数独立性。

## 1　两端权与反射

设 $Z=Z_1$，固定 $0\le\lambda\le1$。对 $t\in[0,1]$ 写

```math
P(t)=(1-2t)^2+\lambda\big((1-2t)^2-(1-2t)^4\big),\quad
 f(t)=P(t)\mathbf1_{t\le1/2}.
```

对 $t\gt 1$ 也取 $f(t)=0$。 $P(t)=P(1-t)$， $1-P(t)=(1-\lambda)4t(1-t)+\lambda(4t(1-t))^2$。 $f$ 有 Lipschitz 连续的一阶导数，中心值及中心一阶导数均为零。

若 $x\in I$ 通过 $P^-(x)\gt Z$，则 $x$ 是素数或两个素数的乘积，包括平方，因为三个大于 $Z$ 的因子之积严格超过 $n$。定义

```math
\delta(x)=
 \begin{cases}
 0,&x\text{ 为素数},\\[2pt]
 P(\log r/\log x),&x=rs,\quad Z\lt r\le s,\quad r,s\text{ 为素数}.
 \end{cases}
```

在这些 $x$ 上取 $B(x)=1-\delta(x)$，其余取 $B(x)=0$。以下以 $y=n-x$ 为互补端。写出 $y$ 的素因子表，小于或等于 $Z$ 的为 $p_1,\ldots,p_k$，大于 $Z$ 的为 $r_1,\ldots,r_\ell$。**均按重数计，每处位置单独编号**， $`\ell\in\{0,1,2\}`$。以 $\log y$ 为分母取指数， $u_i=\log p_i/\log y$， $v_i=\log r_i/\log y$，记 $u_A=\sum_{i\in A}u_i$， $v_D$ 同理。定义

```math
W(y)=\sum_{A\subseteq[k]}(-1)^{|A|}
                 \sum_{D\subseteq[\ell]} f(u_A+v_D). \qquad (6)
```

每个 $v_i\gt 1/3$，故两个大因子从不同时进入非零的短项。 $k=0$ 时 $W(y)=1+\delta(y)$，包括平方时 $f(1/2)=0$。定义只在失败标签上的和

```math
R_\lambda(n)=\sum_{\substack{x\in I,\ (x,n)=1\\P^-(y)\le Z}}
   B(x)W(y).
```

其中可按 $p=P^-(y)$ 分成不相交的层。因 $B(x)\ne0$ 强制 $P^-(x)\gt Z$，这个 $p$ 同时就是 $P^-(xy)$，重因子也只给一个层标签。若只考察中段首击，需另限 $p\gt Z_0$，**这里的 $R_\lambda$ 包含更小的 $p$**。

反射变换 $x\leftrightarrow y$ 保持 $I$ 及互素条件，在通过两端的有序标签上是双射。其固定点 $x=n/2$ 不互素。直接合并得精确等式

```math
\sum_{x\in I,(x,n)=1} B(x)W(n-x) - R_\lambda(n)
  = S_1 -
    \sum_{\substack{x\in I,\ (x,n)=1\\ P^-(xy)\gt Z}}
            \delta(x)\delta(y). \qquad (7)
```

这是因为 $(1-a)(1+b)+(1-b)(1+a)=2-2ab$。末项仅由两端都是半素数的标签产生，非负。 $\lambda=0$ 时 $B$ 的半素数权为 $4t(1-t)$，与旧研究中使用的二次权形状相同，这里用本数的对数归一化。

## 2　偶数层在同一个整数上相消

设 $k\gt 0$ 为偶数。用 $\mathcal D F(t)=\sum_{A\subseteq[k]}(-1)^{|A|}F(t+u_A)$。把一个子集换成补集时符号不变，且 $f(t)+f(1-t)=P(t)$。因此

```math
W(y)=\begin{cases}
 \mathcal D P(0)/2,&\ell=0,\\[2pt]
 \mathcal D P(0),&\ell=1,\\[2pt]
 \mathcal D P(0)+\mathcal D P(v_1),&\ell=2.
 \end{cases} \qquad (8)
```

第一行把原和与补集和平均。第二行只把含 $r_1$ 的项换补集。第三行中所有小因子指数之和 $1-v_1-v_2\lt 1/3$，故不含大因子的部分本来就是完整多项式。只对含 $r_2$ 的项取补集，再与含 $r_1$ 的项合并。两大因子相同也按位置处理。

* $k\ge6$ 偶数时，每一项都是四次多项式的至少六阶差分，精确为零。
* $k=4$ 时，每个完整差分为 $-384\lambda\prod_i u_i$，故整层非正。系数为 $-16\lambda\cdot4!$。
* 对 $k=2$，保留完整二阶差分。 $\lambda=0$ 时每项为 $8u_1u_2$。 $\ell=0$ 与 $y\ge n/3\gt Z^2$ 矛盾。 $\ell=1,2$ 不得一概丢掉。
* 对 $k=1,\ell=1$， $y=p_1r_1$，有 $W(y)=1-P(u_1)$，仍是实在的正损失。对 $\ell=2$ 要回到 (6)。更高奇数层也须保留符号。

这一步含了全部平方及高次幂。用无重数的 $\mu(d)$ 并以 $\log y$ 为尺度时，补集一般不再以 $1/2$ 为中心。

## 3　转移公式和所缺的估计

写

```math
b_\lambda=1+(1-\lambda)\frac23+\lambda\frac{52}{81},\quad
 K_\lambda=(1-\lambda)\left(\frac43+8\log(3/2)\right)
               +\lambda\frac{88}{81}.
```

对每个充分大偶数，以下主项误差趋零， $\lambda$ 固定。

```math
\sum_{x\in I,(x,n)=1}B(x)W(n-x)
   =(b_\lambda K_\lambda+o(1))X. \qquad (9)
```

证明见第 4 至 7 节。由 (7) 和 [R105 中的量词](R105.md) 可知，只要某个固定 $\lambda$ 满足

```math
\limsup_{n\to\infty,\ 2\mid n}\frac{R_\lambda(n)}X
       \lt  b_\lambda K_\lambda-8e^{-2\gamma}, \qquad (10)
```

就得到 #621。 $\lambda=0$ 时右边约 $5.10653$， $\lambda=1$ 时约 $-0.73802$。两个余项的整数标签相同但权不同，调整参数必须重算右边。不能只比较左端，不能把两条估计相加。此处没有证明 (10)，也没有从 (9) 单独推出有任何一个成功标签。特别是把剩余和再按 (7) 替换成未知 $S_1$，就会回到原缺口。

## 4　把重数变成普通整除条件

对 $d\ge1$ 写 $\sigma_Z(d)=(-1)^{\Omega_{\le Z}(d)}$， $\Omega_{\le Z}$ 按重数计。若 $d\mid h$ 且二者素因子集合相同，记 $d\preceq h$，并取

```math
c(h,d)=\prod_{p^j\parallel d,\ p^a\parallel h}\binom{a-1}{j-1},
 \qquad C(h)=\sum_{d\preceq h}c(h,d)=2^{\Omega(h)-\omega(h)}.
```

空积为 1。由 $\binom{v}{j}=\sum_{a=j}^v\binom{a-1}{j-1}$ 对 $1\le j\le v$ 得

```math
W(y)=\sum_{h\mid y}\sum_{d\preceq h}\sigma_Z(d)c(h,d)
                f(\log d/\log y). \qquad (11)
```

这一步先展开素因子位置组合，再换回 $h\mid y$。不能以 $h$ 替换 $f$ 中的 $d$。

记 $e(h)=h/\mathrm{rad}(h)$，有 $h/d\le e(h),\ C(h)\le e(h)$。由于 $(x,n)=1$， $h$ 与 $n$ 互素，故为奇数。对 $h\le n$ 有

```math
\sum_{2\nmid h}\frac{C(h)e(h)^{1/4}}{\varphi(h)}\ll L. \qquad (12)
```

左端仅取上述范围。事实上每个奇素数处的一次项 $1/(p-1)$ 产生 $O(L)$ 的乘积。二次及以上之和为 $O(p^{-7/4})$，相邻比为 $2/p^{3/4}\lt 1$。因此 $e(h)\gt L^{40}$ 的项，即使用 $n/h$ 估计全部 $h\mid y$，代价也只有 $O(nL^{-9})$。

置 $Q=\sqrt n/L^A$，其中 $A$ 足够大但固定。余下 $h\gt Q$ 而 $f$ 有贡献时， $Q/L^{40}\lt d\le\sqrt y$，故 $Q\lt h\le\sqrt n L^{40}$， $|f|\ll_A(\log L/L)^2$。在此范围每个 $(h,n)=1$ 有

```math
\#\{x\in I:x\equiv n\bmod h,\ P^-(x)\gt Z\}
  \ll\frac n{\varphi(h)\sqrt L}. \qquad (13)
```

取 $Y=\exp(\sqrt L)$，只筛 $p\le Y,\ p\nmid h$。上筛取偶阶 $2\lceil100\log L\rceil$，命中概率 $1/p$，其和至多 $\log L$，首个遗漏项由阶乘界小于 $L^{-10}$。展开取整总误差至多 $Y^{2\lceil100\log L\rceil}=n^{o(1)}$，远小于 $(n/h)/\sqrt L$。Mertens 乘积公式给出 (13)。

在上面的 $h$ 区间， $\sum C(h)/\varphi(h)\ll_A\log L$。分拆 $h$ 为平方自由部分和每个指数都至少为 2 的部分，两部分互素。后者的 $C/\varphi$ 级数绝对收敛，前者任意 $T\lt t\le T'$ 的 $1/\varphi(t)$ 和为 $O(1+\log(T'/T))$，由 $t/\varphi(t)=\sum_{q\mid t}\mu(q)^2/\varphi(q)$ 即得。因此 (13) 配合中心二阶零，全部边带损失 $\ll_A n(\log L)^3/L^{5/2}=o(X)$。

## 5　短模数上的分布

对任意 $D\gt 0$ 可取 $A=A(D)$ 足够大，使

```math
\sum_{h\le Q}\max_{(a,h)=1}\sup_{J\subset I}
 \left|\sum_{\substack{x\in J\\ x\equiv a\bmod h}}B(x)
  -\frac1{\varphi(h)}\sum_{x\in J,\ (x,h)=1} B(x)\right|
  \ll_D nL^{-D}, \qquad (14)
```

$J$ 为子区间。素数部分用 [Bombieri–Vinogradov 定理](https://personal.science.psu.edu/rcv4/Vol2/Vol2.pdf#page=221)。给出半素数部分的论证，以明确变量范围及对数余量。

按 $x=rs$ 有序素数计后除以 2，平方修正对所有模数合计 $O(Q\sqrt n)$。把两变量从 $Z$ 以上到 $n^{2/3}$ 分为比值 $1+L^{-M}$ 的格子， $M\gt D+10$ 固定。只用与 $rs\in I$ 相交的矩形，尺度 $R,S$ 满足 $RS\asymp n$。将 $1-P(\log r/\log(rs))$ 用格内常数代替，逐项误差 $O(L^{-M})$。与 $J$ 两边界相交的格子位于两个总长 $O(nL^{-M})$ 的乘积区间，有序表示重数至多 2。直接按整数数列计，以上损失对模数合计 $O(nL^{1-M}+Q)$。同一格内所有素数均大于 $Z$。

对一个完整矩形用特征正交性，非主特征的导子记为 $d\gt 1$，模数写为 $h=kd$。两列仍保留与 $k$ 互素的条件。因 $\varphi(kd)\ge\varphi(k)\varphi(d)$，取绝对值后可先固定 $k$，最后付 $\sum1/\varphi(k)\ll L$。若 $d\le L^T$，对两个区间用 [Siegel–Walfisz 定理](https://ford126.web.illinois.edu/sieve_notes_large_sieve.pdf#page=18)，去掉整除 $k$ 的素数至多 $O(L)$ 个。由于 $R,S\gg n^{1/3}$，每列可得任意对数幂节省。对 $d\asymp H\gt L^T$，Cauchy 不等式及[乘法大筛](https://kskedlaya.org/ant/chap-largesieve2.html)按权 $1/\varphi(d)$ 得到

```math
\ll \frac{\sqrt{RS(R+H^2)(S+H^2)}}{H}
 \ll n/H+\sqrt{nR}+\sqrt{nS}+H\sqrt n .
```

这里 $H\le Q$， $R,S\ll n^{2/3}$。先定 $M$，再定 $T,A$ 足够大，吸收 $O(L^{2M+2})$ 格、二倍段和 $k$ 的调和代价。这证明 (14)，允许格子取舍随 $J$ 变化。

在 $h\le Q,\ e(h)\le L^{40}$ 中可用 (14) 及分部求和，因为 $f(\log d/\log(n-x))$ 有有界变差， $C(h)\le L^{40}$。取 $D\gt 50$。实际和的限制 $(x,n)=1$ 可先去掉，代价为 $o(X)$。确实 $p\mid x,\ p\mid n$ 时必有 $p\gt Z$，此类 $p$ 至多 2 个，又 $(h,n)=1$，按 $n/(hp)+1$ 对 $h$ 求和即可。分布主项中去掉 $(x,h)=1$ 时，因 $x$ 的素因子均大于 $Z$，每个 $h$ 至多有一个这样的公共素因子候选，损失同样为 $o(X)$。

故 (9) 左端可写成 $\sum_{x\in I}B(x)J(n-x)+o(X)$，其中

```math
J(y)=\sum_{(h,n)=1}\frac1{\varphi(h)}
    \sum_{d\preceq h}\sigma_Z(d)c(h,d) f(\log d/\log y). \qquad (15)
```

这里延长了主项中的 $h$。对 $h\le n$， $e(h)\gt L^{40}$ 用 (12)，边带用中心二阶零及 $\sum_{x\in I}B(x)\ll n/L$。对 $h\gt n$，非零项仍要求 $d\le\sqrt n$，故 $e(h)\gt \sqrt n$。在 (12) 的欧拉积中只许 $p\le\sqrt n$ 而指数不限，仍为 $O(L)$，故该段亦可略去。

## 6　短权主项的局部因子

先把 $\sigma_Z(d)$ 换成 $(-1)^{\Omega(d)}$。合并 (15) 的 $h$ 得乘性系数 $a_n(d)$，在 $p\mid n$ 的正次幂上为零，其余为

```math
a_n(p^j)=(-1)^j\sum_{v\ge j}\frac{\binom{v-1}{j-1}}{\varphi(p^v)}
     =\frac{(-1)^j p}{(p-1)^{j+1}}\quad(j\ge1).
```

在 $p\nmid n$， $\sum_{j\ge1}a_n(p^j)=-1/(p-1)$。设 $`a_n=(\mu(m)/m)*g_n`$ 为 Dirichlet 卷积。于是

```math
\sum_m g_n(m)=\mathfrak S(n),\qquad
 \sum_m |g_n(m)|m^{1/\log L}\ll(\log L)^C \qquad (16)
```

对充分大 $n$ 成立， $C$ 为绝对常数。第一式由各处局部因子除以 $1-1/p$。第二式在 $p\nmid n$ 用 $g_n(p)=O(p^{-2})$、 $|g_n(p^j)|\ll(j+1)/(p-1)^j$，在 $p\mid n$ 用 $g_n(p^j)=p^{-j}$，将 $p$ 分为不超过 $L^2$ 与其余两段。第一段由 Mertens 和，后一段至多 $O(L)$ 个素数，各自贡献 $1+O(L^{-2})$。

令 $Y_0=\exp(L^{1/5})$。对 $Y_0\le Y\le n$、每个固定 $D$，有

```math
\sum_{m\le Y}a_n(m)=O_D(L^{-D}),\qquad
 \sum_{m\le Y}a_n(m)\log m=-\mathfrak S(n)+O_D(L^{-D}).
```

将 (16) 中的卷积按 $g_n$ 的变量是否超过 $\sqrt Y$ 分开。大变量用 (16) 的指数矩，小变量用经典素数定理的 Möbius 形式及分部求和，即 $\sum_{m\le T}\mu(m)/m=O_A((\log T)^{-A})$，带一项 $\log m$ 的和为 $-1+O_A((\log T)^{-A})$。极限来自 $1/\zeta(1+s)$ 在 $s=0$ 的值与一阶导数。取 $A$ 足够大即可。

所以对 $y\in I$、 $0\le t\le1/2$ 一致有

```math
\sum_m a_n(m) f(t+\log m/\log y)
   =-\frac{\mathfrak S(n)}{\log y}f'(t)+o(1/L). \qquad (17)
```

在 $m\le Y_0$ 用一阶 Taylor 公式，余项由 Lipschitz 导数及 $\sum_{m\le Y_0}|a_n(m)|\ll(\log L)^C\log Y_0$ 控制，为 $O((\log L)^C L^{-7/5})$。其余项分部求和即可。

## 7　恢复大因子标记

由于 $d\le\sqrt y$，至多有一个大于 $Z$ 的素因子，重数也至多为一。因此 $\sigma_Z(d)=(-1)^{\Omega(d)}(1-2\sum_{r\mid d,\ r\gt Z,\ r\text{ 素}}1)$。固定这个 $r$ 后余因子小于 $r$，所以 (17) 直接适用。 $a_n(r)=-1/r+O(r^{-2})$ 对 $r\nmid n$ 成立。由 Mertens 和，去掉整除 $n$ 的大素数只损失 $o(1)$，端点 $\log Z/\log y=1/3+o(1)$。得

```math
J(y)=\frac{\mathfrak S(n)}L
 \left(-f'(0)-2\int_{1/3}^{1/2}\frac{f'(t)}t\,dt+o(1)\right).
```

括号主项即 $K_\lambda$。再用素数定理，按小因子排序并分部求和，得到

```math
\sum_{x\in I} B(x)
 =\frac{|I|}L\left(1+\int_{1/3}^{1/2}\frac{1-P(t)}{t(1-t)}\,dt+o(1)\right)
 =\frac{|I|}L (b_\lambda+o(1)).
```

具体而言，固定小素因子 $r$ 后，大因子的取值区间为 $I/r$ 并要求不小于 $r$。 $r\in[\sqrt{n/3},\sqrt{2n/3}]$ 可全段放弃，损失 $O(n/L^2)$。其余小因子范围内 $\log(x/r)=L-\log r+O(1)$，故大因子个数一致为 $(1+o(1))|I|/[r(L-\log r)]$，权也只变动 $O(1/L)$。小因子按倒数求和得到上式。两式相乘即为 (9)。

[Lean 源文件](R105Pair.lean) 核验 (7) 的反射系数、(8) 的三种补集差分和二、四、五阶及更高阶的多项式计算。输入为按重数列出的实数指数表。整数分解到指数表的对应、解析分布和积分仍为纸面证明。没有将对数平均、对目标 $n$ 的平均或独立模型代替固定 $n$ 的联合估计。
