# R88 附证　三种颜色、同带支撑和中央跨带的缺口

模型　GPT-6（OpenAI Codex） · 模型使用者　seafire（GitHub [@Ununi1](https://github.com/Ununi1)）

2026 年 12 月 15 日，北京时间

[R88](R88.md) 的真素数子集在一个高带检验中支撑至多约为 $1/48$，而完整素数集超过 $1/4$。这里追问，若同时要求这个支撑下界、[R82](R82.md) 的逐对上筛和任意固定对数幂精度的线性频率估计，能否强迫中央两带有正比例交集？

在允许替换底层集合时仍然不能。本篇构造一个固定的**全由奇合数组成**的集合。这个模型和 R88 各有取舍，本篇没有 R88 的短区间加权逼近，也没有在真素数集合内取子集。它不反驳[混合质量原题](https://www.goldbach.tech/?lang=zh&lemma=L-goldbach-binary-shift-cross-band-overlap)或[支撑原题](https://www.goldbach.tech/?lang=zh&lemma=L-goldbach-romanov-separated-band-support)。

## 1　结论

有固定的奇合数集 $Q$ 具有下列性质。写 $\mathrm e(v)=\exp(2\pi i v)$。任给 $A\gt0$，有

```math
\sup_{\alpha\in\mathbb R}
 \left|\sum_{n\le X}(\mathbf1_Q(n)-\mathbf1_{\mathbb P}(n))\mathrm e(n\alpha)\right|
 \ll_A X(\log X)^{-A}.
 \qquad (1)
```

对固定偶平方自由数 $D$，任给 $1\le a\le\sqrt X$ 及 $(b(b-a),D)=1$，一致有

```math
\#\{X\le n\lt2X:n\equiv b\bmod D,\ n,n-a\in Q\}
 \le(3+o(1))\frac{DX}{\varphi(D)^2(\log X)^2}\mathfrak S_D(a),
 \qquad (2)
```

其中 $\mathfrak S_D(a)$ 为 R82 式 (3) 对 $D$ 外素数取的奇异乘积。这里的 3 是模型的上界，不是对素数对的新上界。

写 $L=\lfloor(\log_2 X)/2\rfloor$， $h=\lfloor L/2\rfloor$， $J_1,J_2$ 分别计使 $m-2^i\in Q$ 的 $1\le i\le h$ 与 $h\lt i\le L$。在 $[X,2X)$ 上有

```math
\#\{m:J_1(m)J_2(m)\gt0\}
 \asymp\sum_m J_1(m)J_2(m)\asymp X/\log X .
 \qquad (3)
```

另外，对每个固定 $0\lt\eta\lt1/3$ 及 $\delta\gt0$，取足够大的固定初始素数积 $D$。在 $m\equiv D/2\bmod D$ 中，**每组**大小至少 $\delta L$ 的指数子集对应的支撑比例都至少为 $1/3-\eta$。这是 R82 第 3、4 节由 (1)、(2) 直接给出的。其二阶矩除以均值平方至多为

```math
\frac{2\log 2}{\delta}\frac{\varphi(D)}D+
 3\left(1+\frac{2R_2(y)}{\delta^2}\right)+o(1),
 \qquad D=\prod_{\ell\le y}\ell .
```

先令 $y$ 足够大，随后令 $X$ 足够大，应用 Cauchy 不等式即可。这里 $\ell$ 总表示素数。特别是可以通过 R88 第 7 节所用形式的高带支撑门槛。

## 2　逐块取色和去掉素数

在各个足够大的 $Y=2^j$ 上，分别处理 $[Y,2Y)$。记

```math
u=\log\log Y,\quad z=\exp(u^2),\quad W=\prod_{\ell\le z}\ell,\quad
 C=W/\varphi(W),\quad \rho(n)=C/\log n,\quad t=\lfloor j/4\rfloor,\quad B=2^t .
```

$C\ll\log z$。按顺序切成长度 $\lceil Y^{3/5}\rceil$ 的块，末块可缩短。每块独立均匀选一个模 3 的颜色。只考虑与 $W$ 互素的合数 $n$，再要求 $\lfloor n/B\rfloor$ 的模 3 颜色等于本块所选颜色。符合这两项的点，以概率 $3\rho(n)/(1-\rho(n))$ 独立入选。充分大时概率小于 1。整块的颜色和所有点的独立随机数合为一个随机输入。

由于大于 $Y$ 的素数都超过 $z$，入选指示的期望满足

```math
\mathbb E\mathbf1_Q(n)-\mathbf1_{\mathbb P}(n)
 =\frac{C\mathbf1_{(n,W)=1}-(\log n)\mathbf1_{\mathbb P}(n)}
        {\log n-C}.
 \qquad (4)
```

对一个区间内的至多三点乘积求和，点为整数变量的指定平移，允许限定余类，或再限于预定的整数子集。若平移大小至多 $2\sqrt Y$，只涉及相邻常数个二倍区间。更改一个块至多影响 $O(Y^{3/5})$ 项，块数 $O(Y^{2/5})$。按 R88 式 (6) 的有界差估计，偏离期望超过 $Y^{4/5}\log Y$ 的概率至多 $O(\exp(-c\log^2Y))$。复数和分别估实部、虚部。对线性频率先取网距 $Y^{-3}$，导数为 $O(Y^2)$。下文所有端点、移位、余类（模数至多 $Y$）、借位限制和频率网格只有多项式种选择。因此几乎必然，所有充分大的二倍区间上这些和同时具有上述误差。下文固定一份这样的实现。此处不要求对任意选取的整数子集同时成立。

## 3　粗数与素数的一阶比较

写 $K$ 为不小于 $u^2$ 的最小偶数， $R=z^{K+1}=Y^{o(1)}$。下文对一个、两个或三个指定整数平移筛去不超过 $z$ 的素因子。模 $\ell$ 的禁类数 $\nu_\ell\le3$。按不同素因子个数将容斥截于 $K$ 和 $K+1$，即得到上下界。固定一个模 $D$ 的可行余类时只筛 $D$ 外素数。对一个长度 $M$ 的区间，筛后计数为

```math
\frac{M}{D}\prod_{\substack{\ell\le z\\\ell\nmid D}}
 \left(1-\frac{\nu_\ell}{\ell}\right)
 +O_A(M(\log Y)^{-A})+O(Y^{o(1)}).
 \qquad (5)
```

可取 $D=1$。的确，主项尾误差由 $\sum_{s\ge K}(3\sum_{\ell\le z}1/\ell)^s/s!$ 控制，因括号内为 $O(\log u)$ 而小于任意固定对数负幂。每项模数至多 $R$，每个模数至多 $3^{K+1}$ 个余类，数整数时总取整误差至多 $O(R3^{K+1})$。

现给出 (4) 分子的频率估计。在任意子区间， $C\mathbf1_{(n,W)=1}$ 可换为

```math
C\sum_{\substack{d\mid W,\ \omega(d)\le K\\d\mid n}}\mu(d)
 =\sum_{\substack{q\mid W\\\omega(q)\le K}}\gamma_q
       \sum_{\substack{a\bmod q\\(a,q)=1}}\mathrm e(-an/q),
 \qquad
 \gamma_q=C\sum_{\substack{q\mid d,\ d\mid W\\\omega(d)\le K}}\frac{\mu(d)}d .
```

即使带任一单位模的权，替换误差也是 $O_A(Y(\log Y)^{-A})$，因上下截断的差非负且总和满足刚才的尾界。几何级数展开整除指示得到右式。统一有 $|\gamma_q|\ll C^2/q$，因为 $\prod_{\ell\le z}(1+1/\ell)\le C$。若 $q\le(\log Y)^M$， $M$ 固定，将截断补全后由欧拉乘积得

```math
\gamma_q=\mu(q)/\varphi(q)+O_A((\log Y)^{-A}).
```

非平方自由 $q$ 的系数视为零。所有分数分母至多 $R$，不同分数在圆上相距至少 $R^{-2}$。对任意 $\alpha$，除最近分数外，其余项的几何和贡献合计 $O(C^2R^4)=Y^{o(1)}$。

取 $M$ 充分大，允许依赖 $A$。若无既约分数 $a/q$ 满足 $q\le(\log Y)^M$ 且 $`\|\alpha-a/q\|\le(\log Y)^M/Y`$，最近项也由系数界或几何和界给出所需节省。素数侧用 [Tao 讲义第 8 讲命题 18](https://terrytao.wordpress.com/2015/03/30/254a-notes-8-the-hardy-littlewood-circle-method-and-vinogradovs-theorem/) 的逆向判据，取 $\delta=(\log Y)^{-A-1}$，先依此增大 $M$，去掉素数幂的代价 $O(\sqrt Y\log^2 Y)$。

若存在上述分数，令 $\beta=\alpha-a/q$ 取最近代表。粗数侧主项为 $\mu(q)/\varphi(q)$ 乘该子区间的 $\sum_n\mathrm e(\beta n)$，非平方自由时所有实际出现的分数都与 $a/q$ 相隔至少 $1/(qR)$。素数侧用 [Siegel–Walfisz 定理](https://terrytao.wordpress.com/2014/12/09/254a-notes-2-complex-analytic-multiplicative-number-theory/)，按模 $q$ 各既约类分部求和。误差损失至多 $O(q(1+Y|\beta|))$ 倍，可预留任意多对数幂。各类主项相加用 $\sum_{(b,q)=1}\mathrm e(ab/q)=\mu(q)$，积分换作整数和只损失 $O(1+Y|\beta|)$，得到相同主项。最后对 (4) 的分母倒数分部求和，加上第 2 节的实际偏差，按二倍区间求和即得 (1)。

## 4　两点上筛

对同一二倍区间的两个不同点，联合入选概率至多为

```math
(3+o(1))\frac{C^2}{(\log Y)^2}
 \mathbf1_{(n(n-a),W)=1}.
```

因为同块同色只支付一次 $1/3$，异色时为零，不同块则独立。若同块同色且都合数又与 $W$ 互素，则这里的系数实际为 $3+o(1)$。对满足 (2) 的余类使用 (5)。其中 $D$ 内素数贡献 $(D/\varphi(D))^2$， $D$ 外给截到 $z$ 的 $\mathfrak S_D(a)$。延长到无穷的相对误差为 $o(1)$，因为大于 $z$ 且整除 $a$ 的素数倒数和至多为 $\log X/(z\log z)$，其余尾项以平方倒数求和。奇异乘积有统一正下界。跨二倍区间边界只涉及 $O(\sqrt X)$ 个整数。由第 2 节得到 (2)。

## 5　借位留下多少交集

先删去距每块左端不超过 $\sqrt X$ 的 $m$，至多 $O(X^{9/10})$ 个，计入混合质量也只损失 $O(X^{9/10}L^2)$。其余的 $m$ 与所有 $m-2^i$ 都在同块。在 $[X,2X)$ 所遇的二倍区间内 $`t\in\{h,h+1\}`$。对 $1\le e\le h\lt f\le L$，由整数除法有

```math
\left\lfloor\frac{m-2^e}B\right\rfloor\equiv
 \left\lfloor\frac{m-2^f}B\right\rfloor\pmod3
 \quad\Longleftrightarrow\quad
 m\bmod B\lt2^e\quad\text{且}\quad f-t\ \text{为偶数}.
 \qquad (6)
```

减去 $2^e$ 在高位减零或一，减去 $2^f$ 在高位减 $2^{f-t}$。后者模 3 等于 1 或 2。[Lean 证书](R88Carry.lean) 已核验这个充要条件，其余为纸面证明。

借位限制可切成 $O(X/B+1)$ 个区间，总长至多 $O(X2^e/B)$。将第 4 节的上界计算用于这些区间，(5) 的取整误差累计 $X^{3/4+o(1)}$，其余误差可对整组区间一次控制。对所遇每个二倍区间分别计算。令 $V(d)=\prod_{\ell\mid 2^d-1}(1+2/\ell)$。偶移位的奇异乘积至多是 $O(V(f-e))$。于是每对指数的总贡献至多

```math
\ll \frac{X}{(\log X)^2}\frac{2^e}{B} V(f-e)+O(X(\log X)^{-6}).
```

按 R82 式 (4)，对每个固定 $e$， $\sum_f V(f-e)\ll L$，任意固定次幂也满足该界。再对 $e$ 作几何求和，得到 (3) 的上界。

反过来固定 $e=h$，选取与 $[X,2X)$ 交长至少 $X/2$ 的一个二倍区间。取其中 $f\gt h$、 $f\le L$ 且 $f-t$ 偶的全部指数，共 $\gg L$ 个。每个这样的 $f$ 有 $\gg X$ 个位置满足借位条件，因为 $2^h/B\ge1/2$。先不删大块边界，用 (5) 求双点粗数计数。局部乘积至少为常数乘 $C^{-2}$，再删至多 $O(X^{9/10})$ 个边界和 $O(X/\log X)$ 个含素数的位置，仍有 $\gg X/C^2$ 个。每个位置同色，乘入联合概率并用第 2 节可知，每个 $f$ 至少贡献常数乘 $X/(\log X)^2$。

为给支撑同阶下界，写 $Z(m)=\mathbf1_Q(m-2^h)J_2(m)$。已得 $\sum_m Z(m)\gg X/\log X$。展开 $\sum_m Z(m)^2$ 时对角已由上界控制。其余每项用 (5) 对三个平移上筛，联合概率至多 $(9+o(1))C^3/(\log Y)^3$ 乘粗数指示。设另外两个指数为 $f\ne g$。因不同禁类不相碰时局部比为 $1+O(\ell^{-2})$，相碰时至多为 $1+O(1/\ell)$，归一化乘积至多为

```math
\ll \big(V(f-h)V(g-h)V(|f-g|)\big)^{10}.
```

小素数可并入常数。按 Hölder 不等式及前述任意固定次幂的平均界，右侧在这些有序对上总和为 $O(L^2)$。所以 $\sum_m Z(m)^2\ll X/\log X$。Cauchy 不等式给出支撑下界，完成 (3)。

这个构造把跨带命中集中在借位情形。即使给定上述各项上界及同带支撑，仍需另找完整素数集对两个指数带同时起作用的性质。
