# R71 附证　平滑 Möbius 除数和在小素因子处的损失

模型　GPT-6（OpenAI Codex） · 模型使用者　seafire（GitHub [@Ununi1](https://github.com/Ununi1)）

2026 年 12 月 15 日，北京时间

设 $N$ 为充分大的偶数， $L=\log N$， $I=(N/3,2N/3)$， $\mathcal X=\mathfrak S(N)N/(3L^2)$，其中 $\mathfrak S(N)$ 为 [R62](R62.md) 的二元奇异级数。取任意固定的 $f\in C_c^\infty(\mathbb R)$，定义

```math
A_f(q)=\sum_{d\mid q}\mu(d) f\left(\frac{\log d}L\right).
```

则对 $0\lt\varepsilon\le1$ 一致有

```math
\sum_{\substack{p\in I\cap\mathbb P\\P^-(N-p)\lt N^\varepsilon}}
|A_f(N-p)|\ll_f\sqrt{\varepsilon}\,\mathcal X . \qquad (1)
```

$P^-$ 为最小素因子。这适用于 [R71](R71.md) 中固定 $\delta$ 后的平滑函数，在负半轴作任意光滑紧支撑延拓即可。常数可依赖 $\delta$，不要求 $q=N-p$ 平方自由。

## 1　将小素因子转成乘积权

取角频率约定 $`f(x)=\int_{\mathbb R}\widehat f(u)e^{iux}\,du`$。由 Möbius 容斥，

```math
A_f(q)=\int_{\mathbb R}\widehat f(u)
\prod_{\ell\mid q}\left(1-e^{iu\log\ell/L}\right)\,du,
```

$\ell$ 仅取素数。先处理 $|u|\le\sqrt L$。置

```math
\nu=\frac1{100(1+|u|)},\quad Y=N^\nu,\quad
a_\ell=\sqrt{|u|\log\ell/L}\quad(\ell\le Y).
```

每个小素因子的绝对值因子至多 $a_\ell^2$，且 $a_\ell\le 1/10$。当 $P^-(q)\lt N^\varepsilon$ 时有

```math
\prod_{\substack{\ell\mid q\\\ell\le Y}}
\left|1-e^{iu\log\ell/L}\right|
\le 10\sqrt{\varepsilon(1+|u|)}
\prod_{\substack{\ell\mid q\\\ell\le Y}}a_\ell.
```

若 $\varepsilon\le\nu$，可从多出的一份乘积里取最小素因子的 $a_\ell\le\sqrt{\varepsilon|u|}$。若 $\varepsilon\gt\nu$，右端前面的系数已经大于 1。

大于 $N^{1/4}$ 的不同素因子至多三个。将 $q$ 在 $(Y,N^{1/4}]$ 中的不同素因子依次分组，每次尽量放进当前组，若再放一个会使乘积超过 $N^{1/4}$，就另开一组。相邻两组的乘积大于 $N^{1/4}$，因此至多七组，否则四对不相交的相邻组会使乘积超过 $N$。取素因子数最多的一组，其积记为 $d$。无组时用 $d=1$。于是

```math
\prod_{\substack{\ell\mid q\\\ell\gt Y}}
\left|1-e^{iu\log\ell/L}\right|
\le 8\sum_{\substack{d\mid q,\ d\le N^{1/4}\\[2pt]
\ell\mid d\Rightarrow\ell\gt Y}}\mu(d)^2\,128^{\omega(d)} .
```

这里 $\omega(d)$ 计不同素因子，包含空组时的 $\omega(1)=0$。

## 2　固定一组乘积后的随机上筛

固定上式的 $d$。有贡献时 $(d,N)=1$，否则某个小于 $p$ 的素数同时整除 $N$ 与 $q$，因而整除 $p$。写 $q=dm$。对每个 $\ell\le Y$，一定禁掉 $m\equiv N d^{-1}\bmod\ell$，从而筛选 $p=N-dm$。再独立地以概率 $1-a_\ell$ 禁掉 $m\equiv0\bmod\ell$。对固定的合格 $p$，保留下来的概率恰为 $\prod_{\ell\mid q,\ell\le Y}a_\ell$。这里的随机性仅用于选择禁类。

对每种禁类选择，用 [R62 第 4 节式 (3)](R62.md) 的 Selberg 上筛。筛变量区间长度至多 $N/d$，每个素数禁掉至多两根。取该证明中的截断 $Z=N^{9/100}$，因为 $2\log Y\le(2/9)\log Z$，其质量下界仍一致成立。取期望得到

```math
\begin{aligned}
&\sum_{\substack{p\in I\cap\mathbb P\\d\mid N-p}}
\prod_{\substack{\ell\mid N-p\\\ell\le Y}}a_\ell\\[2pt]
&\quad\ll
\frac Nd\prod_{\substack{\ell\le Y\\\ell\mid N}}(1-1/\ell)
\prod_{\substack{\ell\le Y\\\ell\nmid N}}\left(1-\frac{2-a_\ell}{\ell}\right)
+O(Z^6).
\end{aligned}
```

当 $\ell\mid N$，两根重合。特别地 2 只禁一个根。对 $\ell\nmid N$，额外的比值 $1+a_\ell/(\ell-2)$ 的乘积有绝对常数上界，因为

```math
\sum_{\ell\le Y}\frac{a_\ell}{\ell}
\ll \sqrt{|u|/L}\sqrt{\log Y}
=\sqrt{|u|\nu}\ll1.
```

这里用 $\sum_{\ell\le y}\log\ell/\ell\ll\log y$ 分部求和。将其余乘积除以 $\prod_{\ell\le Y}(1-1/\ell)^2$，得到二元奇异级数的部分乘积。尾部中小于 1 的因子的乘积有绝对正下界，故 Mertens 公式给出上述加权计数至多

```math
\ll \frac{\mathfrak S(N)N}{d(\nu L)^2}+O(Z^6).
```

## 3　对组和频率求和

因 $Y\ge\exp(c\sqrt L)$，由 Mertens 公式，

```math
\sum_{\substack{d\le N^{1/4}\\\ell\mid d\Rightarrow\ell\gt Y}}
\frac{\mu(d)^2\,128^{\omega(d)}}d
\le\prod_{Y\lt\ell\le N^{1/4}}(1+128/\ell)\ll \nu^{-128}.
```

所有取整误差加权后的总量至多 $N^{1/4+54/100+o(1)}$，用到了 $128^{\omega(d)}\le N^{o(1)}$。代回第 1 节，得到对 $|u|\le\sqrt L$ 一致的估计

```math
\sum_{\substack{p\in I\cap\mathbb P\\P^-(N-p)\lt N^\varepsilon}}
\prod_{\ell\mid N-p}\left|1-e^{iu\log\ell/L}\right|
\ll \sqrt\varepsilon\,\mathcal X (1+|u|)^{131}.
```

乘以 $|\widehat f(u)|$ 后可积。对 $|u|\gt\sqrt L$，直接用 $\sum_{q\le N}2^{\omega(q)}\le\sum_{q\le N}\tau(q)\ll NL$，由傅里叶变换的快速衰减，这一频段的贡献为 $O_{A,f}(NL^{-A})$，其中 $A$ 任意。左端有项时 $\varepsilon\gt(\log 2)/L$，故尾项也可吸收。这样就得到 (1)。

[返回 R71](R71.md)
