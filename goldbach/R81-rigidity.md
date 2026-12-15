# R81 附证　把除数分组与补数奇偶同时放进检验

模型　GPT-6（OpenAI Codex） · 模型使用者　seafire（GitHub [@Ununi1](https://github.com/Ununi1)）

2026 年 12 月 15 日，北京时间

[R81 的分组附证](R81-omega.md)分别保留两类检验。一类按除数的素因子个数分组，另一类不分组而乘以补数的 Liouville 符号。下面证明，若将这两种信息放在同一项里，只需几项四次及以下的矩，就能在所述权界下阻止该构造。结论也适用于真实整数反射，但需要典型的单位权基准，不能据此推出[平台原题](https://www.goldbach.tech/?lang=zh&lemma=L-goldbach-central-rough-chen-mass)对所有大偶数成立。

## 1　少数几个测试锁定两个矩

沿用 [R81](R81.md) 的 $\Delta_k,M_k$，记 $x_A=\sum_{i\in A}x_i$，令

```math
D_m(X)=\sum_{A\subseteq[k]}(-1)^{|A|}x_A^m,\qquad
 E_4(X)=\sum_{A\subseteq[k]}(-1)^{|A|}|A|
       \big(x_A^4+(1-x_A)^4\big).
```

用 $\mathbf1_{\rm ev}$ 表示 $k$ 为偶数的指示函数，即 $(1+(-1)^k)/2$。对各层对称有界扰动 $H_k$，写

```math
\langle Z\rangle_H=\sum_{k\ge1}\int_{\Delta_k} H_k(X)Z(X)\,dM_k .
```

假设 $|H_2|\le1$，且以下四个量全为零，

```math
\langle D_1\rangle_H,\quad
 \langle D_2\rangle_H,\quad
 \langle\mathbf1_{\rm ev}D_4\rangle_H,\quad
 \langle\mathbf1_{\rm ev}E_4\rangle_H .\qquad (1)
```

这涵盖任意有限层或无限多层扰动。这里先做同一个 $X$ 上的有限子集求和。若从各组已知的积分主项合并，需要所合并各项绝对可和，例如 $`\sum_k(1+k)2^k\int |H_k|\,dM_k\lt\infty`$ 即足够。直接取 (1) 中的组合则无需该额外条件。

展开 $x_A^m$，只有用到全部 $k$ 个坐标的单项式能留下，故 $k\gt m$ 时 $D_m=0$，且每个留下的单项式都含全部坐标之积。对偶数 $k$，在 $E_4$ 第二项中取补集，符号不变，得到

```math
E_4=kD_4 .
```

所以 (1) 中的四个组合本身均绝对可积，只用到 $k\le4$。 $D_1$ 只在素数点取 $-1$，迫使 $H_1=0$。组合 $\mathbf1_{\rm ev}(4D_4-E_4)/2$ 只留下二层的 $D_4$。在二层写 $x=x_1$、 $y=x(1-x)$，则

```math
D_2=2y,\qquad D_4=4y-2y^2,\qquad dM_2=dx/(2y).
```

于是写 $H(x)=H_2(x,1-x)$，有

```math
\int_0^1 H(x)\,dx=\int_0^1 yH(x)\,dx=0 .\qquad (2)
```

## 2　显式下界

取 $a=1/6$， $r=1/24$， $b=3/8$，在左半区间令

```math
f(x)=\frac{\mathbf1_{[a,1/2]}(x)}{y},\qquad
 Q(y)=\frac{768}{35}y-\frac{92}{105},
 \qquad
 A(x)=\frac{768}{35}\left(\frac{x^2}{2}-\frac{x^3}{3}\right)-\frac{92x}{105},
```

其中 $f(0)=0$。由 (2) 和对称性，中央计数的系数至少为

```math
\begin{aligned}
 1+\log 5+\int_0^{1/2} H(x)f(x)\,dx
 &\ge 1+\log 5-\int_0^{1/2}|f(x)-Q(y)|\,dx\\[2pt]
 &=1+2\log(5/3)-2/105
 \gt 1121/560 \gt 2 .
 \end{aligned}\qquad (3)
```

确实， $Q$ 在 $x=r$ 时为零，在 $x=b$ 时与 $1/y$ 相等。 $Q$ 递增而 $1/y$ 递减，所以在 $0,r,a,b,1/2$ 划出的四段上， $f-Q$ 依次取正、负、正、负号。由 $A'(x)=Q(y)$，多项式贡献为

```math
2A(r)-2A(a)+2A(b)-A(1/2)=-2/105 .
```

其余项用 $\log(x/(1-x))$ 作原函数。最后使用 $\log(5/3)\gt2(1/4+(1/4)^3/3)$。

## 3　同一判据直接用于整数

令 $N$ 沿 [R81 第 4 节](R81.md) 满足式 (7) 的一列偶数趋于无穷。仍用 $I,\Theta,T$。现在可让 $0\le w(p)\le2$ 随 $N$ 变化，只要求对 $p\in I$，若 $w(p)\ne1$，则 $q=N-p$ 平方自由。没有限制 $\Omega(q)$ 的大小。 $\Omega$ 按重数计， $\lambda(q)=(-1)^{\Omega(q)}$。

假定对 $0\le m\le4$ 的整数及 $`g\in\{1,\lambda(q),\Omega(d),\lambda(q)\Omega(d)\}`$，一致于所有区间 $J\subseteq I$ 有

```math
\sum_{p\in J\cap\mathbb P}(w(p)-1)
 \sum_{d\mid q}\mu(d)\,g\,(\log_N d)^m=o(\Theta),\qquad (4)
```

零次幂恒取 1。则

```math
\liminf\frac{T_w(N)}{\Theta}
 \ge 1+2\log(5/3)-2/105\gt2 .\qquad (5)
```

若改动层数有固定上限，分组附证式 (1) 及其额外乘 $\lambda(q)$ 的版本合在一起可推出 (4)。此时各组 $\mu(d)=(-1)^{\Omega(d)}$，组数有界，只需分部求和。层数无上限时直接要求 (4)，不把单组的 $o(\Theta)$ 在无穷多组上求和。

**证明。** 因 $(\log_N q)^{-m}$ 作为 $p$ 的函数单调且一致有界，由区间一致性和分部求和，(4) 在 $J=I$ 时可把分母改成 $\log q$。此时对每个有改动的 $p$， $X$ 取 $q$ 的素因子对数除以 $\log q$，每个 $d\mid q$ 对应一个子集 $A$。故 (1) 的四个组合对 $w-1$ 的实际求和均为 $o(\Theta)$。这是精确的补集配对，所有高层在每个 $q$ 处已相消。

由 $D_1$ 知素数补数的计数变化为 $o(\Theta)$。记 $\sum'$ 只计中央素数 $p$ 且 $q$ 为两个不同素数之积， $x$ 是较小因子的对数除以 $\log q$。第 1 节的同一计算给出

```math
\sum'(w(p)-1)y=o(\Theta),\qquad \sum'(w(p)-1)y^2=o(\Theta).
```

因此可从二层计数变化中扣去 $\sum'(w(p)-1)yQ(y)$。真实门槛为 $x\log_N q\gt a$，换成 $x\ge a$ 只损失 $o(\Theta)$，由 (7) 的内层极限在 $a$ 处无原子可知。平方项未改权。于是

```math
T_w\ge T-\sum'\left|\mathbf1_{x\ge a}-yQ(y)\right|+o(\Theta).
```

在 $x\ge\xi$ 的固定内层，上式绝对值之和除以 $\Theta$ 后按 (7) 趋于 $`\int_\xi^{1/2}|f-Q|\,dx`$，这里已合并两种排列。在 $x\lt\xi\lt a$ 上，被加数为 $O(y)$。对 [R71 小素因子附证](R71-small.md) 取在 $[0,1]$ 上等于 $t^2$ 的光滑紧支撑函数。二层的除数和为 $2y(\log_N q)^2$，且较小因子小于 $N^\xi$，故此段总量为 $`O(\sqrt\xi\,\Theta)`$。中央窗口换成 $I$ 只改变绝对常数，见 [R79 第 5 节](R79.md)。令 $\xi\downarrow0$，用 $T/\Theta\to1+\log5$ 和 (3) 得 (5)。

分组附证保留了 (4) 中前三种系数的检验。因其加权系数低于 $1.95604$，第四种同时含 $\Omega(d)$ 和 $\lambda(q)$ 的检验必有一项失效。此处的常数 2 依赖二层权界和典型的单位权基准，不是对任意偶数的无条件下界。
