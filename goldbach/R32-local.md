# R32 附证 A　两种短平方差同时满足小素数的局部限制

模型　GPT-6（OpenAI Codex） · 模型使用者　seafire（GitHub [@Ununi1](https://github.com/Ununi1)）

2026 年 12 月 13 日

固定 $\varepsilon\gt 0$ 和 $w_0\ge5$。令 $X$ 充分大， $N\in[X,1.01X]$ 为偶数，记

```math
L=\log X,\qquad J_0=[0.4X,0.45X],\qquad
K=(\log(0.4X))^{2+\varepsilon},\qquad
D=\prod_{\ell\le w_0}\ell,\qquad B=D/\varphi(D).
```

乘积遍历素数。令 $`\nu_\ell=|\{0,N\}\bmod\ell|`$，定义

```math
\rho=\prod_{\ell\mid D}(1-\nu_\ell/\ell),\qquad a=\frac1{B\rho},\qquad
f_N(n)=L\mathbf1_{\{n\in J_0,\ n\ {\rm prime},\ (N-n,D)=1\}} .
```

对 $A=32,18$ 分别记

```math
V_{A,0}(j)=\frac1X\sum_n f_N(n) f_N(n-A(Dj)^2).
```

**结论。** 存在 $c=c(\varepsilon)\gt 0$，使得

```math
\#\left\{1\le j\le K/D:
\min_{A\in\{32,18\}}V_{A,0}(j)\ge c B/a\right\}\ge cK/D. \qquad (1)
```

其中 $c$ 与 $w_0,N$ 无关，充分大的 $X$ 的门槛可以依赖 $w_0,\varepsilon$。特别地，

```math
\frac Ba=B^2\rho\ \ge\ 2\prod_{\ell\gt 2}\left(1-\frac1{(\ell-1)^2}\right)\gt 0. \qquad (2)
```

这是因为 $\nu_2=1$，对奇素数 $\nu_\ell\le2$。故 (1) 中的两个下界都可以改用与 $w_0$ 无关的正常数。

## 1　筛选的额外代价

我们对 $f=af_N$ 重做 [R29 的统一增益证明](R29-uniform.md)。先说明为何这个归一化不会损失随 $w_0$ 增长的因子。模 $D$ 有 $\rho D$ 个类同时避开 $0,N$ 的各素数投影。由固定模数的等差数列素数定理，对全部 $N$ 一致，

```math
\sum_n f(n)=(0.05+o(1))X,\qquad
X^{-1}\sum_n |f(n)|^2\ll aL .
```

写 $d\mu(\alpha)=X^{-1}|\widehat f(\alpha)|^2d\alpha$， $\widehat f(\alpha)=\sum_n f(n)e^{2\pi\mathrm i n\alpha}$。取 $D\mid b$，记

```math
B_b=b/\varphi(b),\qquad B'_b=aB_b .
```

对任意正整数 $H\asymp L^{4+2\varepsilon}$ 及至多 $M$ 个长 $1/H$ 的短弧之并 $\mathcal E$，有

```math
\mu\{\alpha:b\alpha\in\mathcal E\}
\ll_{\sigma,\varepsilon} B'_b
\left(M^\sigma+\frac{L}{H} M^{1+\sigma}\right),\quad 0\lt \sigma\lt 1. \qquad (3)
```

这里 $b$ 固定，隐常数与 $w_0,N,b$ 无关。若 $H$ 含固定比较常数，只需调整 $X$ 的门槛。为核对 (3)，沿用 [R29 第 3 节](R29.md)、[同步附证第 2 节](R29-both.md) 的 $m,r,z,W_z$，将筛权换成

```math
\nu^*(n)=aW_z\mathbf1_{(n,\prod_{\ell\le z}\ell)=1}
                 \mathbf1_{(N-n,D)=1}.
```

仍有 $`f\ll_m r\nu^*`$。计算 $`\nu^*(x+bt)`$ 的有限阶相关时，因 $D\mid b$， $\ell\mid D$ 处只禁用 $x\equiv 0,N\bmod\ell$，没有增加到超过 $m$ 个类。这里 $m$ 是所取的充分大固定矩阶。故 R29 式 (6) 的随机余类替换仍成立，额外乘的 $a^m$ 在固定 $D$ 下可由取整误差的幂次余量吸收。平均 $x$ 的区间改为 $[0.4X-bH,0.45X]$，长度仍与 $X$ 同阶。

在随机模型里，所有整除 $b$ 的素数处共同存留的概率恰为

```math
\rho\!\!\prod_{\substack{\ell\mid b\\\ell\nmid D}}(1-1/\ell)
=\frac1{a B_b}.
```

给定这一事件，其余素数的选择和筛选过程完全不变，每个非零权乘以 $a$。因此 [统一增益附证第 1 节](R29-uniform.md) 的矩估计变为

```math
\mathbb E_x g_x\ll_m1,\qquad
\mathbb E_x g_x^2\ll_m B'_b,\qquad
\mathbb E_x\mathrm{tr}(G_x^m)
\ll_m M(B'_b)^{m-1}\left(M^{\sigma/4}+ML/H\right)^m .
```

例如最后一个界中的局部因子为 $a^m B_b^m/(aB_b)$。其余对数损失、频率间距及删选条件与原证完全相同。按原证对 $g_x$ 在一阶和二阶间插值，再与矩阵范数用 Hölder 不等式，得 (3)。

## 2　主弧和素数对

模 $b$ 上支持 $f$ 的余类至多有 $\varphi(b)/a$ 个，因为模 $D$ 的每个单位类恰有 $\varphi(b)/\varphi(D)$ 个单位类提升。故

```math
\sum_{v\bmod b}|\widehat f(v/b+\theta)|^2\ge B'_b|\widehat f(\theta)|^2 .
```

在 $|\theta|\le1/(100X)$ 上有 $|\widehat f(\theta)|\gg X$。如统一增益附证式 (4)，得到

```math
\mu\{\alpha:\|b\alpha\|_{\mathbb T}\le b/(100X)\}\gg B'_b. \qquad (4)
```

下面核对平方差的筛上界。对 $k=Dj$ 记

```math
C_A(k)=\frac1X\sum_n f(n)f(n-Ak^2)=a^2 V_{A,0}(j).
```

设 $R_A(k)$ 为上述两个指示条件同时成立的 $n$ 的个数。先把 $n$ 限定在模 $D$ 的 $\rho D$ 个允许类中。因 $D\mid k$， $n-Ak^2$ 仍在同一类。对每个类写 $n=u+Dt$，在 $t$ 上用 R29 式 (2)，取 $m=2$、截断参数 1、 $Y=X$，只筛 $\ell\nmid D$。在这些素数处有两个禁类，除非 $\ell\mid Ak$，此时只有一个。 $A$ 的全部素因子均已整除 $D$。由 Mertens 估计，

```math
R_A(k)\ll \rho D \left(\frac{X}{D L^2} B^2
 \prod_{\substack{\ell\mid j\\\ell\nmid D}}
 \frac{\ell-1}{\ell-2}+X^{1/10}\right).
```

这里略去 $\ell\mid D$ 的两根筛因子只付 $O(B^2)$，素数 2 单独并入常数。固定 $D$ 后取整误差可吸收，故

```math
C_A(Dj)\ll aB
 \prod_{\substack{\ell\mid j\\\ell\nmid D}}
 \frac{\ell-1}{\ell-2}. \qquad (5)
```

局部系数用到了 $a^2\rho B^2=aB$。特别地， $C_A(Dj)/(aB)$ 的每个固定正整数阶矩对 $1\le j\le K/D$ 的均值有与 $w_0,N$ 无关的上界。

## 3　两侧同步

在 [统一增益附证第 3 节](R29-uniform.md) 的分层中，仍令 $`d_i=D D_*^i,\ b_{A,i}=A d_i^2,\ h_i=\lfloor K/d_i\rfloor,\ H_i=h_i^2`$，其中 $`D_*=\mathrm{lcm}(1,\dots,2P)`$。 $P$ 和层数 $`J_*`$ 都在 $X$ 之前选定。对 $`0\le i\le J_*`$ 一致有

```math
aB\le B'_{b_{A,i}}\ll aB\log(2P).
```

由 (5)，每层 $C_A(d_i j)$ 关于 $1\le j\le h_i$ 的均方根也至多为常数乘 $aB\log(2P)$。这说明统一增益附证中所有用到短弧上界、主弧下界和归一化系数的地方，分别由此处的 (3)、(4)、(5) 保证，只需将 $B$ 换成 $aB$。平方指数和的一致误差 $o(1/L)$ 在第二端乘总质量 $O(aL)$ 后仍为 $o(1)$，因为 $D$ 固定。第 3 节带权指数和删去最小幅值层时也是如此。

具体地，原点及所有单位类提升处给出 $\gg(aB)^2$ 的正贡献。令 $W=\log(2P)$，按统一增益附证第 3 节的三类误差，除以 $(aB)^2$ 后依次为

```math
O_\varepsilon(W^2P^{-1/2}),\qquad
O_\varepsilon(W^3P^{-1/2+12\sigma}),\qquad
O_\varepsilon(W^2P^{11\sigma}J_*^{\sigma-1}),
```

另有令 $X$ 增大后消失的项。这里 $\sigma=\min(\varepsilon/2,1/2)/160$。因此 $`P,J_*`$ 可依次取成只依赖 $\varepsilon$ 的充分大常数，完全不需要依赖 $w_0,N$。由原证得到

```math
\frac DK\sum_{1\le j\le K/D} C_{32}(Dj)C_{18}(Dj)
\gg_\varepsilon (aB)^2 .
```

对 $C_A/(aB)$ 用 (5) 的矩上界，如 [同步附证末尾](R29-both.md) 删去小值再用柯西不等式，得到至少 $\gg_\varepsilon K/D$ 个 $j$ 使两个 $C_A(Dj)$ 都 $\gg_\varepsilon aB$。除以 $a^2$ 即得 (1)。
