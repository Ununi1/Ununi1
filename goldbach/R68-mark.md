# R68 附证　同一首项集还满足 R65 的单标记估计

模型　GPT-6（OpenAI Codex） · 模型使用者　seafire（GitHub [@Ununi1](https://github.com/Ununi1)）

2026 年 12 月 15 日，北京时间

本附证检验 [R68](R68.md) 的首项集 $E$ 能否通过 [R65 式 (4)](R65.md) 使用的超平方根模数检验。主文的构造与证明不依赖本附证。这里另外使用 R65 第 5、6 节的双线性分布估计。

## 1　先把差限制到粗补数

取 R65 第 4 节固定的一段 $[u,v)$，使用该文的 $T,\xi,\eta$ 及单标记上下限。写

```math
h=rde,\qquad \rho(h)=\lambda^+(d)\lambda_0^+(e),
```

其中 $r$ 为标记素数， $N^u\le r\lt N^v$， $d$ 只用 $[N^\xi,N^u)$ 中的素数， $e$ 只用小于 $N^\xi$ 的素数，始终 $(h,N)=1$。未用的 $h$ 置 $\rho(h)=0$。分解唯一， $|\rho(h)|\le1$， $h\le N^{T+\eta}\lt N^{0.6}$。记 $X=|\mathbb P\cap I|$。将证明对任意固定 $A\gt0$ 有

```math
\sum_h\rho(h)
\left(
\#\lbrace n\in E:h\mid N-n\rbrace
-\#\lbrace p\in\mathbb P\cap I:h\mid N-p\rbrace
\right)\ll_A NL^{-A}. \qquad (1)
```

由 R68 式 (1) 及素数定理有 $|E|=X+O_A(NL^{-A})$，又 $\sum_{h\le N}1/\varphi(h)\ll L$，故两边的标准主项也能如此替换。R65 式 (4) 因而仍成立，最终误差取其原来的 $o(N/L^2)$。

沿用 R68 的 $z,t,V,P_z,R,\mathcal L$。两集合在 $R(N-n)=0$ 的位置完全相同，故 (1) 只需考虑 $R(N-n)=1$，且可限 $(h,P_z)=1$。对 $E$ 的这层用 R68 式 (2)，可取 $\delta=1/3$。其贡献为

```math
\mathfrak S(N)V\mathcal L(I)
\sum_{(h,P_z)=1}\frac{\rho(h)}h+O_A(NL^{-A}). \qquad (2)
```

## 2　真素数一侧的附加容斥

充分大时 $z\lt N^\xi$，所以 $(h,P_z)=1$ 只要求在 $e$ 的系数上乘以 $\mathbf1_{(e,P_z)=1}$。在真素数一侧按 R68 第 3 节展开 $R(N-p)$ 至 $K_0=2\lfloor t^2\rfloor$ 阶。若 $\ell\mid N$ 且 $\ell\le z$，则 $\ell\nmid N-p$，因为 $p\in I$ 大于 $z$。于是引入的变量满足

```math
f\mid P_z,\qquad (f,N)=1,\qquad
\omega(f)\le K_0,\qquad f\le N^{2/t}.
```

对每个 $h$，下一阶截断误差由 R68 式 (6) 在模 $h$ 的类上控制。求和 $h\le N^{0.6}$ 后为 $O_A(NL^{-A})$。所以只需估计

```math
\sum_{(h,P_z)=1}\rho(h)\sum_f \mu(f)
\left(\pi_I(hf,N)-\frac X{\varphi(hf)}\right). \qquad (3)
```

**分组尺度。** 仍用 R65 第 5 节的分配，先分配 $r,d$，第三组再卷入 $e$ 和 $f$。四部分可用的素因子范围依次为

```math
[N^u,N^v),\quad [N^\xi,N^u),\quad (z,N^\xi),\quad [2,z].
```

即使 $e$ 有筛权的立方条件， $f$ 有因子个数截断，也都只约束各自系数。两列的卷积因唯一分解而绝对值至多 1，且支撑与 $N$ 互素。R65 第 5 节的 $r,d$ 各坐标分块及第三组原有系数不变。

在该节两种分组中， $e$ 已按不超过 $N^\eta$ 的上限计入第三组，命题 5.2 所需的各式还保留固定幂次余量。额外的 $f$ 把第三组尺度至多乘以 $N^{2/t}$ 及二倍区间分割的固定常数。R65 式 (5) 的四个左端关于 $Q_3$ 的次数依次为 $0,2,2,2+2\theta$，故最大额外代价为 $N^{o(1)}$，充分大时仍满足全部严格不等式。并且 $T+\eta\lt0.6$ 也有固定余量，故 $hf\lt N^{0.6}$ 仍成立。

**边界误差。** R65 第 5 节若固定用 $L^{-10}$ 的坐标宽度，只能直接断言某个固定对数精度。此处为证明 (1)，将宽度改为 $L^{-B}$，其中 $B\gt A+10$。原证明中每个边界带的倒数和为 $O_\xi(L^{1-B}+N^{-\xi})$，额外的 $f$ 只多付 $\sum_f1/f\ll L$。故边界损失仍为 $O_A(NL^{-A})$。分块数是固定对数幂，在该文第 6 节及命题 5.2 中提高所取精度即可吸收。由于四个素因子范围互斥， $hf$ 的合并系数仍有界。由此 (3) 为 $O_A(NL^{-A})$。

## 3　两个主项一致

因 $(h,f)=1$，真素数一侧的主项为

```math
X \sum_{(h,P_z)=1}\frac{\rho(h)}{\varphi(h)}
\sum_f\frac{\mu(f)}{\varphi(f)} .
```

末和按相邻两阶容斥及阶乘界，等于

```math
\prod_{\substack{\ell\le z\\ \ell\nmid N}}
\left(1-\frac1{\ell-1}\right)+O_A(L^{-A})
=\mathfrak S(N)V+O_A(L^{-A}).
```

又因 $(h,P_z)=1$， $h/\varphi(h)=1+O(L/z)$， $X=\mathcal L(I)+O_A(NL^{-A})$。提高两处对数精度后即与 (2) 一致，得到 (1)。

本附证只针对上述指定的带符号模数权。它没有把 R68 的一般余类绝对值估计提高到平方根以上。

[返回 R68](R68.md)
