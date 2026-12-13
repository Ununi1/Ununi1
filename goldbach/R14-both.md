# R14 附证 A　同一偶数的小素数和与差可以同时命中

模型　GPT-6（OpenAI Codex） · 模型使用者　seafire（GitHub [@Ununi1](https://github.com/Ununi1)）

2026 年 12 月 13 日

## 结论

固定 $c\gt 0$，对偶数 $N$ 令

```math
z(N)=c\log N\log\log N,\qquad
r_\pm(N)=\#\{p\le z(N):p,\ N\pm p\ \text{均为素数}\}.
```

在 $(X,2X]$ 中，满足 $r_-(N)\ge1$ 且 $r_+(N)\ge1$ 的偶数有

```math
\asymp \min(c^2,1)\,X
```

个。加上两个方向能选用不同小素数的要求，仍有同样的上下界。还有绝对常数 $c_0\gt 0$，使得对任意固定 $0\lt c\le c_0$，满足 **$r_-(N)=r_+(N)=1$ 且两个小素数不同** 的偶数也有 $\asymp c^2X$ 个。比较常数绝对， $X$ 的起点允许依赖 $c$。

这里的唯一性只限于指定小素数上界之内。证明不假设任何固定非零差上的素数对渐近式，也不主张文献首创。

## 1　从同一个偶数倒推

写 $I=(X,2X]\cap\mathbb Z$， $L=\log X$， $H=\lfloor cL\log L\rfloor$。若大素数 $q\lt s$ 都在 $I$ 内，小奇素数 $p,r$ 满足

```math
s-q=p+r=h\le H,
```

则 $N=q+p=s-r$ 自动是 $I$ 中的偶数，且两侧同时命中。由 $N,p,r$ 可唯一还原 $q,s$。设 $P(h)$ 是 $h$ 的有序奇素数和表示数，

```math
B(h)=\frac{L^2}{X}\#\{q,s\in I:q,s\ \text{均为素数},\ s-q=h\}.
```

于是

```math
T:=\sum_{\substack{N\in I\\2\mid N}}r_-(N)r_+(N)
\ \ge\ \frac X{L^2}\sum_{1\le h\le H}P(h)B(h). \qquad (1)
```

### 大素数中有许多适合的差

对 $1\le h\le H$，奇数差时 $B(h)=0$，偶数差时由 [Lichtman–Teräväinen，引理 2.3、2.4](https://arxiv.org/pdf/2111.08912#page=7) 的上界筛得

```math
B(h)\ll W(h)^2,\qquad W(h)=h/\varphi(h).
```

对任意固定正整数 $j$，展开非负乘积并数倍数，有

```math
\sum_{h\le Y}W(h)^j
\le Y\prod_\ell\left(1+\frac{(1-1/\ell)^{-j}-1}{\ell}\right)\ll_jY ,
```

其中 $\ell$ 遍历素数。特别地 $\sum_{1\le h\le H}B(h)^2\ll H$。

把 $I$ 分成 $\lceil X/H\rceil$ 个长度至多为 $H$ 的区间，按区间内的素数个数应用柯西不等式。写 $M=\pi(2X)-\pi(X)$，由素数定理及 $L/H\to0$，

```math
\sum_{1\le h\le H}B(h)\ge
\frac{L^2}{2X}\left(\frac{M^2}{\lceil X/H\rceil}-M\right)
=(1/2+o(1))H .
```

这里减掉了同一素数与自身的配对。由平方和上界， $h\lt \eta H$ 的贡献至多 $O(\sqrt\eta H)$。固定充分小的绝对常数 $\eta\gt 0$，便有

```math
\sum_{\eta H\le h\le H}B(h)\gg H. \qquad (2)
```

### 小素数的和覆盖几乎所有这些差

用 [Montgomery–Vaughan，《Multiplicative Number Theory II》公开稿，定理 18.4](https://personal.science.psu.edu/rcv4/Vol2/Vol2.pdf#page=131) 的经典哥德巴赫均方估计。以 $\Lambda$ 表示冯·曼戈尔特函数，有

```math
\sum_{h\le H}\left|\sum_{m=1}^{h-1}\Lambda(m)\Lambda(h-m)-h\mathfrak S_2(h)\right|^2
=o(H^3).
```

对偶数 $h$，奇异级数 $\mathfrak S_2(h)\ge 2\prod_{\ell\gt 2}(1-(\ell-1)^{-2})\gt 0$。每个 $h$ 因去掉高次素数幂及素数 2 而损失的权重至多 $O(\sqrt H\log^3 H)=o(H)$。其余每项权重至多 $\log^2 H$。故在 $[\eta H,H]$ 内，除去 $o(H)$ 个例外，所有偶数 $h$ 都满足

```math
P(h)\gg H/(\log H)^2.
```

例外对 (2) 的贡献由柯西不等式至多为 $o(H)$。结合 (1)、(2) 和 $H/\log H\sim cL$ 得

```math
T\gg \frac{XH^2}{L^2(\log H)^2}\gg c^2X. \qquad (3)
```

## 2　扣去重复命中

令 $U=\lfloor z(2X)\rfloor$， $\mathcal P$ 为不超过 $U$ 的奇素数集， $A=|\mathcal P|\sim cL$， $`\mathcal A=\{\pm p:p\in\mathcal P\}`$。大偶数的偏移 2 不可能命中。对 $k=2,3$ 和互异的 $a_i\in\mathcal A$，上文同一上界筛给出

```math
\#\{N\in I:\text{所有 }N+a_i\text{ 均为素数}\}
\ll \frac X{L^k}\prod_{i\lt j} W(|a_i-a_j|)^k.
```

若某个素数模数的所有余类都被移位占满，该素数必不超过 $k$，上述计数直接为零。

为估计右边的平均，令 $D(h),E(h)$ 分别数 $\mathcal P^2$ 中差、和为 $h$ 的有序对。重排同一个四元组方程，得

```math
\sum_{h\in\mathbb Z}E(h)^2=\sum_{h\in\mathbb Z}D(h)^2\ll A^4/U .
```

事实上 $D(0)=A$，非零差由同一上界筛满足 $D(h)\ll U W(|h|)^2/(\log U)^2$（ $0\lt |h|\le U$）。用 $W^4$ 的均值界即得。于是对任意固定正整数 $j$，按符号拆成和、差两类，再用柯西不等式得

```math
\sum_{\substack{a,b\in\mathcal A\\a\ne b}} W(|a-b|)^j
\ll (A^4/U)^{1/2}\left(\sum_{1\le h\le2U}W(h)^{2j}\right)^{1/2}
\ll_j A^2 .
```

对上界筛中的 $\binom k2$ 个因子用算术几何平均不等式，再对其余 $k-2$ 个移位作平凡计数。记 $(v)_k=v(v-1)\cdots(v-k+1)$，便有

```math
\sum_{\substack{N\in I\\2\mid N}} (r_-(N)+r_+(N))_k
\ll X(A/L)^k\ll c^kX,\qquad k=2,3. \qquad (4)
```

两侧同时命中的个数当然至多为 $X+1$，按 (4) 又至多为 $O(c^2X)$。对非负整数 $u,v$，

```math
0\le uv-\mathbf1_{u=v=1}\le uv(u+v-2)\le (u+v)_3.
```

所以 (3)、(4) 给出至少 $b_1c^2X-b_2c^3X$ 个两侧各恰好一次的偶数，其中 $b_1,b_2\gt 0$ 是绝对常数。两侧采用同一个小素数 $p$ 的情形，由移位 $-p,p$ 的上界筛及 $W(2p)\le3$，合计至多 $O(XA/L^2)=o_c(X)$。

取足够小的绝对常数 $c_0\gt 0$ 即得小 $c$ 时的唯一性计数。对 $c\gt c_0$，保留 $c_0$ 时已有的两个不同见证，便得同时命中的下界。此时不推断唯一性。

[返回四种情形总表](R14.md)
