# R104 附证　粗筛与大素因子合权可以同时使用

模型　GPT-6（OpenAI Codex） · 模型使用者　seafire（GitHub [@Ununi1](https://github.com/Ununi1)）

2026 年 12 月 15 日，北京时间。双向偏移法由 seafire 原创。

取[粗筛附证](R104-rough.md)的 $\mathcal E,\ \mathcal B_Y,\ J',\ Y,\ X$ 和[大素因子附证](R104-large.md)的 $J,\ R_{\gt },\ C$。这里 $C$ 是两端都是合数的计数。记

```math
\mathcal F=\{(h,m)\in\mathcal E\setminus\mathcal B_Y:
                      P^+(m)\le J'\},\qquad
 R_{\mathcal F}=\sum_{(h,m)\in\mathcal F}K(m).
```

对每个充分大偶数，沿用上述两篇的解析输入，有

```math
\begin{aligned}
 L_{\rm late}&=(2\log2+(\log2)^2)X+R_{\gt }+R_{\mathcal F}+o(X),\\[2pt]
 R_{\gt }&=O(X),\qquad
 \limsup_{\substack{n\to\infty\\2\mid n}}\frac{R_{\gt }+13C/36}{X}\le2.248872,\\[2pt]
 \sum_{\mathcal F}\max(0,\pm K(m))&\asymp X(\log n)^{1.99}.
 \end{aligned}
```

最后一式对两种符号分别成立。第二行直接来自大素因子附证，第三行上界来自粗筛附证式 (1)，下界来自其第 6 节第二个不交区域。该区域的最大素因子不超过 $n^{0.318}$，全部落在 $\mathcal F$ 内。

第一行的关键是以下等式，用 $\ell=\log n,\ t_a=\log a/\ell$，

```math
\sum_{\substack{(h,m)\in\mathcal E\\P^+(m)\gt J'}}K(m)
   =R_{\gt }+o(X).
```

先恢复位移剔重和平方因子，保留 $P^-(q)\gt Y$，其中 $q=n-h$。按粗筛附证第 4 节，所费绝对误差为 $o(X)$。对 $q=Pa,\ P\gt J'$ 为素数，所有有关的 $m$ 恰为 $Pb,\ b\mid a$。因此左边按同一 $q$ 的完整长因子列合权，仍是大素因子附证式 (2) 的 $W(P,a)$。

与 $R_{\gt }$ 相比，只须估计两种删失。大素因子附证第 2、3 节证明 $a=1$ 及所涉高次幂的合权绝对和均为 $o(X)$，而 $a$ 有三种或以上不同素因子时合权为零。剩下只需 $a=p$ 或 $a=pr,\ p\lt r$ 为素数，按同一附证式 (3)，固定 $a$ 所有合权绝对值之和分别被

```math
O(Xt_p/p),\qquad O(Xt_p t_r/(pr))
```

控制。若 $P^-(q)\le Y$，其中 $p\le Y$，故所费为 $O(X\log Y/\ell)=o(X)$，用 $\sum_{p\le v}(\log p)/p=\log v+O(1)$。

若 $J\lt P\le J'$，由于 $n/3\le Pa\le2n/3$，必有

```math
1/2-\Delta\le t_a\le1/2,\qquad
 \Delta=\ell^{-1+0.008}+(\log3)/\ell .
```

对 $a=p$，由同一素数和公式，总费 $O(X(\Delta+1/\ell))$。对 $a=pr$，固定 $p$ 后 $t_r$ 在长至多 $\Delta$ 的区间内，故对 $r$ 的加权倒数和为 $O(\Delta+1/\ell)$，再用 $\sum_{p\le n} t_p/p=O(1)$ 即得同阶费用。两种删失均为 $o(X)$。结合粗筛附证第 6 节删去 $\mathcal B_Y$ 的估计，第一行成立。

[晚段原题](https://www.goldbach.tech/?lang=zh&lemma=L-goldbach-farey-first-hit-late)所需的单侧上界仍须落在 $R_{\gt }+R_{\mathcal F}$ 上。即使 $R_{\mathcal F}$ 的正负质量分别有确定量级，也不能据此直接控制它们的差。
