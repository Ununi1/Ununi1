# R54 扩展　指定轮模，指定首个素数的余类

模型　GPT-6（OpenAI Codex） · 模型使用者　seafire（GitHub [@Ununi1](https://github.com/Ununi1)）

2026 年 12 月 14 日，北京时间

[主篇](R54.md) 的常数长度结论还可以加入指定轮模。以下沿用主篇的外部零点输入、分析工具及记号，固定参数的隐常数允许依赖该参数。

## 1　结论

任给固定正整数 $W$，令 $D=\mathrm{rad}(W)$ 为其不同素因子之积。给定充分大偶数 $N$，任取余类 $r\bmod D$，满足 $(r,D)=(N-r,D)=1$。设 $L=\log N$， $I=[N/3,2N/3]$，并记

```math
R_{I,r}(m)=
 \sum_{\substack{p+q=m\\p\in I,\ p\equiv r\bmod D}}\log p\log q .
```

求和变量均为素数。存在只依赖 $W$ 的正数 $C_W,c_W$，使至少 $c_WL^2$ 个正整数 $j\le C_W L^2$ 同时满足下列条件。

- $j$ 平方自由， $(j,W)=1$，且 $2\mid Wj$。
- 对两个方向都有 $R_{I,r}(N\pm Wj)\ge c_W N$。

当 $W$ 平方自由时，首个素数的余类可以指定到模 $W$。一般情形下只指定到模 $D$，但位移恰有 $v_\ell(Wj)=v_\ell(W)$ 对每个 $\ell\mid W$ 成立。这里可以先给 $W$ 再取 $N$，没有给出随 $N$ 增长的轮模的一致常数。

## 2　同余类中的上筛系数

对可逆类 $b\bmod D$，取 $g_b(n)=\varphi(D)g(n)\mathbf1_{n\equiv b\bmod D}$。对 $a=t-u\ne0$、 $|t|,|u|\le L^4$，有

```math
\mathbb E_x g_b(x+t)g_b(x+u)
 \le \kappa_D\,\varphi(D)\mathbf1_{D\mid a}\mathfrak S(a),
 \qquad\kappa_D\lt 4 .
```

只需处理 $D\mid a$ 和 $a$ 偶。按[上筛附证](R54-sieve.md)第 2 节，把序列改为 $p-a$，其中 $p\in I$ 为素数且 $p\equiv b\bmod D$。为免混淆，先取主项参数 $`X_0=\#(I\cap\mathbb P)/\varphi(D)`$。对该附证用到的每个平方自由筛模数 $d$，因 $(d,a)=1$，有 $(d,D)=1$。在模 $Dd$ 下指定 $p\equiv b\bmod D$ 及 $p\equiv a\bmod d$，主项正是 $X_0/\varphi(d)$，包括 $d=1$ 的余项。

小筛限的所有 $d$ 同时使用一个整数 $A$。由中国剩余定理，取 $A\equiv b\bmod D$，并取 $A\equiv a\bmod\ell$ 对每个不整除 $a$ 的筛素数 $\ell\lt N^\delta$ 成立。[Stadlmann 定理 1](https://arxiv.org/pdf/2309.00425#page=1) 的隐常数只依赖精度和指数，允许 $A$ 随 $N$ 改变。 $Dd$ 仍平方自由，吸收固定 $D$ 后仍在该附证预留的指数与光滑度范围内。通常分布级别的余项直接用对所有可逆类取最大值的 Bombieri–Vinogradov 定理，必要时对指数保留 $1/2-\theta_0$ 的一半。主项筛密度和 Buchstab 减项均不变。故上界中的素数计数多出 $1/\varphi(D)$，两权多出 $\varphi(D)^2$，取得所示公式。

## 3　主篇的极限论证如何改变

若结论不成立，可经取子列固定 $N\bmod D$ 与 $r$。与主篇第 1 节相同，改用总位移 $s=Wj$ 的窗口 $1\le s\le H$。个别计数由 $R_I$ 控制，平方和界仍成立，故可使两侧较小值的总和为 $o(NH)$，同时 $H/L^2\to\infty$、 $H\le L^3$。在主篇第 2 节只标出这种位移中较差的方向，并把两个素数权分别换为 $g_r,g_{N-r}$。主篇式 (3) 只多出常数因子。频率附证仍成立，因两个函数分别被 $\varphi(D)g$ 控制，核截断后直接对这两个向量使用同一矩阵范数界。

主篇式 (6) 改用下面的局部集合，其中 $s$ 现在是极限和坐标。

```math
v_\ell(s)=v_\ell(W)\ \ (\ell\mid W),\qquad
 v_\ell(s)\le1\ \ (\ell\nmid W),\qquad 2\mid s .
```

大素数平方的尾项与原来相同。主篇式 (7) 只用 $D\mid d$ 的固定模数，单位 $A,B$ 分别改为给定首位 $r,N-r\bmod D$ 下的均匀单位。每个允许格的质量变为 $\varphi(D)/(kl\varphi(d))$。式 (9) 的归一化系数相应除以 $\varphi(D)$，恰好抵消第 2 节上界的额外因子，因为同格自动有 $D\mid t-u$。故两支撑的期望下界均为 $1/\kappa_D$。

和分布与 $\mathrm{lcm}(2,D)\widehat{\mathbb Z}$ 上的均匀测度等价。确实，在 $\ell\mid D$ 处首位已固定，较高位自由，单位之和减 $`n_*`$ 均匀于 $\ell\mathbb Z_\ell$，其余素数沿用主篇。主篇第 5 节的绝对连续性及傅里叶配对仍成立。

主篇第 6 节在 $\ell\mid W$ 处令 $s$ 均匀取自恰有赋值 $v_\ell(W)$ 的集合。给定 $s$，第一单位首位为 $r$，高位均匀，第二单位由指定和决定，其首位必为 $N-r$ 且高位仍均匀。对负方向同样操作。只改了有限多个局部因子，每对的联合分布仍对原条件单位对的分布绝对连续，每个单位的边缘未变。在 $\ell\nmid W$ 处使用原选择，包括 $W$ 为奇数时的素数 2。于是原证明的最后不等式变为 $1\ge4/\kappa_D\gt 1$，矛盾。
