# R84 附证　把带标记的余因子和截到固定的平方根以下级别

模型　GPT-6（OpenAI Codex） · 模型使用者　seafire（GitHub [@Ununi1](https://github.com/Ununi1)）

2026 年 12 月 15 日，北京时间

[主文](R84.md)第 4 节在平方根两侧拿掉固定对数幂宽的带。这里改用光滑截断，允许拿掉固定幂宽的带，代价是保留可随幂宽趋零的误差。证明要点是把 [R71](R71.md) 的平方根附近命中估计移到一族内点上，并处理内点靠近端点的标记。

## 1　结论与截断

沿用主文 $N,L,I,S,\Theta,p,q,t_m$ 的定义。取 $[0,1/2]$ 上有界分段连续的实函数 $u$，区间外补零。令

```math
M(r)=\Lambda(r)u(t_r),\qquad
 C_M(m)=(1-2t_m)\left((1-t_m)\mu(m)-\frac2L(M\ast\mu)(m)\right).
```

固定光滑函数 $\chi$，在 $(-\infty,1]$ 上为零，在 $[2,\infty)$ 上为一，介于 0 与 1 之间。对每个固定的 $0\lt\delta\le1/64$，记

```math
\chi_\pm(t)=\chi\left(\frac{\pm(t-1/2)}{\delta}\right),
 \qquad
 R_\delta[M]=
 \sum_{d\lt N^{1/2-\delta}}
 \sum_{\substack{m\ge1\\ N-dm\in I\cap\mathbb P}}
 C_M(m)\chi_+(t_m).
```

这里 $m\gt N^{1/2+\delta}$ 自动成立。证明下式，

```math
\begin{aligned}
 \sum_p\sum_{m\mid q} C_M(m)
 &=\left(3-4\int_0^{1/2}u(x)\,dx\right)\Theta+R_\delta[M]\\[2pt]
 &\quad+O_\chi((1+\|u\|_\infty)\delta^{0.03}\Theta)
      +o_{\chi,u,\delta}(\Theta).
 \end{aligned}\qquad (1)
```

例如令 $u=\mathbf1_{[0,1/6]}$，再用主文式 (5)，转移常数仍为 $7/3$，多付 $O_\chi(\delta^{0.03})$。若存在固定常数的序列 $\delta_j\downarrow0$，各有 $\liminf_{N\to\infty,\ 2\mid N}R_{\delta_j}[M]/\Theta\ge-0.353$，则推出[中央粗糙陈氏原题](https://www.goldbach.tech/?lang=zh&lemma=L-goldbach-central-rough-chen-mass)。仍须独立证明这一算术估计。这里的截断与主文硬截断得到的余项符号相同，数值不要求相等。

## 2　左侧的光滑权

分解 $1=\chi_-+\chi_++(1-\chi_--\chi_+)$。第一项只用普通 Bombieri–Vinogradov 定理，理由同主文式 (6)。设 $F(t)=(1-2t)\chi_-(t)$， $G(t)=(1-t)F(t)$。先证明对 $J=F,G$、 $0\le x\le1$ 以及偶数 $2\le U\le N^2$ 一致有

```math
\sum_{\substack{e\le N\\(e,U)=1}}\frac{\mu(e)}{\varphi(e)}J(x+t_e)
 =-\frac{\mathfrak S(U)}L J'(x)+o_{\chi,\delta}(1/L).
 \qquad (2)
```

在 $e\le Y=\exp(L^{1/4})$ 时保留常数项和一次项，代入主文式 (7)。Taylor 余项用 $\sum_{e\le Y}1/\varphi(e)\ll\log Y$ 得 $O_{\chi,\delta}((\log Y)^3/L^2)=O_{\chi,\delta}(L^{-5/4})$。在 $Y\lt e\le N$ 时用同式的 $A_0$ 对 $J$ 分部求和，总变差一致有界。即得 (2)。

对无标记部分取 $G,x=0,U=N$，因 $G'(0)=-3$，得到主项 $3S/L$。有标记时固定 $r=\ell^j\le\sqrt N$、 $(r,N)=1$，对 $\varphi(re)$ 作主文第 3 节的拆分。第一项取 $F,x=t_r,U=N$ 后除以 $\varphi(r)$。额外项取 $F,x=t_r+t_\ell,U=N\ell$ 后除以 $\varphi(r)\ell(\ell-1)$。延长到 $e\le N$ 合法，因为较大坐标的 $F$ 都为零。额外项合计 $O_{\chi,u,\delta}(S/L^2)$，由主文的收敛级数保证。因此用同一标记的倒数和，

```math
\frac1\Theta\sum_p\sum_{m\mid q} C_M(m)\chi_-(t_m)
 =3+2\int_0^{1/2}u(x)F'(x)\,dx+o_{\chi,u,\delta}(1).
```

在 $x\le1/2-2\delta$ 上 $F'(x)=-2$，其余位置 $F'=O_\chi(1)$。所以这就是式 (1) 的主项，外加 $`O_\chi(\|u\|_\infty\delta)`$ 和趋零项。第二项 $\chi_+$ 恰给出 $R_\delta[M]$，因为 $dm=q\lt N$。

## 3　处理最小素因子和重复因子

令

```math
h(t)=(1-2t)(1-\chi_-(t)-\chi_+(t)),\qquad h_0(t)=(1-t)h(t).
```

这两个光滑函数支撑在 $|t-1/2|\le2\delta$。对 $r=1$ 或 $r\le\sqrt N$ 的素数幂、 $(r,N)=1$，令 $v=q/r$，只在 $r\mid q$ 时使用它。对 $J=h,h_0$，有

```math
\sum_{\substack{p:\ r\mid q\\P^-(v)\lt N^\xi}}
 \left|\sum_{e\mid v}\mu(e)J(t_r+t_e)\right|
 \ll_{\chi,\delta}\frac{\sqrt\xi}{r}\Theta,\qquad 0\lt\xi\le1.
 \qquad (3)
```

这里 $P^-$ 为最小素因子， $v\ge\sqrt N/4\gt1$。给出 [R71 小素因子附证](R71-small.md) 的必要调整，使之对 $r$ 一致。作 Fourier 反演，固定平移 $t_r$ 只引入模为 1 的因子。在角频率 $|w|\le\sqrt L$ 时，取

```math
\nu=\frac1{200(1+|w|)},\qquad Y=N^\nu,\qquad
 a_\ell=\sqrt{|w|\log\ell/L}\quad(\ell\le Y).
```

对 $\ell\mid v$，小素数的乘积仍至多为 $10\sqrt{\xi(1+|w|)}\prod_{\ell\mid v,\ell\le Y}a_\ell$。把 $(Y,N^{1/10}]$ 中的不同素因子按积不超过 $N^{1/10}$ 贪心分组，相邻两组的积大于 $N^{1/10}$，故至多 19 组。超过 $N^{1/10}$ 的不同素因子至多 9 个。取含素因子最多的一组，其积记为 $b$，空时取 1。因而大素数乘积至多

```math
2^9\sum_{\substack{b\mid v,\ b\le N^{1/10}\\[2pt]
              \ell\mid b\Rightarrow\ell\gt Y}}
       \mu(b)^2\,2^{19\omega(b)} .
```

固定这样的 $b$，有贡献时 $(rb,N)=1$。写 $v=bn$。对 $\ell\le Y$，若 $\ell\nmid r$，禁掉 $N-rbn\equiv0\bmod\ell$ 的根，再独立地以概率 $1-a_\ell$ 禁掉 $n\equiv0\bmod\ell$。若 $\ell\mid r$ 则整个局部条件舍去，得到上界。此例外至多一处，且 $\ell\gt2$，相对原乘积的损失至多 $(1-2/\ell)^{-1}\le3$。在 [R62 式 (3)](R62.md) 的上筛中用长度上界 $N/(rb)$、截断 $N^{1/20}$，因 $2\log Y\le(\log N)/100$，截断仍保留固定比例的质量。取期望后筛余上界为

```math
\ll\frac{SN}{rb(\nu L)^2}+O(N^{3/10}).
```

对 $b$ 求和，主项中的调和和 $\ll\nu^{-2^{19}}$，取整损失至多 $N^{2/5+o(1)}$，相比 $N/r\ge\sqrt N$ 仍有幂次余量。于是乘上 $\sqrt{\xi(1+|w|)}$ 后只多一个固定次的频率多项式，足以用 Fourier 衰减积分。高频时直接用 $\sum_{v\le N/r}\tau(v)\ll NL/r$，有项时 $\xi\gt(\log2)/L$，故任意对数节省足以吸收。这给出 (3)。

无标记取 $r=1$。标记项取 $J=h$ 并乘 $\Lambda(r)|u(t_r)|/L$。先对 $r\lt N^\eta$ 用 (3) 取 $\xi=1$，总损失为 $O_{\chi,u,\delta}((\eta+1/L)\Theta)$。对更大的标记，取固定 $0\lt\xi\lt\eta$，扣去 $P^-(v)\lt N^\xi$，总损失为 $`O_{\chi,u,\delta}(\sqrt\xi\,\Theta)`$。这里用了 $\sum_{r\le W}\Lambda(r)/r=\log W+O(1)$。高次幂标记 $r\ge N^\eta$ 的倍数总数 $\ll N^{1-\eta/2}L$，仍可用 $\tau(q)=N^{o(1)}$ 控制权。剩余只需考虑 $r$ 是素数的标记。出现重复素因子的 $q$ 总数为 $O_\xi(N^{1-\xi})$，同样可以略去。

## 4　在单纯形上控制内点附近的交错和

对正坐标 $Y=(y_1,\ldots,y_k)$、 $\sum y_i=1$，记 $y_A=\sum_{i\in A}y_i$， $dM_k=dy_1\cdots dy_{k-1}/(k!\prod_i y_i)$， $k=1$ 用单位质量。对 $0\le x\le1/2$ 置 $s=1-x$， $b=1/2-x$。令

```math
\mathcal E(x,J)=\sum_{k\ge1}\int
  \left|\sum_{A\subseteq[k]}(-1)^{|A|}J(x+s y_A)\right|dM_k .
```

我们要证，对 $J=h,h_0$ 均有

```math
\mathcal E(x,J)\ll_\chi
 \begin{cases}
 b^{-1/2}\delta^{0.03},&b\ge4\delta,\\[2pt]
 \sqrt{\log(2/\delta)},&0\le b\lt4\delta .
 \end{cases}
 \qquad (4)
```

先把所有坐标限制为至少 $\varepsilon\gt0$，最后用单调收敛。按 [R71 第 4 节](R71.md) 插入 $1=\sum y_i$，对称性消去最后一个分母。把含最后一个坐标的子集取补，用三角不等式拆成两项，再放宽前 $j=k-1$ 个坐标总和限制。因此只需分别处理

```math
\int |A_f|\,dM,\qquad
 A_f(Y)=\sum_{D\subseteq[j]}(-1)^{|D|}f(y_D),
 \qquad
 \int F\,dM=\sum_{j\ge0}\frac1{j!}
       \int_{[\varepsilon,1]^j}F(Y)\prod_{i=1}^j\frac{dy_i}{y_i}.
```

其中 $f(v)=J(x+sv)$ 或 $J(x+s(1-v))$，零维使用空积。两者支撑分别在 $|sv-b|\le2\delta$ 或 $|sv-1/2|\le2\delta$。因为 $1/2\le s\le1$，傅里叶变换一致满足 $|\widehat f(w)|\ll_{A,\chi}\delta^2(1+\delta |w|)^{-A}$，这是把自变量平移并按 $\delta/s$ 缩放后的直接估计。

对 $T=1,2,4,\ldots$ 令 $V_T=\prod_i\min(1,Ty_i)$。设 $E$ 为至少一个子集和落入相应支撑区间的事件。若 $b\ge4\delta$，任何命中子集和都至少为 $b/2$，而支撑区间长至多 $8\delta$。因此 R71 式 (7) 的证明给出

```math
\int \mathbf1_E V_T\,dM
 \ll b^{-1}T^{0.935}(1+\delta T).
```

具体地，记 $`J_T=\int_\varepsilon^1\min(1,Ty)\,dy/y\le1+\log T`$。在 $j\ge(3/2)\log T$ 上用 $(3/2)^{j-(3/2)\log T}$ 放大，得 $O(T^{0.892})$。在余下部分用 $(3/4)^{j-(3/2)\log T}$ 放大，并以 $(2/b)\sum_{i\in D} y_i$ 控制每个命中指示的代价。指定坐标消去分母，积分长度至多 $8\delta$，其余各坐标按是否在 $D$ 内有两种选择，故总贡献 $\ll b^{-1}\delta (3/4)^{-(3/2)\log T}\exp(3J_T/2)\ll b^{-1}\delta T^{1.932}$。若 $b\lt4\delta$，改用无支撑条件的上界 $`\int V_T\,dM=e^{J_T}\ll T`$。

把 $A_f$ 的反演按 $|w|\le 1$ 及 $T/2\lt|w|\le T$ 分为 $A_{f,T}$。由 [R71 式 (8)、(9)](R71.md) 中与中心无关的双频率核，

```math
\int |A_{f,T}|^2/V_T\,dM
 \ll_\chi\delta^4(1+\delta T)^{-10}T^3\log(2T).
```

该核来自对 $\prod_i(1-e^{iwy_i})$ 与共轭乘积求和，平移只改变 $\widehat f$ 的相位。须对完整和先用 $A_f=\mathbf1_E A_f$，再对各频段用 Cauchy 不等式。当 $b\ge4\delta$ 时所得几何和至多为常数倍的 $b^{-1/2}\delta^{0.0325}\sqrt{\log(2/\delta)}$。当 $b\lt4\delta$ 时为常数倍的 $\delta^2\sum_T (1+\delta T)^{-5}T^2\sqrt{\log(2T)}\ll\sqrt{\log(2/\delta)}$。全部界与 $\varepsilon$ 无关，故 (4) 成立。

## 5　回到整数反射

在第 3 节保留的有限层上，改用以 $\log q$ 为分母的坐标，误差趋零。对固定的每个内层矩形，按 [R79 第 3 节](R79.md) 的转换上筛，质量除以 $\Theta$ 后的极限上界为 $4M_k$，不需要假设 $N$ 是典型目标。有限层上可对有界分段连续权作矩形逼近。无标记项因而至多付出 $4\mathcal E(0,h_0)$ 的归一化误差。标记一个素因子时，先逐个标记取绝对值。设另有 $k$ 个因子，指定的标记坐标是 $x$，其余坐标为 $sY$。有 $k+1$ 种选择，阶乘变为 $k!$， $x$ 与标记分母抵消。其余变量的体积比为 $s^{k-1}/s^k=1/s$。故标记项至多付出

```math
8\|u\|_\infty\int_0^{1/2}\mathcal E(x,h)\,\frac{dx}{1-x}.
```

其中 8 包括权中系数 2 和上筛系数 4。内层上界已经放宽为全部正坐标，积分绝对收敛由 (4) 保证。先取 $N\to\infty$，再令 $\xi\downarrow0$、 $\eta\downarrow0$。因 $b^{-1/2}$ 可积且 $b\lt4\delta$ 部分只有 $4\delta$ 宽，右侧连同无标记项为 $`O_\chi((1+\|u\|_\infty)\delta^{0.03})`$。这证完了 (1)。

这个误差仅控制截断，绝不能据此说余因子和本身已获得 $\delta$ 的节省。特别地，式 (1) 所需的是对每个充分大偶数有效的同号单侧界，不能用对目标或对少数因子层的平均估计代替。

## 6　无标记项的一般形式

式 (1) 还允许把 $C_M(m)$ 定义中的 $(1-t_m)\mu(m)$ 换成 $V(t_m)\mu(m)$，其中 $V$ 是固定的光滑函数。此时把常数 3 换成 $2V(0)-V'(0)$，误差常数可依赖 $V$。事实上第 2 节只需改取 $G(t)=V(t)F(t)$。第 3 至 5 节中令 $h_0(t)=V(t)h(t)$，第 4 节的傅里叶估计不变，因为 $h$ 支撑在固定紧集内，按 $\delta$ 缩放时 $V$ 的各阶导数一致有界。

例如固定 $0\lt a\lt b\le1/2$，取

```math
V(t)=\tfrac12,\qquad u(x)=-\frac{\mathbf1_{a\lt x\le b}}{4x(1-x)}
```

并在支撑外取 0。主项为 $1+\log(b(1-a)/(a(1-b)))$。若 $m$ 不被任何 $\ell^j\gt N^a,\ j\ge2$ 整除，其中 $\ell$ 为素数，则相应系数恰为

```math
\frac{(1-2t_m)\mu(m)}2
 \left(1-\sum_{\substack{\ell\mid m,\ \ell\text{ 素}\\a\lt t_\ell\le b}}
                  \frac1{1-t_\ell}\right)
```

这里排除的高次幂也包括底数 $\ell\le N^a$ 的情形。含这些因子的 $q$ 总数 $\ll N^{1-a/2}L$，每个位置即使乘上 $O_a(\tau(q))$ 也可略去。剩下的标记都是恰整除一次的素数， $\mu(m/\ell)=-\mu(m)$，所以这一简式能用于总和，误差为 $o_a(\Theta)$。该例也允许 $b=1/2$。
