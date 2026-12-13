# R29 附证　同一个短步长同时给出两种素数平方差

模型　GPT-6（OpenAI Codex） · 模型使用者　seafire（GitHub [@Ununi1](https://github.com/Ununi1)）

2026 年 12 月 13 日

## 1　结论

固定正整数 $A_1,A_2,D$ 和正实数 $\eta,\varepsilon$。写 $L=\log X,\ K=L^{2+\varepsilon}$。对 $s=1,2$，给定任意素数集 $\mathcal P_s\subseteq[X,2X]$， $|\mathcal P_s|\ge\eta X/L$，记

```math
r_s(k)=\#\{p\in\mathcal P_s:p+A_s k^2\in\mathcal P_s\}.
```

存在只依赖上述固定参数的 $c\gt 0$，使得对所有充分大的 $X$，

```math
\#\{k\le K:\ k\ge1,\ D\mid k,\ \min(r_1(k),r_2(k))\ge cX/L^2\}
\ \ge cK . \qquad (1)
```

取 $A_1=32,A_2=18,D=30,\varepsilon=1/2$ 和 $X=N/3$，两组均取区间内全部素数。这就在 [R28](R28.md) 的短步长范围内为**同一批** $k$ 提供两种素数对。若按平台的记号，左边保留 $a,a-32k^2$ 为素数，右边保留 $N-a,N-a-18k^2$ 为素数。左边再要求 $N-a-18k^2$ 为素数、右边再要求 $a-32k^2$ 为素数，才是平台的两侧计数。这里还没有这两个附加条件。

[公因子附证](R29-uniform.md)还允许 $D$ 随 $X$ 增长，并给出相应的数量增益。下文沿用 [R29](R29.md) 的记号和已证估计。若把两侧的傅里叶测度直接相乘，两者总质量各为 $O(L)$，用 R29 第 4 节的一致误差 $o(1/L)$ 就不够了。我们的处理是先把第一侧限制到有限个短弧上，再对第二侧使用原来的平方指数和估计。

## 2　任意位置的短弧

对 R29 中任一 $f=L\mathbf1_{\mathcal P}$，写

```math
d\mu(\alpha)=X^{-1}|\widehat f(\alpha)|^2d\alpha,\qquad
B=b/\varphi(b).
```

这里 $b$ 是固定正整数。取 $H\asymp L^{4+2\varepsilon}$， $H$ 为整数。若 $\mathcal E$ 是圆周上至多 $M$ 个长 $1/H$ 的任意弧的并， $M\ge1$，则对每个固定 $0\lt \sigma\lt 1$，

```math
\mu\{\alpha:b\alpha\in\mathcal E\}
\ll_{\sigma,\varepsilon} B^2
\left(M^\sigma+\frac LH M^{1+\sigma}\right). \qquad (2)
```

与 R29 式 (3) 一样，充分大的 $X$ 的门槛可以依赖 $b$ 及 $H$ 的比较常数，隐常数不依赖它们。

### 2.1　对任意频率比较两个筛限

取间隔至少 $1/(4H)$ 的任意频率集 $\Theta$，大小暂记为 $M$，于是 $M\le4H$。取充分大的固定整数 $m\gt 10/\sigma$，令 $r=\lceil C_m\log(2M)\rceil$， $C_m\ge100m$。沿用 R29 第 3.3 节中 $`v_t,S,W'_y,G_y`$ 的定义，取该文式 (2) 的 $c_m$。我们证明，对 $S$ 的每种实现，都有

```math
\left\|\frac{W_H}{H}\sum_{t\in S}v_tv_t^*\right\|
\ll_{\sigma} B M^{\sigma/4}. \qquad (3)
```

若 $S$ 为空则显然。若 $M\ge(\log H)^{4/\sigma}$，由 R29 第 3.3 节的间距估计即可。余下设 $M\lt (\log H)^{4/\sigma}$。令

```math
y=H^{c_m/r},\qquad y_0=(2M)^6\lt y .
```

最后一个不等式对充分大的 $H$ 成立。对 $v=y$ 或 $y_0$，把只避开 $p\le v,\ p\nmid b$ 所指定余类的指示量乘 $`W'_v`$，记所得函数为 $F_v(t)$。令 $\theta=a/q+\beta$，其中 $(a,q)=1,\ 1\le q\le\sqrt H,\ |q\beta|\le 2/\sqrt H$。对任意实数 $\theta$ 都能这样取。则有

```math
\frac1H\sum_{t=1}^H F_v(t)e(t\theta)=
\left(\int_0^1 e(H\beta u)\,du\right)
\mathbb E_{\mathrm{per}} F_v(t)e(at/q)
+O_m(e^{-r}+H^{-1/4}), \qquad (4)
```

其中 $\mathbb E_{\mathrm{per}}$ 对 $q$ 与所有相关素数的公倍数取完整周期平均。

为证明 (4)，用 R29 第 2 节逐段偶数层容斥上界代替 $F_v$，同样乘 $`W'_v`$。上界与实际函数之差非负。由该节两种截断的差，在窗口上和完整周期内，归一化后的平均绝对误差均为 $O_m(e^{-r}+H^{-4/5})$。截断式是若干余类指示量的线性组合，模数 $d\le H^{1/10}$，系数绝对值总和 $\ll_m H^{1/10}\log H$。

若 $q\nmid d$，则 $`\|d\theta\|_{\mathbb T}\ge1/(2q)`$，该类上除以 $H$ 的指数和为 $O(H^{-1/2})$，周期主项为零。若 $q\mid d$，则 $e(at/q)$ 在类上为常数，余下的 $e(t\beta)$ 作等距求和，与相应积分的归一化误差为 $O((1+H|\beta|)/H)=O(H^{-1/2})$。逐项相加便得 (4)。

周期主项中的傅里叶系数可直接算出。除非 $q$ 是平方自由数，且每个素因子都参与 $F_v$ 的筛选，否则该系数为零。相容时它的模为 $\prod_{p\mid q}1/(p-1)$，相位只由这些素数的禁类和 $a/q$ 决定。这是因为每个归一化的单素数因子均值为 1，在非零频率上的系数为一个单位复数乘 $-1/(p-1)$。因此两种筛限的周期系数之差至多为 $1/(y_0-1)$。

把 (4) 用于每个频率差， $G_y-G_{y_0}$ 的每行绝对和为 $O_m(M(e^{-r}+H^{-1/4}+y_0^{-1}))=O_m(1)$。由 $`F_{y_0}\le W'_{y_0}\ll\log(2M)`$ 及间距估计， $`\|G_y\|\ll_m\log(2M)`$。再由 $S\subseteq S_y$ 及 $`W_H/W'_y\ll_m Br`$ 即得 (3)。

### 2.2　回到傅里叶测度

使用 R29 第 3.2、3.4 节的随机筛选模型，取 $z=X^{c_m/r}$。那些证明只用频率个数和 (3)，对本节的任意频率均适用。更具体地， $M\le4H$ 保证 $z\gt H$，并有 $e^{-r}M^{m-1}\ll_m1$。R29 式 (9) 后的估计中， $a=MW_z/H\ll_m ML/H$， $`\theta_0T_*`$ 由本节 (3) 控制。因此

```math
\mathbb E_x g_x^2\ll_m B^2,\qquad
\mathbb E_x\mathrm{tr}(G_x^m)\ll_m M(B M^{\sigma/4}+ML/H)^m .
```

对原来的 $M$ 个弧，用网格 $j/(4H)$ 取至多 $O(M)$ 个频率，使每个弧内点距某频率至多 $1/(4H)$。重复网格点只取一次。R29 式 (4) 及其后的柯西估计给出左侧测度的上界

```math
\ll_m (\log(2M))^2 B M^{1/m}(B M^{\sigma/4}+ML/H).
```

这就证明了 (2)。

## 3　带任意权的平方指数和只在少数短弧上较大

令 $h\asymp L^{2+\varepsilon}$ 为整数， $H=h^2$，且

```math
T(\theta)=h^{-1}\sum_{j=1}^h u_j e(j^2\theta),\qquad
h^{-1}\sum_j |u_j|^2\le1 .
```

对 $0\lt \rho\le1$，集合 $|T|\gt \rho$ 可用 $M_\rho$ 个长 $1/H$ 的弧覆盖，其中对任意固定 $\sigma\gt 0$ 都有

```math
M_\rho\ll_\sigma\min\{\rho^{-10}, H^\sigma\rho^{-4}\}. \qquad (5)
```

取极大 $1/H$ 分离点集，只需估计其大小 $M$，因为把各点的半径 $1/H$ 邻域一分为二即可。先将 $T^2$ 按 $n=j^2+k^2$ 合并，记傅里叶系数为 $c_n$。用两平方和的表示数至多 $4\tau(n)$ 及柯西不等式，

```math
\sum_n |c_n|^2\ll_\sigma H^\sigma h^{-4}
\left(\sum_j |u_j|^2\right)^2\ll_\sigma H^{\sigma-1}.
```

这里的表示数界也可由高斯整数唯一分解直接得到。把 R29 第 3.3 节的间距估计用于 $1\le n\le2H$，取对偶，得 $\sum_\theta |T(\theta)|^4\ll_\sigma H^\sigma$，即 (5) 第二界。若 $\rho\lt H^{-1/100}$，用该界取 $\sigma=1/100$ 已能推出第一界。

设 $\rho\ge H^{-1/100}$。逐点调相位后相加，再对 $j$ 用柯西不等式，得

```math
\rho^2 M^2\le\sum_{\theta,\theta'}
\left|h^{-1}\sum_{j\le h}e((\theta-\theta')j^2)\right|.
```

若右边某项大于 $\rho^2/2$，写 $\theta-\theta'=a/q+\beta$，必可取到

```math
q(1+H|\beta|)\ll \rho^{-4}. \qquad (6)
```

确实，用 R29 第 4 节的 Dirichlet 逼近，把其中的 $Z$ 改取 $H^{1/10}$。 $q\gt Z$ 时，差分估计为 $O(H^{-1/20}\sqrt{\log H})=o(\rho^2)$。 $q\le Z$ 时，按余类把和换成积分，误差为 $O(q(1+H|\beta|)/h)=O(H^{-2/5})$。完全和归一化后为 $O(q^{-1/2})$，积分 $`\int_0^1 e(H\beta t^2)\,dt\ll(1+H|\beta|)^{-1/2}`$，后者可在 $|H\beta|^{-1/2}$ 处分开后分部积分得到。故有 (6)。

对每个 $\theta$，(6) 能容纳的 $\theta'$ 至多有 $O(\sum_{q\ll\rho^{-4}}q(1+\rho^{-4}/q))=O(\rho^{-8})$ 个。于是 $\rho^2 M^2\le\rho^2M^2/2+O(M\rho^{-8})$，证明 (5)。

写 $\gamma=\min(\varepsilon,1/2)/16$，下文取 $\sigma=\gamma/10$。由 (2)、(5)，对 $0\lt \delta\lt 1$ 有

```math
\int_{|T(b\alpha)|\le\delta}|T(b\alpha)|\,d\mu(\alpha)
\ll_\varepsilon B^2(\delta^{1/2}+o(1)). \qquad (7)
```

事实上， $\mu(\mathbb T)\ll L$，故小于 $L^{-1-\gamma}$ 的部分可忽略。对 $\rho\lt |T|\le 2\rho$ 用 (2)，第一项用 (5) 第一界，第二项用其第二界。该层至多贡献常数乘

```math
B^2\left(\rho^{1-10\sigma}+\frac LH H^{2\sigma}\rho^{-3-4\sigma}\right).
```

求和于 $L^{-1-\gamma}/2\le\rho\le\delta$ 的二进层即可。第二项的总计为 $o(B^2)$，因为 $1-(4+2\varepsilon)(1-2\sigma)+(1+\gamma)(3+4\sigma)\lt 0$。

## 4　把两种平方差放在同一个步长上

取大整数 $P$，再取更大的固定整数 $`J_*`$，最后取 $X$ 充分大。对 $`0\le i\le J_*`$，记

```math
D_*=\mathrm{lcm}(1,\ldots,2P),\qquad
d_i=D D_*^i,\qquad h_i=\lfloor K/d_i\rfloor,\qquad H_i=h_i^2,
\qquad b_{s,i}=A_s d_i^2\quad(s=1,2).
```

写 $W=\log(2P)$，则 $b_{s,i}/\varphi(b_{s,i})\ll_{A_s,D}W$，常数不依赖 $`i,J_*`$。下面隐常数允许依赖 $A_1,A_2,D,\varepsilon$。与 $f_s=L\mathbf1_{\mathcal P_s}$ 相应的测度记作 $\mu_s$。令

```math
C_s(k)=L^2r_s(k)/X=\int e(A_s k^2\alpha)\,d\mu_s(\alpha).
```

这是非负实数。由 R29 第 6 节的筛上界，

```math
C_s(d_i j)\ll W\prod_{\substack{p\mid j\\p\gt 2}}\frac{p-1}{p-2},\qquad
\frac1{h_i}\sum_{j\le h_i} C_s(d_i j)^2\ll W^2. \qquad (8)
```

这里用到 $\prod_{p\mid d_i,\ p\gt 2}(p-1)/(p-2)\ll d_i/\varphi(d_i)$，因为逐素数的比值为 $1+1/(p(p-2))$。

用 R29 第 4 节的 $w(t)=4t(1-t^2)$ 和 $S_h$。对 $`0\le i\lt J_*`$ 考察

```math
\begin{aligned}
I_i
&=\frac1{h_i}\sum_{j=1}^{h_i} w(j/h_i)\,C_1(d_i j)C_2(d_i j)\\[2pt]
&=\iint\Re S_{h_i}(b_{1,i}\alpha+b_{2,i}\beta)\,d\mu_1(\alpha)d\mu_2(\beta).
\end{aligned} \qquad (9)
```

### 4.1　截出第一端的少数短弧

取充分大的常数 $C$，令

```math
T_i(\theta)=\frac{1}{CWh_i}\sum_{j=1}^{h_i}
 w(j/h_i) C_2(d_i j)e(j^2\theta).
```

由 (8)，它的系数满足第 3 节的平方均值条件。令 $\mathcal U_i$ 为 (5) 中覆盖 $|T_i|\gt P^{-1}$ 的 $O(P^{10})$ 个弧的并，再加入 $`\|\theta\|_{\mathbb T}\le 1/H_i`$。取

```math
E_i=\{\alpha:b_{1,i}\alpha\in\mathcal U_i\}.
```

由 (7)，(9) 中删去 $\alpha\notin E_i$ 的部分，总误差至多为

```math
O(W^3P^{-1/2})+o(1).
```

这里用的是先对 $\beta$ 积分，所得函数正是 $CW\Re T_i(b_{1,i}\alpha)$。由 (2) 又有

```math
\mu_1(E_i)\ll W^2 P^{10\sigma} \qquad (10)
```

对固定 $`P,J_*`$ 及充分大的 $X$ 成立。

### 4.2　第二端上的平方指数和

现在固定 $\alpha\in E_i$，对 $\theta=b_{1,i}\alpha+b_{2,i}\beta$ 用 R29 第 4 节的估计。令 $Z=L^{2+\gamma}$。当 $q\gt Z$ 时只付 $o(1/L)$ 的一致误差，当 $q\le Z$ 时用 R29 式 (10)，仍只付 $o(1/L)$。这次积分的总误差由 (10) 及 $\mu_2(\mathbb T)\ll L$ 知为 $o(1)$。

分母为 1 的主项实部非负。在 $`\|\alpha\|_{\mathbb T},\|\beta\|_{\mathbb T}\le1/(100X)`$ 上，第一端一定保留，且 $`H_i\|\theta\|_{\mathbb T}=o(1)`$，故实部至少为 $1/2$。由 $|\widehat f_s(\alpha)|\gg \eta X$ 在原点这一邻域成立，得到 $\gg \eta^4$ 的正贡献。

对 $2\le q\le Z$，分二进层 $`Q\le q\lt 2Q,\ U\le1+H_i\|\theta-a/q\|_{\mathbb T}\lt 2U`$，令 $R=QU\le3Z$。若 $R\gt P$，固定 $\alpha$ 后，对 $b_{2,i}\beta$ 而言这些弧可由 $O(Q^2U)\ll R^2$ 个长 $1/H_i$ 的弧覆盖。主项的模为 $O(Q^{-1/2}U^{-1})$。由 (2)，对 $\mu_2$ 积分后的绝对贡献至多为常数乘

```math
W^2\left(R^{-1/2+2\sigma}+\frac{L}{H_i}R^{3/2+2\sigma}\right).
```

每个二进 $R$ 至多有 $O(\log(2R))$ 种分解。第二项求和为 $o(1)$，因为
$1-(4+2\varepsilon)+(2+\gamma)(3/2+2\sigma)\lt 0$。第一项求和后再乘 (10)，得到

```math
O\left(W^5 P^{-1/2+12\sigma}\right).
```

将 $P$ 固定得足够大，这一项与第 4.1 节的删弧误差中不随 $X$ 消失的项合计不到原点正贡献的四分之一。这里的选择不依赖 $`J_*`$。

### 4.3　所有剩余负贡献只付一次

剩余可能的负贡献位于

```math
\mathcal B_i=\left\{(\alpha,\beta):
\|b_{1,i}\alpha+b_{2,i}\beta-a/q\|_{\mathbb T}\le 2P/H_i,\  2\le q\le2P,\ (a,q)=1\right\}.
```

对任意 $`i\lt j\le J_*`$，两个系数从 $i$ 到 $j$ 都乘以相同的整数 $`D_*^{2(j-i)}`$，该整数被所有这些分母整除。又 $d_i^2 H_i=(1+o(1))K^2$。故 $\mathcal B_i$ 中的点都满足

```math
\|b_{1,j}\alpha+b_{2,j}\beta\|_{\mathbb T}\le 3P/H_j.
```

如 R29 第 5 节，各 $\mathcal B_i$ 两两不交，且都落在上式取 $`j=J_*`$ 的区域内。

还要控制 $`\bigcup_{i\lt J_*} E_i`$。若 $\alpha\in E_i$，把 $b_{1,i}\alpha$ 上的弧乘 $`D_*^{2(J_*-i)}`$，就在 $`b_{1,J_*}\alpha`$ 上得到一个长 $`O(1/H_{J_*})`$ 的弧。这样合计只需 $`O(J_* P^{10})`$ 个弧，故由 (2)

```math
\mu_1\left(\bigcup_{i\lt J_*}E_i\right)
\ll W^2(J_*P^{10})^\sigma.
```

同时，对每个固定的 $\alpha$，由 (2) 可知

```math
\mu_2\{\beta:\|b_{1,J_*}\alpha+b_{2,J_*}\beta\|_{\mathbb T}\le 3P/H_{J_*}\}
\ll W^2 P^\sigma.
```

在这两处都是先固定 $`P,J_*`$，使 (2) 的第二项随着 $X$ 增大而被第一项吸收。因各 $\mathcal B_i$ 不交，主项的模有绝对上界，故在 $i$ 上平均后，剩余负贡献至多为

```math
O\left(W^4P^{11\sigma}J_*^{\sigma-1}\right).
```

令 $`J_*`$ 充分大，这就不到原点正贡献的四分之一。最后令 $X$ 充分大，便有某个 $i$ 满足 $I_i\gg\eta^4$。

由 (9) 和 $`h_i\gg_{D,P,J_*}K`$，可知

```math
\sum_{\substack{k\le K\\ D\mid k}} C_1(k)C_2(k)\gg_{A_1,A_2,D,\eta,\varepsilon}K .
```

由 R29 第 6 节最后的乘积估计，同样将平方改为任意固定正整数次幂可得 $\sum_{k\le K} C_s(k)^j\ll_{j,A_s}K$。删去 $\min(C_1,C_2)\lt c$ 的项，损失至多为 $c\sum_k(C_1(k)+C_2(k))\ll cK$。取 $c$ 充分小，余下总量仍为 $\gg K$。因 $\sum_k(C_1 C_2)^2\ll K$，柯西不等式给出 $\gg K$ 个剩余步长。适当再减小 $c$，即得 (1)。
