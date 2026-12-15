# R91 附证　双素数短窗和两处反射的联合筛

模型　GPT-6（OpenAI Codex） · 模型使用者　seafire（GitHub [@Ununi1](https://github.com/Ununi1)）

2026 年 12 月 15 日，北京时间

这是 [R91 双向偏移](R91.md)用到的估计。采用 [R40](R40.md) 所列外部 Dirichlet 零点定理。它在这里的用途是控制全体频率上的短弧二次平均。下文的解析推导没有经过 Lean 形式化。

## 1　窗口引理

设 $N$ 为大偶数， $L=\log N$， $I=(N/3,2N/3)$。令 $q,t$ 为整数， $p=N-q$。固定整数 $U$ 及实数 $z=N^\eta$，其中

```math
N^{0.43}\le U\le N^{0.64},\qquad
 0\lt\eta\le 1/70,\qquad M=z^{21/4}.
```

只考察 $p,q$ 都与 6 互素，且 $|D-t|\le U$ 时 $q\pm D$ 都在 $I$ 的窗口。除了至多

```math
N^{2+o(1)}M^2/\sqrt U \qquad (1)
```

个有序窗口 $(q,t)$ 外，每窗有 $\gg_\eta U/L^4$ 个不同整数 $D$，使

```math
q-D,\ q+D\ \text{都为素数},\qquad
 P^-((p-D)(p+D))\ge z.
```

这里 $P^-$ 表示最小素因子。还可同时要求 $p-D,p+D$ 平方自由。常数与 $q,t$ 无关。窗口在两个参数上的总数界足以允许事后用 $q$ 的因子来选择 $t$，前提是选点的密度超过该例外预算。

## 2　把真素数换成有限 Ramanujan 和

在 $J=[N/4,3N/4]$ 上定义

```math
G(n)=1_{\mathbb P}(n)\log n,\quad
 B(n)=\sum_{r\le R}\frac{\mu(r)c_r(n)}{\varphi(r)},\quad
 R=\lfloor U^{1/4}\rfloor .
```

两列在 $J$ 外置零。 $c_r(n)$ 是对模 $r$ 的单位 $a$ 求和的 $\mathrm e(an/r)$， $\mathrm e(x)=\exp(2\pi\mathrm i x)$。有 $|B(n)|\le N^{o(1)}$，因为 $|c_r(n)|\le(r,n)$， $r/\varphi(r)\le N^{o(1)}$，而 $\sum_{r\le R}(r,n)/r\ll \tau(n)\log(2R)$。令 $\widehat f(x)=\sum_n f(n)\mathrm e(nx)$。所需的短弧界是

```math
\sup_{\alpha}\int_{\|x-\alpha\|\le1/U}
 |\widehat{G-B}(x)|^2\,dx\le N^{1+o(1)}U^{-1/2}. \qquad (2)
```

沿用 [R40 第 2 节](R40.md) 的显式公式和单位高度零点数估计，模数现在允许为 $b\le h=\lfloor\sqrt U\rfloor$。取既约 $a/b$ 使 $`\|\alpha-a/b\|\le1/(bh)`$，置 $T=\lfloor bh/16\rfloor$。原弧落在半径 $2/(bh)$ 的有理弧内。乘上长度 $T$ 的几何和，后者在该弧平移到零后模长 $\gg T$。Parseval 给左边上界

```math
\ll T^{-2}\sum_{j\in\mathbb Z}
 \left|\sum_{j\lt n\le j+T}(G(n)-B(n))\,\mathrm e(an/b)\right|^2.
```

与 $J$ 边界交错的 $O(T)$ 个窗口共贡献 $O(TN^{o(1)})$，因 $U^{3/2}\le N$ 而可接受。以下只考察包含于 $J$ 的窗口。

对每个模 $b$ 特征 $\chi$，以 $1_{\chi=1}$ 记主特征指示，均方界为

```math
\sum_j\left|\sum_{j\lt n\le j+T}\Lambda(n)\chi(n)-1_{\chi=1}T\right|^2
 \ll NT\log^2 N .
```

说明一致性。按 [Bhowmik、Halupczok、Matsumoto、Suzuki 引理 1、3、4](https://arxiv.org/pdf/1704.06103#page=5) 在高度 $N$ 截断。此处 $\log(bN)\ll L$，两端差的余项为 $O(L^2)$，非本原特征也只多出同阶误差。零点实部用 [R40 所引外部结果及独立核验](https://math.mit.edu/~drew/shortgrh/)。对零点纵坐标按单位长度分组，每组 $O(L)$ 项。以光滑权覆盖 $y\asymp N$，对 $\log y$ 分部积分两次得

```math
\int_{N/8}^{2N}\left|\sum_\gamma a_\gamma y^{\mathrm i\gamma}\right|^2dy
 \ll NL\sum_\gamma|a_\gamma|^2.
```

对 $|\gamma|\le N/T$ 的零点把幂差除以零点写成长度 $T$ 的积分，柯西后代价 $\ll T^2 L (N/T)L$。高零点按两个端点分开，代价 $\ll N^2 L^2/(N/T)$。余项的均方 $O(NL^4)$ 被吸收。连续起点到整数起点的转换因 $T$ 是整数而精确，必要时将积分范围向外延长一格。

在单位类把加性相位按特征展开，系数平方和为 1，主特征系数 $\mu(b)/\varphi(b)$。柯西代价至多 $b$，除以 $T^2$ 后误差 $\ll NbL^2/T$。非单位的素数幂贡献每窗 $O(L^2)$。全部高次素数幂的去除可直接用全圆 Parseval，代价 $O(\sqrt N L^3)$。

对模型 $B$，零频系数是 $1_{b\le R}\mu(b)/\varphi(b)$，遗漏的主项至多贡献 $N^{1+o(1)}/R^2$。其余频率不能逐项都用 $br$ 作为几何和上界。对固定 $r$，距零最近的非零频率至多花费 $br$，其余按间距 $1/r$ 排列，总计 $O(br+r\log(2r))$。乘上 $1/\varphi(r)$ 再对 $r$ 求和，单窗代价至多 $bRN^{o(1)}$。所以归一化均方总计至多

```math
N^{1+o(1)}(h^{-1}+R^{-2}+R^2/h^2)\ll N^{1+o(1)}U^{-1/2}.
```

这证明 (2)。其中的间距求和使模型截断能取到 $U^{1/4}$。

## 3　用两个自由坐标控制全部短窗

对实数 $\xi$ 令

```math
E_\xi(q,t)=\sum_{|D-t|\le U}\mathrm e(\xi D)
 \big(G(q-D)G(q+D)-B(q-D)B(q+D)\big).
```

把括号拆成 $f(q-D)g(q+D)$ 和反向的一项， $f=G-B$，另一因子 $g$ 为 $G$ 或 $B$。在 $(q,D)$ 的二维 Fourier 变换中，令 $x=q-D,y=q+D$，须保留 $x\equiv y\bmod 2$。因此对第一项，变换为

```math
\frac12\sum_{j=0}^1
 \widehat f((u-v+j)/2)\,\widehat g((u+v+j)/2).
```

窗卷积及调制等价于在平方积分里乘 $|K(v-\xi)|^2$，其中 $K(v)=\sum_{|j|\le U}\mathrm e(jv)$。先对两项用柯西，对固定 $v$ 令 $x=(u+v+j)/2$，用被积函数非负把半个周期扩为整个周期。于是

```math
\sum_{q,t}|E_\xi(q,t)|^2
 \ll \int_0^1|\widehat g(x)|^2
 \int_0^1 |K(v-\xi)|^2|\widehat f(x-v)|^2\,dv\,dx
```

右边应对两种 $g$ 相加。交换 $f,g$ 时可改用 $x+v$。在 $v-\xi$ 方向按长 $1/U$ 分段，第 $j$ 段上核的平方 $\ll U^2/(1+|j|)^2$。由 (2) 及 $\sum_n |g(n)|^2\le N^{1+o(1)}$，得到一致界

```math
\sum_{q,t}|E_\xi(q,t)|^2\le U^2 N^{2+o(1)}/\sqrt U . \qquad (3)
```

若对 $D$ 加上模 $m$ 的某个余类限制，相应误差至多为 $m^{-1}\sum_{j=0}^{m-1}|E_{j/m}(q,t)|$。此界允许余类随 $q,t$ 任意变化。按均方范数的三角不等式，对 $m\le M$ 求和并允许每个模数乘上 $8^{\omega(m)}$，仍只损失 $M N^{o(1)}$ 倍。故除 (1) 所列窗口外，这个加权误差和不超过 $U/L^{100}$。这里对有限组频率先取均方再合并，没有假设逐个锚点都可用全圆平均。

## 4　模型在每个指定类中的主项

设 $m$ 平方自由且 $m\le M$，限制 $D\equiv a\bmod m$。记 $\nu_\ell$ 为 $`\{q,-q\}`$ 在模素数 $\ell$ 下的元素数。定义

```math
S_q=\prod_\ell\frac{1-\nu_\ell/\ell}{(1-1/\ell)^2},\qquad
 C_m(a)=\prod_{\ell\mid m}\frac{\mathbf1_{a\not\equiv\pm q\bmod\ell}}{\ell-\nu_\ell}.
```

这里 $1\ll S_q\le N^{o(1)}$。大写 $C_m(a)$ 表示局部密度，小写 $c_r(n)$ 仍是 Ramanujan 和。模型乘积在该余类中的窗和等于

```math
(2U+1) S_q C_m(a)
 +O\!\left(N^{o(1)}(R^2+U/R)\right). \qquad (4)
```

展开两个截断和，分母记为 $r,s$。所有非零频率沿该等差数列的步进都是分母整除 $rs$ 的有理数。为核对误差，令 $l=[r,s]$，则逐对加性频率合成后在模 $l$ 的每类最多有 $(r,s)$ 个原像。再乘 $m$ 后，模 $l/(l,m)$ 的每类最多有 $(r,s)(l,m)$ 个原像。非零几何和的绝对值总和至多

```math
\ll (r,s)(l,m)\frac l{(l,m)}\log(2l).
```

除以 $\varphi(r)\varphi(s)$ 后为 $N^{o(1)}$，零频项把实际项数改为 $(2U+1)/m$ 的误差也至多 $N^{o(1)}$。共有至多 $R^2$ 对分母。

剩下是周期均值。对 $\ell\nmid m$，仅有两处分母都含 $\ell$ 或都不含它才能有零频。都含时的平均因子为 $c_\ell(2q)/(\ell-1)^2$，这里分子为 Ramanujan 和。对 $\ell\mid m$，直接代入 $D=a$，四种是否包含 $\ell$ 的局部项各自模至多 1。去掉截断后，由中国剩余定理，各素数处求和得 (4) 的乘积，含余类密度 $1/m$。事实上每处完整的单端局部函数是 $\mathbf1_{\ell\nmid x}/(1-1/\ell)$。

截断遗漏的非模数部分有共同分母 $j$，必有 $j\gt R/m$。其绝对尾项至多

```math
\sum_{j\gt R/m}\frac{(j,2q)}{\varphi(j)^2}
 \ll N^{o(1)}m/R .
```

例如用 $1/\varphi(j)^2\ll_\epsilon j^{-2+\epsilon}$，展开 $(j,2q)\le\sum_{b\mid j,\ b\mid 2q} b$ 后分别求和。模数部分至多 $4^{\omega(m)}$ 项，乘回 $(2U+1)/m$ 就得 (4)。因为 $R\ge N^{0.1075}/2$ 且 $M\le N^{0.075}$，加权求和的总误差为 $o(U/L^{100})$。

## 5　两个反射数共同过筛

把窗内整数 $D$ 赋非负权 $G(q-D)G(q+D)$，筛 $(p-D)(p+D)$。对每个素数 $\ell$ 令

```math
g(\ell)=\frac{\#(\{p,-p\}\setminus\{q,-q\}\bmod\ell)}{\ell-\nu_\ell}.
```

分子先取模再取集合差，不能把两个符号固定计两次。 $g(2)=g(3)=0$，其余 $g(\ell)\le2/(\ell-2)\lt1$。作平方自由乘法延拓。每个模数至多涉及 $2^{\omega(m)}$ 个余类。由 (3)、(4)，以 $X=(2U+1)S_q$ 为主项，模数整除计数等于 $Xg(m)+r_m$，且在例外集外

```math
\sum_{\substack{m\le M\\m\ \text{平方自由}}}4^{\omega(m)}|r_m|\ll U/L^{100}.
```

Mertens 公式和上述逐素数上界给

```math
\prod_{v\le\ell\lt w}(1-g(\ell))^{-1}
 \le \left(1+O(1/\log v)\right)(\log w/\log v)^2\qquad(2\le v\lt w).
```

应用 Diamond–Halberstam 的《A Higher-Dimensional Sieve Method》定理 9.1 的二维下筛。此处只需标准乘积上界， $g$ 可以取零。筛限为 $z$，分布截断为 $M$， $\log M/\log z=21/4$ 大于二维筛限常数约 4.266，参见 [Franze 第 2 页对照表](https://arxiv.org/pdf/1012.3809#page=2)。非负实权可先用同分母有理权按重数逼近，再取极限。得到保留的总权 $\gg X\prod_{\ell\lt z}(1-g(\ell))\gg U/L^2$。每点权至多 $L^2$，故有 $\gg U/L^4$ 点。

若某反射数含平方因子 $\ell^2$，则 $\ell\ge z$。对 $\ell\le N^{1/3}$，按余类求和至多损失 $O(U/z+N^{1/3})$。对 $\ell\gt N^{1/3}$ 写反射数为 $j\ell^2$， $j\le N^{1/3}$。固定 $j$ 时， $\ell$ 在长度 $O(U/\sqrt{Nj})$ 的区间中。累加损失 $O(N^{1/3}+U/N^{1/3})$。两处合计仍为 $o(U/L^4)$。窗口引理得证。
