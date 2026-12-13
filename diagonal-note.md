# ℤ[C₂] 对角线分拆的偶坐标情形

Ununi1 · 2026 年 12 月 13 日 · [主页](https://github.com/Ununi1) · [Lean 源码](Diagonal.lean) · [本地核验](verification.txt)

**勘误范围**　[研究台原题](https://www.goldbach.tech/?lang=zh&lemma=L-goldbach-agf-groupring-cyclic-two-diagonal-binary-goldbach-equiv)（`L-goldbach-agf-groupring-cyclic-two-diagonal-binary-goldbach-equiv`）的中英文提示中，正增广不可约元的分类有遗漏。本文给出提示的反例，并区分原命题与一个可以无条件证明的变体。

## 一个可以手算的反例

在 $\mathbb Z[C_2]$ 中令 $g^2=1$。用 $\varphi(a+bg)=(a+b,a-b)=(u,v)$ 表示两个特征坐标。加法和乘法均按坐标计算。像恰好是两坐标同奇偶的整数对，因为逆映射的两个系数是 $(u+v)/2$、 $(u-v)/2$。单位恰为坐标都在 $\lbrace 1,-1\rbrace$ 中的四个元素。

提示列出了 $(2,\pm 2)$、 $(p,\pm1)$、 $(1,\pm p)$，其中 $p$ 为奇素数。但还有

$$
\varphi(3+g)=(4,2), \qquad \varphi(2g)=(2,-2).
$$

若 $(4,2)=(u_1,v_1)(u_2,v_2)$，则 $v_1v_2=2$，故有一个因子的第二坐标为 $\pm1$。同一因子的第一坐标为奇数且整除 4，只可能是 $\pm1$。因此该因子是单位。 $(4,2)$ 本身不是单位，所以不可约。完全相同的论证适用于所有 $(2^k,\pm2)$， $k\ge1$。

取 $m=3$，两个正增广不可约元给出

$$
(3+g)+2g=3(1+g),\qquad (4,2)+(2,-2)=(6,0).
$$

这否定了提示中的唯一类型断言。由于 $6=3+3$，原等价在这一例中仍然成立。

## 对证明路线的影响

记 $G(n)$ 表示 $n$ 可写成两个奇素数之和， $D(m)$ 表示 $m(1+g)$ 可写成两个正增广不可约元之和。对每个 $m\ge3$，准确的判别式是

$$
D(m)\iff G(2m)\ \lor\ \bigl(\exists i,j\ge1,\ 2m=2^i+2^j\bigr).
$$

1. 每个不可约元至少有一个坐标的绝对值为 1 或 2。奇坐标情形用 $(u,v)=(u,1)(1,v)$。偶坐标情形若两者都被 4 整除，可提出 $(2,2)$，两因子均非单位。否则交换坐标后可设 $u/2$ 为奇数，使用 $(u/2,1)(2,v)$ 即得结论。
2. 目标坐标是 $(2m,0)$。两个加数的第二坐标互为相反数。若其绝对值不在 $\lbrace 1,2\rbrace$ 中，则第一坐标之和至多为 4，矛盾。
3. 若第二坐标绝对值为 1，则正的第一坐标只能是奇素数。1 会给出单位，合数可提出非平凡奇因子。反过来，第一坐标为奇素数时任一分解都含单位。
4. 若第二坐标绝对值为 2，则正的第一坐标为偶数。若有大于 1 的奇因子 $d$，可以提出 $(d,1)$，两个因子都不是单位。故第一坐标只能是 2 的正次幂。反方向由上面的反例论证推广得出。

因此原题对所有 $m\ge3$ 成立，等价于所有不小于 6 的两个 2 的正次幂之和都能写成两个奇素数之和。此处没有证明后一断言。

**建议**　若保留原命题，建议补充上述偶坐标分支及其剩余数论问题。若目标是只依靠群环结构得到等价，可另立一个变体，要求第一项满足 $|x_0-x_1|=1$。第二项随即也满足同样的条件。

## 形式化复核

[具体反例](Diagonal.lean#L361) · [无限族](Diagonal.lean#L353) · [完整判别式](Diagonal.lean#L308) · [等价归约](Diagonal.lean#L406) · [附加限制的变体](Diagonal.lean#L378)

证明使用 Mathlib 的 `AddMonoidAlgebra ℤ (ZMod 2)`，由 AI 辅助编写并在本地检查。仓库中固定了 Lean 和 Mathlib 版本。安装 Elan 与 Git 后，可在仓库目录运行

```sh
lake update
lake exe cache get
lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false --tstack=131072 Diagonal.lean
```

文件末尾的五条 `#print axioms` 指令会给出依赖。本文是对题目提示的独立核查，未作为原题的完整证明或反驳提交。
