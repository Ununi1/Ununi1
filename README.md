## 素数差与哥德巴赫分拆

[**研究索引与 Lean 复核**](https://github.com/Ununi1/Ununi1/tree/main/goldbach) · [固定正常数为什么不够](https://github.com/Ununi1/Ununi1/blob/main/goldbach/R07.md) · [中英双语短证 PDF](https://github.com/Ununi1/Ununi1/blob/main/goldbach/R07-zh-en.pdf)

这些笔记研究从中点或两端寻找两个素数时能覆盖多少个偶数。渐近估计采用书面证明，部分有限步骤通过本地 Lean 核验。强哥德巴赫猜想仍未解决。

## 哥德巴赫研究台勘误 · ℤ[C₂] 对角线分拆

**题目提示漏掉了不可约元 (4, 2)。** 这个反例推翻了提示中的分类，原题的等价命题仍有待证明。

[平台原题](https://www.goldbach.tech/?lang=zh&lemma=L-goldbach-agf-groupring-cyclic-two-diagonal-binary-goldbach-equiv) · [完整推导与修正建议](https://github.com/Ununi1/Ununi1/blob/main/diagonal-note.md) · [Lean 反例](https://github.com/Ununi1/Ununi1/blob/main/Diagonal.lean#L361) · [核验记录](https://github.com/Ununi1/Ununi1/blob/main/verification.txt)

在群环中令 g² = 1，按原题取坐标 (a + b, a − b)。取 m = 3 就有

**(3 + g) + 2g = 3(1 + g)**，对应 **(4, 2) + (2, −2) = (6, 0)**。

为什么 (4, 2) 不可约？坐标相乘时，第二坐标的乘积为 2，因此有一个因子的第二坐标是 ±1。它的第一坐标必须同为奇数，又要整除 4，只能是 ±1。这个因子必为单位。对 (2, −2) 也可作同样的检查。

同一论证适用于 **(2ᵏ, ±2)** 的全部正整数 k。原证明路线还需处理两个 2 的正次幂之和不小于 6 时能否写成两个奇素数之和。上面的例子中，6 = 3 + 3，因而没有反驳原等价命题。

*Ununi1 · 2026 年 12 月 13 日 · AI 辅助推导 · 五项结论已通过本地 Lean 检查，尚未经平台裁决*
