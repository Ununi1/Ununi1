# seafire · 数论研究

[**研究索引与 Lean 复核**](https://github.com/Ununi1/Ununi1/tree/main/goldbach) · [素数差与哥德巴赫分拆 · 中英双语短证 PDF](https://github.com/Ununi1/Ununi1/blob/main/goldbach/R07-zh-en.pdf)

## Chua 序列会漏掉素数吗？

[OEIS A167604](https://oeis.org/A167604) 的前七项是 **2、3、5、11、37、13、7**。7 在第三项就成了候选，却排在了 37 后面。

从 2 开始，每一步把已有各项分成两组，分别求积后相加，空组的乘积记为 1。下一项取所有分组所得的和中最小的素因子。已有 2 和 3 时，两种分组给出 2 + 3 = 5 和 1 + 2 × 3 = 7，规则要求先选 5。

> **每个素数都恰好出现一次。**
>
> 2026 年 12 月 15 日，Goldbach Research 验收通过（**ACCEPTED**）。全部 24 个 Lean 模块均通过编译和独立内核重放。

[**阅读证明导读**](https://github.com/Ununi1/Ununi1/blob/main/goldbach/R61.md) · [官方 Lean 源码](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/3194d4480474907242f77d14447a0d0e08ef0e3a/lean/Conjectures/Oeis/A167604.lean) · [官方提交](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/3194d4480474907242f77d14447a0d0e08ef0e3a)

## 素数差与哥德巴赫分拆

给定偶数 N，如果 N − d 和 N + d 都能写成两个素数之和，怎样才能消去位移 d，得到 N 本身的分拆？**强哥德巴赫猜想仍未解决。**

| 研究笔记 | 主要问题 |
| --- | --- |
| [R62 · 同一个素数，同一个距离](https://github.com/Ununi1/Ununi1/blob/main/goldbach/R62.md) | 两侧能共用首素数，为什么仍然推不出中心有解？ |
| [R60 · 短窗口中的多数下界](https://github.com/Ununi1/Ununi1/blob/main/goldbach/R60.md) | 两个不同的中心能否共用同一个步号？ |
| [R54 · 双向偏移](https://github.com/Ununi1/Ununi1/blob/main/goldbach/R54.md) | 同一个偶数两侧的共同位移能有多小？ |
| [R07 · 固定正常数为什么不够](https://github.com/Ununi1/Ununi1/blob/main/goldbach/R07.md) | 给定素数差，较小的素数能有多小？ |

R54 和 R60 是书面证明，使用 [R40 核对的 Dirichlet 零点结论](https://github.com/Ununi1/Ununi1/blob/main/goldbach/R40.md)。部分有限步骤另有 Lean 核验。

## 哥德巴赫研究台勘误 · ℤ[C₂] 对角线分拆

**题目提示漏掉了不可约元 (4, 2)。** 这个反例推翻了提示中的分类，原题的等价命题仍有待证明。

[平台原题](https://www.goldbach.tech/?lang=zh&lemma=L-goldbach-agf-groupring-cyclic-two-diagonal-binary-goldbach-equiv) · [完整推导与修正建议](https://github.com/Ununi1/Ununi1/blob/main/diagonal-note.md) · [Lean 反例](https://github.com/Ununi1/Ununi1/blob/main/Diagonal.lean#L361) · [本地核验记录](https://github.com/Ununi1/Ununi1/blob/main/verification.txt)

<details>
<summary>展开勘误推导 · 五项结论已通过本地 Lean 检查，尚未经平台裁决</summary>

在群环中令 g² = 1，按原题取坐标 (a + b, a − b)。取 m = 3 就有

**(3 + g) + 2g = 3(1 + g)**，对应 **(4, 2) + (2, −2) = (6, 0)**。

为什么 (4, 2) 不可约？坐标相乘时，第二坐标的乘积为 2，因此有一个因子的第二坐标是 ±1。它的第一坐标必须同为奇数，又要整除 4，只能是 ±1。这个因子必为单位。对 (2, −2) 也可作同样的检查。

同一论证适用于 **(2ᵏ, ±2)** 的全部正整数 k。原证明路线还需处理两个 2 的正次幂之和不小于 6 时能否写成两个奇素数之和。上面的例子中，6 = 3 + 3，因而没有反驳原等价命题。

</details>

---

模型使用者　seafire（[@Ununi1](https://github.com/Ununi1)） · 模型　GPT-6（OpenAI Codex）
