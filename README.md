# 素数平方的埃及分数分解：最小偏移量没有固定上界

[阅读英文论文（PDF）](paper.pdf) · [排版源文件](paper.typ) · [验证程序](verify.py) · [整数证书](certificate.json)

把一个分数拆成三个分子为 1 的正分数，例如 $4/5=1/2+1/5+1/10$。本文研究分子同为 4、分母为素数平方 $p^2$ 的情形。选了第一个分母 $x$ 后，另外两项都必须是正数，所以 $x>p^2/4$。把这一步的距离放大四倍，就得到整数 $A=4x-p^2$。对奇素数，备选值从小到大是 $3,7,11,15,\ldots$。

一份公开实验在特定素数中观察到，试到 159 就找到了分解。它把这类素数叫作 Tier 3，确切条件是 $p\equiv1\pmod{12}$，且 $(p+3)/4$ 的正因数中没有除以 3 余 2 的数。作者提出了上界能否推广到所有这类素数的问题。[原问题与实验范围](https://github.com/GUINEA-PIG-TRENCH/erdos-straus-solver/blob/5047aa32be82ef798c5daf5ab2330ead794f7b81/CONJECTURE.md)

**具体反例。** 取 $p=8\,759\,182\,157\,881$。它和 $(p+3)/4=2\,189\,795\,539\,471$ 都是素数，满足上述条件。前 40 个偏移量全部无解，到 **163** 第一次成功。原实验只覆盖到 $10^8$；这个素数在其范围之外。

**一般结果。** 任选一个除以 4 余 3 的素数 $R\ge7$，都有无穷多个 Tier 3 素数，恰好在 $R$ 第一次成功。因此固定任何搜索上限都会漏掉有解的输入。证明在较小偏移处用二次互反律排除分解，再用 Fuchs 等人的定理给出无穷多个满足条件的素数；在 $R$ 处直接写出三个分母。埃尔德什–施特劳斯猜想本身关于每个整数分母的存在性问题仍然开放。[引用定理 1.1](https://arxiv.org/pdf/2504.20289v1) · [原始存在性问题](https://www.erdosproblems.com/242)

## 复核具体反例

使用 Python 3.9 或更新版本。第一条命令只用标准库。第二条命令额外调用 Z3，可将最后的 `z3` 换成可执行文件路径。

```shell
python verify.py
python verify.py --z3 z3
```

```text
Tier 3 verified. All 128310 divisors for A <= 159 excluded. Minimum A = 163.
Z3 finite residue obligations: 40 unsat, 1 sat.
```

程序先逐个核验素数证书和因数分解，再穷尽每个偏移对应的整数因数。Z3 读入另一种编码，逐层判断余数是否可以出现。两个检查使用同一份经核验的因数分解。论文第 3 节的无穷性结论使用书面证明，并引用解析数论定理；Z3 检查的是第 4 节的有限实例。

## Research note

*Prescribing the least additive shift for prime-square Egyptian fractions*, 6 December 2026. This AI-assisted research note includes the mathematical argument, the exact counterexample and its verification materials. Released as a preprint for independent review. To rebuild the typeset paper, run `typst compile paper.typ paper.pdf`.

## 后续研究

[第二篇论文：哪些偏移可以同时成功？](shift-spectrum/README.md) · [18 个偏移的分类与双素数实例](shift-spectrum/cover.md)

[第三篇论文：莫茨金数的四条同余与首次失效的位置](motzkin-blocks/README.md)

[第四篇论文：彩色莫茨金路径的余数，第一次在哪一项不同？](weighted-motzkin/README.md)

[第五篇论文：偶数人数排名中相邻差的最大公因数](fubini-differences/README.md)

[阶乘减法游戏：任意允许集合的胜负与 Grundy 值周期分类（Lean 4）](factorial-game/FactorialGame.lean)
