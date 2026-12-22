# fingerprints

> Same limit, different fingerprints.

一个玩票 Lean 4 仓库：三种算 π 的方法——阿基米德、马青、莱布尼茨——
给出**同一个极限**，但收敛过程的「指纹」完全不同：

| 算法 | 经验模度 μ(k)（达到 2^{-k} 精度所需步数） |
|------|------------------------------------------|
| 阿基米德（边数翻倍） | ≈ k/2，每步 +1 档 |
| 马青公式 | ≈ k/4.6，每项 25 倍精度 |
| 莱布尼茨级数 | 2^k，精确的指数爆炸 |

极限把这一切压缩成一个数 3.14159…。本仓库把「被压缩掉的东西」形式化。

## What is claimed

全部在 Lean 4.36.0（纯 core，无 Mathlib）下编译通过，公理面仅使用
{propext, Quot.sound, Classical.choice} 的子集，零 sorry。共 192 条定理。

| 主张 | Lean 定理 | 内容 |
|------|-----------|------|
| 连续性生成结构 | `proc_map_spec` | c-双尺度连续 f 把模度生成为 k ↦ μ(k+c) |
| 过程加法 | `procAdd` | 模度取 max，三角不等式可证 |
| **严格结合律不成立** | `procAdd_assoc_homotopic` | 只有「同伦结合律」：极限相同 + 模度互界，挪括号使模度平移 1–2 格 |
| 同极限、速率分离 | `rate_separation` | 2⁻ⁿ 与 1/(n+1) 同趋于 0，速率指数分离 |
| 极限化丢结构 | `limit_loses_structure` | 极限相同的两个过程，速率比可任意大 |
| 经典塌缩 | `classical_collapse` | 经典收敛 ⟹ 存在模度；「有收敛无速率」是证明层现象 |
| Chudnovsky 实例 | `piChudnovskyProcess` | 每项 14 位十进制精度的收敛过程，Cauchy 性与模度全证 |

判死条款 D-DYN-1/2/3 与 Chudnovsky 段 S1a–S3 全部未触发；
暴力推演（Decimal 80 位，k=1..24）复跑与存档逐字一致（运行秒数除外）。

## What is and is not claimed

**Claimed:**

- 模函数（modulus of convergence）是可计算分析的标准工具（Weihrauch 2000）；
  本仓库的新东西不是这个概念，而是把「同极限、异过程」的观察
  做成可重跑的定理与数据——这一点与 dao42 同构，我们毫不掩饰。
- 「严格结合律不成立、只有同伦结合律」是本仓库最锋利的一条：
  过程的代数里，括号是有代价的。

**Not claimed:**

- ℚ 是实数的替身（core 无 `Real`）；`DynReal` 是自建 Cauchy 完备化。
- Machin 组合的极限与 π 重合需要 arctan 加法公式，本仓库未形式化，如实挂账。
- 「过程结构不可压缩」是观察，不是定理——定理只覆盖其可形式化组件。

## Build & verify

```bash
lean --version          # Lean 4.36.0
./verify.sh             # 三文件编译 + 暴力推演复跑 + 与存档比对
```

## Axiom audit

```
192 theorems (dyn 17 + convproc 126 + chud 49)
  all use subset of {propext, Quot.sound, Classical.choice}
sorry: 0    custom axiom: 0    native_decide: 0
```

## Honest limitations

- `lake check --paranoid` 多检查器全量重放未执行（沙箱无 bubblewrap）。
- 暴力推演报告中的 `elapsed_sec` 随机器浮动，比对时已剔除。

## Cold humor section

- Same limit, different fingerprints.
- Associativity holds — homotonically.
- We computed π three ways. The limits agree; the processes don't.
- The limit is a summary. Summaries lie by omission.

## License

MIT


License: MIT. To cite, see CITATION.cff (the "Cite this repository" button).
