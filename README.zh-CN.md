# 零锥引力的 Lean 4 形式化

[English](README.md) · [简体中文](README.zh-CN.md)

对

> Venkatesa Chandrasekaran, *An algebraic quantization of gravity from the null cone*,
> arXiv:[2611.34924v2](https://arxiv.org/abs/2611.34924v2)

**条件代数骨架**的 Lean 4 + Mathlib 形式化。

本仓库**不**声称证明论文的非微扰物理内容。它只把那些可以独立于洛伦兹路径积分进行检验的代数与序论步骤单独提取出来，显式写出它们的假设，并记录论文核心的有限维论证在何处仍然需要独立的分析输入。

## 状态

| 项目 | 取值 |
| --- | --- |
| Lean 工具链 | `leanprover/lean4:v4.33.1` |
| Mathlib | `v4.33.1` |
| 已注册模块 | 20 |
| `lake build` | `2717 jobs`，退出码 0 |
| `sorry` / `admit` | 0 |
| 自定义公理 | 0 |
| 受审定理的公理足迹 | `propext`、`Classical.choice`、`Quot.sound` |

## 已形式化的内容

- **面积带谱投影**（`AreaSpectralProjection.lean`）
  一个与自伴面积算子交换的抽象有限可加投影值测度；带投影按结构假设自伴，
  并验证幂等性（`proj_idem`）、互不相交带的正交性、有限划分的完备性，以及
  面积算子在每个带子空间上的不变性。分辨恒等式
  `area = ∫ λ dP(λ)` **没有**被假设，因此这些是条件性的谱命题，而不是对面积
  算子谱测度的构造。

- **有限维时钟读数**（`ClockProjection.lean`）
  一个有限维模型（不是 §5.2 中的无界时钟）：对有限维复 Hilbert 空间上的对称
  时钟算子，构造正交本征基、允许读数扇区及其正交谱投影，证明存在允许本征值时
  该扇区与投影均非零，并证明扇区的不变性。

- **指标有限性与有限维性**（`FiniteIndexBridge.lean`）
  对 Hilbert 基 `b : HilbertBasis ι ℂ E`，有 `Finite ι ↔ FiniteDimensional ℂ E`。
  由此可把 `TraceDimension.lean` 的 `Finite ι` 结论读作接受 Hilbert 空间的
  有限维性。

- **迹 API**（`TraceAPI.lean`）
  正二次型的非负性、恒等算子处的归一化、可加性、实齐次性，以及 `basisTrace`
  在零算子处的零律。这些代数律是有限维的；非负性与零律对任意指标类型成立。

- **交换子不确定性**（`CommutatorUncertainty.lean`）
  对自伴算子 `A`、`B`：`‖⟪ψ, [A,B] ψ⟫‖ ≤ ‖Aψ‖² + ‖Bψ‖²`，以及更精细的
  `2‖Aψ‖‖Bψ‖` 界。这是线性化时钟 no-go 的算子代数核心，而不是完整的 no-go 本身。

- **迹与维数**（`TraceDimension.lean`）
  沿一组 Hilbert 基，一致正下界加上有限迹迫使维数有限；反之有限维给出有限迹。
  这是 Mogni 评论中命题 5.1 的 Hilbert 基形式。由于在下界条件下基迹的有限性
  *等价于*有限维性，它无法作为独立假设来推出有限维；论文的粘合论证还需要对
  闭合振幅单独给出收敛性论证，而不能只依赖这一等价关系。

- **条件有限维性与粘合**（`CausalDiamond.lean`、`CausalDiamondBoost.lean`、
  `GluingContinuity.lean`、`BoostEstimate.lean`）
  从显式的截断权重、boost、符号与粘合假设推出有限维性结论；求和后的矩阵元
  收敛；标量 boost 预算。

- **有限面积划分与带基**（`AreaPartition.lean`、`AreaBandBasis.lean`、
  `AreaBandComposition.lean`）
  对有界面积范围的有限划分及其偏差界；由彼此正交且总张成稠密的带子空间合成
  带标记的 Hilbert 基；以及把划分定理与基数鸽巢原理组合，得到某一带承载完整
  指标基数。

- **有限循环、权重与截断投影**（`AreaCycles.lean`、`CycleWeights.lean`、
  `CutProjections.lean`、`NullConeGravity.lean`）
  面积带基数鸽巢、循环坐标、带权重界、有限基投影的强收敛，以及条件性的粘合
  矛盾。

- **经典聚焦**（`NullConeGravity.lean`、`Focusing.lean`、`BoostOperator.lean`）
  由标量 Raychaudhuri 约束得到的面积半径方程、无剪切聚焦比较，以及 boost 界
  所依赖的相位期望估计。

- **有限面积谱**（`AreaSpectrum.lean`）
  对有限维扇区，谱与本征空间的维数均不超过扇区维数。这是一个一般的特征多项式
  计数引理；把它应用到物理面积算子仍需要尚未形式化的谱子空间认同。

## 尚未形式化的内容

- 从自伴面积算子构造谱测度，以及分辨恒等式 `proj s = 1_s(area)`。
- `basisTrace` 的基无关性、循环性，以及一般的迹类 API。`basisTrace` 是基对角和
  的实部（`Re Tr`），而 Lean 的实值 `tsum` 在不可求和族上取 `0`，因此它不是
  扩展值迹。`FiniteIndexBridge.lean` 现已把 `Finite ι` 与 `FiniteDimensional ℂ E`
  等同，但 `TraceDimension.lean` 本身仍以基指标形式陈述。
- 洛伦兹路径积分、其测度以及连续极限。
- 含所有模式的引力时钟的自伴性与稠密定义域。
- 粘合截断和到未截断振幅的独立收敛性。
- 把面积带扇区认同为论文中的因果钻石扇区。
- 一圈行列式、Bekenstein–Hawking 熵、对数修正以及半经典 Einstein 方程作为
  定理（它们只作为路线图中的条件性目标出现）。

特别地，`TraceDimension.lean` 与 `FiniteIndexBridge.lean` 一起形式化了如下等价关系

\[
\operatorname{Tr}(W)<\infty
\quad\Longleftrightarrow\quad
\dim\mathcal H<\infty
\]

其前提是一致正下界 \(c\,\mathbf 1\le W\)。前推方向是实质性的：有限的基迹确实
迫使维数有限。对论文 §5.2 而言，关键在于这一有限性*等价于*所期望的结论，
因此不能把它当作独立假设使用；仍然需要对闭合振幅单独给出收敛性论证。
参见

- C. J. Mogni, *Comment on "An algebraic quantization of gravity from the null cone"*,
  arXiv:[2611.40520](https://arxiv.org/abs/2611.40520)。
- R. Sherwood, *On closed gluing and finite-dimensionality in null-cone quantum gravity*,
  Zenodo:[24572346](https://zenodo.org/records/24572346)。

## 复现

```bash
# Lean 工具链与 Mathlib 版本由 lean-toolchain / lakefile.toml 固定
# 可选：Lake 拉取 Mathlib 后，使用其预编译缓存
lake exe cache get
lake build
```

构建输出以 `Build completed successfully (2717 jobs).` 结尾。

单项审计：

```bash
grep -rn "#print axioms" *.lean
grep -rn "sorry" *.lean || echo "no sorry"
```

## 文档

- [CHECKLIST.md](CHECKLIST.md)：逐项证明清单与定理名。
- [ROADMAP.md](ROADMAP.md)：依赖结构、已完成阶段与未决缺口。

## 参考文献

- V. Chandrasekaran, arXiv:[2611.34924v2](https://arxiv.org/abs/2611.34924v2)。
- C. J. Mogni, arXiv:[2611.40520](https://arxiv.org/abs/2611.40520)。
- R. Sherwood, Zenodo:[24572346](https://zenodo.org/records/24572346)。
