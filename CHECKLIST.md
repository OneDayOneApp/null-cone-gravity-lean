# 零锥引力量子化的 Lean 证明清单

对应 [arXiv:2611.34924v2](https://arxiv.org/html/2611.34924v2)。证明的依赖关系和阶段范围见 [路线图](ROADMAP.md)。

条目在对应定理通过 Lean 检查后勾选。条件定理的验收包括核对显式假设。阶段收尾时检查 `#print axioms`，确认无 `sorryAx`。

## 1. 有限循环与截断投影（§5.3）

- [x] 对有界面积标签构造任意正带宽的有限划分，并验证带内及全局偏差界（`exists_finite_area_partition`）。
- [x] 将正交带子空间的局部 Hilbert 基合成为带标记的全空间 Hilbert 基，假设这些子空间的上确界稠密（`exists_hilbertBasis_of_orthogonal_bands`）。
- [x] 给定抽象有限可加 PVM 及与其交换的自伴面积算子；在自伴性作为结构假设的前提下，验证带投影的幂等性（`proj_idem`）、互不相交带的正交性（`inner_eq_zero_of_disjoint_bands`）以及有限谱划分的完备性（`sum_proj_eq_one`、`iSup_bandSubspace_topologicalClosure_eq_top`）；并验证面积算子保持每个带子空间（`area_mem_bandSubspace`）。
- [ ] 从物理面积算子构造该 PVM，并验证分辨恒等式 `proj s = 1_s(area)`；当前 `AreaSpectralMeasure` 只假设抽象 PVM 与 `area` 交换。
- [x] 证明有限块覆盖全部基底标签时，任意有限标签集最终被截断包含（`eventually_subset_of_finite_blocks`）。
- [x] 给定无限基底标签集到有限面积带的划分，证明有一带的基数与整个标签集相同（`exists_area_band_cardinal_eq`）。
- [x] 将全基底双射到等长循环的坐标，每个循环至多含一个带外标签，且带外标签只占第零位（`exists_area_cycle_coordinates`）。
- [x] 在逐标签权重有一致上下界时，验证每个有限循环并集的带外权重上界（`exists_area_cycles_with_weight_bound`）。
- [x] 定义有限循环并集的正交投影，在收敛证明中验证它是压缩映射并固定截断中的基向量（`finiteBasisProjection`、`finiteBasisProjection_tendsto`）。
- [x] 由有限线性组合的稠密性证明等长循环截断的投影网强收敛到恒等算子，覆盖不可数基底（`productBasisProjection_tendsto`）。
- [x] 证明 Hilbert 基指标有限当且仅当空间有限维，把 `TraceDimension` 的 `Finite ι` 结论接到 `FiniteDimensional ℂ E`（`finiteDimensional_iff_finite_hilbertBasis_index`、`finite_index_of_finiteDimensional_hilbertBasis`、`finiteDimensional_of_finite_hilbertBasis_index`）。
- [x] 将有限面积划分与带基数鸽巢组合：有界面积族存在有限带宽划分，且其中一带的基数等于整个指标集基数（`exists_area_band_cardinal_eq_of_partition`）。

## 2. 经典零锥与约化（§3、附录 A–B）

- [x] 从标量 Raychaudhuri 约束推出面积半径方程（`radius_equation`）。
- [x] 证明单条零生成线上的聚焦上界（`radius_le_shear_free`）。
- [x] 推出归一化顶点的 `ρ(T) ≤ T`，以及转向点之后径向导数保持非正（`radius_le_affineParameter`、`radius_deriv_nonpos_after_turning`）。
- [ ] 定义零边界、仿射参数、截面和光学张量，从真空几何推出标量约束。
- [ ] 验证边缘模、辛约化和零锥上的正则对。
- [ ] 推导约化 Hamiltonian、边界项与子区域匹配条件。

## 3. 固定面积量子化（§4.1–4.4、附录 C）

- [ ] 定义观测量代数，证明体微分同胚下余循环消失。
- [ ] 构造 Gaussian/Fock 表示，证明源制备态张成空间在辐射扇区稠密。
- [ ] 在固定耦合下证明去除短波截断时指定重叠有限。
- [ ] 验证先展开耦合常数时论文所给重叠的两圈发散。

## 4. 完整表示与粘合（§4.5–4.7、附录 E–F）

- [ ] 形式化跨面积扇区的态扩张、正性和振幅匹配条件。
- [ ] 在明确的扩张条件下构造完整表示，并验证 I 型因子结论。
- [ ] 编码附录 E 的振幅条件，明确记录各条件在何处使用。
- [x] 证明有限循环截断给出共尾重索引，将全有限截断网的振幅收敛传到循环截断网（`tendsto_block_union_atTop`、`gluing_contradiction_of_all_finite_cuts`）。
- [x] 若振幅具有绝对可求和的向量矩阵元展开，证明强收敛的压缩算子网给出振幅收敛（`tendsto_summed_matrix_coefficients`）。
- [ ] 为论文中的洛伦兹引力振幅证明矩阵元表示及可求和性，或直接证明其粘合收敛。

## 5. 因果钻石的有限维性与面积谱（§5.1–5.3、附录 D.2）

- [x] 证明截断振幅最终非正且极限严格为正时产生矛盾（`gluing_sign_contradiction`）。
- [x] 在无限维情形可推出所需截断振幅条件的假设下，证明有限维性（`finiteDimensional_of_cut_gluing`）。
- [x] 在有限维扇区上用对称时钟算子的正交本征基构造允许读数的谱投影；投影的自伴性由正交投影保证（`clockProjection_isSelfAdjoint`、`clockProjection_mul_self`），并证明有允许本征值时对应扇区与投影均非零（`clockSector_ne_bot`、`clockProjection_ne_zero`）。
- [x] 形式化 (D.25) 的二阶矩界，并在给定 (5.37) 与 (D.36) 的误差预算下推出 (5.42b) 两侧的标量界（`abs_cut_boost_le_half_of_band`、`half_lt_uncut_boost`）。
- [ ] 从引力算子和引力子关联函数推出 (5.37) 与附录 D.2 所需的剪切估计、余项和尺度预算。
- [x] 将带外权重界和截断投影强收敛接到条件有限维定理（`finiteDimensional_of_cycle_gluing`）。
- [x] 形式化 §5.2 闭合迹与维度的关系：在一致正下界 `c • 1 ≤ W` 下，闭合基迹有限当且仅当 Hilbert 基指标有限，并给出维度上下界与无限维 no-go（`finite_iff_basisTrace_summable`、`card_le_basisTrace_div`、`basisTrace_bounds`、`not_summable_basisTrace_of_infinite`）；结合 `FiniteIndexBridge.lean` 可读作接受空间有限维。
- [x] 证明 `basisTrace` 的非负性与零律（任意指标类型），以及有限维下的恒等算子归一化、可加性与实齐次性（`basisTrace_nonneg`、`basisTrace_zero`、`basisTrace_one`、`basisTrace_add`、`basisTrace_smul`）。
- [x] 形式化自伴算子对易子的算子不确定性界 `‖⟪ψ,[A,B]ψ⟫‖ ≤ ‖Aψ‖² + ‖Bψ‖²`，作为线性化时钟 no-go 的算子代数核心，但不包含 Mogni 的完整连续极限论证（`abs_inner_commutator_le`、`abs_re_inner_commutator_le`、`abs_inner_commutator_le_two_mul`）。
- [x] 由严格二阶矩余量选取正的带外质量容差，并在给定 boost 预算和可求和矩阵元表示时推出有限维性（`finiteDimensional_of_boost_budgets`）。
- [x] 给定有限维扇区上的面积线性自同态，证明其谱值数目与各特征空间维数均不超过扇区维数（`finite_area_spectrum_bounds`）。
- [ ] 验证物理面积算子在所构造的因果钻石扇区上的限制满足该结论的前提。当前 `finite_area_spectrum_on_band` 只是对任意有限维带子空间上的限制应用一般特征多项式计数引理，尚未证明该带子空间是 `area` 的谱子空间，也尚未把带扇区认同为论文中的因果钻石扇区。

## 6. 熵与半经典极限（§5.4–5.5、§6、附录 D）

- [ ] 验证热迹、熵公式与拓扑相关的零态论证。
- [ ] 形式化一圈行列式及 Schwarzschild 对数修正，核对余项和适用尺度。
- [ ] 验证低能反作用与一圈半经典 Einstein 方程。
- [ ] 核对整条证明链的公理、物理前提和近似条件，记录 §7 中仍开放的问题。

源码见本目录全部 20 个 `.lean` 模块（`lakefile.toml` 的 `defaultTargets` 列出完整集合）；核心入口包括 [NullConeGravity.lean](NullConeGravity.lean)、[AreaSpectralProjection.lean](AreaSpectralProjection.lean)、[ClockProjection.lean](ClockProjection.lean) 与 [TraceDimension.lean](TraceDimension.lean)。依赖安装后，在项目目录运行 `lake build` 检查所有模块。
