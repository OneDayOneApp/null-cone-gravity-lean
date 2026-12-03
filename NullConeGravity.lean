import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.SetTheory.Cardinal.Pigeonhole

open Filter Set

set_option autoImplicit false
open scoped Topology

namespace NullConeGravity

/-- The scalar Raychaudhuri constraint in (3.25e) gives the area-radius
equation in the form ρ'' + ρ σ² / 2 = 0 at a nondegenerate cut. -/
theorem radius_equation
    {ρ v : ℝ → ℝ} {u a b shearSq : ℝ}
    (hρ : HasDerivAt ρ a u) (hv : HasDerivAt v b u)
    (hvρ : v u = a) (hne : ρ u ≠ 0)
    (hRay : deriv (fun t => 2 * v t / ρ t) u +
      (2 * v u / ρ u)^2 / 2 + shearSq = 0) :
    b + ρ u * shearSq / 2 = 0 := by
  have hd : HasDerivAt (fun t => 2 * v t / ρ t)
      ((2 * b * ρ u - (2 * v u) * a) / (ρ u)^2) u :=
    (hv.const_mul 2).div hρ hne
  rw [hd.deriv, hvρ] at hRay
  have he : (2 * b * ρ u - (2 * a) * a) / (ρ u)^2 +
      (2 * a / ρ u)^2 / 2 + shearSq =
      (b + ρ u * shearSq / 2) * (2 / ρ u) := by
    field_simp
    ring
  rw [he] at hRay
  exact (mul_eq_zero.mp hRay).resolve_right (div_ne_zero (by norm_num) hne)

/-- Focusing comparison along a single generator on [0,T]. -/
theorem radius_le_shear_free
    {ρ v shearSq : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hρ : ∀ u ∈ Icc 0 T, HasDerivAt ρ (v u) u)
    (hv : ∀ u ∈ Icc 0 T, HasDerivAt v (-(ρ u * shearSq u / 2)) u)
    (hρnonneg : ∀ u ∈ Icc 0 T, 0 ≤ ρ u)
    (hs : ∀ u ∈ Icc 0 T, 0 ≤ shearSq u) :
    ρ T ≤ ρ 0 + v 0 * T := by
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT⟩
  have hend : T ∈ Icc 0 T := ⟨hT, le_rfl⟩
  have hanti : AntitoneOn v (Icc 0 T) :=
    antitoneOn_of_deriv_nonpos (convex_Icc 0 T)
      (fun u hu => (hv u hu).continuousAt.continuousWithinAt)
      (fun u hu => (hv u (interior_subset hu)).differentiableAt.differentiableWithinAt)
      (fun u hu => by
        have hm := interior_subset hu
        rw [(hv u hm).deriv]
        exact neg_nonpos.mpr (div_nonneg (mul_nonneg (hρnonneg u hm) (hs u hm)) (by norm_num)))
  have hd (u : ℝ) (hu : u ∈ Icc 0 T) :
      HasDerivAt (fun t => ρ t - v 0 * t) (v u - v 0) u := by
    simpa only [mul_one, id_eq, Pi.sub_def] using (hρ u hu).sub ((hasDerivAt_id u).const_mul (v 0))
  have hg : AntitoneOn (fun t => ρ t - v 0 * t) (Icc 0 T) :=
    antitoneOn_of_deriv_nonpos (convex_Icc 0 T)
      (fun u hu => (hd u hu).continuousAt.continuousWithinAt)
      (fun u hu => (hd u (interior_subset hu)).differentiableAt.differentiableWithinAt)
      (fun u hu => by
        have hm := interior_subset hu
        rw [(hd u hm).deriv]
        exact sub_nonpos.mpr (hanti h0 hm hm.1))
  have := hg h0 hend hT
  linarith

/-- Equations (5.42b)–(5.43) contradict convergence of the cut amplitudes,
including when the index of finite cuts is a net. -/
theorem gluing_sign_contradiction
    {ι : Type*} {l : Filter ι} [NeBot l]
    (cutWeight cutBoost : ι → ℝ) {uncutWeight uncutBoost δ : ℝ}
    (hw : ∀ᶠ i in l, 0 ≤ cutWeight i)
    (hb : ∀ᶠ i in l, |cutBoost i| ≤ δ / 2)
    (hw₀ : 0 < uncutWeight) (hb₀ : δ / 2 < uncutBoost)
    (hglue : Tendsto (fun i => cutWeight i * (cutBoost i - δ / 2)) l
      (𝓝 (uncutWeight * (uncutBoost - δ / 2)))) : False := by
  have hnonpos : uncutWeight * (uncutBoost - δ / 2) ≤ 0 := by
    apply le_of_tendsto hglue
    filter_upwards [hw, hb] with i hwi hbi
    exact mul_nonpos_of_nonneg_of_nonpos hwi
      (sub_nonpos.mpr ((le_abs_self _).trans hbi))
  exact (not_lt_of_ge hnonpos) (mul_pos hw₀ (sub_pos.mpr hb₀))

/-- Conditional finite-dimensionality conclusion of §5.3. The construction
of the cut net and its physical estimates are explicit inputs. -/
theorem finiteDimensional_of_cut_gluing
    {𝕜 E ι : Type*} [DivisionRing 𝕜] [AddCommGroup E] [Module 𝕜 E]
    {l : Filter ι} [NeBot l]
    (cutWeight cutBoost : ι → ℝ) {uncutWeight uncutBoost δ : ℝ}
    (hw₀ : 0 < uncutWeight) (hb₀ : δ / 2 < uncutBoost)
    (hcut : ¬ Module.Finite 𝕜 E →
      (∀ᶠ i in l, 0 ≤ cutWeight i) ∧
      (∀ᶠ i in l, |cutBoost i| ≤ δ / 2) ∧
      Tendsto (fun i => cutWeight i * (cutBoost i - δ / 2)) l
        (𝓝 (uncutWeight * (uncutBoost - δ / 2)))) :
    Module.Finite 𝕜 E := by
  by_contra hinf
  obtain ⟨hw, hb, hglue⟩ := hcut hinf
  exact gluing_sign_contradiction cutWeight cutBoost hw hb hw₀ hb₀ hglue

end NullConeGravity

#print axioms NullConeGravity.radius_equation
#print axioms NullConeGravity.radius_le_shear_free
#print axioms NullConeGravity.finiteDimensional_of_cut_gluing

namespace NullConeGravity

/-- Every prescribed finite set of basis labels is contained in all sufficiently
large finite unions of blocks. The block label type may be uncountable. -/
theorem eventually_subset_of_finite_blocks
    {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    (block : κ → Finset ι) (covers : ∀ i, ∃ k, i ∈ block k)
    (labels : Finset ι) :
    ∀ᶠ cuts : Finset κ in atTop, labels ⊆ cuts.biUnion block := by
  classical
  choose which belongs using covers
  refine eventually_atTop.mpr ⟨labels.image which, ?_⟩
  intro cuts hcuts i hi
  exact Finset.mem_biUnion.mpr
    ⟨which i, hcuts (Finset.mem_image_of_mem which hi), belongs i⟩

end NullConeGravity

#print axioms NullConeGravity.eventually_subset_of_finite_blocks

namespace NullConeGravity

universe u

/-- For a basis indexed by an infinite type, a partition into finitely many
area bands has a band of the same cardinality as the whole basis (§5.3). -/
theorem exists_area_band_cardinal_eq
    {ι κ : Type u} [Infinite ι] [Finite κ] (band : ι → κ) :
    ∃ k : κ, Cardinal.mk {i : ι | band i = k} = Cardinal.mk ι := by
  have hinfinite := Cardinal.aleph0_le_mk ι
  have hcof := Ordinal.aleph0_le_cof_iff.mpr
    (Ordinal.one_lt_cof_iff.mpr (Cardinal.isSuccLimit_ord hinfinite))
  obtain ⟨k, hk⟩ := Cardinal.infinite_pigeonhole band hinfinite
    ((Cardinal.mk_lt_aleph0 (α := κ)).trans_le hcof)
  exact ⟨k, hk⟩

end NullConeGravity

#print axioms NullConeGravity.exists_area_band_cardinal_eq

namespace NullConeGravity

/-- Finite unions of covering blocks induce a cofinal reindexing of finite cuts. -/
theorem tendsto_block_union_atTop
    {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    (block : κ → Finset ι) (covers : ∀ i, ∃ k, i ∈ block k) :
    Tendsto (fun cuts : Finset κ => cuts.biUnion block) atTop atTop :=
  tendsto_atTop.mpr (eventually_subset_of_finite_blocks block covers)

/-- The all-finite-cuts form of the gluing condition implies the cycle-cut
form used in (5.43). -/
theorem gluing_contradiction_of_all_finite_cuts
    {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    (block : κ → Finset ι) (covers : ∀ i, ∃ k, i ∈ block k)
    (amplitude : Finset ι → ℝ) {uncut : ℝ} (hpos : 0 < uncut)
    (hglue : Tendsto amplitude atTop (𝓝 uncut))
    (hcuts : ∀ᶠ cuts : Finset κ in atTop, amplitude (cuts.biUnion block) ≤ 0) :
    False := by
  have hlimit := hglue.comp (tendsto_block_union_atTop block covers)
  exact (not_lt_of_ge (le_of_tendsto hlimit hcuts)) hpos

end NullConeGravity

#print axioms NullConeGravity.gluing_contradiction_of_all_finite_cuts
