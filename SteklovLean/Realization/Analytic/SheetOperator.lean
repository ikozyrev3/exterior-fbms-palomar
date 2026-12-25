module

public import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars
public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Analysis.Calculus.FDeriv.WithLp
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.Complex.OperatorNorm
public import Mathlib.Analysis.FunctionalSpaces.SobolevInequality
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.CategoryTheory.Limits.Types.Pushouts
public import Mathlib.Geometry.Manifold.IntegralCurve.UniformTime
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.NumberTheory.Harmonic.Bounds
public import Mathlib.NumberTheory.ZetaValues
public import Mathlib.Order.KonigLemma
public import Mathlib.Topology.ShrinkingLemma
public import Mathlib.Topology.Subpath
public import Mathlib.Topology.TietzeExtension
public import SteklovLean.Realization.Analytic.BridgeFactor

@[expose] public section

/-! **prop:operator, the sheets.** The actual outer sheets are auxiliary normal graphs of height `h = O(τ)` over the fixed base. On a patch of size `r ≤ 1` the
normalized operator differs from that of the base by `C τ/r`. -/
noncomputable section
open Set Metric
open scoped ContDiff
namespace Steklov.Realization.Analytic.Jets

/-- A smooth family that vanishes at `τ = 0` is `O(τ)` with all derivatives in the other variables, uniformly on compact sets. -/
theorem vanishing_family {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G] {Ψ : ℝ × E → G} {W : Set (ℝ × E)}
    (hW : IsOpen W) (hΨ : ContDiffOn ℝ ∞ Ψ W) (h0 : ∀ x, Ψ (0, x) = 0) {K : Set E} (hK : IsCompact K) (hKW : Icc (0 : ℝ) 1 ×ˢ K ⊆ W) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ τ ∈ Icc (0 : ℝ) 1, ∀ x ∈ K, ContDiffAt ℝ ∞ (fun x => Ψ (τ, x)) x ∧ ∀ j ≤ n, ‖iteratedFDeriv ℝ j (fun x => Ψ (τ, x)) x‖ ≤ C * τ := by
  have at' {z} (hz : z ∈ W) : ContDiffAt ℝ ∞ Ψ z := hΨ.contDiffAt (hW.mem_nhds hz)
  have (j : ℕ) : ∃ D : ℝ, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ K, ‖iteratedFDeriv ℝ (j + 1) Ψ z‖ ≤ D :=
    (isCompact_Icc.prod hK).exists_bound_of_continuousOn fun z hz => ((at' (hKW hz)).continuousAt_iteratedFDeriv (by exact_mod_cast le_top)).continuousWithinAt
  choose D hD using this
  refine ⟨∑ j ∈ Finset.range (n + 1), |D j|, Finset.sum_nonneg fun _ _ => abs_nonneg _, fun τ hτ x hx => ⟨?_, fun j hj => ?_⟩⟩
  · exact (at' (hKW ⟨hτ, hx⟩)).comp x (contDiffAt_const.prodMk contDiffAt_id)
  -- the derivatives of the slices are the restrictions of the derivatives of `Ψ`
  have slice (t) (ht : t ∈ Icc (0 : ℝ) 1) : iteratedFDeriv ℝ j (fun x => Ψ (t, x)) x =
      (iteratedFDeriv ℝ j Ψ (t, x)).compContinuousLinearMap fun _ => ContinuousLinearMap.inr ℝ ℝ E := by
    have hz := hKW (⟨ht, hx⟩ : (t, x) ∈ Icc (0 : ℝ) 1 ×ˢ K)
    let g : ℝ × E → G := fun z => Ψ ((t, 0) + z)
    have eg : (fun x => Ψ (t, x)) = g ∘ (ContinuousLinearMap.inr ℝ ℝ E) := by funext y; simp [g]
    have oz : IsOpen ((fun z : ℝ × E => (t, (0 : E)) + z) ⁻¹' W) := hW.preimage (by fun_prop)
    have mz : ContinuousLinearMap.inr ℝ ℝ E x ∈ (fun z : ℝ × E => (t, (0 : E)) + z) ⁻¹' W := by simpa using hz
    have cg : ContDiffOn ℝ j g ((fun z : ℝ × E => (t, (0 : E)) + z) ⁻¹' W) :=
      (hΨ.of_le (by exact_mod_cast le_top)).comp (contDiff_const.add contDiff_id).contDiffOn fun z hz => hz
    have op : IsOpen (ContinuousLinearMap.inr ℝ ℝ E ⁻¹' ((fun z : ℝ × E => (t, (0 : E)) + z) ⁻¹' W)) := oz.preimage (ContinuousLinearMap.inr ℝ ℝ E).continuous
    have := (ContinuousLinearMap.inr ℝ ℝ E).iteratedFDerivWithin_comp_right cg oz.uniqueDiffOn op.uniqueDiffOn mz (i := j) le_rfl
    rw [iteratedFDerivWithin_of_isOpen j op mz, iteratedFDerivWithin_of_isOpen j oz mz] at this
    rw [eg, this]
    congr 1
    rw [iteratedFDeriv_comp_add_left]
    simp
  have zero : iteratedFDeriv ℝ j (fun x => Ψ (0, x)) x = 0 := by
    have : (fun x => Ψ (0, x)) = fun _ => 0 := funext h0
    rw [this]
    simp
  have mvt : ‖iteratedFDeriv ℝ j Ψ (τ, x) - iteratedFDeriv ℝ j Ψ (0, x)‖ ≤ |D j| * ‖(τ, x) - ((0 : ℝ), x)‖ := by
    refine (((convex_Icc (0 : ℝ) 1).prod (convex_singleton x))).norm_image_sub_le_of_norm_hasFDerivWithin_le (𝕜 := ℝ) (f := iteratedFDeriv ℝ j Ψ)
      (f' := fderiv ℝ (iteratedFDeriv ℝ j Ψ)) (fun z hz => ?_) (fun z hz => ?_) ⟨⟨le_rfl, zero_le_one⟩, rfl⟩ ⟨hτ, rfl⟩
    · obtain ⟨z1, z2⟩ := hz
      have hz : z ∈ Icc (0 : ℝ) 1 ×ˢ K := ⟨z1, by rw [show z.2 = x from z2]; exact hx⟩
      exact (((at' (hKW hz)).iteratedFDeriv_right (m := 1) (i := j) (by exact_mod_cast le_top)).differentiableAt one_ne_zero).hasFDerivAt.hasFDerivWithinAt
    · obtain ⟨z1, z2⟩ := hz
      have hz : z ∈ Icc (0 : ℝ) 1 ×ˢ K := ⟨z1, by rw [show z.2 = x from z2]; exact hx⟩
      rw [norm_fderiv_iteratedFDeriv]
      exact (hD j z hz).trans (le_abs_self _)
  have nτ : ‖(τ, x) - ((0 : ℝ), x)‖ = τ := by
    rw [Prod.mk_sub_mk, sub_self, sub_zero, Prod.norm_def, norm_zero, Real.norm_of_nonneg hτ.1, max_eq_left hτ.1]
  rw [nτ] at mvt
  have e : iteratedFDeriv ℝ j (fun x => Ψ (τ, x)) x =
      (iteratedFDeriv ℝ j Ψ (τ, x) - iteratedFDeriv ℝ j Ψ (0, x)).compContinuousLinearMap fun _ => ContinuousLinearMap.inr ℝ ℝ E := by
    have z := slice 0 ⟨le_rfl, zero_le_one⟩
    rw [zero] at z
    ext v
    have zv := congrArg (fun T => T v) z
    simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply] at zv
    rw [slice τ hτ, ContinuousMultilinearMap.compContinuousLinearMap_apply, ContinuousMultilinearMap.compContinuousLinearMap_apply,
      ContinuousMultilinearMap.sub_apply, ← zv]
    simp
  rw [e]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  have n1 : ∏ _i : Fin j, ‖ContinuousLinearMap.inr ℝ ℝ E‖ ≤ 1 := by
    rw [Finset.prod_const]; exact pow_le_one₀ (norm_nonneg _) (ContinuousLinearMap.norm_inr_le_one ℝ ℝ E)
  refine (mul_le_of_le_one_right (norm_nonneg _) n1).trans (mvt.trans (mul_le_mul_of_nonneg_right ?_ hτ.1))
  exact Finset.single_le_sum (f := fun j => |D j|) (fun _ _ => abs_nonneg _) (Finset.mem_range.mpr (by omega : j < n + 1))


theorem entries_sub_const (Y : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) (c : EuclideanSpace ℝ (Fin 3)) (w : Fin 6 → ℝ × ℝ → ℝ) :
    entries (jetOf fun x => Y x - c) w = entries (jetOf Y) w := by
  have e : fderiv ℝ (fun x => Y x - c) = fderiv ℝ Y := by funext x; exact fderiv_sub_const c
  funext p i
  rcases i with ⟨k, j⟩ | j
  · fin_cases j <;> simp [entries, jetOf, e]
  · rfl


end Steklov.Realization.Analytic.Jets
