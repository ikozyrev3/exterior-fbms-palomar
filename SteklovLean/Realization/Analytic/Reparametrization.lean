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

/-! **prop:operator, changes of coordinates.** The identifications move the cuts and rectify the neck ends by maps `id + η` of relative size `ε`. Composition with
such a map changes the normalized operator and the conormals by `C K^N ε`. -/
noncomputable section
open Set Metric
open scoped ContDiff
namespace Steklov.Realization.Analytic.Jets

/-- **Composition with a map close to the identity** costs one derivative: `‖g ∘ (id + η) - g‖_{C^j} ≤ C ‖g‖_{C^{j+1}} ‖η‖_{C^j}`. -/
theorem reparam_close {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (G : Type) [NormedAddCommGroup G] [NormedSpace ℝ G] (g : E → G) (η : E → E) (K ε : ℝ) (D D' : Set E), IsOpen D → IsOpen D' →
      Convex ℝ D' → D ⊆ D' → (∀ v ∈ D, v + η v ∈ D') → ContDiffOn ℝ (j + 1 : ℕ) g D' → (∀ i ≤ j + 1, ∀ x ∈ D', ‖iteratedFDeriv ℝ i g x‖ ≤ K) →
      ContDiffOn ℝ j η D → (∀ i ≤ j, ∀ v ∈ D, ‖iteratedFDeriv ℝ i η v‖ ≤ ε) → 0 ≤ K → 0 ≤ ε → ε ≤ 1 →
      ContDiffOn ℝ j (fun v => g (v + η v) - g v) D ∧ ∀ i ≤ j, ∀ v ∈ D, ‖iteratedFDeriv ℝ i (fun v => g (v + η v) - g v) v‖ ≤ C * K * ε := by
  -- the values
  have base {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] {g : E → G} {η : E → E} {K ε : ℝ} {D D' : Set E} (oD' : IsOpen D') (cD' : Convex ℝ D')
      (hDD : D ⊆ D') (hm : ∀ v ∈ D, v + η v ∈ D') {n : ℕ} (hn : 1 ≤ n) (sg : ContDiffOn ℝ n g D') (bg : ∀ i ≤ n, ∀ x ∈ D', ‖iteratedFDeriv ℝ i g x‖ ≤ K)
      (bη : ∀ v ∈ D, ‖η v‖ ≤ ε) (hK : 0 ≤ K) : ∀ v ∈ D, ‖g (v + η v) - g v‖ ≤ K * ε := fun v hv => by
    have := cD'.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := g) (C := K)
      (fun x hx => (sg.contDiffAt (oD'.mem_nhds hx)).differentiableAt (by exact_mod_cast (by omega : n ≠ 0)))
      (fun x hx => by rw [← norm_iteratedFDeriv_one]; exact bg 1 hn x hx) (hDD hv) (hm v hv)
    rw [add_sub_cancel_left] at this
    exact this.trans (mul_le_mul_of_nonneg_left (bη v hv) hK)
  have map {η : E → E} {D D' : Set E} {n : ℕ} (sη : ContDiffOn ℝ n η D) : ContDiffOn ℝ n (fun v => v + η v) D := contDiffOn_id.add sη
  induction j with
  | zero =>
    refine ⟨1, zero_le_one, fun G _ _ g η K ε D D' oD oD' cD' hDD hm sg bg sη bη hK hε hε1 => ⟨?_, fun i hi v hv => ?_⟩⟩
    · exact ((sg.of_le (by norm_num)).comp (map (D' := D') sη) hm).sub ((sg.of_le (by norm_num)).mono hDD)
    · obtain rfl : i = 0 := by omega
      rw [norm_iteratedFDeriv_zero, one_mul]
      exact base oD' cD' hDD hm le_rfl sg bg (fun v hv => by simpa using bη 0 le_rfl v hv) hK v hv
  | succ j ih =>
    obtain ⟨C, hC, h⟩ := ih
    refine ⟨1 + C + 2 ^ j * (j.factorial * 2 ^ j), by positivity, fun G _ _ g η K ε D D' oD oD' cD' hDD hm sg bg sη bη hK hε hε1 => ?_⟩
    have sφ := map (D' := D') sη
    have s1 : ContDiffOn ℝ (j + 1 : ℕ) (fun v => g (v + η v) - g v) D :=
      ((sg.of_le (by exact_mod_cast Nat.le_succ _)).comp sφ hm).sub ((sg.of_le (by exact_mod_cast Nat.le_succ _)).mono hDD)
    refine ⟨s1, fun i hi v hv => ?_⟩
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · rw [norm_iteratedFDeriv_zero]
      refine (base oD' cD' hDD hm (by omega) sg bg (fun v hv => by simpa using bη 0 (Nat.zero_le _) v hv) hK v hv).trans ?_
      have : 0 ≤ (C + 2 ^ j * (j.factorial * 2 ^ j)) * (K * ε) := by positivity
      linarith
    obtain ⟨i, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
    have hij : i ≤ j := by omega
    -- the derivative of the difference
    let g' := fderiv ℝ g
    have sg' : ContDiffOn ℝ (j + 1 : ℕ) g' D' := sg.fderiv_of_isOpen oD' (by exact_mod_cast le_rfl)
    have bg' : ∀ i ≤ j + 1, ∀ x ∈ D', ‖iteratedFDeriv ℝ i g' x‖ ≤ K := fun i hi x hx => by rw [norm_iteratedFDeriv_fderiv]; exact bg (i + 1) (by omega) x hx
    have sη' : ContDiffOn ℝ j (fderiv ℝ η) D := sη.fderiv_of_isOpen oD (by exact_mod_cast le_rfl)
    have bη' : ∀ i ≤ j, ∀ v ∈ D, ‖iteratedFDeriv ℝ i (fderiv ℝ η) v‖ ≤ ε := fun i hi x hx => by rw [norm_iteratedFDeriv_fderiv]; exact bη (i + 1) (by omega) x hx
    have sηj : ContDiffOn ℝ j η D := sη.of_le (by exact_mod_cast Nat.le_succ _)
    have sφj := map (D' := D') sηj
    let A := fun v => g' (v + η v) - g' v
    let B := fun v => (g' (v + η v)).comp (fderiv ℝ η v)
    have eq : ∀ x ∈ D, fderiv ℝ (fun v => g (v + η v) - g v) x = A x + B x := fun x hx => by
      have d1 : HasFDerivAt η (fderiv ℝ η x) x := ((sη.contDiffAt (oD.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
      have d2 {y} (hy : y ∈ D') : HasFDerivAt g (g' y) y := ((sg.contDiffAt (oD'.mem_nhds hy)).differentiableAt (by simp)).hasFDerivAt
      have d3 : HasFDerivAt (fun v => v + η v) (ContinuousLinearMap.id ℝ E + fderiv ℝ η x) x := (hasFDerivAt_id x).add d1
      have d4 := ((d2 (hm x hx)).comp x d3).sub (d2 (hDD hx))
      refine (d4.fderiv).trans ?_
      simp only [A, B, ContinuousLinearMap.comp_add, ContinuousLinearMap.comp_id]
      abel
    obtain ⟨sA, bA⟩ := h _ g' η K ε D D' oD oD' cD' hDD hm sg' bg' sηj (fun i hi => bη i (by omega)) hK hε hε1
    have sc : ContDiffOn ℝ j (fun v => g' (v + η v)) D := (sg'.of_le (by exact_mod_cast Nat.le_succ _)).comp sφj hm
    have sB : ContDiffOn ℝ j B D := sc.clm_comp sη'
    -- the outer factor of the second term
    have bc : ∀ k ≤ j, ‖iteratedFDerivWithin ℝ k (fun v => g' (v + η v)) D v‖ ≤ j.factorial * K * 2 ^ j := fun k hk => by
      have := norm_iteratedFDerivWithin_comp_le (n := k) (sg'.of_le (by exact_mod_cast (by omega : k ≤ j + 1))) (sφj.of_le (by exact_mod_cast hk)) le_rfl
        oD'.uniqueDiffOn oD.uniqueDiffOn hm hv (C := K) (D := 2) (fun l hl => by rw [iteratedFDerivWithin_of_isOpen l oD' (hm v hv)]; exact bg' l (by omega) _ (hm v hv))
        fun l h1 hl => by
          rw [iteratedFDerivWithin_of_isOpen l oD hv]
          have e : iteratedFDeriv ℝ l (fun v => v + η v) v = iteratedFDeriv ℝ l (fun v => v) v + iteratedFDeriv ℝ l η v :=
            iteratedFDeriv_add_apply contDiffAt_id ((sηj.contDiffAt (oD.mem_nhds hv)).of_le (by exact_mod_cast (hl.trans hk)))
          have n1 : ‖iteratedFDeriv ℝ l (fun v : E => v) v‖ ≤ 1 := by
            have := affine_jets (0 : E) zero_le_one v l h1
            simpa only [zero_add, one_smul, one_pow] using this
          rw [e]
          refine (norm_add_le _ _).trans ?_
          have := bη l (by omega) v hv
          have := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) h1
          linarith
      refine this.trans ?_
      have f1 : (k.factorial : ℝ) ≤ j.factorial := by exact_mod_cast Nat.factorial_le hk
      have f2 : (2 : ℝ) ^ k ≤ 2 ^ j := pow_le_pow_right₀ (by norm_num) hk
      gcongr
    have bB : ‖iteratedFDerivWithin ℝ i B D v‖ ≤ 2 ^ j * (j.factorial * 2 ^ j) * K * ε := by
      have := (ContinuousLinearMap.compL ℝ E E G).norm_iteratedFDerivWithin_le_of_bilinear_of_le_one sc sη' oD.uniqueDiffOn hv (n := i) (by exact_mod_cast hij)
        (ContinuousLinearMap.norm_compL_le ℝ E E G)
      refine this.trans ?_
      calc _ ≤ ∑ k ∈ Finset.range (i + 1), (i.choose k : ℝ) * (j.factorial * K * 2 ^ j) * ε := by
            refine Finset.sum_le_sum fun k hk => ?_
            have hk' : k ≤ i := by simpa [Nat.lt_succ_iff] using hk
            refine mul_le_mul (mul_le_mul_of_nonneg_left (bc k (hk'.trans hij)) (by positivity)) ?_ (norm_nonneg _) (by positivity)
            rw [iteratedFDerivWithin_of_isOpen _ oD hv]; exact bη' _ (by omega) v hv
        _ = 2 ^ i * (j.factorial * K * 2 ^ j) * ε := by
            rw [← Finset.sum_mul, ← Finset.sum_mul]
            congr 2
            exact_mod_cast Nat.sum_range_choose i
        _ ≤ 2 ^ j * (j.factorial * K * 2 ^ j) * ε := by
            have := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hij
            gcongr
        _ = _ := by ring
    rw [iteratedFDerivWithin_of_isOpen i oD hv] at bB
    rw [← norm_iteratedFDeriv_fderiv, ((Filter.eventuallyEq_of_mem (oD.mem_nhds hv) eq).iteratedFDeriv ℝ i).eq_of_nhds]
    have e : iteratedFDeriv ℝ i (fun x => A x + B x) v = iteratedFDeriv ℝ i A v + iteratedFDeriv ℝ i B v :=
      iteratedFDeriv_add_apply ((sA.contDiffAt (oD.mem_nhds hv)).of_le (by exact_mod_cast hij)) ((sB.contDiffAt (oD.mem_nhds hv)).of_le (by exact_mod_cast hij))
    rw [e]
    refine (norm_add_le _ _).trans ((add_le_add (bA i hij v hv) bB).trans ?_)
    have : 0 ≤ K * ε := by positivity
    linarith


end Steklov.Realization.Analytic.Jets
