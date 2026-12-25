module

public import SteklovLean.Realization.Analytic.FilledScaledPatchC2Norm
public import SteklovLean.Realization.Analytic.HoleGlobalNativeStripLogRate

@[expose] public section

/-! For lem:lift: a bound for the scaled `C^{2,α}` patch norm at scale `h` bounds the function by `P` and
its first derivatives by `P / h`. At `h = R/4` the correction of the lift, for which `P` is of order
`R (1 + |log R|)²`, therefore has first derivatives of order `(1 + |log R|)²`. -/

noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Set

theorem filledScaledPatch_first_bounds {a h P : ℝ} {α : ℝ≥0} (E : FilledC2HolderJet a α)
    (D : Set (FilledCylinder a)) (hh : 0 < h) (hP : filledScaledPatchC2Norm h D E ≤ P)
    {p : FilledCylinder a} (hp : p ∈ D) :
    |values (E.val 0) p| ≤ P ∧ |values (E.val 1) p| ≤ P / h ∧ |values (E.val 2) p| ≤ P / h := by
  let V := fun (i : Fin 6) (n : ℕ) => ‖h ^ n • values (sourceRestriction D (E.val i))‖
  let H := fun i : Fin 6 => h ^ 2 * h ^ (α : ℝ) * ‖quotient (sourceRestriction D (E.val i))‖
  have hdef : filledScaledPatchC2Norm h D E =
      V 0 0 + V 1 1 + V 2 1 + V 3 2 + V 4 2 + V 5 2 + H 3 + H 4 + H 5 := rfl
  have hV (i : Fin 6) (n : ℕ) : 0 ≤ V i n := norm_nonneg _
  have hH (i : Fin 6) : 0 ≤ H i := by positivity
  have hpt (i : Fin 6) (n : ℕ) : h ^ n * |values (E.val i) p| ≤ V i n := by
    have := (h ^ n • values (sourceRestriction D (E.val i))).norm_coe_le_norm ⟨p, hp⟩
    rw [BoundedContinuousFunction.smul_apply, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (by positivity)] at this
    exact this
  have h0 := hpt 0 0
  have h1 := hpt 1 1
  have h2 := hpt 2 1
  rw [pow_zero, one_mul] at h0
  rw [pow_one] at h1 h2
  have hs : V 0 0 ≤ P ∧ V 1 1 ≤ P ∧ V 2 1 ≤ P := by
    refine ⟨?_, ?_, ?_⟩ <;>
    linarith [hV 0 0, hV 1 1, hV 2 1, hV 3 2, hV 4 2, hV 5 2, hH 3, hH 4, hH 5]
  refine ⟨h0.trans hs.1, ?_, ?_⟩
  · rw [le_div_iff₀ hh, mul_comm]; exact h1.trans hs.2.1
  · rw [le_div_iff₀ hh, mul_comm]; exact h2.trans hs.2.2

/-- The first-derivative bound at scale `h = R/4` for a patch norm of the size known for the lift. -/
theorem filledScaledPatch_log_bounds {a R P d δ L t b N : ℝ} {α : ℝ≥0} (E : FilledC2HolderJet a α)
    (D : Set (FilledCylinder a)) (hR : 0 < R)
    (hP : filledScaledPatchC2Norm (R / 4) D E ≤ holeGlobalNativeStripPatchBound α δ L d t b R N)
    (hC : holeGlobalNativeStripLogRateConstant α δ L d t b N ≤ P)
    {p : FilledCylinder a} (hp : p ∈ D) :
    |values (E.val 0) p| ≤ P * R * (1 + |Real.log R|) ^ 2 ∧
    |values (E.val 1) p| ≤ 4 * P * (1 + |Real.log R|) ^ 2 ∧
    |values (E.val 2) p| ≤ 4 * P * (1 + |Real.log R|) ^ 2 := by
  have h1 : holeGlobalNativeStripPatchBound α δ L d t b R N ≤ P * R * (1 + |Real.log R|) ^ 2 := by
    refine (le_abs_self _).trans ((abs_holeGlobalNativeStripPatchBound_le_log_rate α δ L d t b R N
      hR.le).trans ?_)
    gcongr
  have h := filledScaledPatch_first_bounds E D (by positivity) (hP.trans h1) hp
  have e : P * R * (1 + |Real.log R|) ^ 2 / (R / 4) = 4 * P * (1 + |Real.log R|) ^ 2 := by
    field_simp
  rwa [e] at h


end Steklov.Realization.Analytic
