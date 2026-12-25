module

public import SteklovLean.Realization.Analytic.NeckClosedZeroUniqueness
public import SteklovLean.Realization.Analytic.NeckCompatibleProjectedUniqueness
public import SteklovLean.Realization.Analytic.NeckCompatibleZeroGauge
public import SteklovLean.Realization.Analytic.NeckPoissonCompatibleCorrectionOperator
public import SteklovLean.Realization.Analytic.NeckZeroUniqueness

@[expose] public section

/-! Uniqueness on the neck including the radial mode: a height with the allowed first-mode sources, zero gauges and zero end values
vanishes if `Z♯(S) ≠ 0`, in particular on every long neck. No condition on the radial mean is imposed. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Neck
open Holder Interface Set
local instance localInstance_119fb4f4_1 : Fact (0 < 2*Real.pi) := ⟨by positivity⟩

/-- The radial equation with zero end values on the closed neck. -/
theorem closed_zero_zero_of_zero_boundary {S : ℝ} (hS : 0 < S) (hnon : sharpField S ≠ 0) {F G H : ℝ → ℝ}
    (hF : Continuous F) (hG : Continuous G) (hdF : ∀ t ∈ Ioo (-S) S, HasDerivAt F (G t) t)
    (hdG : ∀ t ∈ Ioo (-S) S, HasDerivAt G (H t) t) (heq : ∀ t ∈ Ioo (-S) S, H t+2*neckPotential t*F t = 0)
    (hl : F (-S) = 0) (hr : F S = 0) : ∀ t ∈ Icc (-S) S, F t = 0 := by
  have h1 := closed_zero_homogeneous_representation hS.le hF hG hdF hdG heq (t := -S) ⟨le_rfl,by linarith⟩
  have h2 := closed_zero_homogeneous_representation hS.le hF hG hdF hdG heq (t := S) ⟨by linarith,le_rfl⟩
  have hodd : zeroField (-S) = -zeroField S := Real.tanh_neg S
  have heven : sharpField (-S) = sharpField S := by simp [sharpField,Real.tanh_neg]
  rw [hl,hodd,heven] at h1
  rw [hr] at h2
  have hF0 : F 0 = 0 := (mul_eq_zero.mp (show F 0*sharpField S = 0 by linarith)).resolve_right hnon
  have hG0 : G 0 = 0 := (mul_eq_zero.mp (show G 0*zeroField S = 0 by linarith)).resolve_right (zeroField_pos hS).ne'
  exact closed_zero_zero_of_zero_waist hS.le hF hG hdF hdG heq hF0 hG0

/-- **Zero data**: sources in the first modes, zero gauges and zero end values force the height and the sources to vanish. -/
theorem compatible_zero_of_zero_data (χ : ForceProfileCutoff) {S : ℝ} {hS0 : 0 ≤ S} (hS : 1 < S) (hnon : sharpField S ≠ 0)
    {α : ℝ≥0} (U : NeckC2HolderJet hS0 α) (a b : ℝ)
    (heq : ∀ t : Icc (-S) S, t.val ∈ Ioo (-S) S → ∀ θ,
      neckCompatibleJacobiSlice U t θ = fullCoreSource χ t.val*realCirclePair (2*Real.pi) 1 a b θ)
    (hgauge : ∀ sine : Bool, neckMomentContinuation hS0 U.val.1 sine 1 0 = 0)
    (hl : ∀ θ, values U.val.1 (cylinderEndpoint (zero_lt_one.trans hS) false,θ) = 0)
    (hr : ∀ θ, values U.val.1 (cylinderEndpoint (zero_lt_one.trans hS) true,θ) = 0) :
    a = 0 ∧ b = 0 ∧ U = 0 := by
  have hSp := zero_lt_one.trans hS
  have h := closed_zero_zero_of_zero_boundary hSp hnon (continuous_neckMomentContinuation hS0 U.val.1 false 0)
    (continuous_neckMomentContinuation hS0 U.val.2.1 false 0) (fun t ht => neckC2HolderJet_moment_first U false 0 ht)
    (fun t ht => neckC2HolderJet_moment_second U false 0 ht) (by
      intro t ht
      let x : Icc (-S) S := ⟨t,ht.1.le,ht.2.le⟩
      have hJ := neckCompatibleJacobiSlice_moment U x false 0
      have hP := neckCompatibleJacobiSlice_zero_source_moment U x (fullCoreSource χ t) a b (heq x ht)
      norm_num only [Nat.cast_zero,zero_pow (by norm_num : (2 : ℕ) ≠ 0),sub_zero] at hJ
      rw [hP] at hJ
      exact hJ.symm)
    (neckMomentContinuation_endpoint_zero hSp U.val.1 false hl false 0)
    (neckMomentContinuation_endpoint_zero hSp U.val.1 true hr false 0)
  refine compatibleProjected_zero_of_zero_boundary χ hS U a b heq (fun t => ?_) hgauge hl hr
  rw [← neckMomentContinuation_on_interval hS0 U.val.1 false 0 t]
  exact h t.val t.property

end Steklov.Realization.Analytic.Neck
