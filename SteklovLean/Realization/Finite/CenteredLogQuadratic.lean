module

public import SteklovLean.Realization.Finite.LogarithmicPoleGradientTail
public import SteklovLean.Realization.Finite.VariableShiftBounds

@[expose] public section

/-! Taylor estimates for the literal centered cylinder logarithm. -/

noncomputable section
open Set
namespace SteklovLean.Realization.Finite

def logStrip : Set (ℝ × ℝ) := Set.univ ×ˢ Set.Icc (-Real.pi) Real.pi

theorem logStrip_mem (p : ℝ × ℝ) : p ∈ logStrip ↔ |p.2| ≤ Real.pi := by
  simp [logStrip, abs_le]

theorem logStrip_convex : Convex ℝ logStrip :=
  convex_univ.prod (convex_Icc _ _)

theorem centeredLog_hessian_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ p ∈ logStrip,
      DifferentiableAt ℝ (fun q => fderiv ℝ smoothLogarithmicPoleCorrection q) p ∧
      ‖fderiv ℝ (fun q => fderiv ℝ smoothLogarithmicPoleCorrection q) p‖ ≤ C := by
  obtain ⟨C, hC, hb⟩ := exists_smoothLogarithmicPoleCorrection_global_iteratedFDeriv_two_bound
  refine ⟨C, hC, ?_⟩
  intro p hp
  have hs := smoothLogarithmicPoleCorrection_contDiffAt_physical_strip p
    ((logStrip_mem p).mp hp)
  refine ⟨(hs.fderiv_right (m := 1) (by simp)).differentiableAt (by norm_num), ?_⟩
  calc
    _ = ‖iteratedFDeriv ℝ 2 smoothLogarithmicPoleCorrection p‖ := by
      rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
    _ ≤ C := hb p ((logStrip_mem p).mp hp)

/-- The centered correction has a quadratic remainder and its gradient is
Lipschitz throughout the physical strip. The same constant works everywhere. -/
theorem centeredLog_quadratic_and_gradient_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ p : ℝ × ℝ, |p.2| ≤ Real.pi →
      |smoothLogarithmicPoleCorrection p| ≤ C * ‖p‖^2 ∧
      ‖fderiv ℝ smoothLogarithmicPoleCorrection p‖ ≤ C * ‖p‖ := by
  obtain ⟨C, hC, hb⟩ := centeredLog_hessian_bound
  have hd (p) (hp : p ∈ logStrip) :
      DifferentiableAt ℝ smoothLogarithmicPoleCorrection p :=
    (smoothLogarithmicPoleCorrection_contDiffAt_physical_strip p
      ((logStrip_mem p).mp hp)).differentiableAt (by simp)
  have hl (p) (hp : p ∈ logStrip) (q) (hq : q ∈ logStrip) :
      ‖fderiv ℝ smoothLogarithmicPoleCorrection p -
          fderiv ℝ smoothLogarithmicPoleCorrection q‖ ≤ C * ‖p-q‖ :=
    logStrip_convex.norm_image_sub_le_of_norm_fderiv_le
      (fun z hz => (hb z hz).1) (fun z hz => (hb z hz).2) hq hp
  have h0 : (0 : ℝ × ℝ) ∈ logStrip := (logStrip_mem _).mpr (by simp [Real.pi_pos.le])
  refine ⟨C, hC, ?_⟩
  intro p hp
  have hp' := (logStrip_mem p).mpr hp
  have ht := convex_taylor_remainder_bound logStrip_convex
    smoothLogarithmicPoleCorrection hd hC.le hl h0 hp'
  have hz : smoothLogarithmicPoleCorrection (0 : ℝ × ℝ) = 0 :=
    smoothLogarithmicPoleCorrection_zero
  have hz' : fderiv ℝ smoothLogarithmicPoleCorrection (0 : ℝ × ℝ) = 0 :=
    smoothLogarithmicPoleCorrection_hasFDerivAt_zero.fderiv
  constructor
  · simpa [hz, hz', Real.norm_eq_abs] using ht
  · simpa [hz'] using hl p hp' 0 h0


end SteklovLean.Realization.Finite


