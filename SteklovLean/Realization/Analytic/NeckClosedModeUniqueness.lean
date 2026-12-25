module

public import Mathlib.Topology.MetricSpace.HolderNorm
public import SteklovLean.Realization.Analytic.NeckHigherUniqueness

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace Steklov.Realization.Analytic.Holder
end Steklov.Realization.Analytic.Holder

@[expose] public section

/-! # Higher scalar uniqueness from actual closed derivative coordinates
No ordinary differentiability of a continuation at the endpoints, nor global
C² extension, is assumed. Only genuine interior derivatives are used by FTC.
-/
noncomputable section
namespace Steklov.Realization.Analytic.Neck
open Holder Set

def closedModeEnergy (k : ℝ) (F G : ℝ → ℝ) (t : ℝ) : ℝ :=
  G t^2+(k^2-2*neckPotential t)*F t^2

theorem continuous_closedModeEnergy (k : ℝ) {F G : ℝ → ℝ} (hF : Continuous F) (hG : Continuous G) :
    Continuous (closedModeEnergy k F G) := by
  have hp : Continuous neckPotential := continuous_iff_continuousAt.mpr fun t => (hasDerivAt_neckPotential t).continuousAt
  exact (hG.pow 2).add ((continuous_const.sub (continuous_const.mul hp)).mul (hF.pow 2))

theorem integral_closedModeEnergy_eq_zero {k S : ℝ} (hS : 0 < S) {F G H : ℝ → ℝ}
    (hF : Continuous F) (hG : Continuous G)
    (hdF : ∀ t ∈ Ioo (-S) S, HasDerivAt F (G t) t)
    (hdG : ∀ t ∈ Ioo (-S) S, HasDerivAt G (H t) t)
    (heq : ∀ t ∈ Ioo (-S) S, H t+(2*neckPotential t-k^2)*F t = 0)
    (hl : F (-S) = 0) (hr : F S = 0) :
    (∫ t in (-S)..S, closedModeEnergy k F G t) = 0 := by
  have hd : ∀ t ∈ Ioo (-S) S, HasDerivAt (fun x => F x*G x) (closedModeEnergy k F G t) t := by
    intro t ht
    apply ((hdF t ht).mul (hdG t ht)).congr_deriv
    have he := congrArg (fun x : ℝ => F t*x) (heq t ht)
    unfold closedModeEnergy
    nlinarith only [he]
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (show -S ≤ S by linarith)
    (hF.mul hG).continuousOn hd ((continuous_closedModeEnergy k hF hG).intervalIntegrable (-S) S)
  simpa only [Pi.mul_apply,hl,hr,zero_mul,sub_self] using hi

theorem closed_mode_zero_of_zero_boundary {k S : ℝ} (hk : 2 ≤ k) (hS : 0 < S) {F G H : ℝ → ℝ}
    (hF : Continuous F) (hG : Continuous G)
    (hdF : ∀ t ∈ Ioo (-S) S, HasDerivAt F (G t) t)
    (hdG : ∀ t ∈ Ioo (-S) S, HasDerivAt G (H t) t)
    (heq : ∀ t ∈ Ioo (-S) S, H t+(2*neckPotential t-k^2)*F t = 0)
    (hl : F (-S) = 0) (hr : F S = 0) : ∀ t ∈ Icc (-S) S, F t = 0 := by
  intro t ht
  by_contra hne
  have hpos : 0 < closedModeEnergy k F G t := by
    have hp := mul_pos (modeCoercivePotential_pos hk t) (sq_pos_of_ne_zero hne)
    unfold closedModeEnergy
    linarith [sq_nonneg (G t)]
  have hn (x : ℝ) : 0 ≤ closedModeEnergy k F G x :=
    add_nonneg (sq_nonneg _) (mul_nonneg (modeCoercivePotential_pos hk x).le (sq_nonneg _))
  have hstrict := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    (show -S < S by linarith) (continuous_const.continuousOn)
    (continuous_closedModeEnergy k hF hG).continuousOn
    (fun x (_ : x ∈ Ioc (-S) S) => hn x) ⟨t,ht,hpos⟩
  rw [integral_closedModeEnergy_eq_zero hS hF hG hdF hdG heq hl hr] at hstrict
  simp at hstrict

end Steklov.Realization.Analytic.Neck
