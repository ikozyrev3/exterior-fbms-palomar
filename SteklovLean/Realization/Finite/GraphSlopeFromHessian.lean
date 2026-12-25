module

public import SteklovLean.Realization.Finite.ShiftNormAlgebra

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
open Set
open scoped RealInnerProductSpace
namespace SteklovLean.Realization.Finite
local notation "P" => EuclideanSpace ℝ (Fin 2)
local instance slopeDualGroup : NormedAddCommGroup (P →L[ℝ] ℝ) := inferInstance
local instance slopeDualSpace : NormedSpace ℝ (P →L[ℝ] ℝ) := inferInstance
local instance slopeHessGroup : NormedAddCommGroup (P →L[ℝ] P →L[ℝ] ℝ) := inferInstance
local instance slopeHessSpace : NormedSpace ℝ (P →L[ℝ] P →L[ℝ] ℝ) := inferInstance

/-- A centered field on a convex open patch is controlled by the full
scaled norm of its actual derivative. The diameter supplies the value bound. -/
theorem scaledHolder_from_centered_derivative
    {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {S : Set E} (ho : IsOpen S) (hc : Convex ℝ S) {p : E} (hp : p ∈ S)
    {a r H : ℝ} (ha : 0 < a) (ha1 : a < 1) (hr : 0 < r) (hH : 0 ≤ H)
    (hd : ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ 2*r)
    (f : E → F) (hf : DifferentiableOn ℝ f S) (hf0 : f p = 0)
    {k : ℕ} (hDf : ScaledHolder.MemScaledHolder S k a r (fderiv ℝ f))
    (hDfN : ScaledHolder.scaledHolderNorm S k a r (fderiv ℝ f) ≤ H) :
    ScaledHolder.MemScaledHolder S (k+1) a r f ∧
      ScaledHolder.scaledHolderNorm S (k+1) a r f ≤ 3*H*r := by
  letI : NormedAddCommGroup (E →L[ℝ] F) := inferInstance
  letI : NormedSpace ℝ (E →L[ℝ] F) := inferInstance
  have heq : EqOn (fderivWithin ℝ f S) (fderiv ℝ f) S :=
    fun x hx => fderivWithin_of_isOpen ho hx
  have hval (x) (hx : x ∈ S) : ‖fderiv ℝ f x‖ ≤ H := by
    have hh := (ScaledHolder.ofReal_norm_le_eSupNormOn S (fderiv ℝ f) x hx).trans
      (by simpa only [ScaledHolder.eSupNormOn_jet_zero] using
        (ScaledHolder.eSupNormOn_le_eScaledHolderNorm S k a r (fderiv ℝ f)))
    have ht := ENNReal.toReal_mono hDf.2.2.2.2.ne hh
    exact (by simpa only [ENNReal.toReal_ofReal (norm_nonneg _), ScaledHolder.scaledHolderNorm]
      using ht : ‖fderiv ℝ f x‖ ≤ ScaledHolder.scaledHolderNorm S k a r (fderiv ℝ f)).trans hDfN
  have hfval (x) (hx : x ∈ S) : ‖f x‖ ≤ 2*H*r := by
    have hh := hc.norm_image_sub_le_of_norm_fderiv_le
      (fun z hz => (hf z hz).differentiableAt (ho.mem_nhds hz)) hval hp hx
    rw [hf0, sub_zero] at hh
    have hx' := hd x hx p hp
    rw [dist_eq_norm] at hx'
    exact hh.trans (by nlinarith only [mul_le_mul_of_nonneg_left hx' hH])
  have hmD := hDf.congr heq.symm
  have hnD : ScaledHolder.scaledHolderNorm S k a r (fderivWithin ℝ f S) ≤ H := by
    unfold ScaledHolder.scaledHolderNorm
    rw [ScaledHolder.eScaledHolderNorm_congr S k a r heq]
    exact hDfN
  obtain ⟨hm, hn⟩ := ScaledHolder.scaledHolder_succ_bound ho.uniqueDiffOn ha ha1 hr hf
    (by positivity : 0 ≤ 2*H*r) (by positivity : 0 ≤ r*H) hfval hmD
    (mul_le_mul_of_nonneg_left hnD hr.le)
  exact ⟨hm, hn.trans_eq (by ring)⟩


end SteklovLean.Realization.Finite


