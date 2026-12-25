module

public import SteklovLean.Realization.Finite.BridgeForceSource

@[expose] public section

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite.BridgeScale
set_option maxHeartbeats 1800000

def forceNumerator (χ : ℝ → ℝ) :=
  primitive (fun s => Real.cosh s ^ 2 * forceFlux χ s)

def forceW (χ : ℝ → ℝ) (s : ℝ) := forceNumerator χ s / Real.cosh s

theorem force_flux_smooth {χ : ℝ → ℝ} (hc : ContDiff ℝ ∞ χ) :
    ContDiff ℝ ∞ (forceFlux χ) := by
  apply primitive_smooth
  unfold forceSource
  fun_prop (disch := exact fun x => (Real.cosh_pos x).ne')

theorem force_W_smooth {χ : ℝ → ℝ} (hc : ContDiff ℝ ∞ χ) :
    ContDiff ℝ ∞ (forceW χ) := by
  have hf := force_flux_smooth hc
  have hn : ContDiff ℝ ∞ (forceNumerator χ) := by
    apply primitive_smooth
    fun_prop
  unfold forceW
  fun_prop (disch := exact fun x => (Real.cosh_pos x).ne')

theorem force_W_even {χ : ℝ → ℝ} (he : ∀ x, χ (-x) = χ x) (s : ℝ) :
    forceW χ (-s) = forceW χ s := by
  have h (x : ℝ) : forceFlux χ (-x) = -forceFlux χ x := by
    unfold forceFlux
    rw [primitive_reflect]
    simp only [forceSource,he,Real.cosh_neg]
  unfold forceW forceNumerator
  rw [primitive_reflect,Real.cosh_neg]
  simp only [Real.cosh_neg,h,mul_neg,primitive,intervalIntegral.integral_neg,neg_neg]

theorem force_W_deriv {χ : ℝ → ℝ} (hc : ContDiff ℝ ∞ χ) (s : ℝ) :
    HasDerivAt (forceW χ)
      (Real.cosh s * forceFlux χ s - Real.sinh s / Real.cosh s * forceW χ s) s := by
  have hf := (force_flux_smooth hc).continuous
  have h := primitive_deriv (f := fun s => Real.cosh s ^ 2 * forceFlux χ s) ((Real.continuous_cosh.pow 2).mul hf) s
  have hp := Real.cosh_pos s
  apply (h.div (Real.hasDerivAt_cosh s) hp.ne').congr_deriv
  unfold forceW forceNumerator
  field_simp


theorem force_W_tail {χ : ℝ → ℝ} (hc : ContDiff ℝ ∞ χ) (he : ∀ x, χ (-x) = χ x)
    (hs : tsupport χ ⊆ Ioo (-1) 1) (hm : 0 < forceMass χ) :
    ∃ c : ℝ, ∀ s : ℝ, 1 ≤ s →
      forceW χ s = (Real.sinh s + s / Real.cosh s)/(4*Real.pi) + c / Real.cosh s := by
  let g := fun x => (Real.sinh x * Real.cosh x + x)/(4*Real.pi)
  let f := fun s => Real.cosh s ^ 2 * forceFlux χ s
  have hf : Continuous f := (Real.continuous_cosh.pow 2).mul (force_flux_smooth hc).continuous
  refine ⟨forceNumerator χ 1 - g 1,?_⟩
  intro s h
  have hd (x : ℝ) (hx : x ∈ uIcc 1 s) : HasDerivAt g (f x) x := by
    rw [uIcc_of_le h] at hx
    apply ((((Real.hasDerivAt_sinh x).mul (Real.hasDerivAt_cosh x)).add
      (hasDerivAt_id' x)).div_const (4*Real.pi)).congr_deriv
    unfold f
    rw [force_flux_tail hc.continuous he hs hm hx.1]
    field_simp
    nlinarith [Real.cosh_sq_sub_sinh_sq x]
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hf.intervalIntegrable 1 s)
  have hn : forceNumerator χ s = forceNumerator χ 1 + (g s - g 1) := by
    rw [← hi]
    exact (intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable 0 1)
      (hf.intervalIntegrable 1 s)).symm
  unfold forceW
  rw [hn]
  unfold g
  have hp := Real.cosh_pos s
  field_simp
  ring

end SteklovLean.Realization.Finite.BridgeScale


