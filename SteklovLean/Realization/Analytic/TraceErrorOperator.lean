module

public import Mathlib.Analysis.Normed.Operator.Mul
public import Mathlib.Analysis.Normed.Operator.Prod

@[expose] public section

/-! For lem:sheet: errors that are given for each datum separately, by their values, form one bounded operator. The error
is determined by its values, so it depends linearly on the datum as soon as the values do. -/

noncomputable section
namespace Steklov.Realization.Analytic

/-- `ev` reads the values of an element of the trace space `Y`. -/
theorem exists_errorOperator {X Y P : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] (ev : Y →ₗ[ℝ] (P → ℝ)) (hev : Function.Injective ev) (e : X → P → ℝ)
    (hlin : ∀ (c : ℝ) (f f' : X), e (c • f + f') = c • e f + e f') {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ f, ∃ V : Y, ‖V‖ ≤ M * ‖f‖ ∧ ev V = e f) :
    ∃ T : X →L[ℝ] Y, ‖T‖ ≤ M ∧ ∀ f, ev (T f) = e f := by
  choose V hV hr using h
  have hcomb (c : ℝ) (f f' : X) : V (c • f + f') = c • V f + V f' := by
    apply hev
    rw [hr, hlin, map_add, map_smul, hr, hr]
  have h0 : V 0 = 0 := by
    have h1 := hV 0
    rw [norm_zero, mul_zero] at h1
    exact norm_le_zero_iff.mp h1
  let L : X →ₗ[ℝ] Y :=
    { toFun := V
      map_add' := fun f f' => by simpa using hcomb 1 f f'
      map_smul' := fun c f => by simpa [h0] using hcomb c f 0 }
  exact ⟨L.mkContinuous M hV, L.mkContinuous_norm_le hM hV, hr⟩


end Steklov.Realization.Analytic
