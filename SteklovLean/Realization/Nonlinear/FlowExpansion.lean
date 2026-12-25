module

public import SteklovLean.Realization.Finite.UniformAuxiliaryFlow
public import SteklovLean.Realization.Nonlinear.Hadamard

@[expose] public section

/-! **The auxiliary exponential map to second order**, for lem:nonlinear: the position of the auxiliary geodesic flow is `x + t v + t² B((x, v), t)` with `B` smooth on the whole domain of the flow.
Dividing by a scale `r`, the map `(y, v, t) ↦ r⁻¹ (β(P + r y, v, r t) - P) = y + t v + r t² B((P + r y, v), r t)` is smooth up to `r = 0` (`exists_expansion_scaled`). -/
noncomputable section
namespace Steklov.Realization.Nonlinear
open Set Filter Metric SteklovLean.Realization.Finite SteklovLean.Realization.Finite.FreeBoundary
open scoped Topology ContDiff
set_option autoImplicit false
local notation "Phase" => ExteriorAmbient × ExteriorAmbient

/-- **The second-order expansion of the auxiliary geodesics.** -/
theorem exists_flow_expansion {η : ℝ} {V : Set Phase} {β : Phase × ℝ → Phase} (fl : auxiliaryFlow η V β) (hβ : ContDiffOn ℝ ∞ β (V ×ˢ ball (0 : ℝ) η)) :
    ∃ B : Phase × ℝ → ExteriorAmbient, ContDiffOn ℝ ∞ B (V ×ˢ ball (0 : ℝ) η) ∧ ∀ z ∈ V, ∀ t ∈ ball (0 : ℝ) η, (β (z, t)).1 = z.1 + t • z.2 + t ^ 2 • B (z, t) := by
  have hg : ContDiffOn ℝ ∞ (fun q => (β q).1) (V ×ˢ ball (0 : ℝ) η) := contDiff_fst.comp_contDiffOn hβ
  obtain ⟨B, hB, e⟩ := exists_taylor_two fl.2.1 hg
  refine ⟨B, hB, fun z hz t ht => ?_⟩
  have h0 : (0 : ℝ) ∈ ball (0 : ℝ) η := mem_ball_self fl.1
  have d1 : HasDerivAt (fun s => (β (z, s)).1) z.2 0 := by
    have h := (hasFDerivAt_fst (𝕜 := ℝ) (p := β (z, 0))).comp_hasDerivAt (0 : ℝ) (fl.2.2.2 z hz 0 h0).2
    refine h.congr_deriv ?_
    rw [fl.2.2.1 z hz]
    rfl
  have d2 : HasDerivAt (fun s => (β (z, s)).1) (fderiv ℝ (fun q => (β q).1) (z, 0) (0, 1)) 0 := by
    have h1 : HasDerivAt (fun s : ℝ => (z, s)) ((0 : Phase), (1 : ℝ)) 0 := (hasDerivAt_const _ z).prodMk (hasDerivAt_id _)
    exact ((hg.contDiffAt ((fl.2.1.prod isOpen_ball).mem_nhds ⟨hz, h0⟩)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h1
  rw [e z hz t ht, ← d1.unique d2]
  simp only [fl.2.2.1 z hz]

/-- **The rescaled auxiliary exponential map is smooth up to the scale zero.** -/
theorem exists_expansion_scaled {η : ℝ} {V : Set Phase} {β : Phase × ℝ → Phase} (fl : auxiliaryFlow η V β) (hβ : ContDiffOn ℝ ∞ β (V ×ˢ ball (0 : ℝ) η)) :
    ∃ E : (ℝ × ExteriorAmbient) × Phase × ℝ → ExteriorAmbient,
      ContDiffOn ℝ ∞ E {q | (q.1.2 + q.1.1 • q.2.1.1, q.2.1.2) ∈ V ∧ q.1.1 * q.2.2 ∈ ball (0 : ℝ) η} ∧
      (∀ P y v t, E ((0, P), (y, v), t) = y + t • v) ∧
      ∀ r P y v t, (P + r • y, v) ∈ V → r * t ∈ ball (0 : ℝ) η → (β ((P + r • y, v), r * t)).1 = P + r • E ((r, P), (y, v), t) := by
  obtain ⟨B, hB, e⟩ := exists_flow_expansion fl hβ
  refine ⟨fun q => q.2.1.1 + q.2.2 • q.2.1.2 + (q.1.1 * q.2.2 ^ 2) • B ((q.1.2 + q.1.1 • q.2.1.1, q.2.1.2), q.1.1 * q.2.2), ?_, fun P y v t => by simp, fun r P y v t hz ht => ?_⟩
  · have m : ContDiff ℝ ∞ fun q : (ℝ × ExteriorAmbient) × Phase × ℝ => (((q.1.2 + q.1.1 • q.2.1.1, q.2.1.2), q.1.1 * q.2.2) : Phase × ℝ) := by fun_prop
    have k : ContDiff ℝ ∞ fun q : (ℝ × ExteriorAmbient) × Phase × ℝ => q.2.1.1 + q.2.2 • q.2.1.2 := by fun_prop
    have c : ContDiff ℝ ∞ fun q : (ℝ × ExteriorAmbient) × Phase × ℝ => q.1.1 * q.2.2 ^ 2 := by fun_prop
    exact k.contDiffOn.add (c.contDiffOn.smul (hB.comp m.contDiffOn fun q hq => ⟨hq.1, hq.2⟩))
  · rw [e _ hz _ ht]
    simp only [smul_add, smul_smul]
    rw [show r * (r * t ^ 2) = (r * t) ^ 2 by ring]
    abel


end Steklov.Realization.Nonlinear
