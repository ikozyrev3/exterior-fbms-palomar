module

public import SteklovLean.Realization.Finite.DoublingScaledCharts
public import SteklovLean.Realization.Finite.UniformAuxiliaryChart

@[expose] public section

/-!
# The size of the auxiliary normal graphs over a doubling

If a surface has charts with a constant `C` at a scale `R ≥ τ/4`, then the auxiliary normal graph of a function `u` with
`|u| ≤ cτ` and `|du| ≤ c` is immersed (`scaled_graph_immersion`). The number `c` depends only on `C`. By
`matched_doubling_charts` and `genusZero_doubling_charts` this holds on the doublings, with `c` chosen before `d`.
-/

noncomputable section
open Set Filter Metric Topology Function
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false
namespace SteklovLean.Realization.Finite.StackOuter
open InitialError FreeBoundary BridgeScale
local notation "Phase" => ExteriorAmbient × ExteriorAmbient
local notation "Plane" => ℝ × ℝ
local notation "Ω" => articleSectionTwoAuxiliaryAmbientOmega

/-- **Auxiliary normal graphs of height `cτ` are immersed** in a chart of scale `R ≥ τ/4`. -/
theorem scaled_chart_immersion {C : ℝ} (hC : 0 < C) : ∃ c : ℝ, 0 < c ∧
    ∀ {η : ℝ} {V : Set Phase} {β : Phase × ℝ → Phase}, auxiliaryFlow η V β → ContDiffOn ℝ ∞ β (V ×ˢ ball (0 : ℝ) η) →
    ∀ {Φ : Plane → ExteriorAmbient} {D : Set Plane} {y : Plane} {R τ : ℝ}, 0 < τ → τ ≤ 1 → τ/4 ≤ R → 1 ≤ ‖Φ y‖ →
      chartScale Φ y R C → ∀ {s : ℝ} {u : Plane → ℝ} {u' : Plane →L[ℝ] ℝ}, |s| = 1 → HasFDerivWithinAt u u' D y →
        (Φ y,(Ω (Φ y))⁻¹ • s • unitCross (fderiv ℝ Φ y)) ∈ V → (∀ v, |u' v| ≤ c*‖fderiv ℝ Φ y v‖) → |u y| < η →
        |u y| ≤ c*τ →
        ∃ G' : Plane →L[ℝ] ExteriorAmbient,
          HasFDerivWithinAt (auxiliaryChartGraph β Φ (fun z => s • unitCross (fderiv ℝ Φ z)) u) G' D y ∧
          Injective G' ∧ ∀ v, ‖G' v-fderiv ℝ Φ y v‖ ≤ 1/2*‖fderiv ℝ Φ y v‖ := by
  obtain ⟨c,hc,main⟩ := chart_graph_immersion
  refine ⟨c/(1+4*C^3),by positivity,?_⟩
  intro η V β fl smooth Φ D y R τ ht ht1 low ext sc s u u' hs du hp bu hη hle
  have R0 : 0 < R := by linarith
  obtain ⟨n₁,n₂,n₃⟩ := chart_normal sc.smooth (sc.inj R0 hC)
  have c1 : c/(1+4*C^3) ≤ c := div_le_self hc.le (by linarith [pow_pos hC 3])
  have K : C*R/(R/C)^2 = C^3/R := by field_simp
  refine main fl smooth (m := R/C) (B := C*R) (by positivity) (by positivity) sc.smooth sc.lower sc.second
    ((n₁.differentiableAt one_ne_zero).hasFDerivAt.const_smul s) ?_ ?_ du ext hp
    (fun v => (bu v).trans (mul_le_mul_of_nonneg_right c1 (norm_nonneg _))) hη ?_
  · filter_upwards [n₂] with z hz
    rw [norm_smul,Real.norm_eq_abs,hs,hz,one_mul]
  · filter_upwards [n₃] with z hz v
    rw [real_inner_smul_left,hz v,mul_zero]
  · rw [K]
    have h₁ : C^3/R ≤ 4*C^3/τ := by
      rw [div_le_div_iff₀ R0 ht]
      nlinarith [mul_le_mul_of_nonneg_left low (pow_pos hC 3).le]
    have h₂ : 1 ≤ 1/τ := (one_le_div₀ ht).mpr ht1
    calc |u y| * (1+C^3/R) ≤ (c/(1+4*C^3)*τ)*(1/τ+4*C^3/τ) :=
          mul_le_mul hle (by linarith) (by positivity) (by positivity)
      _ = c := by field_simp

/-- **Auxiliary normal graphs of height `cτ` are immersed** over a surface with charts at a scale `R ≥ τ/4`. -/
theorem scaled_graph_immersion {C : ℝ} (hC : 0 < C) : ∃ c : ℝ, 0 < c ∧
    ∀ {η : ℝ} {V : Set Phase} {β : Phase × ℝ → Phase}, auxiliaryFlow η V β → ContDiffOn ℝ ∞ β (V ×ˢ ball (0 : ℝ) η) →
    ∀ {M : Set ExteriorAmbient} {R : ExteriorAmbient → ℝ} {τ : ℝ}, 0 < τ → τ ≤ 1 → (∀ X ∈ M, 1 ≤ ‖X‖) →
      scaledCharts M R C → (∀ X ∈ M, τ/4 ≤ R X) → ∀ X ∈ M, ∃ Φ D y, surfaceChart M Φ D y ∧ Φ y = X ∧
        ∀ {s : ℝ} {u : Plane → ℝ} {u' : Plane →L[ℝ] ℝ}, |s| = 1 → HasFDerivWithinAt u u' D y →
          (X,(Ω X)⁻¹ • s • unitCross (fderiv ℝ Φ y)) ∈ V → (∀ v, |u' v| ≤ c*‖fderiv ℝ Φ y v‖) → |u y| < η →
          |u y| ≤ c*τ →
          ∃ G' : Plane →L[ℝ] ExteriorAmbient,
            HasFDerivWithinAt (auxiliaryChartGraph β Φ (fun z => s • unitCross (fderiv ℝ Φ z)) u) G' D y ∧
            Injective G' ∧ ∀ v, ‖G' v-fderiv ℝ Φ y v‖ ≤ 1/2*‖fderiv ℝ Φ y v‖ := by
  obtain ⟨c,hc,main⟩ := scaled_chart_immersion hC
  refine ⟨c,hc,?_⟩
  intro η V β fl smooth M R τ ht ht1 ext charts low X hX
  obtain ⟨Φ,D,y,ch,rfl,sc⟩ := charts X hX
  exact ⟨Φ,D,y,ch,rfl,main fl smooth ht ht1 (low _ hX) (ext _ hX) sc⟩

end SteklovLean.Realization.Finite.StackOuter
