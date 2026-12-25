module

public import SteklovLean.Realization.Finite.DoublingSlope
public import SteklovLean.Realization.Finite.DoublingThreshold

@[expose] public section

/-!
# Auxiliary normal graphs over a doubling: immersion and exterior side together

`scaled_auxiliary_graph`: over a surface `M` with charts of constant `C` at a scale `R ≥ τ/4` and with
`|⟨X,N⟩| ≤ (K/τ)(|X|-1)` for its normals, the auxiliary normal graph of `u` with `|u| ≤ cτ`, `|du| ≤ c` is immersed, stays on
the sphere over the points of the sphere, and is strictly outside the ball over all other points. The number `c` depends only
on `C` and `K`. The hypotheses are the conclusions of `matched_doubling_charts` and `matched_slope` (`γ ≥ 1`), and of
`genusZero_doubling_charts` and `genusZero_slope`.
-/

noncomputable section
open Set Filter Metric Topology Function
open scoped ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false
namespace SteklovLean.Realization.Finite.StackOuter
open InitialError FreeBoundary BridgeScale
local notation "Phase" => ExteriorAmbient × ExteriorAmbient
local notation "Plane" => ℝ × ℝ
local notation "Ω" => articleSectionTwoAuxiliaryAmbientOmega

/-- A vector orthogonal to the tangent plane of a chart is a normal of the set. -/
theorem _root_.SteklovLean.Realization.Finite.InitialError.surfaceChart.normal {M : Set ExteriorAmbient}
    {Φ : Plane → ExteriorAmbient} {D : Set Plane} {y : Plane}
    (h : surfaceChart M Φ D y) {N : ExteriorAmbient} (hN : ∀ v, ⟪N,fderiv ℝ Φ y v⟫ = 0) : normalAt M (Φ y) N := by
  have d := (h.smooth.differentiableAt (by simp)).hasFDerivAt
  have emb := LinearMap.isClosedEmbedding_of_injective (f := (fderiv ℝ Φ y).toLinearMap) (LinearMap.ker_eq_bot.mpr h.inj)
  have rev : (fun z => z-y) =O[𝓝 y] fun z => Φ z-Φ y := (d.isTheta_sub emb.isInducing).isBigO_symm
  have o : (fun z => ⟪Φ z-Φ y,N⟫) =o[𝓝 y] fun z => z-y := by
    have h₁ := (innerSL ℝ N).isBigO_comp (fun z => Φ z-Φ y-fderiv ℝ Φ y (z-y)) (𝓝 y)
    refine (h₁.trans_isLittleO d.isLittleO).congr_left fun z => ?_
    change ⟪N,Φ z-Φ y-fderiv ℝ Φ y (z-y)⟫ = _
    rw [inner_sub_right,hN,sub_zero,real_inner_comm]
  unfold normalAt
  rw [← h.nhds,Asymptotics.isLittleO_map]
  exact (o.trans_isBigO rev).mono nhdsWithin_le_nhds

/-- **Auxiliary normal graphs of height `cτ`** are immersed and lie on the correct side of the sphere. -/
theorem scaled_auxiliary_graph {C K : ℝ} (hC : 0 < C) (hK : 0 < K) : ∃ c : ℝ, 0 < c ∧
    ∀ {η : ℝ} {V : Set Phase} {β : Phase × ℝ → Phase}, auxiliaryFlow η V β → ContDiffOn ℝ ∞ β (V ×ˢ ball (0 : ℝ) η) →
    ∀ {M : Set ExteriorAmbient} {R : ExteriorAmbient → ℝ} {τ : ℝ}, 0 < τ → τ ≤ 1 → (∀ X ∈ M, 1 ≤ ‖X‖) →
      scaledCharts M R C → (∀ X ∈ M, τ/4 ≤ R X) → (∀ X ∈ M, slopeAt M X (K/τ)) →
      ∀ X ∈ M, ∃ Φ D y, surfaceChart M Φ D y ∧ Φ y = X ∧
        ∀ {s : ℝ} {u : Plane → ℝ} {u' : Plane →L[ℝ] ℝ}, |s| = 1 → HasFDerivWithinAt u u' D y →
          (X,(Ω X)⁻¹ • s • unitCross (fderiv ℝ Φ y)) ∈ V → (∀ v, |u' v| ≤ c*‖fderiv ℝ Φ y v‖) → |u y| < η →
          |u y| ≤ c*τ →
          let Γ := auxiliaryChartGraph β Φ (fun z => s • unitCross (fderiv ℝ Φ z)) u
          (∃ G' : Plane →L[ℝ] ExteriorAmbient, HasFDerivWithinAt Γ G' D y ∧ Injective G' ∧
            ∀ v, ‖G' v-fderiv ℝ Φ y v‖ ≤ 1/2*‖fderiv ℝ Φ y v‖) ∧
          (‖X‖ = 1 → ‖Γ y‖ = 1) ∧ (1 < ‖X‖ → 1 < ‖Γ y‖) := by
  obtain ⟨c₁,hc₁,imm⟩ := scaled_graph_immersion hC
  obtain ⟨c₂,hc₂,side⟩ := slope_exterior hK
  refine ⟨min c₁ c₂,by positivity,?_⟩
  intro η V β fl smooth M R τ ht ht1 ext charts low sl X hX
  obtain ⟨Φ,D,y,ch,rfl,main⟩ := imm fl smooth ht ht1 ext charts low X hX
  refine ⟨Φ,D,y,ch,rfl,?_⟩
  intro s u u' hs du hp bu hη hle Γ
  obtain ⟨_,n₂,n₃⟩ := chart_normal ch.smooth ch.inj
  refine ⟨main hs du hp (fun v => (bu v).trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg _))) hη
    (hle.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) ht.le)),?_⟩
  refine side fl ht ht1 (ext _ hX) (sl _ hX) (ch.normal fun v => ?_) ?_ hp hη
    (hle.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) ht.le))
  · rw [real_inner_smul_left,n₃.self_of_nhds v,mul_zero]
  · rw [norm_smul,Real.norm_eq_abs,hs,n₂.self_of_nhds,one_mul]

end SteklovLean.Realization.Finite.StackOuter
