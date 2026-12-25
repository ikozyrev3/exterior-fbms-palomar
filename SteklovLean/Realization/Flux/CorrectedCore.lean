module

public import SteklovLean.Realization.Finite.ScaledSurfaceChart
public import SteklovLean.Realization.Finite.UniformAuxiliaryChart
public import SteklovLean.Realization.Flux.CoreFlux

@[expose] public section

/-!
# The core of a corrected bridge

`corrected_close`: the auxiliary normal graph of a height `u` over a placed bridge `z ↦ p + L (Y z)`. If `|u| ≤ μ` and
`|Du| ≤ μ` in the parameters `(σ,φ)`, its differential differs from that of the bridge by the factor `Cμ/a` at most. For the
heights of the projected problem `μ = O⋆(τ²)`, so the factor is `O⋆(τ)`. The constants are universal.
-/

noncomputable section
open Set Filter Topology Metric Function
open scoped ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace SteklovLean.Realization.Flux
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.InitialError
  SteklovLean.Realization.Finite.BridgeCurvature SteklovLean.Realization.Finite.FreeBoundary
local notation "Plane" => ℝ × ℝ
local notation "E3" => ExteriorAmbient
local notation "Phase" => ExteriorAmbient × ExteriorAmbient
local notation "Ω" => articleSectionTwoAuxiliaryAmbientOmega

theorem corrected_close : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ {η : ℝ} {V : Set Phase} {β : Phase × ℝ → Phase},
    auxiliaryFlow η V β → ContDiffOn ℝ ∞ β (V ×ˢ ball (0 : ℝ) η) →
    ∀ {Φ : Plane → E3} {y : Plane} {a s μ : ℝ} {u : Plane → ℝ} {D : Set Plane} {u' : Plane →L[ℝ] ℝ},
      0 < a → a ≤ 1 → chartScale Φ y (a*Real.cosh y.1) 5 → |s| = 1 → HasFDerivWithinAt u u' D y → 1 ≤ ‖Φ y‖ →
      (Φ y,(Ω (Φ y))⁻¹ • s • unitCross (fderiv ℝ Φ y)) ∈ V → |u y| ≤ μ → (∀ v, |u' v| ≤ μ*‖v‖) → |u y| < η → μ ≤ c →
      ∃ G' : Plane →L[ℝ] E3,
        HasFDerivWithinAt (auxiliaryChartGraph β Φ (fun z => s • unitCross (fderiv ℝ Φ z)) u) G' D y ∧
        ∀ v, ‖G' v-fderiv ℝ Φ y v‖ ≤ C*(μ/a)*‖fderiv ℝ Φ y v‖ := by
  obtain ⟨c,C,hc,hC,main⟩ := chart_graph_differential
  refine ⟨c,C*131,hc,by positivity,?_⟩
  intro η V β fl smooth Φ y a s μ u D u' ha ha1 sc hs du r1 hp bu bu' hη hμ
  have c1 := Real.one_le_cosh y.1
  have R0 : 0 < a*Real.cosh y.1 := by positivity
  have aR : a ≤ a*Real.cosh y.1 := le_mul_of_one_le_right ha.le c1
  have μ0 : 0 ≤ μ := (abs_nonneg _).trans bu
  obtain ⟨n₁,n₂,n₃⟩ := chart_normal sc.smooth (sc.inj R0 (by norm_num))
  have dn := (n₁.differentiableAt one_ne_zero).hasFDerivAt.const_smul s
  have unit : ∀ᶠ z in 𝓝 y, ‖s • unitCross (fderiv ℝ Φ z)‖ = 1 := by
    filter_upwards [n₂] with z hz
    rw [norm_smul,Real.norm_eq_abs,hs,hz,one_mul]
  have orth : ∀ᶠ z in 𝓝 y, ∀ v, ⟪s • unitCross (fderiv ℝ Φ z),fderiv ℝ Φ z v⟫ = 0 := by
    filter_upwards [n₃] with z hz v
    rw [real_inner_smul_left,hz v,mul_zero]
  have bn := normal_derivative_le (n := fun z => s • unitCross (fderiv ℝ Φ z)) (m := a*Real.cosh y.1/5)
    (B := 5*(a*Real.cosh y.1)) (by positivity) sc.smooth sc.lower sc.second dn unit orth
  have K : 5*(a*Real.cosh y.1)/(a*Real.cosh y.1/5)^2 = 125/(a*Real.cosh y.1) := by field_simp; norm_num
  rw [K] at bn
  have bd (v : Plane) : |u' v| ≤ 5*μ/(a*Real.cosh y.1)*‖fderiv ℝ Φ y v‖ := by
    refine (bu' v).trans ?_
    have h := mul_le_mul_of_nonneg_left (sc.lower v) (show 0 ≤ 5*μ/(a*Real.cosh y.1) by positivity)
    refine le_trans (le_of_eq ?_) h
    field_simp
  obtain ⟨G',dG,cl⟩ := main fl smooth (sc.smooth.differentiableAt (by norm_num)).hasFDerivAt.hasFDerivWithinAt
    dn.hasFDerivWithinAt du r1 unit.self_of_nhds hp (by positivity) (by positivity) bn bd hη (bu.trans hμ)
  refine ⟨G',dG,fun v => (cl v).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))⟩
  have q : |u y| * (1+125/(a*Real.cosh y.1))+5*μ/(a*Real.cosh y.1) ≤ 131*(μ/a) := by
    have h₁ : 125/(a*Real.cosh y.1) ≤ 125/a := div_le_div_of_nonneg_left (by norm_num) ha aR
    have h₂ : 5*μ/(a*Real.cosh y.1) ≤ 5*μ/a := div_le_div_of_nonneg_left (by positivity) ha aR
    have h₃ : 1 ≤ 1/a := (one_le_div₀ ha).mpr ha1
    calc _ ≤ μ*(1/a+125/a)+5*μ/a := add_le_add (mul_le_mul bu (by linarith) (by positivity) μ0) h₂
      _ = 131*(μ/a) := by ring
  calc _ ≤ C*(131*(μ/a)) := mul_le_mul_of_nonneg_left q hC.le
    _ = C*131*(μ/a) := by ring

/-- Closeness to the catenoid survives a relative change of the differential, seen in the model frame. -/
theorem catClose.perturb {D D' : Plane →L[ℝ] E3} {a δ κ T : ℝ} {y : Plane} (ha : 0 < a) (hκ : 0 ≤ κ) (hδ : δ ≤ 1)
    (hT : Real.cosh y.1 ≤ T) (h : catClose D a δ y) (hD : ∀ v, ‖D' v-D v‖ ≤ κ*‖D v‖) : catClose D' a (δ+(T+1)*κ) y := by
  obtain ⟨n₁,n₂,-⟩ := cat_tangents y.1 y.2
  have key {v : Plane} {w : E3} (hw : ‖w‖ = Real.cosh y.1) (hv : ‖D v-a • w‖ ≤ a*δ) : ‖D' v-a • w‖ ≤ a*(δ+(T+1)*κ) := by
    have n : ‖D v‖ ≤ a*(T+1) := by
      have h₁ := norm_sub_norm_le (D v) (a • w)
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos ha,hw] at h₁
      have h₂ := mul_le_mul_of_nonneg_left hT ha.le
      have h₃ := mul_le_mul_of_nonneg_left hδ ha.le
      linarith
    have e : D' v-a • w = (D' v-D v)+(D v-a • w) := by abel
    rw [e]
    refine (norm_add_le _ _).trans ?_
    have := (hD v).trans (mul_le_mul_of_nonneg_left n hκ)
    linarith
  exact ⟨key n₁ h.1,key n₂ h.2⟩

end SteklovLean.Realization.Flux
