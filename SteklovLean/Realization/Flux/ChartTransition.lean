module

public import SteklovLean.Realization.Finite.UniformAuxiliaryChart
public import SteklovLean.Realization.Flux.AnnulusFlux

@[expose] public section

/-!
# From the bridge chart to the graph chart

The horizontal position of the point `(σ,φ)` of a bridge is `rad(σ,φ)(cos φ,sin φ)`. In the tail the bridge is a graph `Φ₂` over
this position, `Φ₁ = Φ₂ ∘ T` with `T = polarMap rad`; `d = 1` on the upper and `d = -1` on the lower tail.

* `graph_transition`: the auxiliary graphs of corresponding heights satisfy `Γ₁ = Γ₂ ∘ T`;
* `curve_transition`: the flux densities along `σ = const` agree up to the sign `d`;
* `cap_flux`: the flux through the two ends of the core is the sum of the fluxes through the two cuts `r = R`.
-/

noncomputable section
open Set Filter Topology Metric Function MeasureTheory intervalIntegral
open scoped ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace SteklovLean.Realization.Flux
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.InitialError
  SteklovLean.Realization.Finite.StackOuter SteklovLean.Realization.Finite.FreeBoundary
local notation "Plane" => ℝ × ℝ
local notation "E3" => ExteriorAmbient
local notation "Phase" => ExteriorAmbient × ExteriorAmbient
local notation "Ω" => articleSectionTwoAuxiliaryAmbientOmega

/-- The horizontal position with radius `rad` and angle `φ`. -/
def polarMap (rad : Plane → ℝ) (y : Plane) : Plane := rad y • cutNormal y.2

theorem polarMap_deriv {rad : Plane → ℝ} {y : Plane} (h : DifferentiableAt ℝ rad y) :
    HasFDerivAt (polarMap rad) (fderiv ℝ (polarMap rad) y) y ∧
    fderiv ℝ (polarMap rad) y (1,0) = fderiv ℝ rad y (1,0) • cutNormal y.2 ∧
    fderiv ℝ (polarMap rad) y (0,1) = fderiv ℝ rad y (0,1) • cutNormal y.2+rad y • ((-Real.sin y.2,Real.cos y.2) : Plane) ∧
    planeDet (fderiv ℝ (polarMap rad) y) = rad y*fderiv ℝ rad y (1,0) := by
  have dn : HasFDerivAt (fun z : Plane => cutNormal z.2)
      ((ContinuousLinearMap.toSpanSingleton ℝ ((-Real.sin y.2,Real.cos y.2) : Plane)).comp (ContinuousLinearMap.snd ℝ ℝ ℝ)) y :=
    ((Real.hasDerivAt_cos y.2).prodMk (Real.hasDerivAt_sin y.2)).hasFDerivAt.comp y hasFDerivAt_snd
  have d := h.hasFDerivAt.smul dn
  have e : fderiv ℝ (polarMap rad) y = _ := d.fderiv
  have a₁ : fderiv ℝ (polarMap rad) y (1,0) = fderiv ℝ rad y (1,0) • cutNormal y.2 := by rw [e]; simp
  have a₂ : fderiv ℝ (polarMap rad) y (0,1) = fderiv ℝ rad y (0,1) • cutNormal y.2+
      rad y • ((-Real.sin y.2,Real.cos y.2) : Plane) := by
    rw [e]; simp [add_comm]
  refine ⟨d.differentiableAt.hasFDerivAt,a₁,a₂,?_⟩
  unfold planeDet
  rw [a₁,a₂]
  simp only [cutNormal,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  linear_combination rad y*fderiv ℝ rad y (1,0)*Real.sin_sq_add_cos_sq y.2

/-- **Auxiliary graphs in two charts.** The normals `s₁ N₁` and `s₂ N₂` agree when `s₁ d = s₂`. -/
theorem graph_transition {β : Phase × ℝ → Phase} {Φ₁ Φ₂ : Plane → E3} {T : Plane → Plane} {u₁ u₂ : Plane → ℝ} {s₁ s₂ d : ℝ}
    {y : Plane} (e : Φ₁ =ᶠ[𝓝 y] Φ₂ ∘ T) (hT : DifferentiableAt ℝ T y) (hΦ : DifferentiableAt ℝ Φ₂ (T y)) (hd : |d| = 1)
    (det : 0 < d*planeDet (fderiv ℝ T y)) (hs : s₁*d = s₂) (hu : u₁ y = u₂ (T y)) :
    auxiliaryChartGraph β Φ₁ (fun z => s₁ • unitCross (fderiv ℝ Φ₁ z)) u₁ y =
      auxiliaryChartGraph β Φ₂ (fun z => s₂ • unitCross (fderiv ℝ Φ₂ z)) u₂ (T y) := by
  have e₁ : Φ₁ y = Φ₂ (T y) := e.self_of_nhds
  have e₂ : unitCross (fderiv ℝ Φ₁ y) = d • unitCross (fderiv ℝ Φ₂ (T y)) := by
    rw [e.fderiv_eq,fderiv_comp y hΦ hT,unitCross_comp _ hd det]
  change (β ((Φ₁ y,(Ω (Φ₁ y))⁻¹ • s₁ • unitCross (fderiv ℝ Φ₁ y)),u₁ y)).1 =
    (β ((Φ₂ (T y),(Ω (Φ₂ (T y)))⁻¹ • s₂ • unitCross (fderiv ℝ Φ₂ (T y))),u₂ (T y))).1
  rw [e₁,e₂,hu,smul_smul s₁ d,hs]

/-- **The flux densities along `σ = const`.** -/
theorem curve_transition {K : E3 → E3} {Γ₁ Γ₂ : Plane → E3} {W₁ W₂ : Set Plane} {rad : Plane → ℝ} {σ φ d : ℝ}
    (u₁ : UniqueDiffWithinAt ℝ W₁ (σ,φ)) (mem : ((σ,φ) : Plane) ∈ W₁) (hr : DifferentiableAt ℝ rad (σ,φ))
    (e : ∀ᶠ z in 𝓝[W₁] ((σ,φ) : Plane), polarMap rad z ∈ W₂ ∧ Γ₁ z = Γ₂ (polarMap rad z))
    (h₂ : DifferentiableWithinAt ℝ Γ₂ W₂ (polarMap rad (σ,φ))) (hd : |d| = 1)
    (det : 0 < d*(rad (σ,φ)*fderiv ℝ rad (σ,φ) (1,0))) :
    coreForm K Γ₁ (fderivWithin ℝ Γ₁ W₁) (0,1) (σ,φ) =
      d*curveForm K Γ₂ (fderivWithin ℝ Γ₂ W₂) (fun t => rad (σ,t)) φ := by
  obtain ⟨dT,-,t₂,dt⟩ := polarMap_deriv hr
  have dT' : HasFDerivWithinAt (polarMap rad) (fderiv ℝ (polarMap rad) (σ,φ)) (W₁ ∩ polarMap rad ⁻¹' W₂) (σ,φ) := dT.hasFDerivWithinAt
  have c := (h₂.hasFDerivWithinAt.comp (σ,φ) dT' fun z hz => hz.2)
  have nh : W₁ ∩ polarMap rad ⁻¹' W₂ ∈ 𝓝[W₁] ((σ,φ) : Plane) := by
    filter_upwards [self_mem_nhdsWithin,e] with z a b using ⟨a,b.1⟩
  have at0 := e.self_of_nhdsWithin mem
  have c' : HasFDerivWithinAt Γ₁ ((fderivWithin ℝ Γ₂ W₂ (polarMap rad (σ,φ))).comp (fderiv ℝ (polarMap rad) (σ,φ))) W₁ (σ,φ) :=
    (c.mono_of_mem_nhdsWithin nh).congr_of_eventuallyEq (e.mono fun z hz => hz.2) at0.2
  have dr : deriv (fun t => rad (σ,t)) φ = fderiv ℝ rad (σ,φ) (0,1) :=
    (HasFDerivAt.comp_hasDerivAt φ hr.hasFDerivAt ((hasDerivAt_const φ σ).prodMk (hasDerivAt_id' φ))).deriv
  unfold coreForm curveForm
  rw [c'.fderivWithin u₁,unitCross_comp _ hd (by rw [dt]; exact det),ContinuousLinearMap.comp_apply,t₂,dr,at0.2,cross_smul_right,
    inner_smul_right]
  rfl

/-- **The flux through the ends of a core equals the flux through the two cuts.** The functions `radᵤ` and `radₗ` are the
horizontal radii near the two ends. -/
theorem cap_flux {K : E3 → E3} {Γ Γᵤ Γₗ : Plane → E3} {W Wᵤ Wₗ : Set Plane} {rad : Plane → ℝ} {S R p : ℝ}
    (hp : 0 ≤ p) (up : ∀ φ ∈ Icc (-p) p, coreForm K Γ (fderivWithin ℝ Γ W) (0,1) (S,φ) =
      1*curveForm K Γᵤ (fderivWithin ℝ Γᵤ Wᵤ) (fun t => rad (S,t)) φ)
    (lo : ∀ φ ∈ Icc (-p) p, coreForm K Γ (fderivWithin ℝ Γ W) (0,1) (-S,φ) =
      -1*curveForm K Γₗ (fderivWithin ℝ Γₗ Wₗ) (fun t => rad (-S,t)) φ)
    (cu : ∫ φ in (-p)..p, cutDensity K Γᵤ Wᵤ R φ =
      ∫ φ in (-p)..p, curveForm K Γᵤ (fderivWithin ℝ Γᵤ Wᵤ) (fun t => rad (S,t)) φ)
    (cl : ∫ φ in (-p)..p, cutDensity K Γₗ Wₗ R φ =
      ∫ φ in (-p)..p, curveForm K Γₗ (fderivWithin ℝ Γₗ Wₗ) (fun t => rad (-S,t)) φ) :
    cutFlux K Γᵤ Wᵤ R (-p) p+cutFlux K Γₗ Wₗ R (-p) p = endFlux K Γ (fderivWithin ℝ Γ W) (-S) S p := by
  have le : -p ≤ p := by linarith
  have h₁ : ∫ φ in (-p)..p, coreForm K Γ (fderivWithin ℝ Γ W) (0,1) (S,φ) =
      ∫ φ in (-p)..p, curveForm K Γᵤ (fderivWithin ℝ Γᵤ Wᵤ) (fun t => rad (S,t)) φ := integral_congr fun φ hφ => by
    rw [uIcc_of_le le] at hφ
    simpa using up φ hφ
  have h₂ : ∫ φ in (-p)..p, coreForm K Γ (fderivWithin ℝ Γ W) (0,1) (-S,φ) =
      -∫ φ in (-p)..p, curveForm K Γₗ (fderivWithin ℝ Γₗ Wₗ) (fun t => rad (-S,t)) φ := by
    rw [← intervalIntegral.integral_neg]
    refine integral_congr fun φ hφ => ?_
    rw [uIcc_of_le le] at hφ
    simpa using lo φ hφ
  unfold endFlux cutFlux
  rw [cu,cl,h₁,h₂,sub_neg_eq_add]

end SteklovLean.Realization.Flux
