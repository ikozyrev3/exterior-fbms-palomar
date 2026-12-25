module

public import SteklovLean.Realization.Flux.CorrectedChart
public import SteklovLean.Realization.Flux.CurveFlux

@[expose] public section

/-!
# From a curve on a half tail to a circle

The flux through a curve `r = g(φ)` on a half ring of charts, on which the source vanishes, is the flux through the circle `r = R'`.
-/

noncomputable section
open Set Filter Topology Metric Function MeasureTheory
open scoped ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace SteklovLean.Realization.Flux
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.InitialError
open SteklovLean.Realization.Finite.StackOuter SteklovLean.Realization.Finite.FreeBoundary
local notation "Plane" => ℝ × ℝ
local notation "Phase" => ExteriorAmbient × ExteriorAmbient
local notation "E3" => ExteriorAmbient

theorem flatRadius_polar {r : ℝ} (hr : 0 ≤ r) (φ : ℝ) : flatRadius (r • cutNormal φ) = r := by
  have e : flatRadius (r • cutNormal φ)^2 = r^2 := by
    rw [flatRadius_sq]
    change (r*Real.cos φ)^2+(r*Real.sin φ)^2 = r^2
    linear_combination r^2*Real.sin_sq_add_cos_sq φ
  exact (sq_eq_sq₀ (Real.sqrt_nonneg _) hr).mp e

theorem halfPlane_nhds {x : Plane} (h : 0 < x.1) : halfPlane ∈ 𝓝 x := by
  filter_upwards [(continuous_fst.continuousAt (x := x)).eventually_const_lt h] with y hy using hy.le

variable {M : Set E3} {β : Phase × ℝ → Phase} {ν : E3 → E3} {R w : E3 → ℝ}

theorem smallGraph.circle (g : smallGraph M β ν R w) (hR : ∀ X ∈ M, 0 < R X) {q : E3 → ℝ} (eq : sourceEq M β ν R w q)
    {K : E3 → E3} (hK : killing K) (tan : ∀ X, ⟪K X,X⟫ = 0) {S : Plane → E3} {r₁ r₂ R' : ℝ} (h₁ : 0 < r₁) (h₂ : R' < r₂)
    (ch : ∀ y ∈ halfPlane ∩ ring r₁ r₂, chartedAt M S halfPlane y ∧ q (S y) = 0)
    (sph : ∀ y ∈ halfPlane ∩ ring r₁ r₂, y.1 = 0 → ‖S y‖ = 1) {c : ℝ → ℝ} (hc : ContDiff ℝ 2 c)
    (low : ∀ φ ∈ Icc (-(Real.pi/2)) (Real.pi/2), r₁ < c φ ∧ c φ < R') :
    curveFlux K (graphOver β ν w ∘ S) halfPlane c (Real.pi/2) =
      ∫ φ in (-(Real.pi/2))..(Real.pi/2), edgeForm K (graphOver β ν w ∘ S) halfPlane (cutVelocity R' φ) (R' • cutNormal φ) := by
  let W := halfPlane ∩ ring r₁ r₂
  let Γ := graphOver β ν w ∘ S
  have uH : UniqueDiffOn ℝ halfPlane := uniqueDiffOn_convex halfPlane_convex halfPlane_fat
  have dW {x : Plane} (hx : x ∈ W) : fderivWithin ℝ Γ W x = fderivWithin ℝ Γ halfPlane x :=
    fderivWithin_inter ((ring_open r₁ r₂).mem_nhds hx.2)
  have cos0 {φ : ℝ} (hφ : φ ∈ Icc (-(Real.pi/2)) (Real.pi/2)) : 0 ≤ Real.cos φ := Real.cos_nonneg_of_mem_Icc hφ
  have mem {φ r : ℝ} (hφ : φ ∈ Icc (-(Real.pi/2)) (Real.pi/2)) (hr : r ∈ Icc (c φ) R') : r • cutNormal φ ∈ W := by
    have r0 : r₁ < r := (low φ hφ).1.trans_le hr.1
    refine ⟨mul_nonneg (h₁.trans r0).le (cos0 hφ),?_,?_⟩ <;> rw [flatRadius_polar (h₁.trans r0).le]
    · exact r0
    · exact hr.2.trans_lt h₂
  have strip : stripIn W c R' (Real.pi/2) := by
    refine ⟨hc,fun φ hφ => ⟨h₁.trans (low φ hφ).1,(low φ hφ).2⟩,fun φ hφ r hr => mem hφ hr,fun φ hφ r hr => ?_⟩
    have m := mem (Ioo_subset_Icc_self hφ) (Ioo_subset_Icc_self hr)
    refine mem_interior_iff_mem_nhds.mpr (inter_mem (halfPlane_nhds ?_) ((ring_open r₁ r₂).mem_nhds m.2))
    exact mul_pos (h₁.trans ((low φ (Ioo_subset_Icc_self hφ)).1.trans hr.1)) (Real.cos_pos_of_mem_Ioo hφ)
  have key := annulus_half hK tan (Φ := Γ) (uH.inter (ring_open r₁ r₂)) (fun x hx => (g.at (ch x hx).1).1.mono inter_subset_left)
    (fun x hx => by rw [dW hx]; exact (g.at (ch x hx).1).2.1)
    (fun x hx => g.minimal hR eq (ch x (interior_subset hx)).1 (interior_mono inter_subset_left hx) (ch x (interior_subset hx)).2)
    strip (fun φ hφ r hr => ?_)
  · have ev (φ : ℝ) (hφ : φ ∈ uIcc (-(Real.pi/2)) (Real.pi/2)) : φ ∈ Icc (-(Real.pi/2)) (Real.pi/2) := by
      rwa [uIcc_of_le (by linarith [Real.pi_pos])] at hφ
    refine Eq.trans ?_ (key.symm.trans ?_)
    · refine intervalIntegral.integral_congr fun φ hφ => ?_
      have m := mem (ev φ hφ) (left_mem_Icc.mpr (low φ (ev φ hφ)).2.le)
      have d : fderivWithin ℝ Γ (halfPlane ∩ ring r₁ r₂) (c φ • cutNormal φ) = fderivWithin ℝ (graphOver β ν w ∘ S) halfPlane (c φ • cutNormal φ) := dW m
      simp only [curveForm]
      rw [d]
    · refine intervalIntegral.integral_congr fun φ hφ => ?_
      have m := mem (ev φ hφ) (right_mem_Icc.mpr (low φ (ev φ hφ)).2.le)
      have d : fderivWithin ℝ Γ (halfPlane ∩ ring r₁ r₂) (R' • cutNormal φ) = fderivWithin ℝ (graphOver β ν w ∘ S) halfPlane (R' • cutNormal φ) := dW m
      simp only [cutDensity]
      rw [d]; rfl
  · have hφ' : φ ∈ Icc (-(Real.pi/2)) (Real.pi/2) := by rcases hφ with rfl | rfl <;> constructor <;> linarith [Real.pi_pos]
    have m := mem hφ' hr
    have c0 : Real.cos φ = 0 := by rcases hφ with rfl | rfl <;> simp
    have x0 : (r • cutNormal φ).1 = 0 := by change r*Real.cos φ = 0; rw [c0,mul_zero]
    obtain ⟨n,v,hv⟩ := (g.at (ch _ m).1).2.2 (sph _ m x0)
    refine ⟨n,?_,v,by rw [dW m]; exact hv⟩
    rw [dW m,real_inner_comm]
    refine g.edge_line (ch _ m).1 ?_
    have t : Tendsto (fun t : ℝ => r • cutNormal φ+t • cutNormal φ) (𝓝 0) (𝓝 (r • cutNormal φ)) := by
      have : Continuous fun t : ℝ => r • cutNormal φ+t • cutNormal φ := by fun_prop
      simpa using this.tendsto 0
    filter_upwards [t.eventually ((ring_open r₁ r₂).mem_nhds m.2)] with t ht
    have z : (r • cutNormal φ+t • cutNormal φ).1 = 0 := by
      change r*Real.cos φ+t*Real.cos φ = 0; rw [c0]; ring
    have m' : r • cutNormal φ+t • cutNormal φ ∈ W := ⟨z.ge,ht⟩
    exact ⟨m'.1,(ch _ m').1,sph _ m' z⟩

end SteklovLean.Realization.Flux
