module

public import SteklovLean.Realization.Finite.ArticleExactAuxiliaryNormalTube
public import SteklovLean.Realization.Finite.UniformAuxiliaryFlow
public import SteklovLean.Realization.Finite.UniformAuxiliaryImmersion

/-! This module is a part of a module of the full development: only the declarations needed for the main theorem are kept.
A name mentioned in a comment below and not declared in this repository belongs to the full development. -/
@[expose] public section

/-!
# Auxiliary normal graphs: a uniform threshold for the exterior side

In the collar `|x| < 2` the auxiliary metric is a product, so along a geodesic `log|γ|` is affine:
`log|exp_x(t n_A)| = log|x| + t⟨x,N⟩/|x|` (`collar_radius`). Hence the auxiliary graph of `u` stays in the closed exterior,
and touches the sphere only along the boundary, at every point with `|u| ≤ c` and `|u||⟨x,N⟩| < |x|-1`, with a universal
constant `c` (`uniform_graph_exterior`). The bound of the shape operator is expressed by the second fundamental form in
`shape_le`.
-/

noncomputable section
open Set Filter Metric Topology Function Bundle Manifold
open scoped ContDiff Manifold RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false
namespace SteklovLean.Realization.Finite.FreeBoundary
open HigherCodimensionImmersionCoordinates HigherCodimensionImmersionInducedMetric
open HigherCodimensionImmersionNormalProjection HigherCodimensionImmersionDifferentialInjective
local notation "Phase" => ExteriorAmbient × ExteriorAmbient
local notation "Ω" => articleSectionTwoAuxiliaryAmbientOmega

/-- Along a geodesic of the auxiliary metric inside the collar, `log|γ|²` is affine. -/
theorem collar_radius {γ : ℝ → Phase} {a : ℝ} (ha : 0 ≤ a)
    (col : ∀ s, |s| ≤ a → 1/2 < ‖(γ s).1‖ ∧ ‖(γ s).1‖ < 2)
    (flow : ∀ s, |s| ≤ a → HasDerivAt γ (articleSectionTwoAuxiliaryAmbientGeodesicSpray (γ s)) s) :
    ∀ t, |t| ≤ a → Real.log (‖(γ t).1‖^2) = Real.log (‖(γ 0).1‖^2)+t*(2*(⟪(γ 0).1,(γ 0).2⟫/‖(γ 0).1‖^2)) := by
  have mem {s : ℝ} : s ∈ closedBall (0 : ℝ) a ↔ |s| ≤ a := by rw [mem_closedBall,Real.dist_eq,sub_zero]
  have z : (0 : ℝ) ∈ closedBall (0 : ℝ) a := mem_closedBall_self ha
  let q : ℝ → ℝ := fun s => ⟪(γ s).1,(γ s).2⟫/‖(γ s).1‖^2
  have d₁ (s : ℝ) (hs : |s| ≤ a) : HasDerivAt (fun s => (γ s).1) (γ s).2 s := (flow s hs).fst
  have d₂ (s : ℝ) (hs : |s| ≤ a) : HasDerivAt (fun s => (γ s).2)
      ((‖(γ s).1‖⁻¹^2) • ((2*⟪(γ s).1,(γ s).2⟫) • (γ s).2-⟪(γ s).2,(γ s).2⟫ • (γ s).1)) s := by
    have : HasDerivAt (fun s => (γ s).2) (articleSectionTwoAuxiliaryAmbientGeodesicSpray (γ s)).2 s := (flow s hs).snd
    rwa [show (articleSectionTwoAuxiliaryAmbientGeodesicSpray (γ s)).2 =
      articleSectionTwoAuxiliaryAmbientGeodesicCoefficient ‖(γ s).1‖ •
        ((2*⟪(γ s).1,(γ s).2⟫) • (γ s).2-⟪(γ s).2,(γ s).2⟫ • (γ s).1) from rfl,
      articleSectionTwoAuxiliaryAmbientGeodesicCoefficient_eq_inv_sq_on_open_collar (col s hs).1 (col s hs).2] at this
  have dR (s : ℝ) (hs : |s| ≤ a) : HasDerivAt (fun s => ‖(γ s).1‖^2) (2*⟪(γ s).1,(γ s).2⟫) s := (d₁ s hs).norm_sq
  have pos (s : ℝ) (hs : |s| ≤ a) : 0 < ‖(γ s).1‖ := by linarith [(col s hs).1]
  have dq (s : ℝ) (hs : |s| ≤ a) : HasDerivAt q 0 s := by
    have h := ((d₁ s hs).inner ℝ (d₂ s hs)).div (dR s hs) (pow_ne_zero 2 (pos s hs).ne')
    refine h.congr_deriv ?_
    have p := (pos s hs).ne'
    rw [inner_smul_right,inner_sub_right,inner_smul_right,inner_smul_right,real_inner_self_eq_norm_sq (γ s).1]
    field_simp
    ring
  have cq (s : ℝ) (hs : |s| ≤ a) : q s = q 0 := by
    have := (convex_closedBall (0 : ℝ) a).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0)
      (fun x hx => (dq x (mem.mp hx)).hasDerivWithinAt) (fun x _ => by simp) z (mem.mpr hs)
    rw [zero_mul] at this
    exact sub_eq_zero.mp (norm_le_zero_iff.mp this)
  let g : ℝ → ℝ := fun s => Real.log (‖(γ s).1‖^2)-s*(2*q 0)
  have dg (s : ℝ) (hs : |s| ≤ a) : HasDerivAt g 0 s := by
    have h := ((dR s hs).log (pow_ne_zero 2 (pos s hs).ne')).sub ((hasDerivAt_id s).mul_const (2*q 0))
    refine h.congr_deriv ?_
    rw [← cq s hs]
    simp only [q]
    ring
  intro t ht
  have := (convex_closedBall (0 : ℝ) a).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0)
    (fun x hx => (dg x (mem.mp hx)).hasDerivWithinAt) (fun x _ => by simp) z (mem.mpr ht)
  rw [zero_mul] at this
  have e : g t = g 0 := sub_eq_zero.mp (norm_le_zero_iff.mp this)
  simp only [g,q] at e
  linarith

/-- **Short auxiliary geodesics from a point `x` of the exterior in a unit direction `n`.** They stay on the sphere if `x` is
on the sphere and `n` is tangent to it, and strictly outside if `|t||⟨x,n⟩| < |x|-1`. -/
theorem uniform_point_exterior : ∃ c : ℝ, 0 < c ∧ ∀ {η : ℝ} {V : Set Phase} {β : Phase × ℝ → Phase},
    auxiliaryFlow η V β → ∀ (x n : ExteriorAmbient) (t : ℝ), 1 ≤ ‖x‖ → ‖n‖ = 1 → (x,(Ω x)⁻¹ • n) ∈ V → |t| < η → |t| ≤ c →
      (‖x‖ = 1 → ⟪x,n⟫ = 0 → ‖(β ((x,(Ω x)⁻¹ • n),t)).1‖ = 1) ∧
      (|t| * |⟪x,n⟫| < ‖x‖-1 → 1 < ‖(β ((x,(Ω x)⁻¹ • n),t)).1‖) := by
  obtain ⟨c,C,hc,hC,flow⟩ := uniform_flow
  refine ⟨min c (1/(4*C)),by positivity,?_⟩
  intro η V β fl x n t r1 hn hp hη hle
  set z : Phase := (x,(Ω x)⁻¹ • n) with hz
  set r := ‖x‖ with hr
  have O0 : 0 < (Ω x)⁻¹ := inv_pos.mpr (articleSectionTwoAuxiliaryAmbientOmega_pos _)
  have z₂ : ‖z.2‖ ≤ 3 := by
    change ‖(Ω x)⁻¹ • n‖ ≤ 3
    rw [norm_smul,hn,mul_one,Real.norm_of_nonneg O0.le]
    exact inverse_multiplier_le r1
  have near (s : ℝ) (hs : |s| ≤ |t|) : ‖(β (z,s)).1-x‖ ≤ 1/4 := by
    have h := (flow fl z hp r1 z₂ s (hs.trans_lt hη) (hs.trans (hle.trans (min_le_left _ _)))).2
    have h₁ : C*|s| ≤ 1/4 := by
      calc C*|s| ≤ C*(1/(4*C)) := mul_le_mul_of_nonneg_left (hs.trans (hle.trans (min_le_right _ _))) hC.le
        _ = 1/4 := by field_simp
    exact (norm_fst_le (β (z,s)-z)).trans (h.trans h₁)
  have bounds (s : ℝ) (hs : |s| ≤ |t|) : r-1/4 ≤ ‖(β (z,s)).1‖ ∧ ‖(β (z,s)).1‖ ≤ r+1/4 := by
    have h := abs_le.mp ((abs_norm_sub_norm_le (β (z,s)).1 x).trans (near s hs))
    exact ⟨by linarith [h.1],by linarith [h.2]⟩
  rcases lt_or_ge (3/2) r with big | small
  · have h := (bounds t le_rfl).1
    exact ⟨fun e => by linarith,fun _ => by linarith⟩
  have mt {s : ℝ} (hs : |s| ≤ |t|) : s ∈ ball (0 : ℝ) η := by
    rw [mem_ball,Real.dist_eq,sub_zero]; exact hs.trans_lt hη
  have col := collar_radius (γ := fun s => β (z,s)) (abs_nonneg t)
    (fun s hs => ⟨by linarith [(bounds s hs).1],by linarith [(bounds s hs).2]⟩)
    (fun s hs => (fl.2.2.2 z hp s (mt hs)).2) t le_rfl
  simp only [fl.2.2.1 z hp] at col
  have r0 : 0 < r := by linarith
  have Oe : (Ω x)⁻¹ = r := by
    rw [articleSectionTwoAuxiliaryAmbientOmega_eq_sectionTwo_of_exterior r1,
      articleSectionTwoAuxiliaryOmegaProfile_eq_inv_of_le_two r0 (by linarith),inv_inv]
  have e₁ : ⟪z.1,z.2⟫/‖z.1‖^2 = ⟪x,n⟫/r := by
    change ⟪x,(Ω x)⁻¹ • n⟫/r^2 = _
    rw [inner_smul_right,Oe]
    field_simp
  have R0 : 0 < ‖(β (z,t)).1‖ := by linarith [(bounds t le_rfl).1]
  have col' : Real.log ‖(β (z,t)).1‖ = Real.log r+t*(⟪x,n⟫/r) := by
    rw [e₁,show ‖z.1‖ = r from rfl,Real.log_pow,Real.log_pow] at col
    push_cast at col
    linarith
  refine ⟨fun re o => ?_,fun s => ?_⟩
  · rw [o,re,Real.log_one,zero_div,mul_zero,add_zero] at col'
    rw [← Real.exp_log R0,col',Real.exp_zero]
  · have pos : 0 < Real.log ‖(β (z,t)).1‖ := by
      rw [col']
      have h₁ := Real.one_sub_inv_le_log_of_pos r0
      have h₂ : -(t*(⟪x,n⟫/r)) ≤ |t| * |⟪x,n⟫|/r := by
        refine (neg_le_abs _).trans (le_of_eq ?_)
        rw [abs_mul,abs_div,abs_of_pos r0,mul_div_assoc]
      have h₃ : |t| * |⟪x,n⟫|/r < (r-1)/r := div_lt_div_of_pos_right s r0
      have h₄ : (r-1)/r = 1-r⁻¹ := by field_simp
      linarith
    by_contra h
    linarith [Real.log_nonpos R0.le (not_lt.mp h)]


variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  {F : C2Immersion 3 (M := M) (𝓡∂ 2)}


end SteklovLean.Realization.Finite.FreeBoundary
