module

public import SteklovLean.Realization.Flux.TotalCurvature

@[expose] public section

/-! # The density `|A|² dA` under a change of parameters -/

noncomputable section
set_option autoImplicit false
open Set Topology Filter Metric Function
open scoped ContDiff RealInnerProductSpace
namespace SteklovLean.Realization.Assembly
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.InitialError
  SteklovLean.Realization.Finite.StackOuter SteklovLean.Realization.Finite.FreeBoundary SteklovLean.Realization.Finite.AnnulusGraph
  SteklovLean.Realization.Flux.EndDecay

local notation "E3" => ExteriorAmbient
local notation "Plane" => ℝ × ℝ

/-- The density as a function of the coefficients of the two fundamental forms. -/
def formDensity (E F G l n m : ℝ) : ℝ := (traceForm E F G l n m^2-2*((l*n-m^2)/(E*G-F^2)))*Real.sqrt (E*G-F^2)

/-- The transformation rule of the density. -/
theorem formDensity_change {E F G l n m : ℝ} (a b c d : ℝ) (hg : E*G-F^2 ≠ 0) (hd : a*d-b*c ≠ 0) :
    formDensity (a^2*E+2*a*b*F+b^2*G) (a*c*E+(a*d+b*c)*F+b*d*G) (c^2*E+2*c*d*F+d^2*G)
      (a^2*l+2*a*b*m+b^2*n) (c^2*l+2*c*d*m+d^2*n) (a*c*l+(a*d+b*c)*m+b*d*n) = |a*d-b*c| * formDensity E F G l n m := by
  have g : (a^2*E+2*a*b*F+b^2*G)*(c^2*E+2*c*d*F+d^2*G)-(a*c*E+(a*d+b*c)*F+b*d*G)^2 = (a*d-b*c)^2*(E*G-F^2) := by ring
  have t : traceForm (a^2*E+2*a*b*F+b^2*G) (a*c*E+(a*d+b*c)*F+b*d*G) (c^2*E+2*c*d*F+d^2*G)
      (a^2*l+2*a*b*m+b^2*n) (c^2*l+2*c*d*m+d^2*n) (a*c*l+(a*d+b*c)*m+b*d*n) = traceForm E F G l n m := by
    unfold traceForm
    rw [g,div_eq_div_iff (mul_ne_zero (pow_ne_zero 2 hd) hg) hg]
    ring
  have k : ((a^2*l+2*a*b*m+b^2*n)*(c^2*l+2*c*d*m+d^2*n)-(a*c*l+(a*d+b*c)*m+b*d*n)^2)/((a*d-b*c)^2*(E*G-F^2)) = (l*n-m^2)/(E*G-F^2) := by
    rw [div_eq_div_iff (mul_ne_zero (pow_ne_zero 2 hd) hg) hg]
    ring
  unfold formDensity
  rw [t,g,k,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq_eq_abs]
  ring

/-- The density of the first derivative `D` and the second derivative `B` with respect to a unit normal `N`. -/
def normalDensity (N : E3) (D : Plane →L[ℝ] E3) (B : Plane →L[ℝ] Plane →L[ℝ] E3) : ℝ :=
  formDensity ⟪D (1,0),D (1,0)⟫ ⟪D (1,0),D (0,1)⟫ ⟪D (0,1),D (0,1)⟫ ⟪N,B (1,0) (1,0)⟫ ⟪N,B (0,1) (0,1)⟫ ⟪N,B (1,0) (0,1)⟫

theorem jetDensity_eq (D : Plane →L[ℝ] E3) (B : Plane →L[ℝ] Plane →L[ℝ] E3) : jetDensity D B = normalDensity (unitCross D) D B := rfl

theorem normalDensity_neg (N : E3) (D : Plane →L[ℝ] E3) (B : Plane →L[ℝ] Plane →L[ℝ] E3) :
    normalDensity (-N) D B = normalDensity N D B := by
  unfold normalDensity formDensity traceForm
  simp only [inner_neg_left]
  ring

/-- A unit normal of an immersed plane is the normalized cross product up to the sign. -/
theorem unit_normal_sign {D : Plane →L[ℝ] E3} (inj : Injective D) {N : E3} (n₁ : ‖N‖ = 1) (n₂ : ∀ v, ⟪N,D v⟫ = 0) :
    unitCross D = N ∨ unitCross D = -N := by
  have n₀ : N ≠ 0 := by intro h; rw [h,norm_zero] at n₁; norm_num at n₁
  have u₀ := unitCross_norm inj
  have : Fact (Module.finrank ℝ E3 = 2+1) := ⟨by simp⟩
  have le : LinearMap.range D.toLinearMap ≤ (ℝ ∙ N)ᗮ := by
    rintro _ ⟨v,rfl⟩
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.mpr (n₂ v)
  have eq := Submodule.eq_of_le_of_finrank_eq le (by
    rw [LinearMap.finrank_range_of_inj inj,Submodule.finrank_orthogonal_span_singleton (n := 2) n₀]
    simp)
  have m : unitCross D ∈ (LinearMap.range D.toLinearMap)ᗮ := by
    rw [Submodule.mem_orthogonal]
    rintro _ ⟨v,rfl⟩
    exact unitCross_orthogonal D v
  rw [eq,Submodule.orthogonal_orthogonal] at m
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp m
  rw [← hc,norm_smul,n₁,mul_one,Real.norm_eq_abs] at u₀
  rcases eq_or_eq_neg_of_abs_eq u₀ with h | h
  · left; rw [← hc,h,one_smul]
  · right; rw [← hc,h,neg_one_smul]

/-- The density does not depend on the choice of the unit normal. -/
theorem jetDensity_normal {D : Plane →L[ℝ] E3} (inj : Injective D) (B : Plane →L[ℝ] Plane →L[ℝ] E3) {N : E3} (n₁ : ‖N‖ = 1)
    (n₂ : ∀ v, ⟪N,D v⟫ = 0) : jetDensity D B = normalDensity N D B := by
  rw [jetDensity_eq]
  rcases unit_normal_sign inj n₁ n₂ with h | h
  · rw [h]
  · rw [h,normalDensity_neg]

/-- **The change of the density** under a change of parameters with the differential `A`. -/
theorem jetDensity_change {D D' : Plane →L[ℝ] E3} (inj : Injective D) {B B' : Plane →L[ℝ] Plane →L[ℝ] E3} {A : Plane →L[ℝ] Plane}
    (hA : A.det ≠ 0) (hD : D' = D.comp A) {N : E3} (n₁ : ‖N‖ = 1) (n₂ : ∀ v, ⟪N,D v⟫ = 0)
    (sym : ⟪N,B (1,0) (0,1)⟫ = ⟪N,B (0,1) (1,0)⟫) (hB : ∀ v w, ⟪N,B' v w⟫ = ⟪N,B (A v) (A w)⟫) :
    jetDensity D' B' = |A.det| * jetDensity D B := by
  have det : A.det = (A (1,0)).1*(A (0,1)).2-(A (1,0)).2*(A (0,1)).1 := by
    rw [ContinuousLinearMap.det,← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ),Matrix.det_fin_two]
    simp [LinearMap.toMatrix_apply]
    ring
  have injA : Injective A := by
    have : IsUnit (A : Plane →ₗ[ℝ] Plane) := (LinearMap.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hA)
    exact ((Module.End.isUnit_iff _).mp this).1
  have inj' : Injective D' := by rw [hD]; exact inj.comp injA
  rw [jetDensity_normal inj B n₁ n₂,jetDensity_normal inj' B' n₁ (fun v => by rw [hD]; exact n₂ _)]
  have sp (v : Plane) : v = v.1 • ((1,0) : Plane)+v.2 • ((0,1) : Plane) := by ext <;> simp
  have dD (v : Plane) : D v = v.1 • D (1,0)+v.2 • D (0,1) := by
    conv_lhs => rw [sp v]
    rw [map_add,map_smul,map_smul]
  have dB (v w : Plane) : ⟪N,B v w⟫ = v.1*w.1*⟪N,B (1,0) (1,0)⟫+(v.1*w.2+v.2*w.1)*⟪N,B (1,0) (0,1)⟫+v.2*w.2*⟪N,B (0,1) (0,1)⟫ := by
    conv_lhs => rw [sp v,sp w]
    simp only [map_add,map_smul,add_apply,smul_apply,inner_add_right,real_inner_smul_right]
    rw [← sym]
    ring
  rw [det] at hA ⊢
  unfold normalDensity
  rw [← formDensity_change _ _ _ _ (gram_ne_zero inj) hA]
  have dD' (v : Plane) : D' v = (A v).1 • D (1,0)+(A v).2 • D (0,1) := by rw [hD]; exact dD _
  simp only [hB,dB (A _) (A _),dD']
  simp only [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,real_inner_comm (D (1,0)) (D (0,1))]
  congr 1 <;> ring


end SteklovLean.Realization.Assembly
