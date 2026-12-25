module

public import SteklovLean.Realization.Finite.AnnulusGraphTraceTransfer
public import SteklovLean.Realization.Finite.ArticleBridgeDefinitions
public import SteklovLean.Realization.Finite.ArticleBridgeNeckIdentities
public import SteklovLean.Realization.Finite.BridgeTraceExpansion

@[expose] public section

/-! The linearized mean curvature of the unit catenoid in an arbitrary ambient
direction is the Jacobi operator of its normal component. -/
noncomputable section
open Set Filter
open scoped Topology ContDiff RealInnerProductSpace
namespace SteklovLean.Realization.Finite.BridgeCurvature
open AnnulusGraph
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
local notation "E" => ExteriorAmbient
local notation "Plane" => ℝ × ℝ

def vec (x y z : ℝ) : E :=
  x • EuclideanSpace.single 0 1 + y • EuclideanSpace.single 1 1 + z • EuclideanSpace.single 2 1

theorem vec_inner (x y z x' y' z' : ℝ) :
    inner ℝ (vec x y z) (vec x' y' z') = x*x'+y*y'+z*z' := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [vec,dotProduct,Fin.sum_univ_succ]
  ring

theorem vec_deriv {x y z : ℝ → ℝ} {x' y' z' s : ℝ} (hx : HasDerivAt x x' s)
    (hy : HasDerivAt y y' s) (hz : HasDerivAt z z' s) :
    HasDerivAt (fun t => vec (x t) (y t) (z t)) (vec x' y' z') s :=
  ((hx.smul_const _).add (hy.smul_const _)).add (hz.smul_const _)

theorem vec_smooth {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {x y z : F → ℝ}
    (hx : ContDiff ℝ ∞ x) (hy : ContDiff ℝ ∞ y) (hz : ContDiff ℝ ∞ z) :
    ContDiff ℝ ∞ (fun t => vec (x t) (y t) (z t)) :=
  ((hx.smul contDiff_const).add (hy.smul contDiff_const)).add (hz.smul contDiff_const)

/-- The unit catenoid, its normal and its coordinate vectors on the angular cover. -/
def cat (s t : ℝ) : E := vec (Real.cosh s*Real.cos t) (Real.cosh s*Real.sin t) s
def nor (s t : ℝ) : E :=
  vec (-(Real.cosh s)⁻¹*Real.cos t) (-(Real.cosh s)⁻¹*Real.sin t) (Real.tanh s)
def catS (s t : ℝ) : E := vec (Real.sinh s*Real.cos t) (Real.sinh s*Real.sin t) 1
def catT (s t : ℝ) : E := vec (-(Real.cosh s*Real.sin t)) (Real.cosh s*Real.cos t) 0
def catSS (s t : ℝ) : E := vec (Real.cosh s*Real.cos t) (Real.cosh s*Real.sin t) 0
def catST (s t : ℝ) : E := vec (-(Real.sinh s*Real.sin t)) (Real.sinh s*Real.cos t) 0

theorem cat_eq (a s t : ℝ) : articleBridgeCatenoid a s (t : Real.Angle) = a • cat s t := by
  ext i
  fin_cases i
  · change articleBridgeCatenoid a s (t : Real.Angle) 0 = _
    simp [cat,vec,mul_assoc]
  · change articleBridgeCatenoid a s (t : Real.Angle) 1 = _
    simp [cat,vec,mul_assoc]
  · change articleBridgeCatenoid a s (t : Real.Angle) 2 = _
    simp [cat,vec]

theorem nor_eq (s t : ℝ) : articleBridgeNormal s (t : Real.Angle) = nor s t := by
  ext i
  fin_cases i
  · change articleBridgeNormal s (t : Real.Angle) 0 = _
    simp [nor,vec]
  · change articleBridgeNormal s (t : Real.Angle) 1 = _
    simp [nor,vec]
  · change articleBridgeNormal s (t : Real.Angle) 2 = _
    simp [nor,vec]


theorem cat_ds (s t : ℝ) : HasDerivAt (fun x => cat x t) (catS s t) s :=
  vec_deriv ((Real.hasDerivAt_cosh s).mul_const _) ((Real.hasDerivAt_cosh s).mul_const _)
    (hasDerivAt_id' s)

theorem catS_ds (s t : ℝ) : HasDerivAt (fun x => catS x t) (catSS s t) s :=
  vec_deriv ((Real.hasDerivAt_sinh s).mul_const _) ((Real.hasDerivAt_sinh s).mul_const _)
    (hasDerivAt_const s 1)

theorem cat_dt (s t : ℝ) : HasDerivAt (cat s) (catT s t) t := by
  have h := vec_deriv ((Real.hasDerivAt_cos t).const_mul (Real.cosh s))
    ((Real.hasDerivAt_sin t).const_mul (Real.cosh s)) (hasDerivAt_const t s)
  simp only [mul_neg] at h
  exact h

theorem catT_dt (s t : ℝ) : HasDerivAt (catT s) (-catSS s t) t := by
  have h := vec_deriv ((Real.hasDerivAt_sin t).const_mul (Real.cosh s)).neg
    ((Real.hasDerivAt_cos t).const_mul (Real.cosh s)) (hasDerivAt_const t (0:ℝ))
  refine h.congr_deriv ?_
  simp only [catSS,vec]; module

theorem catT_ds (s t : ℝ) : HasDerivAt (fun x => catT x t) (catST s t) s :=
  vec_deriv ((Real.hasDerivAt_cosh s).mul_const _).neg ((Real.hasDerivAt_cosh s).mul_const _)
    (hasDerivAt_const s 0)


/-- The linearized trace, before division by the conformal factor. -/
def linear (V : Plane → E) (s t : ℝ) : ℝ :=
  inner ℝ (nor s t) (deriv (deriv fun x => V (x,t)) s+deriv (deriv fun y => V (s,y)) t) +
    2*(Real.cosh s)⁻¹^2*(inner ℝ (catS s t) (deriv (fun x => V (x,t)) s) -
      inner ℝ (catT s t) (deriv (fun y => V (s,y)) t))


theorem linear_smul (k : ℝ) (V : Plane → E) (s t : ℝ) :
    linear (k • V) s t = k*linear V s t := by
  have e (f : ℝ → E) : deriv (fun y => k • f y) = fun x => k • deriv f x :=
    funext fun x => deriv_fun_const_smul_field k f
  unfold linear
  simp only [Pi.smul_apply,e,inner_add_right,real_inner_smul_right]
  ring

/-- The quadratic middle graph with the trace-free normal correction. -/
def quadGraph (x : Plane) : E :=
  vec 0 0 (1/2*Real.cosh x.1^2*Real.cos (2*x.2)) +
    (1/4*Real.tanh x.1*Real.cos (2*x.2)) • nor x.1 x.2

/-- The quadratic term of the sphere chart with its normal correction. -/
def quadSphere (x : Plane) : E :=
  articleBridgeQuadraticTerm (cat x.1 x.2) +
    articleBridgeSphereCorrection x.1 x.2 • nor x.1 x.2


theorem cat_smooth : ContDiff ℝ ∞ (fun x : Plane => cat x.1 x.2) :=
  vec_smooth (by fun_prop) (by fun_prop) contDiff_fst


theorem quadratic_smooth : ContDiff ℝ ∞ articleBridgeQuadraticTerm := by
  unfold articleBridgeQuadraticTerm
  have h : ContDiff ℝ ∞ (fun Y : E => Y.ofLp 0) :=
    (PiLp.proj 2 (fun _ : Fin 3 => ℝ) 0 : E →L[ℝ] ℝ).contDiff
  exact (h.smul contDiff_id).sub (((contDiff_norm_sq ℝ).div_const 2).smul contDiff_const)


theorem nor_unit (s t : ℝ) : ‖nor s t‖ = 1 := by
  rw [← nor_eq]; exact articleBridgeNormal_unit _ _


/-- The jet of the catenoid scaled by `q`. -/
def catJet (q : ℝ) (x : Plane) : SurfaceJet :=
  jet (nor x.1 x.2) (fun y => q • cat y.1 y.2) x.1 x.2 1

theorem catJet_eq (q : ℝ) (x : Plane) : catJet q x =
    (nor x.1 x.2,q • catS x.1 x.2,q • catT x.1 x.2,q • catSS x.1 x.2,
      -(q • catSS x.1 x.2),q • catST x.1 x.2) := by
  have h₁ : deriv (fun s => q • cat s x.2) = fun s => q • catS s x.2 :=
    funext fun s => ((cat_ds s x.2).const_smul q).deriv
  have h₂ (s : ℝ) : deriv (fun t => q • cat s t) = fun t => q • catT s t :=
    funext fun t => ((cat_dt s t).const_smul q).deriv
  simp only [catJet,jet,surfaceJet,h₁,h₂,one_smul]
  have h₃ : deriv (fun s => q • catS s x.2) x.1 = q • catSS x.1 x.2 :=
    ((catS_ds x.1 x.2).const_smul q).deriv
  have h₄ : deriv (fun t => q • catT x.1 t) x.2 = q • -catSS x.1 x.2 :=
    ((catT_dt x.1 x.2).const_smul q).deriv
  have h₅ : deriv (fun s => q • catT s x.2) x.1 = q • catST x.1 x.2 :=
    ((catT_ds x.1 x.2).const_smul q).deriv
  rw [h₃,h₄,h₅,smul_neg]

/-- The scaled catenoid is regular and minimal, and the derivative of its trace
in the direction `V` is the normalized Jacobi expression. -/
theorem catJet_variation {q : ℝ} (hq : 0 < q) (V : Plane → E) (x : Plane) :
    regularJet (catJet q x) ∧ detJet (catJet q x) = (q*Real.cosh x.1)^4 ∧
    jetTrace (catJet q x) = 0 ∧
    HasDerivAt (fun t : ℝ => jetTrace (catJet q x+t • jet 0 V x.1 x.2 1))
      (((q*Real.cosh x.1)^2)⁻¹*linear V x.1 x.2) 0 := by
  obtain ⟨s,t⟩ := x
  have c := Real.cosh_pos s
  have hc := Real.cosh_sq_sub_sinh_sq s
  have ht := Real.cos_sq_add_sin_sq t
  have e₁ : inner ℝ (nor s t) (q • catS s t) = 0 := by
    rw [real_inner_smul_right,nor,catS,vec_inner,Real.tanh_eq_sinh_div_cosh]
    field_simp; linear_combination -q*Real.sinh s*ht
  have e₂ : inner ℝ (nor s t) (q • catT s t) = 0 := by
    rw [real_inner_smul_right,nor,catT,vec_inner]; ring
  have e₃ : inner ℝ (q • catS s t) (q • catS s t) = (q*Real.cosh s)^2 := by
    rw [real_inner_smul_right,real_inner_smul_left,catS,vec_inner]
    linear_combination q^2*Real.sinh s^2*ht-q^2*hc
  have e₄ : inner ℝ (q • catT s t) (q • catT s t) = (q*Real.cosh s)^2 := by
    rw [real_inner_smul_right,real_inner_smul_left,catT,vec_inner]
    linear_combination q^2*Real.cosh s^2*ht
  have e₅ : inner ℝ (q • catS s t) (q • catT s t) = 0 := by
    rw [real_inner_smul_right,real_inner_smul_left,catS,catT,vec_inner]; ring
  have e₆ : inner ℝ (nor s t) (q • catSS s t) = -q := by
    rw [real_inner_smul_right,nor,catSS,vec_inner]
    field_simp; linear_combination -ht
  have e₇ : inner ℝ (nor s t) (q • catST s t) = 0 := by
    rw [real_inner_smul_right,nor,catST,vec_inner]; ring
  have e0 : 0 < (q*Real.cosh s)^2 := by positivity
  have h := first_variation (u' := deriv (fun x => V (x,t)) s) (v' := deriv (fun y => V (s,y)) t)
    (p' := deriv (deriv fun x => V (x,t)) s) (q' := deriv (deriv fun y => V (s,y)) t)
    (r' := deriv (fun x => deriv (fun y => V (x,y)) t) s) e0 (nor_unit s t) e₁ e₂ e₃ e₄ e₅
    (add_neg_cancel (q • catSS s t)) e₆ e₇
  rw [catJet_eq]
  refine ⟨⟨nor_unit s t,e₁,e₂⟩,?_,h.1,?_⟩
  · simp only [detJet,e₃,e₄,e₅]; ring
  · have hj : jet 0 V s t 1 = (0,deriv (fun x => V (x,t)) s,deriv (fun y => V (s,y)) t,
        deriv (deriv fun x => V (x,t)) s,deriv (deriv fun y => V (s,y)) t,
        deriv (fun x => deriv (fun y => V (x,y)) t) s) := by
      simp only [jet,surfaceJet,one_smul]
    dsimp only
    rw [hj]
    refine h.2.congr_deriv ?_
    unfold linear
    simp only [real_inner_smul_left]
    field_simp
    ring

end SteklovLean.Realization.Finite.BridgeCurvature
