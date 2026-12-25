module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps
public import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj
public import Mathlib.AlgebraicTopology.SingularHomology.Basic
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Topology.Homotopy.Lifting
public import SteklovLean.Realization.Embedding.StackSheetTube

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! Points of one outer sheet that are close in space are close on the annulus. The estimate is relative to
`λ(t)`, so the ends are included. -/
noncomputable section
open Set Filter Topology Metric
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace SteklovLean.Realization.Embedding
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.BridgeScale
open SteklovLean.Realization.Finite.AnnulusGraph SteklovLean.Realization.Finite.StackOuter

private abbrev Plane := ℝ × ℝ

theorem cos_le_quadratic {x : ℝ} (h : |x| ≤ Real.pi) : Real.cos x ≤ 1-2/Real.pi^2*x^2 := by
  have pi := Real.pi_pos
  have h₁ := Real.mul_le_sin (x := |x|/2) (by positivity) (by linarith)
  have h₂ := pow_le_pow_left₀ (by positivity) h₁ 2
  have e : Real.cos x = 1-2*Real.sin (|x|/2)^2 := by
    rw [← Real.cos_abs x,show |x| = 2*(|x|/2) by ring,Real.cos_two_mul,Real.cos_sq',
      show 2*(|x|/2)/2 = |x|/2 by ring]
    ring
  have e' : (2/Real.pi*(|x|/2))^2 = 1/Real.pi^2*x^2 := by
    rw [mul_pow,div_pow,div_pow,sq_abs]; ring
  rw [e'] at h₂
  rw [e,show 2/Real.pi^2*x^2 = 2*(1/Real.pi^2*x^2) by ring]
  linarith

theorem cosh_near {ε s t : ℝ} (hε : ε ≤ 1/8) (hs : 0 ≤ s) (hst : s ≤ t)
    (h₁ : t-s ≤ 2*ε*Real.cosh s) (h₂ : Real.cosh t-Real.cosh s ≤ 2*ε*Real.cosh s) : t-s ≤ 6*ε := by
  have C0 := Real.cosh_pos s
  have ε0 : 0 ≤ ε := by
    by_contra h
    have : 2*ε*Real.cosh s < 0 := mul_neg_of_neg_of_pos (by linarith) C0
    linarith
  rcases le_or_gt (Real.cosh s) 2 with h | h
  · have := mul_le_mul_of_nonneg_left h (by linarith : 0 ≤ 2*ε)
    linarith
  · have hs' : 0 ≤ Real.sinh s := Real.sinh_nonneg_iff.mpr hs
    have sh : Real.cosh s/2 ≤ Real.sinh s := by
      refine abs_le_of_sq_le_sq' ?_ hs' |>.2
      rw [Real.sinh_sq]; nlinarith
    have g : Real.sinh s*(t-s) ≤ Real.cosh t-Real.cosh s := by
      have e : Real.cosh t = Real.cosh s*Real.cosh (t-s)+Real.sinh s*Real.sinh (t-s) := by
        rw [← Real.cosh_add]; congr 1; ring
      have k₁ := mul_le_mul_of_nonneg_left (Real.one_le_cosh (t-s)) C0.le
      have k₂ := mul_le_mul_of_nonneg_left (Real.self_le_sinh_iff.mpr (by linarith : 0 ≤ t-s)) hs'
      linarith
    have k := mul_le_mul_of_nonneg_right sh (by linarith : 0 ≤ t-s)
    have : Real.cosh s*(t-s) ≤ Real.cosh s*(4*ε) := by linarith
    have := le_of_mul_le_mul_left this C0
    linarith

/-- **Close points of the annulus have close coordinates.** -/
theorem base_near {c ε : ℝ} (hc : 1/2 ≤ c) (hc1 : c ≤ 4/5) (hε : ε ≤ 1/8) {x y : Plane} (hx : 0 ≤ x.1)
    (hy : 0 ≤ y.1)
    (h : ‖annulusPosition c x.1 x.2-annulusPosition c y.1 y.2‖ ≤ ε*annulusRadius c x.1) :
    ∃ θ : ℝ, (θ : Real.Angle) = (y.2 : Real.Angle) ∧ dist x (y.1,θ) ≤ 6*ε := by
  let n := neckScale c
  have n0 : 0 < n := by have := neckScale_window hc hc1; change 1/4 ≤ n at this; linarith
  let a := Real.cosh x.1
  let b := Real.cosh y.1
  have a0 : 0 < a := Real.cosh_pos _
  have b0 : 0 < b := Real.cosh_pos _
  have ε0 : 0 ≤ ε := by
    by_contra h'
    have : ε*annulusRadius c x.1 < 0 := mul_neg_of_neg_of_pos (by linarith) (mul_pos n0 a0)
    linarith [norm_nonneg (annulusPosition c x.1 x.2-annulusPosition c y.1 y.2)]
  let φ := Real.Angle.toReal ((y.2 : Real.Angle)-(x.2 : Real.Angle))
  have hφ : |φ| ≤ Real.pi := Real.Angle.abs_toReal_le_pi _
  have ang : ((x.2+φ : ℝ) : Real.Angle) = (y.2 : Real.Angle) := by
    rw [Real.Angle.coe_add,Real.Angle.coe_toReal,add_sub_cancel]
  have cs : Real.cos φ = Real.cos x.2*Real.cos y.2+Real.sin x.2*Real.sin y.2 := by
    rw [← Real.cos_sub,← Real.Angle.cos_coe φ,Real.Angle.coe_toReal,← Real.Angle.coe_sub,
      Real.Angle.cos_coe,← Real.cos_neg]
    congr 1; ring
  have sq : ‖annulusPosition c x.1 x.2-annulusPosition c y.1 y.2‖^2 =
      n^2*((a-b)^2+2*a*b*(1-Real.cos φ)+(x.1-y.1)^2) := by
    rw [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_three,cs]
    simp only [annulusPosition,annulusCoordinates,annulusRadius,annulusHeight]
    simp
    linear_combination n^2*a^2*Real.sin_sq_add_cos_sq x.2+n^2*b^2*Real.sin_sq_add_cos_sq y.2
  have h' := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [sq,show (ε*annulusRadius c x.1)^2 = n^2*(ε*a)^2 by change (ε*(n*a))^2 = _; ring] at h'
  have h' := le_of_mul_le_mul_left h' (by positivity : 0 < n^2)
  have q : 0 ≤ 1-Real.cos φ := by linarith [Real.cos_le_one φ]
  have q' : 0 ≤ 2*a*b*(1-Real.cos φ) := by positivity
  have d₁ : |a-b| ≤ ε*a := abs_le_of_sq_le_sq (by linarith [sq_nonneg (x.1-y.1)]) (by positivity)
  have d₂ : |x.1-y.1| ≤ ε*a := abs_le_of_sq_le_sq (by linarith [sq_nonneg (a-b)]) (by positivity)
  have εa : ε*a ≤ 1/8*a := mul_le_mul_of_nonneg_right hε a0.le
  have ab : a ≤ 2*b := by linarith [(abs_le.mp d₁).2]
  have dt : |x.1-y.1| ≤ 6*ε := by
    rcases le_total x.1 y.1 with hh | hh
    · rw [abs_sub_comm,abs_of_nonneg (by linarith)] at d₂ ⊢
      have : 0 ≤ ε*a := by positivity
      exact cosh_near hε hx hh (by change _ ≤ 2*ε*a; linarith)
        (by change b-a ≤ 2*ε*a; linarith [(abs_le.mp d₁).1])
    · rw [abs_of_nonneg (by linarith)] at d₂ ⊢
      have := mul_le_mul_of_nonneg_left ab ε0
      exact cosh_near hε hy hh (by change _ ≤ 2*ε*b; linarith)
        (by change a-b ≤ 2*ε*b; linarith [(abs_le.mp d₁).2])
  have dφ : |φ| ≤ 6*ε := by
    have k := cos_le_quadratic hφ
    have k₁ : 2/Real.pi^2*φ^2 ≤ 1-Real.cos φ := by linarith
    have k₂ : a*a*(1-Real.cos φ) ≤ 2*a*b*(1-Real.cos φ) :=
      mul_le_mul_of_nonneg_right (by nlinarith) q
    have k₃ : a^2*(2/Real.pi^2*φ^2) ≤ a^2*ε^2 := by
      have := mul_le_mul_of_nonneg_left k₁ (by positivity : 0 ≤ a^2)
      nlinarith [sq_nonneg (a-b),sq_nonneg (x.1-y.1)]
    have k₄ := le_of_mul_le_mul_left k₃ (by positivity)
    have pi : Real.pi^2 ≤ 16 := by nlinarith [Real.pi_pos,Real.pi_le_four]
    refine abs_le_of_sq_le_sq ?_ (by positivity)
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)] at k₄
    nlinarith [sq_nonneg ε,mul_le_mul_of_nonneg_left pi (sq_nonneg ε)]
  refine ⟨x.2+φ,ang,?_⟩
  rw [Prod.dist_eq]
  refine max_le (by rw [Real.dist_eq]; exact dt) ?_
  rw [Real.dist_eq,show x.2-(x.2+φ) = -φ by ring,abs_neg]
  exact dφ

/-- The sheet stays close to the annulus, relative to `λ`. -/
theorem sheet_shift : ∃ η C : ℝ, 0 < η ∧ 1 ≤ C ∧ ∀ {c : ℝ}, 1/2 ≤ c → c ≤ 4/5 → ∀ {f : Plane → ℝ} {x : Plane},
    Real.artanh c ≤ x.1 → |f x| ≤ η*annulusRadius c x.1 →
    ‖auxSheet c f x-annulusPosition c x.1 x.2‖ ≤ C*|f x| := by
  obtain ⟨δ,C,hδ,hC,disp⟩ := endpoint_displacement
  refine ⟨min (δ/12) (1/8),C+1,by positivity,by linarith,?_⟩
  intro c hc hc1 f x hx hf
  have c0 : 0 < c := by linarith
  have c1 : c < 1 := by linarith
  let r := annulusRadius c x.1
  have hr : 0 < r := annulusRadius_pos c0 c1 x.1
  have hn : ‖annulusNormal x.1 x.2‖ = 1 := by
    have h := annulusNormal_unit x.1 x.2
    rw [real_inner_self_eq_norm_sq] at h
    nlinarith [norm_nonneg (annulusNormal x.1 x.2)]
  have pos : r ≤ ‖annulusPosition c x.1 x.2‖ := radius_le_position x.1 x.2
  change ‖endpoint ((annulusPosition c x.1 x.2,annulusNormal x.1 x.2),f x)-_‖ ≤ _
  rcases le_or_gt r 12 with h | h
  · have one : 1 ≤ ‖annulusPosition c x.1 x.2‖ := annulusPosition_norm_ge_one_of_boundary c0 c1 hx
    have s : |f x| ≤ δ := by
      refine hf.trans ((mul_le_mul (min_le_left _ _) h hr.le (by positivity)).trans (le_of_eq ?_))
      ring
    have h' := disp (annulusPosition c x.1 x.2) (annulusNormal x.1 x.2) (f x) one hn s
    refine h'.trans ?_
    linarith [abs_nonneg (f x)]
  · have s : |f x| ≤ 1/8*r := hf.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hr.le)
    rw [(relative_flat (p := annulusPosition c x.1 x.2) (v := annulusNormal x.1 x.2) (h := f x)
      (by rw [hn,mul_one]; linarith)).1,add_sub_cancel_left,norm_smul,hn,mul_one,Real.norm_eq_abs]
    linarith [mul_nonneg hC.le (abs_nonneg (f x))]

/-- The radius is a projection. -/
theorem radius_sub_le {c : ℝ} (hc : 1/2 ≤ c) (hc1 : c ≤ 4/5) (x y : Plane) :
    |annulusRadius c x.1-annulusRadius c y.1| ≤
      ‖annulusPosition c x.1 x.2-annulusPosition c y.1 y.2‖ := by
  refine abs_le_of_sq_le_sq ?_ (norm_nonneg _)
  have hx : 0 < annulusRadius c x.1 := annulusRadius_pos (by linarith) (by linarith) _
  have hy : 0 < annulusRadius c y.1 := annulusRadius_pos (by linarith) (by linarith) _
  rw [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_three]
  simp only [annulusPosition,annulusCoordinates]
  simp
  have cs : Real.cos (x.2-y.2) = Real.cos x.2*Real.cos y.2+Real.sin x.2*Real.sin y.2 := Real.cos_sub _ _
  have h := mul_nonneg (mul_pos hx hy).le (sub_nonneg.mpr (Real.cos_le_one (x.2-y.2)))
  rw [cs] at h
  have e₁ := congrArg (annulusRadius c x.1^2*·) (Real.sin_sq_add_cos_sq x.2)
  have e₂ := congrArg (annulusRadius c y.1^2*·) (Real.sin_sq_add_cos_sq y.2)
  simp only [mul_one] at e₁ e₂
  linarith [sq_nonneg (annulusHeight c x.1-annulusHeight c y.1)]

/-- The sheet of a smooth small field is an immersion. -/
theorem sheet_immersed : ∃ η : ℝ, 0 < η ∧ ∀ {c : ℝ}, 1/2 ≤ c → c ≤ 4/5 → ∀ {f : Plane → ℝ} {x : Plane},
    Real.artanh c ≤ x.1 → |f x| ≤ η*annulusRadius c x.1 → ContDiffAt ℝ 6 f x →
    ContDiffAt ℝ 6 (auxSheet c f) x ∧ Function.Injective (fderiv ℝ (auxSheet c f) x) := by
  obtain ⟨ε,hε,H⟩ := tubeRegular_wide
  refine ⟨ε,hε,fun {c} hc hc1 {f x} hx hf sm => ?_⟩
  exact tube_graph_immersion (H c hc hc1 x.1 x.2 (f x) hx
    (hf.trans (mul_le_mul_of_nonneg_left (radius_le_position x.1 x.2) hε.le))) sm

/-- On a convex patch with interior the derivative in `patchTube` is the full one. -/
theorem patchTube.full {c m κ : ℝ} {f : Plane → ℝ} {T : Set Plane} (h : patchTube c m κ f T)
    (hT : Convex ℝ T) (hi : (interior T).Nonempty) (hd : ∀ x ∈ T, DifferentiableAt ℝ (auxSheet c f) x) :
    ∀ x ∈ T, ∀ y ∈ T, m*‖x-y‖ ≤ ‖auxSheet c f x-auxSheet c f y‖ ∧
      tubeCondition κ (auxSheet c f x) (auxSheet c f y) (unitCross (fderiv ℝ (auxSheet c f) x))
        (unitCross (fderiv ℝ (auxSheet c f) y)) := by
  obtain ⟨D,d₁,d₂⟩ := h
  have e (x) (hx : x ∈ T) : D x = fderiv ℝ (auxSheet c f) x :=
    (uniqueDiffOn_convex hT hi x hx).eq (d₁ x hx) (hd x hx).hasFDerivAt.hasFDerivWithinAt
  intro x hx y hy
  rw [← e x hx,← e y hy]
  exact d₂ x hx y hy

/-- **Two close points of one sheet.** Suppose the patches of the sheet inside `S` satisfy the tube condition,
and `S` contains the half disc of radius `r` at `x`. If the heights at `x` and `y` and the distance of the two
points are at most `e λ` with `C e ≤ r`, both points lie in this half disc, after a change of the angle of
`y` by a period, and satisfy the tube condition. -/
theorem sheet_pair : ∃ C : ℝ, 1 ≤ C ∧ ∀ {c : ℝ}, 1/2 ≤ c → c ≤ 4/5 →
    ∀ {f : Plane → ℝ} {S : Set Plane} {δ m κ r e : ℝ}, r < δ → 0 < r → C*e ≤ r → C*e ≤ 1 →
    (∀ {t₁ θ₁ : ℝ}, Real.artanh c ≤ t₁ → |θ₁| ≤ Real.pi → ∀ T : Set Plane, Convex ℝ T →
        T ⊆ ball (t₁,θ₁) δ → T ⊆ S → patchTube c (m*annulusRadius c t₁) (κ/annulusRadius c t₁) f T) →
    (∀ z ∈ S, DifferentiableAt ℝ (auxSheet c f) z) →
    (∀ z ∈ S, ∀ z' ∈ S, z.1 = z'.1 → (z.2 : Real.Angle) = (z'.2 : Real.Angle) → f z = f z') →
    ∀ {x y : Plane}, Real.artanh c ≤ x.1 → Real.artanh c ≤ y.1 → |x.2| ≤ Real.pi →
    upperHalf (Real.artanh c) ∩ closedBall x r ⊆ S → y ∈ S →
    |f x| ≤ e*annulusRadius c x.1 → |f y| ≤ e*annulusRadius c y.1 →
    ‖auxSheet c f x-auxSheet c f y‖ ≤ e*annulusRadius c x.1 →
    ∃ θ : ℝ, (θ : Real.Angle) = (y.2 : Real.Angle) ∧ dist x (y.1,θ) ≤ r ∧
      auxSheet c f (y.1,θ) = auxSheet c f y ∧
      m*annulusRadius c x.1*dist x (y.1,θ) ≤ ‖auxSheet c f x-auxSheet c f y‖ ∧
      tubeCondition (κ/annulusRadius c x.1) (auxSheet c f x) (auxSheet c f y)
        (unitCross (fderiv ℝ (auxSheet c f) x)) (unitCross (fderiv ℝ (auxSheet c f) (y.1,θ))) := by
  obtain ⟨η,B,hη,hB,shift⟩ := sheet_shift
  refine ⟨64*B+1/η,by have := one_div_pos.mpr hη; linarith,?_⟩
  intro c hc hc1 f S δ m κ r e hrδ hr her he1 patch dif per x y hx hy hθ sub yS fx fy near
  have c0 : 0 < c := by linarith
  have c1 : c < 1 := by linarith
  have a0 : 0 ≤ Real.artanh c := Real.artanh_nonneg c0.le
  let R := annulusRadius c x.1
  let R' := annulusRadius c y.1
  have hR : 0 < R := annulusRadius_pos c0 c1 _
  have hR' : 0 < R' := annulusRadius_pos c0 c1 _
  have e0 : 0 ≤ e := by
    by_contra h
    have : e*R < 0 := mul_neg_of_neg_of_pos (by linarith) hR
    have := fx.trans_lt this
    linarith [abs_nonneg (f x)]
  have k₀ : 0 ≤ 1/η*e := by positivity
  have k₁ : 0 ≤ 64*B*e := by positivity
  have eη : e ≤ η := by
    have h : 1/η*e ≤ 1 := by linarith
    rwa [one_div,inv_mul_le_iff₀ hη,mul_one] at h
  have eB : 64*(B*e) ≤ 1 := by linarith
  have eB' : 64*(B*e) ≤ r := by linarith
  have Be : e ≤ B*e := le_mul_of_one_le_left e0 hB
  let D := ‖annulusPosition c x.1 x.2-annulusPosition c y.1 y.2‖
  have hD : 0 ≤ D := norm_nonneg _
  have s₁ := (shift hc hc1 hx (fx.trans (mul_le_mul_of_nonneg_right eη hR.le))).trans
    (mul_le_mul_of_nonneg_left fx (by linarith))
  have s₂ := (shift hc hc1 hy (fy.trans (mul_le_mul_of_nonneg_right eη hR'.le))).trans
    (mul_le_mul_of_nonneg_left fy (by linarith))
  have rr : R' ≤ R+D := by linarith [(abs_le.mp (radius_sub_le hc hc1 x y)).1]
  have tri : D ≤ ‖auxSheet c f x-annulusPosition c x.1 x.2‖+‖auxSheet c f x-auxSheet c f y‖+
      ‖auxSheet c f y-annulusPosition c y.1 y.2‖ := by
    have h₁ := norm_sub_le_norm_sub_add_norm_sub (annulusPosition c x.1 x.2) (auxSheet c f x)
      (annulusPosition c y.1 y.2)
    have h₂ := norm_sub_le_norm_sub_add_norm_sub (auxSheet c f x) (auxSheet c f y)
      (annulusPosition c y.1 y.2)
    rw [norm_sub_rev (annulusPosition c x.1 x.2) (auxSheet c f x)] at h₁
    change D ≤ _ at h₁
    linarith
  have D6 : D ≤ 8*(B*e)*R := by
    change _ ≤ B*(e*R) at s₁
    change _ ≤ B*(e*R') at s₂
    change _ ≤ e*R at near
    have q₁ : e*R ≤ B*e*R := mul_le_mul_of_nonneg_right Be hR.le
    have q₂ : B*e*R' ≤ B*e*(R+D) := mul_le_mul_of_nonneg_left rr (by positivity)
    have q₃ : B*e*D ≤ 1/64*D := mul_le_mul_of_nonneg_right (by linarith) hD
    have q₄ : 0 ≤ B*e*R := by positivity
    linarith
  obtain ⟨θ,hθ',dist⟩ := base_near hc hc1 (by linarith : 8*(B*e) ≤ 1/8) (a0.trans hx) (a0.trans hy) D6
  let y' : Plane := (y.1,θ)
  have dr : Dist.dist x y' ≤ r := dist.trans (by linarith)
  have eqs : auxSheet c f y' = auxSheet c f y := by
    have e₁ : f y' = f y :=
      per y' (sub ⟨hy,mem_closedBall'.mpr dr⟩) y yS rfl hθ'
    have e₂ : Real.cos θ = Real.cos y.2 := by rw [← Real.Angle.cos_coe,hθ',Real.Angle.cos_coe]
    have e₃ : Real.sin θ = Real.sin y.2 := by rw [← Real.Angle.sin_coe,hθ',Real.Angle.sin_coe]
    have e₄ : annulusPosition c y.1 θ = annulusPosition c y.1 y.2 := by
      unfold annulusPosition annulusCoordinates; rw [e₂,e₃]
    have e₅ : annulusNormal y.1 θ = annulusNormal y.1 y.2 := by
      unfold annulusNormal; rw [e₂,e₃]
    change endpoint ((annulusPosition c y.1 θ,annulusNormal y.1 θ),f y') = _
    rw [e₁,e₄,e₅]; rfl
  let T := upperHalf (Real.artanh c) ∩ closedBall x r
  have cT : Convex ℝ T := (upperHalf_convex _).inter (convex_closedBall _ _)
  have iT : (interior T).Nonempty := by
    refine ⟨(x.1+r/2,x.2),?_⟩
    have o : IsOpen ({z : Plane | Real.artanh c < z.1} ∩ ball x r) :=
      (isOpen_lt continuous_const continuous_fst).inter isOpen_ball
    refine interior_maximal ?_ o ⟨?_,?_⟩
    · exact inter_subset_inter (fun z (hz : _ < z.1) => (hz.le : Real.artanh c ≤ z.1)) ball_subset_closedBall
    · change Real.artanh c < x.1+r/2; linarith
    · rw [mem_ball,Prod.dist_eq,Real.dist_eq,Real.dist_eq,sub_self,abs_zero,add_sub_cancel_left,
        abs_of_pos (by linarith)]
      exact max_lt (by linarith) hr
  have P := (patch hx hθ T cT (fun z hz => (mem_closedBall.mp hz.2).trans_lt hrδ) sub).full cT iT
    (fun z hz => dif z (sub hz)) x ⟨hx,mem_closedBall_self hr.le⟩ y' ⟨hy,mem_closedBall'.mpr dr⟩
  rw [eqs,← dist_eq_norm x y'] at P
  exact ⟨θ,hθ',dr,eqs,P.1,P.2⟩

end SteklovLean.Realization.Embedding
