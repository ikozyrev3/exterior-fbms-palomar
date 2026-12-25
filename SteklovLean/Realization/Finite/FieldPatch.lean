module

public import SteklovLean.Realization.Finite.FarFieldSource
public import SteklovLean.Realization.Finite.FieldSheetPoint

@[expose] public section

/-!
# The graph of a Jacobi field on a half-ball, at every height

`field_patch` joins the compact part `|Y| ≤ 4` and the far part `|Y| ≥ 7/2`: on a small half-ball around
any point `(t,θ)` with `t ≥ artanh c` the graph of `a u` satisfies `sheetEstimate` with the length factor
`λ(t)`.
-/

noncomputable section
open Set Filter Metric Topology
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite.StackOuter
open AnnulusGraph ScaledHolder BridgeScale InitialError
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
local notation "Plane" => ℝ × ℝ

theorem position_norm_sq (c : ℝ) (x : Plane) : ‖annulusPosition c x.1 x.2‖^2 =
    annulusRadius c x.1^2+annulusHeight c x.1^2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [annulusPosition,annulusCoordinates,Fin.sum_univ_three,Real.norm_eq_abs,sq_abs,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons]
  linear_combination annulusRadius c x.1^2*Real.sin_sq_add_cos_sq x.2

theorem radius_near {c t s r : ℝ} (hc : 0 < c) (hc1 : c < 1) (hr : r ≤ 1) (h : |s-t| ≤ r) :
    annulusRadius c s ≤ (1+2*r)*annulusRadius c t := by
  have r0 : 0 ≤ r := (abs_nonneg _).trans h
  obtain ⟨h₁,h₂⟩ := abs_le.mp h
  have e : Real.exp r ≤ 1+2*r := by
    have := Real.abs_exp_sub_one_le (x := r) (by rwa [abs_of_nonneg r0])
    rw [abs_of_nonneg r0] at this
    linarith [le_abs_self (Real.exp r-1)]
  have he := Real.exp_le_exp.mpr (show s ≤ r+t by linarith)
  have he' := Real.exp_le_exp.mpr (show -s ≤ r+ -t by linarith)
  rw [Real.exp_add] at he he'
  have hh : Real.cosh s ≤ (1+2*r)*Real.cosh t := by
    have := mul_le_mul_of_nonneg_right e (Real.cosh_pos t).le
    refine le_trans ?_ this
    rw [Real.cosh_eq,Real.cosh_eq]
    linarith
  have := mul_le_mul_of_nonneg_left hh (neckScale_pos hc hc1).le
  unfold annulusRadius
  linarith

theorem neckScale_le_one {c : ℝ} (hc : 0 < c) (hc1 : c < 1) : neckScale c ≤ 1 := by
  unfold neckScale
  exact mul_le_one₀ hc1.le (Real.sqrt_nonneg _) (Real.sqrt_le_one.mpr (by linarith [sq_nonneg c]))

theorem position_near {c r : ℝ} (hc : 0 < c) (hc1 : c < 1) (hr : r ≤ 1) {x y : Plane}
    (h : |y.1-x.1| ≤ r) :
    ‖annulusPosition c y.1 y.2‖ ≤ (1+2*r)*‖annulusPosition c x.1 x.2‖+r := by
  have r0 : 0 ≤ r := (abs_nonneg _).trans h
  have h₁ := radius_near hc hc1 hr h
  have h₂ : |annulusHeight c y.1| ≤ |annulusHeight c x.1|+r := by
    have e : annulusHeight c y.1 = annulusHeight c x.1+neckScale c*(y.1-x.1) := by unfold annulusHeight; ring
    rw [e]
    refine (abs_add_le _ _).trans (add_le_add_right ?_ _)
    rw [abs_mul,abs_of_pos (neckScale_pos hc hc1)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (neckScale_le_one hc hc1)).trans h
  let N := ‖annulusPosition c x.1 x.2‖
  have N0 : 0 ≤ N := norm_nonneg _
  have e₁ : N^2 = annulusRadius c x.1^2+annulusHeight c x.1^2 := position_norm_sq c x
  have h₃ : |annulusHeight c x.1| ≤ N := by
    refine abs_le_of_sq_le_sq ?_ N0
    rw [e₁]
    linarith [sq_nonneg (annulusRadius c x.1)]
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [position_norm_sq]
  have k₁ := pow_le_pow_left₀ (annulusRadius_pos hc hc1 _).le h₁ 2
  have k₂ := pow_le_pow_left₀ (abs_nonneg _) h₂ 2
  rw [sq_abs] at k₂
  have k₃ : (|annulusHeight c x.1|+r)^2 ≤ annulusHeight c x.1^2+2*r*N+r^2 := by
    have := mul_le_mul_of_nonneg_left h₃ (by linarith : 0 ≤ 2*r)
    rw [add_sq,sq_abs]
    linarith
  have k₄ : annulusHeight c x.1^2 ≤ (1+2*r)^2*annulusHeight c x.1^2 :=
    le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ (by linarith))
  have k₅ : 2*r*N ≤ 2*r*N*(1+2*r) := le_mul_of_one_le_right (by positivity) (by linarith)
  change _ ≤ ((1+2*r)*N+r)^2
  have k₆ : ((1+2*r)*N+r)^2 = (1+2*r)^2*N^2+2*r*N*(1+2*r)+r^2 := by ring
  rw [k₆,e₁]
  rw [mul_pow] at k₁
  linarith

theorem sheetEstimate.rescale {α c r l K B m : ℝ} {f : Plane → ℝ} {T : Set Plane}
    (h : sheetEstimate α c r 1 K B f T) (hl : 0 < l) (hm : 1 ≤ m) (h₁ : l ≤ m) (h₂ : 1 ≤ m*l) (hK : 0 < K)
    (hB : 0 ≤ B) (hr : 0 ≤ r) : sheetEstimate α c r l (m*K) (m^2*B) f T := by
  obtain ⟨g₁,g₂,g₃,g₄⟩ := h
  have e (y : Plane) : auxSource c f y.1 y.2 (l*r) = l^2*auxSource c f y.1 y.2 (1*r) := by
    unfold auxSource
    ring
  have m0 : 0 < m := by linarith
  have l2 : l^2 ≤ m^2 := pow_le_pow_left₀ hl.le h₁ 2
  refine ⟨g₁,fun x hx y hy => ⟨?_,?_⟩,fun x hx => ?_,fun x hx y hy => ?_⟩
  · refine le_trans (mul_le_mul_of_nonneg_right ?_ dist_nonneg) (g₂ x hx y hy).1
    rw [div_le_div_iff₀ (by positivity) hK]
    have := mul_le_mul_of_nonneg_right h₁ hK.le
    linarith
  · refine (g₂ x hx y hy).2.trans (mul_le_mul_of_nonneg_right ?_ dist_nonneg)
    have := mul_le_mul_of_nonneg_left h₂ hK.le
    linarith
  · rw [e,abs_mul,abs_of_nonneg (sq_nonneg l)]
    exact mul_le_mul l2 (g₃ x hx) (abs_nonneg _) (sq_nonneg m)
  · rw [e,e,← mul_sub,abs_mul,abs_of_nonneg (sq_nonneg l),mul_assoc]
    exact mul_le_mul l2 (g₄ x hx y hy) (abs_nonneg _) (sq_nonneg m)

theorem sheetEstimate.mono {α c r l K K' B B' : ℝ} {f : Plane → ℝ} {T : Set Plane}
    (h : sheetEstimate α c r l K B f T) (hl : 0 < l) (hK : 0 < K) (hKK : K ≤ K') (hB : B ≤ B')
    (hr : 0 ≤ r) : sheetEstimate α c r l K' B' f T := by
  obtain ⟨g₁,g₂,g₃,g₄⟩ := h
  refine ⟨g₁,fun x hx y hy => ⟨?_,?_⟩,fun x hx => (g₃ x hx).trans hB,fun x hx y hy => ?_⟩
  · exact le_trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hl.le hK hKK) dist_nonneg)
      (g₂ x hx y hy).1
  · exact (g₂ x hx y hy).2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hKK hl.le) dist_nonneg)
  · exact (g₄ x hx y hy).trans (mul_le_mul_of_nonneg_right hB (Real.rpow_nonneg (div_nonneg dist_nonneg hr) α))

/-- The Jacobi equation of the catenoid in the coordinates `(t,θ)`. -/
def fieldEquation (u : Plane → ℝ) (x : Plane) : Prop :=
  deriv (deriv (fun s => u (s,x.2))) x.1+deriv (deriv (fun y => u (x.1,y))) x.2+
    2*u x*(Real.cosh x.1)⁻¹^2 = 0

/-- **The graph of a Jacobi field on a half-ball.** -/
theorem field_patch {α : ℝ} (ha : 0 < α) (ha1 : α < 1) :
    ∃ r₀ ε C K : ℝ, 0 < r₀ ∧ r₀ ≤ 1/40 ∧ 0 < ε ∧ 0 < C ∧ 1 ≤ K ∧
      ∀ {c r a M P : ℝ} {u : Plane → ℝ} {x : Plane}, 1/2 ≤ c → c < 1 → 1/4 ≤ neckScale c →
      x ∈ upperHalf (Real.artanh c) → 0 < r → r ≤ r₀ →
      (∀ y ∈ upperHalf (Real.artanh c) ∩ closedBall x r, ContDiffAt ℝ 2 u y ∧ fieldEquation u y) →
      MemScaledHolder (interior (upperHalf (Real.artanh c) ∩ closedBall x r)) 2 α r u →
      scaledHolderNorm (interior (upperHalf (Real.artanh c) ∩ closedBall x r)) 2 α r u ≤ M →
      1 ≤ M → 1 ≤ P → |a| ≤ P*r^2 → |a| *M ≤ ε*r →
      sheetEstimate α c r (annulusRadius c x.1) K (C*P*a^2*M^3) (a • u)
        (upperHalf (Real.artanh c) ∩ closedBall x r) := by
  obtain ⟨ρ,ε₁,C₁,hρ,hε₁,hC₁,near⟩ := compact_field_source ha ha1
  obtain ⟨ε₂,C₂,L,hε₂,hC₂,hL,far⟩ := far_field_source ha ha1
  refine ⟨min (1/40) (ρ/2),min ε₁ ε₂,16*C₁+C₂,128+L,by positivity,min_le_left _ _,by positivity,
    by positivity,by linarith,?_⟩
  intro c r a M P u x hc hc1 hn hx hr hr₀ jac hu hnu hM hP ha2 hsm
  obtain ⟨r₁,r₂⟩ := le_min_iff.mp hr₀
  obtain ⟨ho,hv,hT,hb,hd,hxT⟩ := half_ball hr hx
  have c0 : 0 < c := by linarith
  have e₁ : min ε₁ ε₂*r ≤ ε₁*r := mul_le_mul_of_nonneg_right (min_le_left _ _) hr.le
  have e₂ : min ε₁ ε₂*r ≤ ε₂*r := mul_le_mul_of_nonneg_right (min_le_right _ _) hr.le
  have p0 : 0 < P := by linarith
  have m0 : 0 < M := by linarith
  have q0 : 0 ≤ P*a^2*M^3 := by positivity
  have low (y : Plane) (hy : y ∈ upperHalf (Real.artanh c)) : 1/2 ≤ annulusRadius c y.1 := by
    have h : annulusRadius c (Real.artanh c) = c := annulusRadius_boundary c0 hc1
    have h₀ : 0 ≤ Real.artanh c := Real.artanh_nonneg c0.le
    have h₁ : Real.cosh (Real.artanh c) ≤ Real.cosh y.1 :=
      Real.cosh_le_cosh.mpr (by rw [abs_of_nonneg h₀,abs_of_nonneg (h₀.trans hy)]; exact hy)
    have h₂ := mul_le_mul_of_nonneg_left h₁ (neckScale_pos c0 hc1).le
    change annulusRadius c (Real.artanh c) ≤ annulusRadius c y.1 at h₂
    linarith
  have close (y : Plane) (hy : y ∈ upperHalf (Real.artanh c) ∩ closedBall x r) : |y.1-x.1| ≤ r :=
    (le_max_left _ _).trans (mem_closedBall.mp hy.2)
  have r1 : r ≤ 1 := by linarith
  have l0 := low x hx
  by_cases hs : ‖annulusPosition c x.1 x.2‖ ≤ 15/4
  · have h := near hc hc1 hn ho hv hT hd (fun y hy z hz => (hd y hy z hz).trans (by linarith)) hr
      (by linarith) hu hnu (T := upperHalf (Real.artanh c) ∩ closedBall x r) (fun y hy => by
        refine ⟨⟨(jac y hy).1,low y hy.1,?_,(jac y hy).2⟩,hy.1⟩
        have h₁ := position_near c0 hc1 r1 (close y hy)
        have h₂ := mul_le_mul (show 1+2*r ≤ 21/20 by linarith) hs (norm_nonneg _) (by norm_num)
        linarith) hM hP ha2 (hsm.trans e₁)
    have l4 : annulusRadius c x.1 ≤ 4 := by
      have : annulusRadius c x.1 ≤ ‖annulusPosition c x.1 x.2‖ := by
        refine le_of_sq_le_sq ?_ (norm_nonneg _)
        rw [position_norm_sq]
        linarith [sq_nonneg (annulusHeight c x.1)]
      linarith
    refine (h.rescale (m := 4) (by linarith) (by norm_num) l4 (by linarith) (by norm_num) (by positivity)
      hr.le).mono (by linarith) (by norm_num) (by linarith) ?_ hr.le
    have := mul_nonneg hC₂.le q0
    linarith
  · refine (far (t := x.1) (θ := x.2) c0 hc1 hx l0 ho hv (hb.trans (ball_subset_ball (by linarith))) hT hd r1
      hu hnu (fun y hy => ⟨⟨(jac y hy).1,low y hy.1,(close y hy).trans r1,(jac y hy).2⟩,?_,hy.1,?_⟩) hM hP ha2
      (hsm.trans e₂)).mono (by linarith) (by linarith) (by linarith) ?_ hr.le
    · have h₁ := radius_near c0 hc1 r1 (show |x.1-y.1| ≤ r by rw [abs_sub_comm]; exact close y hy)
      exact h₁.trans (mul_le_mul_of_nonneg_right (by linarith) (by linarith [low y hy.1]))
    · by_contra! hlt
      have h₁ := position_near c0 hc1 r1 (x := y) (y := x) (by rw [abs_sub_comm]; exact close y hy)
      have h₂ := mul_le_mul (show 1+2*r ≤ 21/20 by linarith) hlt.le (norm_nonneg _) (by norm_num)
      push Not at hs
      linarith
    · have := mul_nonneg hC₁.le q0
      linarith

end SteklovLean.Realization.Finite.StackOuter
