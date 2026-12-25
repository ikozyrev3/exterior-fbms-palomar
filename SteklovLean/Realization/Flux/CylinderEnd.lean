module

public import Mathlib
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

/-!
# Solutions of `Δv = O(e^{-3s/2})` on the end of a cylinder

`cylinder_expansion`: a `C²` function `v(s,θ)`, `2π`-periodic in `θ`, with `|v| ≤ K(1+s)` and `|Δv| ≤ K e^{-3s/2}` for large `s`, has the
form `v = Bs + C + O(e^{-s})`. The oscillation on the circles is estimated by the maximum principle for the odd differences
`v(s,θ₀+θ) - v(s,θ₀-θ)`, with the barrier `A e^{-s} sin θ - c e^{-3s/2} sin²θ` on `0 ≤ θ ≤ π`; the mean value solves an ordinary
differential equation.
-/

noncomputable section
open Set Filter Topology Metric Function MeasureTheory
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace SteklovLean.Realization.Flux.CylinderEnd
local notation "Plane" => ℝ × ℝ

/-- The flat Laplacian in the coordinates `(s,θ)`. -/
def lap (v : Plane → ℝ) (x : Plane) : ℝ := deriv (deriv fun t => v (t,x.2)) x.1+deriv (deriv fun t => v (x.1,t)) x.2

theorem second_at_max {φ : ℝ → ℝ} {x : ℝ} (h : IsLocalMax φ x) (c : ContinuousAt φ x) : deriv (deriv φ) x ≤ 0 := by
  by_contra! pos
  have mn := isLocalMin_of_deriv_deriv_pos pos h.deriv_eq_zero c
  have e : φ =ᶠ[𝓝 x] fun _ => φ x := by
    filter_upwards [h,mn] with y h₁ h₂ using le_antisymm h₁ h₂
  have := e.deriv.deriv_eq
  simp at this
  linarith

/-- The maximum principle on a rectangle. -/
theorem rectangle_max {F : Plane → ℝ} {T U : ℝ} (hTU : T ≤ U) (c : ∀ x ∈ Icc T U ×ˢ Icc 0 Real.pi, ContinuousAt F x)
    (l : ∀ x ∈ Ioo T U ×ˢ Ioo 0 Real.pi, 0 < lap F x) (b₁ : ∀ θ ∈ Icc 0 Real.pi, F (T,θ) ≤ 0 ∧ F (U,θ) ≤ 0)
    (b₂ : ∀ s ∈ Icc T U, F (s,0) ≤ 0 ∧ F (s,Real.pi) ≤ 0) : ∀ x ∈ Icc T U ×ˢ Icc 0 Real.pi, F x ≤ 0 := by
  obtain ⟨m,hm,mx⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn (s := Icc T U ×ˢ Icc 0 Real.pi)
    ⟨(T,0),⟨le_rfl,hTU⟩,⟨le_rfl,Real.pi_pos.le⟩⟩ fun x hx => (c x hx).continuousWithinAt
  refine fun x hx => (mx hx).trans ?_
  by_contra! pos
  obtain ⟨⟨h₁,h₂⟩,h₃,h₄⟩ := id hm
  have i₁ : T < m.1 := h₁.lt_of_ne fun e => absurd (b₁ m.2 ⟨h₃,h₄⟩).1 (by rw [e]; exact pos.not_ge)
  have i₂ : m.1 < U := h₂.lt_of_ne fun e => absurd (b₁ m.2 ⟨h₃,h₄⟩).2 (by rw [← e]; exact pos.not_ge)
  have i₃ : 0 < m.2 := h₃.lt_of_ne fun e => absurd (b₂ m.1 ⟨h₁,h₂⟩).1 (by rw [show (m.1,(0:ℝ)) = m from Prod.ext rfl e]; exact pos.not_ge)
  have i₄ : m.2 < Real.pi := h₄.lt_of_ne fun e => absurd (b₂ m.1 ⟨h₁,h₂⟩).2 (by rw [← e]; exact pos.not_ge)
  have loc : IsLocalMax F m := mx.isLocalMax (prod_mem_nhds (Icc_mem_nhds i₁ i₂) (Icc_mem_nhds i₃ i₄))
  have t₁ : Tendsto (fun t => (t,m.2)) (𝓝 m.1) (𝓝 m) := continuousAt_id.prodMk_nhds continuousAt_const
  have t₂ : Tendsto (fun t => (m.1,t)) (𝓝 m.2) (𝓝 m) := continuousAt_const.prodMk_nhds continuousAt_id
  have d₁ := second_at_max (φ := fun t => F (t,m.2)) (t₁.eventually loc) ((c m hm).tendsto.comp t₁)
  have d₂ := second_at_max (φ := fun t => F (m.1,t)) (t₂.eventually loc) ((c m hm).tendsto.comp t₂)
  have := l m ⟨⟨i₁,i₂⟩,i₃,i₄⟩
  unfold lap at this
  linarith

/-! ### The barrier -/

def barrier (A c η : ℝ) (x : Plane) : ℝ :=
  A*(Real.exp (-x.1)*Real.sin x.2)-c*(Real.exp (-(3/2*x.1))*Real.sin x.2^2)+
    η*(Real.exp (x.1/2)*Real.cos (3/4*(x.2-Real.pi/2)))


theorem barrier_lap {A c η : ℝ} (hc : 0 ≤ c) (hη : 0 < η) {x : Plane} (h₀ : 0 ≤ x.2) (h₁ : x.2 ≤ Real.pi) :
    lap (barrier A c η) x < -(c/4*Real.exp (-(3/2*x.1))) := by
  obtain ⟨s,θ⟩ := x
  simp only at h₀ h₁
  have e₁ : deriv (deriv fun t => barrier A c η (t,θ)) s = A*(Real.exp (-s)*Real.sin θ)-c*(9/4*Real.exp (-(3/2*s))*Real.sin θ^2)+
      η*(1/4*Real.exp (s/2)*Real.cos (3/4*(θ-Real.pi/2))) := by
    have d₁ (t : ℝ) : HasDerivAt (fun t => barrier A c η (t,θ)) (A*(-Real.exp (-t)*Real.sin θ)-c*(-(3/2)*Real.exp (-(3/2*t))*Real.sin θ^2)+
        η*(1/2*Real.exp (t/2)*Real.cos (3/4*(θ-Real.pi/2)))) t := by
      have a₁ := ((((hasDerivAt_id t).neg.exp).mul_const (Real.sin θ)).const_mul A)
      have a₂ := (((((hasDerivAt_id t).const_mul (3/2)).neg.exp).mul_const (Real.sin θ^2)).const_mul c)
      have a₃ := ((((hasDerivAt_id t).div_const 2).exp.mul_const (Real.cos (3/4*(θ-Real.pi/2)))).const_mul η)
      refine ((a₁.sub a₂).add a₃).congr_deriv ?_
      simp; ring
    have d₂ : HasDerivAt (fun t => A*(-Real.exp (-t)*Real.sin θ)-c*(-(3/2)*Real.exp (-(3/2*t))*Real.sin θ^2)+
        η*(1/2*Real.exp (t/2)*Real.cos (3/4*(θ-Real.pi/2)))) (A*(Real.exp (-s)*Real.sin θ)-c*(9/4*Real.exp (-(3/2*s))*Real.sin θ^2)+
        η*(1/4*Real.exp (s/2)*Real.cos (3/4*(θ-Real.pi/2)))) s := by
      have a₁ := ((((hasDerivAt_id s).neg.exp).neg.mul_const (Real.sin θ)).const_mul A)
      have a₂ := (((((hasDerivAt_id s).const_mul (3/2)).neg.exp).const_mul (-(3/2))).mul_const (Real.sin θ^2)).const_mul c
      have a₃ := ((((((hasDerivAt_id s).div_const 2).exp).const_mul (1/2)).mul_const (Real.cos (3/4*(θ-Real.pi/2)))).const_mul η)
      refine ((a₁.sub a₂).add a₃).congr_deriv ?_
      simp; ring
    rw [show (deriv fun t => barrier A c η (t,θ)) = _ from funext fun t => (d₁ t).deriv,d₂.deriv]
  have e₂ : deriv (deriv fun t => barrier A c η (s,t)) θ = A*(Real.exp (-s)*(-Real.sin θ))-
      c*(Real.exp (-(3/2*s))*(2*(Real.cos θ^2-Real.sin θ^2)))+η*(Real.exp (s/2)*(-(9/16)*Real.cos (3/4*(θ-Real.pi/2)))) := by
    have d₁ (t : ℝ) : HasDerivAt (fun t => barrier A c η (s,t)) (A*(Real.exp (-s)*Real.cos t)-
        c*(Real.exp (-(3/2*s))*(2*Real.sin t*Real.cos t))+η*(Real.exp (s/2)*(-(3/4)*Real.sin (3/4*(t-Real.pi/2))))) t := by
      have a₁ := (((Real.hasDerivAt_sin t).const_mul (Real.exp (-s))).const_mul A)
      have a₂ := ((((Real.hasDerivAt_sin t).pow 2).const_mul (Real.exp (-(3/2*s)))).const_mul c)
      have a₃ := ((((((hasDerivAt_id t).sub_const (Real.pi/2)).const_mul (3/4)).cos).const_mul (Real.exp (s/2))).const_mul η)
      refine ((a₁.sub a₂).add a₃).congr_deriv ?_
      simp only [id_eq,Nat.cast_ofNat,Nat.add_one_sub_one,pow_one,mul_one]
      ring
    have d₂ : HasDerivAt (fun t => A*(Real.exp (-s)*Real.cos t)-c*(Real.exp (-(3/2*s))*(2*Real.sin t*Real.cos t))+
        η*(Real.exp (s/2)*(-(3/4)*Real.sin (3/4*(t-Real.pi/2))))) (A*(Real.exp (-s)*(-Real.sin θ))-
        c*(Real.exp (-(3/2*s))*(2*(Real.cos θ^2-Real.sin θ^2)))+η*(Real.exp (s/2)*(-(9/16)*Real.cos (3/4*(θ-Real.pi/2))))) θ := by
      have a₁ := (((Real.hasDerivAt_cos θ).const_mul (Real.exp (-s))).const_mul A)
      have a₂ := ((((Real.hasDerivAt_sin θ).const_mul 2).mul (Real.hasDerivAt_cos θ)).const_mul (Real.exp (-(3/2*s)))).const_mul c
      have a₃ := (((((((hasDerivAt_id θ).sub_const (Real.pi/2)).const_mul (3/4)).sin).const_mul (-(3/4))).const_mul (Real.exp (s/2))).const_mul η)
      refine ((a₁.sub a₂).add a₃).congr_deriv ?_
      simp; ring
    rw [show (deriv fun t => barrier A c η (s,t)) = _ from funext fun t => (d₁ t).deriv,d₂.deriv]
  have k : 0 < Real.cos (3/4*(θ-Real.pi/2)) := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos],by linarith [Real.pi_pos]⟩
  have p : 0 < η*(Real.exp (s/2)*Real.cos (3/4*(θ-Real.pi/2))) := by positivity
  have q : Real.sin θ^2 ≤ 1 := Real.sin_sq_le_one θ
  have r : 0 ≤ c*Real.exp (-(3/2*s)) := by positivity
  have t := mul_le_mul_of_nonneg_left q r
  have cs := Real.cos_sq θ
  unfold lap
  simp only
  rw [e₁,e₂,Real.cos_sq']
  nlinarith

theorem barrier_continuous (A c η : ℝ) : ContDiff ℝ ∞ (barrier A c η) := by
  unfold barrier
  fun_prop

theorem barrier_pos {A c η : ℝ} (hc : 0 ≤ c) (_ : c ≤ A) {x : Plane} (hs : 0 ≤ x.1) (h₀ : 0 ≤ x.2) (h₁ : x.2 ≤ Real.pi) :
    (A-c)*Real.exp (-x.1)*Real.sin x.2+η*(Real.exp (x.1/2)*Real.cos (3/4*(x.2-Real.pi/2))) ≤ barrier A c η x := by
  have s0 := Real.sin_nonneg_of_nonneg_of_le_pi h₀ h₁
  have s1 : Real.sin x.2^2 ≤ Real.sin x.2 := by nlinarith [Real.sin_le_one x.2]
  have e : Real.exp (-(3/2*x.1)) ≤ Real.exp (-x.1) := Real.exp_le_exp.mpr (by linarith)
  have := mul_le_mul_of_nonneg_left (mul_le_mul e s1 (sq_nonneg _) (Real.exp_pos _).le) hc
  unfold barrier
  linarith

theorem barrier_le {A c : ℝ} (hc : 0 ≤ c) (_ : 0 ≤ A) {x : Plane} : barrier A c 0 x ≤ A*Real.exp (-x.1) := by
  have h₁ : 0 ≤ c*(Real.exp (-(3/2*x.1))*Real.sin x.2^2) := by positivity
  have h₂ := mul_le_mul_of_nonneg_left (Real.sin_le_one x.2) (show 0 ≤ A*Real.exp (-x.1) by positivity)
  unfold barrier
  linarith

/-! ### The oscillation -/

theorem sin_lower {θ : ℝ} (h₀ : 0 ≤ θ) (h₁ : θ ≤ Real.pi) : min θ (Real.pi-θ) ≤ Real.pi/2*Real.sin θ := by
  have p := Real.pi_pos
  rcases le_total θ (Real.pi/2) with h | h
  · have := Real.mul_le_sin h₀ h
    have := mul_le_mul_of_nonneg_left this (show 0 ≤ Real.pi/2 by positivity)
    refine (min_le_left _ _).trans (this.trans' (le_of_eq ?_))
    field_simp
  · have := Real.mul_le_sin (show 0 ≤ Real.pi-θ by linarith) (by linarith)
    rw [Real.sin_pi_sub] at this
    have := mul_le_mul_of_nonneg_left this (show 0 ≤ Real.pi/2 by positivity)
    refine (min_le_right _ _).trans (this.trans' (le_of_eq ?_))
    field_simp

theorem slices {v : Plane → ℝ} {x : Plane} (h : ContDiffAt ℝ 2 v x) :
    ContDiffAt ℝ 2 (fun t => v (t,x.2)) x.1 ∧ ContDiffAt ℝ 2 (fun t => v (x.1,t)) x.2 :=
  ⟨h.comp x.1 (contDiffAt_id.prodMk contDiffAt_const),h.comp x.2 (contDiffAt_const.prodMk contDiffAt_id)⟩

theorem second_sub {f g : ℝ → ℝ} {x : ℝ} (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    deriv (deriv fun t => f t-g t) x = deriv (deriv f) x-deriv (deriv g) x := by
  have e : (deriv fun t => f t-g t) =ᶠ[𝓝 x] fun t => deriv f t-deriv g t := by
    filter_upwards [hf.eventually (by simp),hg.eventually (by simp)] with t h₁ h₂
    exact deriv_fun_sub (h₁.differentiableAt (by simp)) (h₂.differentiableAt (by simp))
  have d {f : ℝ → ℝ} (hf : ContDiffAt ℝ 2 f x) : DifferentiableAt ℝ (deriv f) x :=
    ((hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt (by simp)
  rw [e.deriv_eq,deriv_fun_sub (d hf) (d hg)]

theorem lap_sub {f g : Plane → ℝ} {x : Plane} (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    lap (fun x => f x-g x) x = lap f x-lap g x := by
  unfold lap
  rw [second_sub (slices hf).1 (slices hg).1,second_sub (slices hf).2 (slices hg).2]
  ring

/-- **The oscillation on the circles decays like `e^{-s}`.** -/
theorem oscillation {v : Plane → ℝ} {T K : ℝ} (hT : 0 ≤ T) (hK : 0 ≤ K) (sm : ∀ x : Plane, T ≤ x.1 → ContDiffAt ℝ 2 v x)
    (per : ∀ s θ, T ≤ s → v (s,θ+2*Real.pi) = v (s,θ)) (gr : ∀ x : Plane, T ≤ x.1 → |v x| ≤ K*(1+x.1))
    (eq : ∀ x : Plane, T ≤ x.1 → |lap v x| ≤ K*Real.exp (-(3/2*x.1))) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ s θ₁ θ₂ : ℝ, T ≤ s → |v (s,θ₁)-v (s,θ₂)| ≤ A*Real.exp (-s) := by
  -- the Lipschitz constant on the first circle
  obtain ⟨L,hL,lip⟩ : ∃ L : ℝ, 0 ≤ L ∧ ∀ a b : ℝ, |v (T,a)-v (T,b)| ≤ L*|a-b| := by
    have cd : ContDiff ℝ 1 fun t => v (T,t) := contDiff_iff_contDiffAt.mpr fun t => ((slices (sm (T,t) le_rfl)).2).of_le (by norm_num)
    have cc : Continuous (deriv fun t => v (T,t)) := cd.continuous_deriv le_rfl
    have pd : Function.Periodic (deriv fun t => v (T,t)) (2*Real.pi) := by
      intro t
      rw [← deriv_comp_add_const]
      congr 1
      exact funext fun t => per T t le_rfl
    obtain ⟨L,hL⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc 0 (0+2*Real.pi)) cc.continuousOn
    have bd (t : ℝ) : ‖deriv (fun t => v (T,t)) t‖ ≤ L := by
      obtain ⟨t',ht',e⟩ := pd.exists_mem_Ico₀ (by positivity : 0 < 2*Real.pi) t
      rw [e]
      exact hL t' ⟨ht'.1,by linarith [ht'.2]⟩
    refine ⟨L,(norm_nonneg _).trans (bd 0),fun a b => ?_⟩
    have := convex_univ.norm_image_sub_le_of_norm_deriv_le (f := fun t => v (T,t)) (fun t _ => (cd.differentiable (by simp)) t)
      (fun t _ => bd t) (mem_univ b) (mem_univ a)
    simpa [Real.norm_eq_abs] using this
  let c := 8*K
  let A := c+Real.pi*L*Real.exp T
  have c0 : 0 ≤ c := by positivity
  have cA : c ≤ A := le_add_of_nonneg_right (by positivity)
  have A0 : 0 ≤ A := c0.trans cA
  -- one sided bound for the odd difference
  have key (σ : ℝ) (hσ : |σ| = 1) (θ₀ s θ : ℝ) (hs : T ≤ s) (h₀ : 0 ≤ θ) (h₁ : θ ≤ Real.pi) :
      σ*(v (s,θ₀+θ)-v (s,θ₀-θ)) ≤ A*Real.exp (-s) := by
    let w : Plane → ℝ := fun x => σ*(v (x.1,θ₀+x.2)-v (x.1,θ₀-x.2))
    have sw (x : Plane) (hx : T ≤ x.1) : ContDiffAt ℝ 2 w x := by
      have a₁ : ContDiffAt ℝ 2 (fun x : Plane => v (x.1,θ₀+x.2)) x :=
        (sm (x.1,θ₀+x.2) hx).comp x (f := fun x : Plane => (x.1,θ₀+x.2)) (by fun_prop)
      have a₂ : ContDiffAt ℝ 2 (fun x : Plane => v (x.1,θ₀-x.2)) x :=
        (sm (x.1,θ₀-x.2) hx).comp x (f := fun x : Plane => (x.1,θ₀-x.2)) (by fun_prop)
      exact contDiffAt_const.mul (a₁.sub a₂)
    have lw (x : Plane) (hx : T ≤ x.1) : |lap w x| ≤ 2*K*Real.exp (-(3/2*x.1)) := by
      have p₁ := sm (x.1,θ₀+x.2) hx
      have p₂ := sm (x.1,θ₀-x.2) hx
      have e : lap w x = σ*(lap v (x.1,θ₀+x.2)-lap v (x.1,θ₀-x.2)) := by
        have two (φ : ℝ → ℝ) (t : ℝ) : deriv (deriv fun t => σ*φ t) t = σ*deriv (deriv φ) t := by
          rw [show (deriv fun t => σ*φ t) = fun t => σ*deriv φ t from funext fun t => deriv_const_mul_field σ,deriv_const_mul_field]
        have r₁ : deriv (deriv fun t => v (x.1,θ₀+t)) x.2 = deriv (deriv fun t => v (x.1,t)) (θ₀+x.2) := by
          rw [show (deriv fun t => v (x.1,θ₀+t)) = fun t => deriv (fun t => v (x.1,t)) (θ₀+t) from
            funext fun t => deriv_comp_const_add (fun t => v (x.1,t)) θ₀ t,deriv_comp_const_add]
        have r₂ : deriv (deriv fun t => v (x.1,θ₀-t)) x.2 = deriv (deriv fun t => v (x.1,t)) (θ₀-x.2) := by
          rw [show (deriv fun t => v (x.1,θ₀-t)) = fun t => -deriv (fun t => v (x.1,t)) (θ₀-t) from
            funext fun t => deriv_comp_const_sub (fun t => v (x.1,t)) θ₀ t,deriv.fun_neg,deriv_comp_const_sub,neg_neg]
        have q₁ : ContDiffAt ℝ 2 (fun t => v (x.1,θ₀+t)) x.2 := (slices p₁).2.comp x.2 (f := fun t => θ₀+t) (by fun_prop)
        have q₂ : ContDiffAt ℝ 2 (fun t => v (x.1,θ₀-t)) x.2 := (slices p₂).2.comp x.2 (f := fun t => θ₀-t) (by fun_prop)
        unfold lap
        simp only [w]
        rw [two (fun t => v (t,θ₀+x.2)-v (t,θ₀-x.2)),two (fun t => v (x.1,θ₀+t)-v (x.1,θ₀-t)),
          second_sub (slices p₁).1 (slices p₂).1,second_sub q₁ q₂,r₁,r₂]
        ring
      rw [e,abs_mul,hσ,one_mul]
      exact (abs_sub _ _).trans (by linarith [eq (x.1,θ₀+x.2) hx,eq (x.1,θ₀-x.2) hx])
    have gw (x : Plane) (hx : T ≤ x.1) : w x ≤ 2*K*(1+x.1) := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul,hσ,one_mul]
      exact (abs_sub _ _).trans (by linarith [gr (x.1,θ₀+x.2) hx,gr (x.1,θ₀-x.2) hx])
    have zero₁ (s : ℝ) : w (s,0) = 0 := by simp [w]
    have zero₂ (s : ℝ) (hs : T ≤ s) : w (s,Real.pi) = 0 := by
      have := per s (θ₀-Real.pi) hs
      rw [show θ₀-Real.pi+2*Real.pi = θ₀+Real.pi by ring] at this
      simp [w,this]
    have first (θ : ℝ) (h₀ : 0 ≤ θ) (h₁ : θ ≤ Real.pi) : w (T,θ) ≤ Real.pi*L*Real.sin θ := by
      have a₁ : w (T,θ) ≤ L*(2*θ) := by
        refine (le_abs_self _).trans ?_
        rw [abs_mul,hσ,one_mul]
        refine (lip _ _).trans_eq ?_
        rw [show θ₀+θ-(θ₀-θ) = 2*θ by ring,abs_of_nonneg (by linarith)]
      have a₂ : w (T,θ) ≤ L*(2*(Real.pi-θ)) := by
        refine (le_abs_self _).trans ?_
        rw [abs_mul,hσ,one_mul]
        have := per T (θ₀-θ) le_rfl
        rw [← this]
        refine (lip _ _).trans_eq ?_
        rw [show θ₀+θ-(θ₀-θ+2*Real.pi) = -(2*(Real.pi-θ)) by ring,abs_neg,abs_of_nonneg (by linarith)]
      have := mul_le_mul_of_nonneg_left (sin_lower h₀ h₁) hL
      rcases min_choice θ (Real.pi-θ) with e | e <;> rw [e] at this <;> linarith
    have k0 : 0 < Real.cos (3/8*Real.pi) := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos],by linarith [Real.pi_pos]⟩
    have kl {θ : ℝ} (h₀ : 0 ≤ θ) (h₁ : θ ≤ Real.pi) : Real.cos (3/8*Real.pi) ≤ Real.cos (3/4*(θ-Real.pi/2)) := by
      rw [← Real.cos_abs (3/4*(θ-Real.pi/2))]
      refine Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) (abs_le.mpr ⟨by linarith,by linarith⟩)
    have main (η : ℝ) (hη : 0 < η) : w (s,θ) ≤ barrier A c η (s,θ) := by
      have lim : Tendsto (fun U : ℝ => 2*K*(1+U)-η*(Real.exp (U/2)*Real.cos (3/8*Real.pi))) atTop atBot := by
        have h₁ : Tendsto (fun U : ℝ => (U/2)^1*Real.exp (-(U/2))) atTop (𝓝 0) :=
          (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp (tendsto_id.atTop_div_const two_pos)
        have h₂ : Tendsto (fun U : ℝ => Real.exp (-(U/2))) atTop (𝓝 0) :=
          Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.atTop_div_const two_pos)
        have h₃ : Tendsto (fun U : ℝ => 2*K*(Real.exp (-(U/2))+2*((U/2)^1*Real.exp (-(U/2))))-η*Real.cos (3/8*Real.pi)) atTop
            (𝓝 (-(η*Real.cos (3/8*Real.pi)))) := by
          simpa using ((h₂.add (h₁.const_mul 2)).const_mul (2*K)).sub_const (η*Real.cos (3/8*Real.pi))
        have h₄ : Tendsto (fun U : ℝ => Real.exp (U/2)) atTop atTop := Real.tendsto_exp_atTop.comp (tendsto_id.atTop_div_const two_pos)
        refine (h₄.atTop_mul_neg (by linarith [mul_pos hη k0]) h₃).congr fun U => ?_
        have : Real.exp (U/2)*Real.exp (-(U/2)) = 1 := by rw [← Real.exp_add,add_neg_cancel,Real.exp_zero]
        linear_combination (2*K*(1+U))*this
      obtain ⟨U,hU₁,hU₂⟩ := ((lim.eventually_le_atBot 0).and (eventually_ge_atTop s)).exists
      have bc := (barrier_continuous A c η)
      have := rectangle_max (F := fun x => w x-barrier A c η x) (hs.trans hU₂) (fun x hx => ((sw x hx.1.1).continuousAt).sub bc.continuous.continuousAt)
        (fun x hx => by
          rw [lap_sub (sw x hx.1.1.le) (bc.contDiffAt.of_le (by simp))]
          have b := barrier_lap (A := A) c0 hη hx.2.1.le hx.2.2.le (x := x)
          have := (abs_le.mp (lw x hx.1.1.le)).1
          have e : c/4 = 2*K := by simp only [c]; ring
          rw [e] at b
          linarith)
        (fun θ hθ => by
          constructor
          · have b := barrier_pos (η := η) c0 cA (x := (T,θ)) hT hθ.1 hθ.2
            simp only at b
            have e : (A-c)*Real.exp (-T) = Real.pi*L := by
              simp only [A,add_sub_cancel_left]
              rw [mul_assoc,← Real.exp_add,add_neg_cancel,Real.exp_zero,mul_one]
            rw [e] at b
            have p : 0 ≤ η*(Real.exp (T/2)*Real.cos (3/4*(θ-Real.pi/2))) := by
              have := k0.trans_le (kl hθ.1 hθ.2)
              positivity
            linarith [first θ hθ.1 hθ.2]
          · have b := barrier_pos (η := η) c0 cA (x := (U,θ)) (by linarith) hθ.1 hθ.2
            simp only at b
            have p : 0 ≤ (A-c)*Real.exp (-U)*Real.sin θ :=
              mul_nonneg (mul_nonneg (by linarith) (Real.exp_pos _).le) (Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2)
            have q := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (kl hθ.1 hθ.2) (Real.exp_pos (U/2)).le) hη.le
            linarith [gw (U,θ) (hs.trans hU₂)])
        (fun r hr => by
          have n {φ : ℝ} (h₀ : 0 ≤ φ) (h₁ : φ ≤ Real.pi) : 0 ≤ barrier A c η (r,φ) := by
            refine le_trans ?_ (barrier_pos (η := η) c0 cA (x := (r,φ)) (hT.trans hr.1) h₀ h₁)
            have := k0.trans_le (kl h₀ h₁)
            have := mul_nonneg (mul_nonneg (sub_nonneg.mpr cA) (Real.exp_pos (-r)).le) (Real.sin_nonneg_of_nonneg_of_le_pi h₀ h₁)
            have : 0 ≤ η*(Real.exp (r/2)*Real.cos (3/4*(φ-Real.pi/2))) := by positivity
            simp only
            linarith
          constructor
          · linarith [zero₁ r,n le_rfl Real.pi_pos.le]
          · linarith [zero₂ r hr.1,n Real.pi_pos.le le_rfl])
        (s,θ) ⟨⟨hs,hU₂⟩,h₀,h₁⟩
      linarith
    have lim : Tendsto (fun η : ℝ => barrier A c η (s,θ)) (𝓝[>] 0) (𝓝 (barrier A c 0 (s,θ))) := by
      have : Continuous fun η : ℝ => barrier A c η (s,θ) := by unfold barrier; fun_prop
      exact (this.tendsto 0).mono_left nhdsWithin_le_nhds
    exact (ge_of_tendsto lim (by filter_upwards [self_mem_nhdsWithin] with η hη using main η hη)).trans (barrier_le c0 A0)
  refine ⟨A,A0,fun s θ₁ θ₂ hs => ?_⟩
  have pd : Function.Periodic (fun t => v (s,t)) (2*Real.pi) := fun t => per s t hs
  obtain ⟨θ,hθ,e⟩ := pd.exists_mem_Ico (by positivity : 0 < 2*Real.pi) θ₁ θ₂
  replace e : v (s,θ₁) = v (s,θ) := e
  rw [e]
  have h (σ : ℝ) (hσ : |σ| = 1) := key σ hσ ((θ+θ₂)/2) s ((θ-θ₂)/2) hs (by linarith [hθ.1]) (by linarith [hθ.2])
  rw [show (θ+θ₂)/2+(θ-θ₂)/2 = θ by ring,show (θ+θ₂)/2-(θ-θ₂)/2 = θ₂ by ring] at h
  exact abs_le.mpr ⟨by linarith [h (-1) (by simp)],by linarith [h 1 (by simp)]⟩

/-! ### The mean value -/

/-- A function whose derivative decays has a limit, with the same rate. -/
theorem limit_of_deriv {φ g : ℝ → ℝ} {T C γ : ℝ} (hγ : 0 < γ) (hC : 0 ≤ C) (d : ∀ s, T ≤ s → HasDerivAt φ (g s) s)
    (b : ∀ s, T ≤ s → |g s| ≤ C*Real.exp (-(γ*s))) : ∃ l : ℝ, ∀ s, T ≤ s → |φ s-l| ≤ C/γ*Real.exp (-(γ*s)) := by
  let e : ℝ → ℝ := fun s => C/γ*Real.exp (-(γ*s))
  have de (s : ℝ) : HasDerivAt e (-(C*Real.exp (-(γ*s)))) s := by
    refine ((((hasDerivAt_id s).const_mul γ).neg.exp).const_mul (C/γ)).congr_deriv ?_
    simp only [id_eq,mul_one,Pi.neg_apply]
    field_simp
  have mono : MonotoneOn (fun s => φ s-e s) (Ici T) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici T) (fun s hs => ((d s hs).sub (de s)).continuousAt.continuousWithinAt)
      (fun s hs => ((d s (interior_subset hs)).sub (de s)).differentiableAt.differentiableWithinAt) fun s hs => ?_
    change 0 ≤ deriv (φ-e) s
    rw [((d s (interior_subset hs)).sub (de s)).deriv]
    linarith [(abs_le.mp (b s (interior_subset hs))).1]
  have anti : AntitoneOn (fun s => φ s+e s) (Ici T) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici T) (fun s hs => ((d s hs).add (de s)).continuousAt.continuousWithinAt)
      (fun s hs => ((d s (interior_subset hs)).add (de s)).differentiableAt.differentiableWithinAt) fun s hs => ?_
    change deriv (φ+e) s ≤ 0
    rw [((d s (interior_subset hs)).add (de s)).deriv]
    linarith [(abs_le.mp (b s (interior_subset hs))).2]
  have e0 (s : ℝ) : 0 ≤ e s := by positivity
  -- all lower values are below all upper values
  have cross (s t : ℝ) (hs : T ≤ s) (ht : T ≤ t) : φ s-e s ≤ φ t+e t := by
    have h₁ := mono hs (show max s t ∈ Ici T from hs.trans (le_max_left _ _)) (le_max_left s t)
    have h₂ := anti ht (show max s t ∈ Ici T from hs.trans (le_max_left _ _)) (le_max_right s t)
    simp only at h₁ h₂
    linarith [e0 (max s t)]
  let V := (fun s => φ s-e s) '' Ici T
  have ne : V.Nonempty := ⟨_,T,show T ≤ T from le_rfl,rfl⟩
  have ub (t : ℝ) (ht : T ≤ t) : φ t+e t ∈ upperBounds V := by rintro _ ⟨s,hs,rfl⟩; exact cross s t hs ht
  refine ⟨sSup V,fun s hs => abs_le.mpr ⟨?_,?_⟩⟩
  · linarith [csSup_le ne (ub s hs)]
  · linarith [le_csSup ⟨_,ub T le_rfl⟩ ⟨s,hs,rfl⟩]

/-- Differentiation of the integral over a circle. -/
theorem circle_deriv {F F' : ℝ → ℝ → ℝ} {T s : ℝ} (hs : T < s) (cF : ∀ t, T < t → Continuous (F t))
    (cF' : ContinuousOn (uncurry F') (Ioi T ×ˢ univ)) (d : ∀ t, T < t → ∀ y, HasDerivAt (fun t => F t y) (F' t y) t) :
    HasDerivAt (fun t => ∫ y in (0:ℝ)..2*Real.pi, F t y) (∫ y in (0:ℝ)..2*Real.pi, F' s y) s := by
  obtain ⟨r,hr,sub⟩ : ∃ r > 0, closedBall s r ⊆ Ioi T := Metric.nhds_basis_closedBall.mem_iff.mp (Ioi_mem_nhds hs)
  obtain ⟨M,hM⟩ := ((isCompact_closedBall s r).prod (isCompact_uIcc (a := 0) (b := 2*Real.pi))).exists_bound_of_continuousOn
    (cF'.mono (prod_mono sub (subset_univ _)))
  have cF's : Continuous (F' s) := by
    rw [← continuousOn_univ]
    exact cF'.comp (f := fun y => (s,y)) (by fun_prop) fun y _ => ⟨hs,mem_univ _⟩
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (bound := fun _ => M) (ball_mem_nhds s hr) ?_ ?_ ?_ ?_ ?_ ?_).2
  · filter_upwards [Ioi_mem_nhds hs] with t ht using (cF t ht).aestronglyMeasurable
  · exact (cF s hs).intervalIntegrable _ _
  · exact cF's.aestronglyMeasurable
  · exact Eventually.of_forall fun y hy t ht => hM (t,y) ⟨ball_subset_closedBall ht,uIoc_subset_uIcc hy⟩
  · exact intervalIntegrable_const
  · exact Eventually.of_forall fun y _ t ht => d t (sub (ball_subset_closedBall ht)) y

/-- **The expansion on the end of a cylinder.** -/
theorem cylinder_expansion {v : Plane → ℝ} {T K : ℝ} (hT : 0 ≤ T) (hK : 0 ≤ K) (sm : ∀ x : Plane, T ≤ x.1 → ContDiffAt ℝ 2 v x)
    (per : ∀ s θ, T ≤ s → v (s,θ+2*Real.pi) = v (s,θ)) (gr : ∀ x : Plane, T ≤ x.1 → |v x| ≤ K*(1+x.1))
    (eq : ∀ x : Plane, T ≤ x.1 → |lap v x| ≤ K*Real.exp (-(3/2*x.1))) :
    ∃ B C A : ℝ, ∀ x : Plane, T+1 ≤ x.1 → |v x-(B*x.1+C)| ≤ A*Real.exp (-x.1) := by
  obtain ⟨A,hA,osc⟩ := oscillation hT hK sm per gr eq
  have op : IsOpen {x : Plane | T < x.1} := isOpen_lt continuous_const continuous_fst
  have cv : ContDiffOn ℝ 2 v {x : Plane | T < x.1} := fun x hx => (sm x (le_of_lt hx)).contDiffWithinAt
  -- partial derivatives as continuous functions
  let ds : Plane → ℝ := fun x => fderiv ℝ v x (1,0)
  let dθ : Plane → ℝ := fun x => fderiv ℝ v x (0,1)
  have c₁ (e : Plane) : ContDiffOn ℝ 1 (fun x => fderiv ℝ v x e) {x : Plane | T < x.1} :=
    (cv.fderiv_of_isOpen op (m := 1) (by norm_num)).clm_apply contDiffOn_const
  have hs (s θ : ℝ) (h : T < s) : HasDerivAt (fun t => v (t,θ)) (ds (s,θ)) s :=
    ((sm (s,θ) h.le).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s ((hasDerivAt_id s).prodMk (hasDerivAt_const s θ))
  have hθ (s θ : ℝ) (h : T < s) : HasDerivAt (fun t => v (s,t)) (dθ (s,θ)) θ :=
    ((sm (s,θ) h.le).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt θ ((hasDerivAt_const θ s).prodMk (hasDerivAt_id θ))
  have hd {e : Plane} {x : Plane} (h : T < x.1) : HasFDerivAt (fun x => fderiv ℝ v x e) (fderiv ℝ (fun x => fderiv ℝ v x e) x) x :=
    (((c₁ e).contDiffAt (op.mem_nhds h)).differentiableAt (by simp)).hasFDerivAt
  let dss : Plane → ℝ := fun x => fderiv ℝ ds x (1,0)
  let dθθ : Plane → ℝ := fun x => fderiv ℝ dθ x (0,1)
  have hss (s θ : ℝ) (h : T < s) : HasDerivAt (fun t => ds (t,θ)) (dss (s,θ)) s :=
    (hd (e := (1,0)) (x := (s,θ)) h).comp_hasDerivAt (f := fun t => (t,θ)) s ((hasDerivAt_id s).prodMk (hasDerivAt_const s θ))
  have hθθ (s θ : ℝ) (h : T < s) : HasDerivAt (fun t => dθ (s,t)) (dθθ (s,θ)) θ :=
    (hd (e := (0,1)) (x := (s,θ)) h).comp_hasDerivAt (f := fun t => (s,t)) θ ((hasDerivAt_const θ s).prodMk (hasDerivAt_id θ))
  have el (s θ : ℝ) (h : T < s) : lap v (s,θ) = dss (s,θ)+dθθ (s,θ) := by
    have e₁ : (deriv fun t => v (t,θ)) =ᶠ[𝓝 s] fun t => ds (t,θ) := by
      filter_upwards [Ioi_mem_nhds h] with t ht using (hs t θ ht).deriv
    have e₂ : (deriv fun t => v (s,t)) = fun t => dθ (s,t) := funext fun t => (hθ s t h).deriv
    unfold lap
    simp only
    rw [e₁.deriv_eq,(hss s θ h).deriv,e₂,(hθθ s θ h).deriv]
  have c₂ {e e' : Plane} : ContinuousOn (fun x => fderiv ℝ (fun x => fderiv ℝ v x e) x e') {x : Plane | T < x.1} :=
    ((c₁ e).continuousOn_fderiv_of_isOpen op le_rfl).clm_apply continuousOn_const
  have line {f : Plane → ℝ} (cf : ContinuousOn f {x : Plane | T < x.1}) {s : ℝ} (h : T < s) : Continuous fun y => f (s,y) := by
    rw [← continuousOn_univ]
    exact cf.comp (f := fun y => (s,y)) (by fun_prop) fun y _ => h
  have se : (Ioi T ×ˢ univ : Set Plane) = {x : Plane | T < x.1} := by ext x; simp
  let m : ℝ → ℝ := fun s => ∫ y in (0:ℝ)..2*Real.pi, v (s,y)
  let m₁ : ℝ → ℝ := fun s => ∫ y in (0:ℝ)..2*Real.pi, ds (s,y)
  have dm (s : ℝ) (h : T < s) : HasDerivAt m (m₁ s) s :=
    circle_deriv (F := fun s y => v (s,y)) (F' := fun s y => ds (s,y)) h (fun t ht => line cv.continuousOn ht)
      (by rw [se]; exact (c₁ (1,0)).continuousOn) fun t ht y => hs t y ht
  have dm₁ (s : ℝ) (h : T < s) : HasDerivAt m₁ (∫ y in (0:ℝ)..2*Real.pi, dss (s,y)) s :=
    circle_deriv (F := fun s y => ds (s,y)) (F' := fun s y => dss (s,y)) h (fun t ht => line (c₁ (1,0)).continuousOn ht)
      (by rw [se]; exact c₂) fun t ht y => hss t y ht
  have p2 : 0 < 2*Real.pi := by positivity
  have mm (s : ℝ) (h : T < s) : |∫ y in (0:ℝ)..2*Real.pi, dss (s,y)| ≤ 2*Real.pi*K*Real.exp (-(3/2*s)) := by
    have z : ∫ y in (0:ℝ)..2*Real.pi, dθθ (s,y) = 0 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hθθ s y h) ((line c₂ h).intervalIntegrable _ _)]
      have : (fun t => v (s,t)) = fun t => v (s,t+2*Real.pi) := funext fun t => (per s t h.le).symm
      have e₁ : dθ (s,2*Real.pi) = dθ (s,0) := by
        rw [← (hθ s (2*Real.pi) h).deriv,← (hθ s 0 h).deriv]
        conv_rhs => rw [this]
        rw [deriv_comp_add_const (fun t => v (s,t)),zero_add]
      rw [e₁,sub_self]
    have e : ∫ y in (0:ℝ)..2*Real.pi, dss (s,y) = ∫ y in (0:ℝ)..2*Real.pi, lap v (s,y) := by
      rw [show (fun y => lap v (s,y)) = fun y => dss (s,y)+dθθ (s,y) from funext fun y => el s y h,
        intervalIntegral.integral_add ((line c₂ h).intervalIntegrable _ _) ((line c₂ h).intervalIntegrable _ _),z,add_zero]
    rw [e,← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := K*Real.exp (-(3/2*s))) fun y _ => eq (s,y) h.le).trans_eq ?_
    rw [sub_zero,abs_of_pos p2]
    ring
  obtain ⟨b,hb⟩ := limit_of_deriv (T := T+1) (γ := 3/2) (by norm_num) (by positivity) (fun s h => dm₁ s (by linarith)) fun s h => mm s (by linarith)
  have dn (s : ℝ) (h : T+1 ≤ s) : HasDerivAt (fun s => m s-b*s) (m₁ s-b) s := by
    refine ((dm s (by linarith)).sub ((hasDerivAt_id s).const_mul b)).congr_deriv ?_
    rw [mul_one]
  obtain ⟨c,hc⟩ := limit_of_deriv (γ := 3/2) (by norm_num) (by positivity) dn hb
  refine ⟨b/(2*Real.pi),c/(2*Real.pi),A+2*Real.pi*K/(3/2)/(3/2),fun x hx => ?_⟩
  obtain ⟨s,θ⟩ := x
  simp only at hx ⊢
  have h : T < s := by linarith
  have o : |2*Real.pi*v (s,θ)-m s| ≤ 2*Real.pi*(A*Real.exp (-s)) := by
    have e : 2*Real.pi*v (s,θ)-m s = ∫ y in (0:ℝ)..2*Real.pi, (v (s,θ)-v (s,y)) := by
      rw [intervalIntegral.integral_sub intervalIntegrable_const ((line cv.continuousOn h).intervalIntegrable _ _),
        intervalIntegral.integral_const,sub_zero,smul_eq_mul]
    rw [e,← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const fun y _ => osc s θ y h.le).trans_eq ?_
    rw [sub_zero,abs_of_pos p2]
    ring
  have q := hc s hx
  have ex : Real.exp (-(3/2*s)) ≤ Real.exp (-s) := Real.exp_le_exp.mpr (by linarith)
  have q' := q.trans (mul_le_mul_of_nonneg_left ex (by positivity))
  have t : |2*Real.pi*(v (s,θ)-(b/(2*Real.pi)*s+c/(2*Real.pi)))| ≤ 2*Real.pi*(A*Real.exp (-s))+2*Real.pi*K/(3/2)/(3/2)*Real.exp (-s) := by
    have e : 2*Real.pi*(v (s,θ)-(b/(2*Real.pi)*s+c/(2*Real.pi))) = (2*Real.pi*v (s,θ)-m s)+(m s-b*s-c) := by
      field_simp
      ring
    rw [e]
    exact (abs_add_le _ _).trans (add_le_add o q')
  rw [abs_mul,abs_of_pos p2] at t
  have one : 1 ≤ 2*Real.pi := by linarith [Real.pi_gt_three]
  have z : 0 ≤ 2*Real.pi*K/(3/2)/(3/2)*Real.exp (-s) := by positivity
  have := mul_le_mul_of_nonneg_right one z
  refine le_of_mul_le_mul_left (t.trans ?_) p2
  linarith

end SteklovLean.Realization.Flux.CylinderEnd
