module

public import SteklovLean.Realization.Flux.EndRegular

@[expose] public section

/-!
# The axial flux of an end vanishes in the limit

For an end `Φ = (ρ e^{t+iθ}(1+q), μt+ζ+p)` with decaying `q`, `p` the flux of the rotation about the vertical axis through the circle
`t = T` tends to zero. With `W = ∂_θ Φ` and the unit normal `N` the density is `⟪e₃,W⟫⟪Φ,N⟫ - ⟪e₃,N⟫⟪Φ,W⟫`. The first term is
`O((1+t) e^{-δt})`, the second is `-∂_θ|Φ|²/2 + O((1+t) e^{-δt})`, because `1 - ⟪e₃,N⟫ = O(e^{-2t})`.
-/

noncomputable section
open Set Filter Topology Metric Function MeasureTheory
open scoped ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace SteklovLean.Realization.Flux.EndDecay
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.BridgeScale
local notation "Plane" => ℝ × ℝ
local notation "E3" => ExteriorAmbient
local notation "cross" => articleAmbientCross

theorem hor_norm_sq (X : E3) : ‖hor X‖^2 = X 0^2+X 1^2 := by
  rw [← Complex.normSq_eq_norm_sq]; simp [hor,Complex.normSq_apply]; ring

/-- The identity of Lagrange for the density. -/
theorem axial_split (Γ W N : E3) : ⟪cross (vec3 0 0 1) Γ,cross W N⟫ = W 2*⟪Γ,N⟫-N 2*⟪Γ,W⟫ := by
  rw [cross_eq,cross_eq,inner_eq,inner_eq,inner_eq]
  simp [vec3]
  ring

/-- **The density of the axial flux at one point.** Here `r` is the radius, `ε` bounds the decaying terms. -/
theorem axial_density {Γ V W : E3} {r ε m b : ℝ} (hr : 1 ≤ r) (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (hm : 1 ≤ m) (hb : 1 ≤ b)
    (g₁ : ‖hor Γ‖ ≤ 2*r) (g₂ : |Γ 2| ≤ m*b) (v₁ : ‖hor V‖ ≤ 2*r) (v₂ : |V 2| ≤ m) (w₁ : ‖hor W‖ ≤ 2*r) (w₂ : |W 2| ≤ ε)
    (d : r^2/2 ≤ (cross V W) 2) (gw : |⟪Γ,W⟫| ≤ (2*r^2+m*b)*ε) :
    |⟪cross (vec3 0 0 1) Γ,cross W (‖cross V W‖⁻¹ • cross V W)⟫+⟪Γ,W⟫| ≤ 400*m^3*b*ε := by
  set c := cross V W with hc
  have r0 : 0 < r := by linarith
  have c3 : 0 < c 2 := lt_of_lt_of_le (by positivity) d
  have ch : ‖hor c‖ ≤ 4*r*m := by
    have e : hor c = Complex.I*((V 2:ℝ)*hor W)+-Complex.I*((W 2:ℝ)*hor V) := by
      rw [hc,cross_eq]
      apply Complex.ext <;> simp [hor,vec3] <;> ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    simp only [norm_mul,norm_neg,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs]
    have a₁ := mul_le_mul v₂ w₁ (norm_nonneg _) (by linarith)
    have a₂ := mul_le_mul (w₂.trans (hε1.trans hm)) v₁ (norm_nonneg _) (by linarith)
    linarith
  have nn : ‖c‖^2 = ‖hor c‖^2+c 2^2 := by
    rw [hor_norm_sq,← real_inner_self_eq_norm_sq,inner_eq]; ring
  have nc : c 2 ≤ ‖c‖ := (sq_le_sq₀ c3.le (norm_nonneg _)).mp (by rw [nn]; linarith [sq_nonneg ‖hor c‖])
  have n0 : 0 < ‖c‖ := c3.trans_le nc
  have rc : r^2/2 ≤ ‖c‖ := d.trans nc
  set N := ‖c‖⁻¹ • c with hN
  have N2 : N 2 = c 2/‖c‖ := by simp [hN,div_eq_inv_mul]
  have Nh : ‖hor N‖ ≤ 8*m/r := by
    have e : hor N = ((‖c‖⁻¹:ℝ):ℂ)*hor c := by
      apply Complex.ext <;> simp [hor,hN]
    rw [e,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr n0),inv_mul_eq_div,div_le_div_iff₀ n0 r0]
    calc _ ≤ 4*r*m*r := mul_le_mul_of_nonneg_right ch r0.le
      _ = 8*m*(r^2/2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left rc (by positivity)
  have N2le : N 2 ≤ 1 := by rw [N2]; exact (div_le_one n0).mpr nc
  have N20 : 0 ≤ N 2 := by rw [N2]; positivity
  have nN : ‖hor N‖^2+N 2^2 = 1 := by
    have : ‖N‖ = 1 := by rw [hN,norm_smul,norm_inv,norm_norm,inv_mul_cancel₀ n0.ne']
    have e : ‖N‖^2 = ‖hor N‖^2+N 2^2 := by rw [hor_norm_sq,← real_inner_self_eq_norm_sq,inner_eq]; ring
    rw [← e,this,one_pow]
  have gap : |1-N 2| ≤ 64*m^2/r^2 := by
    rw [abs_of_nonneg (by linarith)]
    have s : ‖hor N‖^2 ≤ (8*m/r)^2 := pow_le_pow_left₀ (norm_nonneg _) Nh 2
    have e : (8*m/r)^2 = 64*m^2/r^2 := by rw [div_pow]; ring
    nlinarith
  have gN : |⟪Γ,N⟫| ≤ 17*m*b := by
    rw [inner_hor]
    have a₁ : |((starRingEnd ℂ) (hor Γ)*hor N).re| ≤ 2*r*(8*m/r) := by
      refine (Complex.abs_re_le_norm _).trans ?_
      rw [norm_mul,RCLike.norm_conj]
      exact mul_le_mul g₁ Nh (norm_nonneg _) (by positivity)
    have e : 2*r*(8*m/r) = 16*m := by field_simp; ring
    have a₂ : |Γ 2*N 2| ≤ m*b := by
      rw [abs_mul,abs_of_nonneg N20]
      exact (mul_le_of_le_one_right (abs_nonneg _) N2le).trans g₂
    have := (abs_add_le (((starRingEnd ℂ) (hor Γ)*hor N).re) (Γ 2*N 2)).trans (add_le_add (a₁.trans e.le) a₂)
    refine this.trans ?_
    nlinarith
  rw [axial_split]
  have e : W 2*⟪Γ,N⟫-N 2*⟪Γ,W⟫+⟪Γ,W⟫ = W 2*⟪Γ,N⟫+(1-N 2)*⟪Γ,W⟫ := by ring
  rw [e]
  have b₁ : |W 2*⟪Γ,N⟫| ≤ ε*(17*m*b) := by
    rw [abs_mul]; exact mul_le_mul w₂ gN (abs_nonneg _) hε
  have b₂ : |(1-N 2)*⟪Γ,W⟫| ≤ 192*m^3*b*ε := by
    rw [abs_mul]
    refine (mul_le_mul gap gw (abs_nonneg _) (by positivity)).trans ?_
    have r2 : 1 ≤ r^2 := one_le_pow₀ hr
    have f : 64*m^2/r^2*((2*r^2+m*b)*ε) = 64*m^2*(2+m*b/r^2)*ε := by field_simp
    rw [f]
    have mb : 1 ≤ m*b := one_le_mul_of_one_le_of_one_le hm hb
    have g : m*b/r^2 ≤ m*b := div_le_self (by positivity) r2
    calc _ ≤ 64*m^2*(3*(m*b))*ε := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) hε
      _ = _ := by ring
  refine (abs_add_le _ _).trans ((add_le_add b₁ b₂).trans ?_)
  have m2 : m ≤ m^3 := by nlinarith [mul_nonneg (by linarith : 0 ≤ m) (by nlinarith : 0 ≤ m^2-1)]
  have : m*b*ε ≤ m^3*b*ε := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right m2 (by linarith)) hε
  have : 0 ≤ m^3*b*ε := by positivity
  linarith

theorem dec₀.at {E : Type} [NormedAddCommGroup E] {α δ : ℝ} {g : Plane → E} (h : dec₀ α δ g) :
    ∃ C T : ℝ, 0 ≤ C ∧ ∀ x : Plane, T ≤ x.1 → ‖g x‖ ≤ C*Real.exp (-(δ*x.1)) := by
  obtain ⟨C,T,hC,-,H⟩ := h
  exact ⟨C,T,hC,fun x hx => (H x.1 hx x x le_rfl le_rfl).1⟩

/-- The density on an end, with the exact term `∂_θ|Φ|²/2` split off. -/
theorem endForm.axial_density {α δ : ℝ} (hδ : 0 < δ) {ρ μ ζ : ℝ} (hρ : 0 < ρ) {Φ : Plane → E3} {T₀ : ℝ}
    {q : Plane → ℂ} {p : Plane → ℝ} (h : endForm α δ 2 ρ μ ζ Φ T₀ q p) :
    ∃ C T' : ℝ, 0 ≤ C ∧ ∀ x : Plane, T' ≤ x.1 → DifferentiableAt ℝ Φ x ∧
      |fluxForm (rotationField 1) Φ (0,1) x+⟪Φ x,fderiv ℝ Φ x (0,1)⟫| ≤ C*((1+x.1)*Real.exp (-(δ*x.1))) := by
  obtain ⟨T₁,hT₁,D⟩ := h.derivative
  obtain ⟨T₂,-,s₂⟩ := h.decq.zero.small hδ (show (0:ℝ) < 1/20 by norm_num)
  obtain ⟨T₃,-,s₃⟩ := h.decq.2.2.zero.small hδ (show (0:ℝ) < 1/20 by norm_num)
  obtain ⟨T₄,-,s₄⟩ := h.decp.zero.small hδ one_pos
  obtain ⟨T₅,-,s₅⟩ := h.decp.2.2.zero.small hδ one_pos
  obtain ⟨C₁,T₆,hC₁,b₁⟩ := h.decq.2.2.zero.at
  obtain ⟨C₂,T₇,hC₂,b₂⟩ := h.decp.2.2.zero.at
  let m := |μ|+|ζ|+2
  have hm : 1 ≤ m := by have := abs_nonneg μ; have := abs_nonneg ζ; change 1 ≤ |μ|+|ζ|+2; linarith
  obtain ⟨T₈,-,s₈⟩ : ∃ T : ℝ, 0 ≤ T ∧ ∀ t : ℝ, T ≤ t → (C₁+C₂)*Real.exp (-(δ*t)) < 1 := by
    have l : Tendsto (fun a : ℝ => (C₁+C₂)*Real.exp (-(δ*a))) atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hδ)).const_mul (C₁+C₂)
    obtain ⟨T,h⟩ := eventually_atTop.mp (l.eventually_lt_const one_pos)
    exact ⟨max 0 T,le_max_left _ _,fun t ht => h t ((le_max_right _ _).trans ht)⟩
  let T' := |T₀|+|T₁|+|T₂|+|T₃|+|T₄|+|T₅|+|T₆|+|T₇|+|T₈|+|Real.log ρ⁻¹|
  refine ⟨400*m^3*(C₁+C₂),T',by positivity,fun x hx => ?_⟩
  have big : ∀ t ∈ [T₀,T₁,T₂,T₃,T₄,T₅,T₆,T₇,T₈,Real.log ρ⁻¹,0], t ≤ x.1 := by
    have := abs_nonneg T₀; have := abs_nonneg T₁; have := abs_nonneg T₂; have := abs_nonneg T₃; have := abs_nonneg T₄
    have := abs_nonneg T₅; have := abs_nonneg T₆; have := abs_nonneg T₇; have := abs_nonneg T₈; have := abs_nonneg (Real.log ρ⁻¹)
    have := le_abs_self T₀; have := le_abs_self T₁; have := le_abs_self T₂; have := le_abs_self T₃; have := le_abs_self T₄
    have := le_abs_self T₅; have := le_abs_self T₆; have := le_abs_self T₇; have := le_abs_self T₈; have := le_abs_self (Real.log ρ⁻¹)
    change |T₀|+|T₁|+|T₂|+|T₃|+|T₄|+|T₅|+|T₆|+|T₇|+|T₈|+|Real.log ρ⁻¹| ≤ x.1 at hx
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> linarith
  simp only [List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq] at big
  obtain ⟨t₀,t₁,t₂,t₃,t₄,t₅,t₆,t₇,t₈,t₉,x0⟩ := big
  obtain ⟨-,-,L,hL,f⟩ := D x t₁
  refine ⟨hL.differentiableAt,?_⟩
  set r := ρ*Real.exp x.1 with hr
  have r1 : 1 ≤ r := by
    have := Real.exp_le_exp.mpr t₉
    rw [Real.exp_log (inv_pos.mpr hρ)] at this
    calc 1 = ρ*ρ⁻¹ := (mul_inv_cancel₀ hρ.ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_left this hρ.le
  have npol : ‖(ρ:ℂ)*polar x‖ = r := by
    rw [norm_mul,norm_polar,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hρ]
  have q₀ := s₂ x t₂
  have qd (v : Plane) (hv : ‖v‖ ≤ 1) : ‖fderiv ℝ q x v‖ ≤ ‖fderiv ℝ q x‖ := (fderiv ℝ q x).le_of_opNorm_le_of_le le_rfl hv |>.trans_eq (mul_one _)
  have pd (v : Plane) (hv : ‖v‖ ≤ 1) : |fderiv ℝ p x v| ≤ ‖fderiv ℝ p x‖ := (fderiv ℝ p x).le_of_opNorm_le_of_le le_rfl hv |>.trans_eq (mul_one _)
  have n₁ : ‖((1,0) : Plane)‖ ≤ 1 := by simp [Prod.norm_def]
  have n₂ : ‖((0,1) : Plane)‖ ≤ 1 := by simp [Prod.norm_def]
  have q₁ := (qd _ n₁).trans (s₃ x t₃).le
  have q₂ := (qd _ n₂).trans (s₃ x t₃).le
  have eA : ‖coefA q x-1‖ ≤ 1/10 := by
    have : coefA q x-1 = q x+fderiv ℝ q x (1,0) := by unfold coefA; ring
    rw [this]; exact (norm_add_le _ _).trans (by linarith)
  have eB : ‖coefB q x-Complex.I‖ ≤ 1/10 := by
    have : coefB q x-Complex.I = Complex.I*q x+fderiv ℝ q x (0,1) := by unfold coefB; ring
    rw [this]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,Complex.norm_I,one_mul]; linarith
  have nA : ‖coefA q x‖ ≤ 2 := by
    have := norm_sub_norm_le (coefA q x) 1; rw [norm_one] at this; linarith
  have nB : ‖coefB q x‖ ≤ 2 := by
    have := norm_sub_norm_le (coefB q x) Complex.I; rw [Complex.norm_I] at this; linarith
  have hV := (f (1,0)).1
  have hW := (f (0,1)).1
  have hV2 := (f (1,0)).2
  have hW2 := (f (0,1)).2
  simp only [Complex.ofReal_one,Complex.ofReal_zero,one_mul,zero_mul,add_zero,zero_add] at hV hW hV2 hW2
  have hΓ := h.horizontal x t₀
  have hΓ2 := h.height x t₀
  set ε := (C₁+C₂)*Real.exp (-(δ*x.1)) with hε
  have e0 : 0 < Real.exp (-(δ*x.1)) := Real.exp_pos _
  have ε0 : 0 ≤ ε := by positivity
  have qε : ‖fderiv ℝ q x‖ ≤ ε := (b₁ x t₆).trans (by rw [hε]; nlinarith)
  have pε : ‖fderiv ℝ p x‖ ≤ ε := (b₂ x t₇).trans (by rw [hε]; nlinarith)
  have nq : ‖1+q x‖ ≤ 2 := (norm_add_le _ _).trans (by rw [norm_one]; linarith)
  have w2 : |L (0,1) 2| ≤ ε := by rw [hW2]; exact (pd _ n₂).trans pε
  have γ2 : |Φ x 2| ≤ m*(1+x.1) := by
    have p1 : |p x| < 1 := s₄ x t₄
    rw [hΓ2]
    have a := (abs_add_le (μ*x.1+ζ) (p x)).trans (add_le_add_left (abs_add_le (μ*x.1) ζ) _)
    rw [abs_mul,abs_of_nonneg x0] at a
    change _ ≤ (|μ|+|ζ|+2)*(1+x.1)
    nlinarith [abs_nonneg μ,abs_nonneg ζ,mul_nonneg (abs_nonneg ζ) x0]
  have key := EndDecay.axial_density (Γ := Φ x) (V := L (1,0)) (W := L (0,1)) (r := r) (ε := ε) (m := m) (b := 1+x.1) r1 ε0
    (s₈ _ t₈).le hm (by linarith)
    (by rw [hΓ,norm_mul,npol]; nlinarith) γ2 (by rw [hV,norm_mul,npol]; nlinarith)
    (by
      rw [hV2]
      have := (pd _ n₁).trans (s₅ x t₅).le
      refine (abs_add_le _ _).trans ?_
      change _ ≤ |μ|+|ζ|+2
      linarith [abs_nonneg ζ]) (by rw [hW,norm_mul,npol]; nlinarith) w2 ?_ ?_
  · have e₀ : fderiv ℝ Φ x = L := hL.fderiv
    unfold fluxForm rotationField unitCross crossOf
    rw [e₀,inv_one,one_smul]
    refine key.trans_eq ?_
    rw [hε]; ring
  · have e₁ : (cross (L (1,0)) (L (0,1))) 2 = ((starRingEnd ℂ) (hor (L (1,0)))*hor (L (0,1))).im := by
      rw [cross_eq]; simp [vec3,hor]; ring
    have e₂ : (starRingEnd ℂ) (hor (L (1,0)))*hor (L (0,1)) = (r^2:ℝ)*((starRingEnd ℂ) (coefA q x)*coefB q x) := by
      rw [hV,hW,← npol,Complex.sq_norm,Complex.normSq_eq_conj_mul_self]
      simp only [map_mul]; ring
    rw [e₁,e₂,Complex.im_ofReal_mul]
    have b : ‖(starRingEnd ℂ) (coefA q x)*coefB q x-Complex.I‖ ≤ 1/2 := by
      have : (starRingEnd ℂ) (coefA q x)*coefB q x-Complex.I =
          (starRingEnd ℂ) (coefA q x-1)*coefB q x+(coefB q x-Complex.I) := by
        rw [map_sub,map_one]; ring
      rw [this]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul,RCLike.norm_conj]
      have := mul_le_mul eA nB (norm_nonneg _) (by norm_num)
      linarith
    have i := (Complex.abs_im_le_norm _).trans b
    rw [Complex.sub_im,Complex.I_im] at i
    have := (abs_le.mp i).1
    nlinarith [sq_nonneg r]
  · rw [inner_hor,hΓ,hW]
    have e₂ : (starRingEnd ℂ) (↑ρ*polar x*(1+q x))*(↑ρ*polar x*coefB q x) =
        (r^2:ℝ)*((starRingEnd ℂ) (1+q x)*coefB q x) := by
      rw [← npol,Complex.sq_norm,Complex.normSq_eq_conj_mul_self]
      simp only [map_mul]; ring
    have e₃ : ((starRingEnd ℂ) (1+q x)*coefB q x).re = ((starRingEnd ℂ) (1+q x)*fderiv ℝ q x (0,1)).re := by
      have : (starRingEnd ℂ) (1+q x)*coefB q x = Complex.I*(Complex.normSq (1+q x):ℝ)+(starRingEnd ℂ) (1+q x)*fderiv ℝ q x (0,1) := by
        rw [Complex.normSq_eq_conj_mul_self]; unfold coefB; ring
      rw [this,Complex.add_re]; simp
    rw [e₂,Complex.re_ofReal_mul,e₃,add_mul]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul,abs_of_nonneg (sq_nonneg r)]
      have a : ‖(starRingEnd ℂ) (1+q x)*fderiv ℝ q x (0,1)‖ ≤ 2*ε := by
        rw [norm_mul,RCLike.norm_conj]; exact mul_le_mul nq ((qd _ n₂).trans qε) (norm_nonneg _) (by norm_num)
      refine (mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans a) (sq_nonneg r)).trans_eq ?_
      ring
    · rw [abs_mul]; exact mul_le_mul γ2 w2 (abs_nonneg _) (by positivity)

/-- **The axial flux of an end vanishes in the limit.** -/
theorem endForm.axial_flux {α δ : ℝ} (hα : 0 < α) (hδ : 0 < δ) {ρ μ ζ : ℝ} (hρ : 0 < ρ) {Φ : Plane → E3} {T₀ : ℝ}
    {q : Plane → ℂ} {p : Plane → ℝ} (h : endForm α δ 2 ρ μ ζ Φ T₀ q p) (c : ℝ) :
    Tendsto (fun T : ℝ => ∫ s in (0:ℝ)..2*Real.pi, fluxForm (rotationField c) Φ (0,1) (T,s)) atTop (𝓝 0) := by
  obtain ⟨C,T₁,hC,b⟩ := h.axial_density hδ hρ
  obtain ⟨T₂,inj⟩ := h.injective hδ hρ
  obtain ⟨T₃,sm⟩ := h.contDiffAt hα
  have lim : Tendsto (fun T : ℝ => |c⁻¹| * (C*((1+T)*Real.exp (-(δ*T)))*(2*Real.pi))) atTop (𝓝 0) := by
    have l₁ : Tendsto (fun T : ℝ => T*Real.exp (-(δ*T))) atTop (𝓝 0) := by
      have := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp (tendsto_id.const_mul_atTop hδ)
      have := this.const_mul δ⁻¹
      simp only [mul_zero] at this
      refine this.congr fun T => ?_
      simp only [comp_apply,id,pow_one]
      field_simp
    have l₂ : Tendsto (fun T : ℝ => Real.exp (-(δ*T))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hδ)
    have := (((l₂.add l₁).const_mul C).mul_const (2*Real.pi)).const_mul |c⁻¹|
    simp only [add_zero,mul_zero,zero_mul] at this
    exact this.congr fun T => by ring
  refine squeeze_zero_norm' ?_ lim
  filter_upwards [eventually_ge_atTop (max T₀ (max T₁ (max T₂ T₃)))] with T hT
  obtain ⟨h₀,hT⟩ := max_le_iff.mp hT
  obtain ⟨h₁,hT⟩ := max_le_iff.mp hT
  obtain ⟨h₂,h₃⟩ := max_le_iff.mp hT
  have scale (y : Plane) : fluxForm (rotationField c) Φ (0,1) y = c⁻¹*fluxForm (rotationField 1) Φ (0,1) y := by
    unfold fluxForm rotationField
    rw [inner_smul_left,inner_smul_left]; simp
  have dpath (s : ℝ) : HasDerivAt (fun s : ℝ => ((T,s) : Plane)) (0,1) s := (hasDerivAt_const s T).prodMk (hasDerivAt_id' s)
  have dΦ (s : ℝ) : HasDerivAt (fun s : ℝ => Φ (T,s)) (fderiv ℝ Φ (T,s) (0,1)) s :=
    (b (T,s) h₁).1.hasFDerivAt.comp_hasDerivAt s (dpath s)
  have cd : Continuous fun s : ℝ => fderiv ℝ Φ (T,s) (0,1) := by
    refine continuous_iff_continuousAt.mpr fun s => ?_
    have := (((sm (T,s) h₃).fderiv_right (m := 1) (by norm_num)).continuousAt).comp (dpath s).continuousAt
    exact this.clm_apply continuousAt_const
  have c₁ : Continuous fun s : ℝ => ⟪Φ (T,s),fderiv ℝ Φ (T,s) (0,1)⟫ :=
    (continuous_iff_continuousAt.mpr fun s => (dΦ s).continuousAt).inner cd
  have c₂ : Continuous fun s : ℝ => fluxForm (rotationField 1) Φ (0,1) (T,s) :=
    continuous_iff_continuousAt.mpr fun s =>
      ((killing_divergence (rotationField_killing 1) (sm (T,s) h₃) (inj (T,s) h₂).2).1.continuousAt).comp (dpath s).continuousAt
  have per : Φ (T,2*Real.pi) = Φ (T,0) := by
    have q₁ := h.perq T 0 h₀
    have p₁ := h.perp T 0 h₀
    rw [zero_add] at q₁ p₁
    refine ext_hor ?_ ?_
    · rw [h.horizontal _ h₀,h.horizontal _ h₀,q₁]
      congr 2
      unfold polar
      simp [Complex.exp_add]
    · rw [h.height _ h₀,h.height _ h₀,p₁]
  have exact0 : ∫ s in (0:ℝ)..2*Real.pi, ⟪Φ (T,s),fderiv ℝ Φ (T,s) (0,1)⟫ = 0 := by
    have := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 2*Real.pi) (f := fun s => 1/2*⟪Φ (T,s),Φ (T,s)⟫)
      (f' := fun s => ⟪Φ (T,s),fderiv ℝ Φ (T,s) (0,1)⟫)
      (fun s _ => (((dΦ s).inner ℝ (dΦ s)).const_mul (1/2)).congr_deriv (by rw [real_inner_comm]; ring)) (c₁.intervalIntegrable _ _)
    rw [this,per,sub_self]
  have e : ∫ s in (0:ℝ)..2*Real.pi, fluxForm (rotationField c) Φ (0,1) (T,s) =
      c⁻¹*∫ s in (0:ℝ)..2*Real.pi, (fluxForm (rotationField 1) Φ (0,1) (T,s)+⟪Φ (T,s),fderiv ℝ Φ (T,s) (0,1)⟫) := by
    rw [intervalIntegral.integral_add (c₂.intervalIntegrable _ _) (c₁.intervalIntegrable _ _),exact0,add_zero,
      ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun s _ => scale _
  rw [e,norm_mul,Real.norm_eq_abs]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 2*Real.pi)
    (f := fun s => fluxForm (rotationField 1) Φ (0,1) (T,s)+⟪Φ (T,s),fderiv ℝ Φ (T,s) (0,1)⟫) (C := C*((1+T)*Real.exp (-(δ*T))))
    fun s _ => (b (T,s) h₁).2
  rwa [sub_zero,abs_of_pos Real.two_pi_pos] at this

end SteklovLean.Realization.Flux.EndDecay
