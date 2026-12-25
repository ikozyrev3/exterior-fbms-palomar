module

public import SteklovLean.Realization.Finite.NearTailCurvature
public import SteklovLean.Realization.Finite.RingGluing

@[expose] public section

/-!
# Slopes and second derivatives of the graphs on the rings

`ringJet half R f`: on the open ring of radius `R` the graph `f` is smooth, its height is at most `3R`, its slope is at most one and its second
derivative at most `1/R`. This is the part of the scaled estimates which gives charts of bounded geometry at the scale `R`.
The tails of the forced bridges satisfy it on every ring `a/ε ≤ R ≤ ε` (`tail_jet`).
-/

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite.BridgeTail
open ScaledHolder BridgeScale
set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- `f` is smooth on the ring of radius `R`, with `|f| ≤ 3R`, `|Df| ≤ 1` and `R|D²f| ≤ 1`. -/
structure ringJet (half : Bool) (R : ℝ) (f : ℂ → ℝ) : Prop where
  smooth : ContDiffOn ℝ ∞ f (ringP half R)
  value : ∀ x ∈ ringP half R, |f x| ≤ 3*R
  slope : ∀ x ∈ ringP half R, ‖fderiv ℝ f x‖ ≤ 1
  second : ∀ x ∈ ringP half R, R*‖fderiv ℝ (fderiv ℝ f) x‖ ≤ 1

theorem ringP_subset (half : Bool) (R : ℝ) : ringP half R ⊆ matchingRing half R := by
  intro x hx
  cases half
  · exact ⟨hx.1.le,hx.2.1.le⟩
  · exact ⟨⟨hx.1.le,hx.2.1.le⟩,(hx.2.2 rfl).le⟩

/-- A function of scaled size at most `R/2`, plus a linear function of slope at most `1/2`. -/
theorem ringJet_of_norm {half : Bool} {R α : ℝ} (hR : 0 < R) {f g : ℂ → ℝ} (L : ℂ →L[ℝ] ℝ)
    (hf : ContDiffOn ℝ ∞ f (ringP half R)) (e : ∀ x, f x = g x+L x) (hL : ‖L‖ ≤ 1/2)
    (mg : MemScaledHolder (matchingRing half R) 4 α R g)
    (ng : scaledHolderNorm (matchingRing half R) 4 α R g ≤ R/2) : ringJet half R f := by
  have op := ringP_open half hR
  have sg : ContDiffOn ℝ ∞ g (ringP half R) := by
    have : g = fun x => f x-L x := by funext x; rw [e]; ring
    rw [this]; exact hf.sub L.contDiff.contDiffOn
  have at' {x : ℂ} (hx : x ∈ ringP half R) : ContDiffAt ℝ ∞ g x := sg.contDiffAt (op.mem_nhds hx)
  have first {x : ℂ} (hx : x ∈ ringP half R) : fderiv ℝ f x = fderiv ℝ g x+L := by
    have := (((at' hx).differentiableAt (by simp)).hasFDerivAt.add L.hasFDerivAt).fderiv
    rw [show f = g+(L : ℂ → ℝ) from funext e]
    exact this
  have jets {x : ℂ} (hx : x ∈ ringP half R) (j : ℕ) (hj : j ≤ 4) : R^j*‖iteratedFDeriv ℝ j g x‖ ≤ R/2 := by
    have h := jet_le mg hj (ringP_subset half R hx)
    have nb : matchingRing half R =ᶠ[𝓝 x] (univ : Set ℂ) :=
      eventuallyEq_univ.mpr (mem_of_superset (op.mem_nhds hx) (ringP_subset half R))
    rw [iteratedFDerivWithin_congr_set nb,iteratedFDerivWithin_univ] at h
    exact h.trans ng
  refine ⟨hf,fun x hx => ?_,fun x hx => ?_,fun x hx => ?_⟩
  · have h := jets hx 0 (by norm_num)
    rw [pow_zero,one_mul,norm_iteratedFDeriv_zero,Real.norm_eq_abs] at h
    have h₂ : ‖L x‖ ≤ 1/2*‖x‖ := (L.le_opNorm x).trans (mul_le_mul_of_nonneg_right hL (norm_nonneg x))
    rw [Real.norm_eq_abs] at h₂
    rw [e]
    linarith [abs_add_le (g x) (L x),hx.2.1]
  · have h := jets hx 1 (by norm_num)
    rw [norm_iteratedFDeriv_one,pow_one] at h
    have h' : ‖fderiv ℝ g x‖ ≤ 1/2 := le_of_mul_le_mul_left (by linarith) hR
    rw [first hx]
    linarith [norm_add_le (fderiv ℝ g x) L]
  · have h := jets hx 2 (by norm_num)
    rw [← norm_iteratedFDeriv_fderiv,norm_iteratedFDeriv_one] at h
    have ev : fderiv ℝ f =ᶠ[𝓝 x] fun y => fderiv ℝ g y+L := by
      filter_upwards [op.mem_nhds hx] with y hy using first hy
    rw [ev.fderiv_eq,fderiv_add_const]
    have : R*(R*‖fderiv ℝ (fderiv ℝ g) x‖) ≤ R*(1/2) := by linarith
    linarith [le_of_mul_le_mul_left this hR]

/-- `f` is smooth on the ring of radius `R`, with `|f| ≤ θR`, `|Df| ≤ θ` and `R|D²f| ≤ θ`. -/
structure ringSlope (half : Bool) (R θ : ℝ) (f : ℂ → ℝ) : Prop where
  smooth : ContDiffOn ℝ ∞ f (ringP half R)
  value : ∀ x ∈ ringP half R, |f x| ≤ θ*R
  slope : ∀ x ∈ ringP half R, ‖fderiv ℝ f x‖ ≤ θ
  second : ∀ x ∈ ringP half R, R*‖fderiv ℝ (fderiv ℝ f) x‖ ≤ θ

/-- The scaled norm of any order at least two controls the slope and the second derivative. -/
theorem slope_of_norm {half : Bool} {R α θ : ℝ} (hR : 0 < R) {g : ℂ → ℝ} {k : ℕ} (hk : 2 ≤ k)
    (sg : ContDiffOn ℝ ∞ g (ringP half R)) (mg : MemScaledHolder (matchingRing half R) k α R g)
    (ng : scaledHolderNorm (matchingRing half R) k α R g ≤ θ*R) : ringSlope half R θ g := by
  have op := ringP_open half hR
  have jets {x : ℂ} (hx : x ∈ ringP half R) (j : ℕ) (hj : j ≤ k) : R^j*‖iteratedFDeriv ℝ j g x‖ ≤ θ*R := by
    have h := jet_le mg hj (ringP_subset half R hx)
    have nb : matchingRing half R =ᶠ[𝓝 x] (univ : Set ℂ) :=
      eventuallyEq_univ.mpr (mem_of_superset (op.mem_nhds hx) (ringP_subset half R))
    rw [iteratedFDerivWithin_congr_set nb,iteratedFDerivWithin_univ] at h
    exact h.trans ng
  refine ⟨sg,fun x hx => ?_,fun x hx => ?_,fun x hx => ?_⟩
  · have h := jets hx 0 (by omega)
    rwa [pow_zero,one_mul,norm_iteratedFDeriv_zero,Real.norm_eq_abs] at h
  · have h := jets hx 1 (by omega)
    rw [norm_iteratedFDeriv_one,pow_one] at h
    exact le_of_mul_le_mul_left (by linarith) hR
  · have h := jets hx 2 hk
    rw [← norm_iteratedFDeriv_fderiv,norm_iteratedFDeriv_one] at h
    exact le_of_mul_le_mul_left (by linarith) hR

/-- The sum of two functions of slope at most `1/2`. -/
theorem ringSlope.add {half : Bool} {R : ℝ} (hR : 0 < R) {f g : ℂ → ℝ} (hf : ringSlope half R (1/2) f)
    (hg : ringSlope half R (1/2) g) : ringJet half R (fun x => f x+g x) := by
  have op := ringP_open half hR
  have sm {h : ℂ → ℝ} (k : ringSlope half R (1/2) h) {x : ℂ} (hx : x ∈ ringP half R) : ContDiffAt ℝ ∞ h x :=
    k.smooth.contDiffAt (op.mem_nhds hx)
  have first {x : ℂ} (hx : x ∈ ringP half R) :
      fderiv ℝ (fun x => f x+g x) x = fderiv ℝ f x+fderiv ℝ g x :=
    fderiv_fun_add ((sm hf hx).differentiableAt (by simp)) ((sm hg hx).differentiableAt (by simp))
  have two {h : ℂ → ℝ} (k : ringSlope half R (1/2) h) {x : ℂ} (hx : x ∈ ringP half R) :
      DifferentiableAt ℝ (fderiv ℝ h) x :=
    ((sm k hx).fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero
  refine ⟨hf.smooth.add hg.smooth,fun x hx => ?_,fun x hx => ?_,fun x hx => ?_⟩
  · linarith [abs_add_le (f x) (g x),hf.value x hx,hg.value x hx]
  · rw [first hx]
    linarith [norm_add_le (fderiv ℝ f x) (fderiv ℝ g x),hf.slope x hx,hg.slope x hx]
  · have ev : fderiv ℝ (fun x => f x+g x) =ᶠ[𝓝 x] fun y => fderiv ℝ f y+fderiv ℝ g y := by
      filter_upwards [op.mem_nhds hx] with y hy using first hy
    rw [ev.fderiv_eq,fderiv_fun_add (two hf hx) (two hg hx)]
    have := mul_le_mul_of_nonneg_left
      (norm_add_le (fderiv ℝ (fderiv ℝ f) x) (fderiv ℝ (fderiv ℝ g) x)) hR.le
    linarith [hf.second x hx,hg.second x hx]

theorem mul_lg_le {q : ℝ} (h : 0 < q) (h1 : q ≤ 1) : q*lg q ≤ 3*Real.sqrt q := by
  have s0 : 0 < Real.sqrt q := Real.sqrt_pos.mpr h
  have ss := Real.mul_self_sqrt h.le
  have s1 : Real.sqrt q ≤ 1 := Real.sqrt_le_one.mpr h1
  have l : Real.log q⁻¹ = 2*Real.log (Real.sqrt q)⁻¹ := by
    rw [Real.log_inv,Real.log_inv,Real.log_sqrt h.le]; ring
  have b := Real.log_le_sub_one_of_pos (inv_pos.mpr s0)
  have m := mul_le_mul_of_nonneg_left b h.le
  have c : q*(Real.sqrt q)⁻¹ = Real.sqrt q := by
    nth_rewrite 1 [← ss]
    field_simp
  rw [mul_sub,c,mul_one] at m
  have : q ≤ Real.sqrt q := by
    calc q = Real.sqrt q*Real.sqrt q := ss.symm
      _ ≤ 1*Real.sqrt q := mul_le_mul_of_nonneg_right s1 s0.le
      _ = _ := one_mul _
  unfold lg
  rw [l]
  linarith

/-- **The tails of the forced bridges have slope at most one and second derivative at most `1/R`.** -/
theorem tail_jet {α M U : ℝ} (hM : 0 < M) (hU : 1 ≤ U) (half : Bool) (ha : 0 < α) (ha1 : α < 1) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ a R sign b c e : ℝ, 0 < a → |sign| = 1 → a/ε ≤ R → R ≤ ε → |b|+|c| ≤ U*a →
      ∀ B : ℝ × ℝ → ℝ, B 0 = 0 → MemScaledHolder (Metric.ball 0 (16*R)) 6 α (16*R) B →
      scaledHolderNorm (Metric.ball 0 (16*R)) 6 α (16*R) B ≤ M*(16*R)^2 →
      ∀ F : ℂ → ℝ, e ≤ a → ContDiffOn ℝ ∞ F (ringP half R) →
        MemScaledHolder (matchingRing half R) 4 α R (fun x => F x-forcedTail half a b c sign B x) →
        scaledHolderNorm (matchingRing half R) 4 α R (fun x => F x-forcedTail half a b c sign B x) ≤ e →
        ringJet half R F := by
  obtain ⟨K₀,middle⟩ := middle_ring half ha ha1 hM
  obtain ⟨C,hC,size⟩ := tail_size half ha ha1
  let K := max K₀ 0
  have hK : 0 ≤ K := le_max_right _ _
  let ε := min (min (1/8) (1/(8*(K+1)))) (min ((1/(24*(C+1)))^2) (1/(2*U)))
  have hε : 0 < ε := by unfold ε; positivity
  have e₁ : ε ≤ 1/8 := (min_le_left _ _).trans (min_le_left _ _)
  have e₂ : ε*(8*(K+1)) ≤ 1 := (le_div_iff₀ (by positivity)).mp ((min_le_left _ _).trans (min_le_right _ _))
  have e₃ : ε ≤ (1/(24*(C+1)))^2 := (min_le_right _ _).trans (min_le_left _ _)
  have e₄ : ε*(2*U) ≤ 1 := (le_div_iff₀ (by positivity)).mp ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨ε,hε,?_⟩
  intro a R sign b c e hp hsg haR hRε hbc B hB0 mB nB F he sF mF nF
  have hR : 0 < R := (div_pos hp hε).trans_le haR
  have aR : a ≤ ε*R := by have := (div_le_iff₀ hε).mp haR; linarith
  have q0 : 0 < a/R := div_pos hp hR
  have qε : a/R ≤ ε := (div_le_iff₀ hR).mpr aR
  have hu := matching_unique half hR
  obtain ⟨mb,nb⟩ := middle R B hR hB0 mB nB
  obtain ⟨m₁,n₁⟩ := ring_undilate half (f := pull B) hR (sq_nonneg R) mb
    (nb.trans (le_max_left K₀ 0)) fun y _ => by field_simp
  obtain ⟨m₂,n₂⟩ := size a R hp hR (by linarith) (qε.trans e₁)
  obtain ⟨m₃,n₃⟩ := signed_add hu m₁ m₂ hsg
  let L : ℂ →L[ℝ] ℝ := sign • (b • Complex.reCLM+c • Complex.imCLM)
  have hL : ‖L‖ ≤ 1/2 := by
    have r1 : ‖(Complex.reCLM : ℂ →L[ℝ] ℝ)‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => by
        simpa using Complex.abs_re_le_norm z
    have i1 : ‖(Complex.imCLM : ℂ →L[ℝ] ℝ)‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => by
        simpa using Complex.abs_im_le_norm z
    have h₁ : ‖L‖ ≤ |b|+|c| := by
      simp only [L]
      rw [norm_smul,Real.norm_eq_abs,hsg,one_mul]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [norm_smul,Real.norm_eq_abs]
      · exact mul_le_of_le_one_right (abs_nonneg _) r1
      · exact mul_le_of_le_one_right (abs_nonneg _) i1
    have h₂ : a ≤ ε := aR.trans (mul_le_of_le_one_right hε.le (by linarith))
    have h₃ := mul_le_mul_of_nonneg_left h₂ (by linarith : 0 ≤ U)
    linarith
  refine ringJet_of_norm (α := α) hR L sF (g := fun x => (pull B x+sign*(a*Real.arcosh (‖x‖/a)+sphericalTail half a x))+
    (F x-forcedTail half a b c sign B x)) (fun x => ?_) hL (m₃.add mF hu) ?_
  · simp only [forcedTail,pull,L,ContinuousLinearMap.smul_apply,ContinuousLinearMap.add_apply,Complex.reCLM_apply,
      Complex.imCLM_apply,smul_eq_mul]
    ring
  refine (add_estimate hu m₃ mF).trans ((add_le_add (n₃.trans (add_le_add n₁ n₂)) (nF.trans he)).trans ?_)
  have b₁ : K*R^2 ≤ R/8 := by
    have h₁ : R*(8*(K+1)) ≤ 1 := (mul_le_mul_of_nonneg_right hRε (by positivity)).trans e₂
    have h₂ := mul_le_mul_of_nonneg_right h₁ hR.le
    linarith [sq_nonneg R,show R*(8*(K+1))*R = 8*(K*R^2)+8*R^2 by ring]
  have b₂ : C*(a*lg (a/R)) ≤ R/8 := by
    have h₁ : Real.sqrt (a/R) ≤ 1/(24*(C+1)) := Real.sqrt_le_iff.mpr ⟨by positivity,qε.trans e₃⟩
    have h₂ := (mul_lg_le q0 (by linarith)).trans (mul_le_mul_of_nonneg_left h₁ (by norm_num : (0:ℝ) ≤ 3))
    have h₃ := mul_le_mul_of_nonneg_left h₂ hC
    have h₄ : C*(3*(1/(24*(C+1)))) ≤ 1/8 := by
      rw [show C*(3*(1/(24*(C+1)))) = C/(C+1)*(1/8) by field_simp; ring]
      exact mul_le_of_le_one_left (by norm_num) ((div_le_one (by positivity)).mpr (by linarith))
    calc C*(a*lg (a/R)) = C*(a/R*lg (a/R))*R := by field_simp
      _ ≤ 1/8*R := mul_le_mul_of_nonneg_right (h₃.trans h₄) hR.le
      _ = R/8 := by ring
  have b₃ : a ≤ R/8 := aR.trans ((mul_le_mul_of_nonneg_right e₁ hR.le).trans_eq (by ring))
  change K*R^2+C*(a*lg (a/R))+a ≤ R/2
  linarith

end SteklovLean.Realization.Finite.BridgeTail
