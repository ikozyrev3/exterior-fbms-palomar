module

public import SteklovLean.Realization.Assembly.EllipticDifference

@[expose] public section

/-!
# Second differences and the second derivative

The difference between the second derivative and a second difference quotient is bounded through the third differences alone (dyadic sum).
-/

noncomputable section
set_option autoImplicit false
namespace SteklovLean.Realization.Assembly
open Filter Set Topology Metric
open scoped ContDiff
set_option maxHeartbeats 1000000

local notation:max "D2" v:max => fderiv ℝ (fderiv ℝ v)

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The second difference is close to the second derivative. -/
theorem secondDiff_near {v : E → ℝ} {x : E} {ρ : ℝ} (cv : ContDiffOn ℝ 2 v (ball x ρ)) {a b : E} (hab : ‖a‖+‖b‖ < ρ) {κ : ℝ}
    (hκ : ∀ y, ‖y-x‖ ≤ ‖a‖+‖b‖ → ‖D2 v y-D2 v x‖ ≤ κ) : |secondDiff v a b x-D2 v x b a| ≤ κ*‖a‖*‖b‖ := by
  have na := norm_nonneg a
  have nb := norm_nonneg b
  have at' {y : E} (hy : ‖y-x‖ ≤ ‖a‖+‖b‖) : ContDiffAt ℝ 2 v y :=
    cv.contDiffAt (isOpen_ball.mem_nhds (by rw [mem_ball,dist_eq_norm]; linarith))
  have d₁ {y : E} (hy : ‖y-x‖ ≤ ‖a‖+‖b‖) : HasFDerivAt v (fderiv ℝ v y) y := ((at' hy).differentiableAt (by norm_num)).hasFDerivAt
  have d₂ {y : E} (hy : ‖y-x‖ ≤ ‖a‖+‖b‖) : HasFDerivAt (fderiv ℝ v) (D2 v y) y :=
    (((at' hy).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
  have h₁ {z : E} (hz : z ∈ closedBall x ‖a‖) : ‖fderiv ℝ v (z+b)-fderiv ℝ v z-D2 v x b‖ ≤ κ*‖b‖ := by
    rw [mem_closedBall,dist_eq_norm] at hz
    have h := (convex_closedBall z ‖b‖).norm_image_sub_le_of_norm_hasFDerivWithin_le (𝕜 := ℝ)
      (f := fun y => fderiv ℝ v y-D2 v x y) (f' := fun y => D2 v y-D2 v x) (C := κ) (x := z) (y := z+b) (fun y hy => ?_) (fun y hy => ?_)
      (mem_closedBall_self nb) (by rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left])
    · rw [add_sub_cancel_left,map_add] at h
      convert h using 2
      abel
    all_goals
      rw [mem_closedBall,dist_eq_norm] at hy
      have hy' : ‖y-x‖ ≤ ‖a‖+‖b‖ := by
        have := norm_add_le (y-z) (z-x)
        rw [sub_add_sub_cancel] at this
        linarith
    · exact ((d₂ hy').sub (D2 v x).hasFDerivAt).hasFDerivWithinAt
    · exact hκ y hy'
  have h := (convex_closedBall x ‖a‖).norm_image_sub_le_of_norm_hasFDerivWithin_le (𝕜 := ℝ)
    (f := fun z => v (z+b)-v z-D2 v x b z) (f' := fun z => fderiv ℝ v (z+b)-fderiv ℝ v z-D2 v x b) (C := κ*‖b‖) (x := x) (y := x+a)
    (fun z hz => ?_) (fun z hz => h₁ hz) (mem_closedBall_self na) (by rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left])
  · rw [add_sub_cancel_left,map_add,Real.norm_eq_abs] at h
    unfold secondDiff
    calc _ = |v (x+a+b)-v (x+a)-(D2 v x b x+D2 v x b a)-(v (x+b)-v x-D2 v x b x)| := by congr 1; ring
      _ ≤ _ := h.trans_eq (by ring)
  · rw [mem_closedBall,dist_eq_norm] at hz
    have z₁ : ‖z+b-x‖ ≤ ‖a‖+‖b‖ := by
      have := norm_add_le (z-x) b
      rw [show z-x+b = z+b-x by abel] at this
      linarith
    exact ((((hasFDerivAt_comp_add_right b).mpr (d₁ z₁)).sub (d₁ (by linarith))).sub (D2 v x b).hasFDerivAt).hasFDerivWithinAt

theorem secondDiff_double (v : E → ℝ) (a b x : E) : secondDiff v ((2:ℝ) • a) ((2:ℝ) • b) x-4*secondDiff v a b x =
    (secondDiff v a b (x+a)-secondDiff v a b x)+(secondDiff v a b (x+b)-secondDiff v a b x)+
      (secondDiff v a b (x+(a+b))-secondDiff v a b x) := by
  unfold secondDiff
  rw [two_smul,two_smul,show x+(a+a)+(b+b) = x+(a+b)+a+b by abel,show x+(a+a) = x+a+a by abel,show x+(b+b) = x+b+b by abel,
    show x+b+a+b = x+(a+b)+b by abel,show x+a+a+b = x+(a+b)+a by abel,show x+b+a = x+a+b by abel,show x+(a+b) = x+a+b by abel]
  ring

theorem bilinear_smul (B : E →L[ℝ] E →L[ℝ] ℝ) (t : ℝ) (a b : E) : B (t • a) (t • b) = t*(t*B a b) := by
  rw [map_smul,map_smul]
  rfl

omit [NormedSpace ℝ E] in
theorem near_of_continuousAt {F : Type*} [NormedAddCommGroup F] {g : E → F} {x : E} (h : ContinuousAt g x) {e : ℝ} (he : 0 < e) :
    ∃ δ > 0, ∀ y, ‖y-x‖ < δ → ‖g y-g x‖ < e := by
  obtain ⟨δ,hδ,near⟩ := Metric.continuousAt_iff.mp h e he
  refine ⟨δ,hδ,fun y hy => ?_⟩
  rw [← dist_eq_norm] at hy ⊢
  exact near hy

theorem half_pow_tendsto (c : ℝ) : Tendsto (fun n : ℕ => (1/2:ℝ)^n*c) atTop (𝓝 0) := by
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_const c
  rwa [zero_mul] at h

/-- **The second derivative and a second difference quotient, through the third differences.** -/
theorem secondDiff_dyadic {v : E → ℝ} {x : E} {ρ : ℝ} (hρ : 0 < ρ) (cv : ContDiffOn ℝ 2 v (ball x ρ)) {H g s₀ : ℝ} (hg : 0 < g)
    (third : ∀ s, 0 < s → s ≤ s₀ → ∀ a b h : E, ‖a‖ ≤ s → ‖b‖ ≤ s → ‖h‖ ≤ s → |secondDiff v a b (x+h)-secondDiff v a b x| ≤ H*s^(2+g))
    {s : ℝ} (hs : 0 < s) (hs₀ : s ≤ s₀) {a b : E} (ha : ‖a‖ ≤ s) (hb : ‖b‖ ≤ s) :
    |secondDiff v a b x-D2 v x b a| ≤ 3*H*s^(2+g)/(1-(1/2:ℝ)^g) := by
  let a' (n : ℕ) : E := ((1/2:ℝ)^n) • a
  let b' (n : ℕ) : E := ((1/2:ℝ)^n) • b
  let q (n : ℕ) : ℝ := 4^n*secondDiff v (a' n) (b' n) x
  have na (n : ℕ) : ‖a' n‖ = (1/2:ℝ)^n*‖a‖ := by simp only [a']; rw [norm_smul,Real.norm_of_nonneg (by positivity)]
  have nb (n : ℕ) : ‖b' n‖ = (1/2:ℝ)^n*‖b‖ := by simp only [b']; rw [norm_smul,Real.norm_of_nonneg (by positivity)]
  have pow4 (n : ℕ) : (4:ℝ)^n*((1/2:ℝ)^n*(1/2:ℝ)^n) = 1 := by
    rw [← mul_pow,← mul_pow]; norm_num
  have step (n : ℕ) : dist (q n) (q (n+1)) ≤ 3*H*s^(2+g)*((1/2:ℝ)^g)^n := by
    have ea : a' n = (2:ℝ) • a' (n+1) := by simp only [a']; rw [smul_smul,pow_succ]; congr 1; ring
    have eb : b' n = (2:ℝ) • b' (n+1) := by simp only [b']; rw [smul_smul,pow_succ]; congr 1; ring
    have p : (0:ℝ) < (1/2)^n := by positivity
    have p1 : ((1:ℝ)/2)^n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have la : ‖a' (n+1)‖ ≤ (1/2:ℝ)^n*s/2 := by rw [na,pow_succ]; nlinarith
    have lb : ‖b' (n+1)‖ ≤ (1/2:ℝ)^n*s/2 := by rw [nb,pow_succ]; nlinarith
    have sp : 0 < (1/2:ℝ)^n*s := by positivity
    have ss : (1/2:ℝ)^n*s ≤ s₀ := by nlinarith
    have T := fun h hh => third _ sp ss (a' (n+1)) (b' (n+1)) h (by linarith) (by linarith) hh
    have t₁ := T (a' (n+1)) (by linarith)
    have t₂ := T (b' (n+1)) (by linarith)
    have t₃ := T (a' (n+1)+b' (n+1)) (by linarith [norm_add_le (a' (n+1)) (b' (n+1))])
    have e : q n-q (n+1) = 4^n*(secondDiff v ((2:ℝ) • a' (n+1)) ((2:ℝ) • b' (n+1)) x-4*secondDiff v (a' (n+1)) (b' (n+1)) x) := by
      simp only [q]; rw [ea,eb,pow_succ]; ring
    have pw : ((1/2:ℝ)^n*s)^(2+g) = ((1/2:ℝ)^n*(1/2:ℝ)^n)*((1/2:ℝ)^g)^n*s^(2+g) := by
      rw [Real.mul_rpow p.le hs.le,Real.rpow_add p,← Real.rpow_natCast ((1/2:ℝ)^g) n,← Real.rpow_mul (by norm_num),mul_comm g,
        Real.rpow_mul (by norm_num),Real.rpow_natCast,Real.rpow_two,sq]
    rw [Real.dist_eq,e,secondDiff_double,abs_mul,abs_of_pos (by positivity : (0:ℝ) < 4^n)]
    rw [pw] at t₁ t₂ t₃
    set W := (1/2:ℝ)^n*(1/2:ℝ)^n
    calc _ ≤ 4^n*(3*(H*(W*((1/2:ℝ)^g)^n*s^(2+g)))) := by
          gcongr
          refine (abs_add_le _ _).trans ?_
          linarith [abs_add_le (secondDiff v (a' (n+1)) (b' (n+1)) (x+a' (n+1))-secondDiff v (a' (n+1)) (b' (n+1)) x)
            (secondDiff v (a' (n+1)) (b' (n+1)) (x+b' (n+1))-secondDiff v (a' (n+1)) (b' (n+1)) x)]
      _ = (4^n*W)*(3*H*s^(2+g)*((1/2:ℝ)^g)^n) := by ring
      _ = _ := by rw [pow4,one_mul]
  have lim : Tendsto q atTop (𝓝 (D2 v x b a)) := by
    have c2 : ContinuousAt (D2 v) x := by
      have := (cv.contDiffAt (isOpen_ball.mem_nhds (mem_ball_self hρ))).fderiv_right (m := 1) (by norm_num)
      exact (this.fderiv_right (m := 0) (by norm_num)).continuousAt
    refine Metric.tendsto_atTop.mpr fun ε hε => ?_
    let e' := ε/(s*s+1)
    have he' : 0 < e' := by positivity
    obtain ⟨δ,hδ,near⟩ := near_of_continuousAt (F := E →L[ℝ] E →L[ℝ] ℝ) (g := D2 v) c2 he'
    have hz := half_pow_tendsto (2*s)
    obtain ⟨n₀,hn₀⟩ := eventually_atTop.mp (hz.eventually (gt_mem_nhds (lt_min hδ hρ)))
    refine ⟨n₀,fun n hn => ?_⟩
    have small := hn₀ n hn
    have p : (0:ℝ) < (1/2)^n := by positivity
    have sum : ‖a' n‖+‖b' n‖ ≤ (1/2:ℝ)^n*(2*s) := by rw [na,nb]; nlinarith
    have k := secondDiff_near cv (a := a' n) (b := b' n) (κ := e') (by linarith [min_le_right δ ρ]) fun y hy => by
      exact (near y (by linarith [min_le_left δ ρ])).le
    have e₁ : D2 v x (b' n) (a' n) = (1/2:ℝ)^n*((1/2:ℝ)^n*D2 v x b a) := by
      change D2 v x (((1/2:ℝ)^n) • b) (((1/2:ℝ)^n) • a) = _
      exact bilinear_smul _ _ _ _
    have e : q n-D2 v x b a = 4^n*(secondDiff v (a' n) (b' n) x-D2 v x (b' n) (a' n)) := by
      rw [e₁]
      change 4^n*secondDiff v (a' n) (b' n) x-_ = _
      generalize D2 v x b a = d
      have := congrArg (fun t => t*d) (pow4 n)
      linarith
    rw [Real.dist_eq,e,abs_mul,abs_of_pos (by positivity : (0:ℝ) < 4^n)]
    calc _ ≤ 4^n*(e'*‖a' n‖*‖b' n‖) := by gcongr
      _ = (4^n*((1/2:ℝ)^n*(1/2:ℝ)^n))*(e'*(‖a‖*‖b‖)) := by rw [na,nb]; ring
      _ = e'*(‖a‖*‖b‖) := by rw [pow4,one_mul]
      _ ≤ e'*(s*s) := by gcongr
      _ < ε := by
        simp only [e']
        rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity),mul_add,mul_one]
        linarith
  have r1 : (1/2:ℝ)^g < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hg
  have fin := dist_le_of_le_geometric_of_tendsto₀ _ _ r1 step lim
  rw [Real.dist_eq] at fin
  simpa [q,a',b'] using fin
end

end SteklovLean.Realization.Assembly
