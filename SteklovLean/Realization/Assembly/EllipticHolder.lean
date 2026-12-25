module

public import SteklovLean.Realization.Assembly.EllipticDyadic
public import SteklovLean.Realization.Assembly.EllipticForm
public import SteklovLean.Realization.Assembly.EllipticTaylor

@[expose] public section

/-!
# The second derivative of a `C²` solution is Hölder continuous

`a·D²w=f` with elliptic Hölder coefficients and a Hölder right side. The bound is linear in the supremum of `D²w` and the Hölder constant
of `f`. Only `w ∈ C²` is assumed: no Hölder bound of `D²w` is used.
-/

noncomputable section
set_option autoImplicit false
namespace SteklovLean.Realization.Assembly
open Filter Set Topology Metric
open scoped ContDiff
set_option maxHeartbeats 1000000

local notation "Plane" => ℝ × ℝ
local notation:max "D2" v:max => fderiv ℝ (fderiv ℝ v)

/-- The equation `a·D²w=f` on `U` with elliptic coefficients of Hölder constant `K` and a right side of Hölder constant `F`. -/
structure solves (l L β K F : ℝ) (U : Set Plane) (a : Plane → ℝ × ℝ × ℝ) (f w : Plane → ℝ) : Prop where
  smooth : ContDiffOn ℝ 2 w U
  ell : ∀ y ∈ U, elliptic l L (a y)
  coef : ∀ y ∈ U, ∀ z ∈ U, ‖a y-a z‖ ≤ K*‖y-z‖^β
  right : ∀ y ∈ U, ∀ z ∈ U, |f y-f z| ≤ F*‖y-z‖^β
  eq : ∀ y ∈ U, form (a y) (D2 w y) = f y

theorem solves.mono {l L β K F : ℝ} {U V : Set Plane} {a : Plane → ℝ × ℝ × ℝ} {f w : Plane → ℝ} (h : solves l L β K F U a f w) (s : V ⊆ U) :
    solves l L β K F V a f w :=
  ⟨h.smooth.mono s,fun y hy => h.ell y (s hy),fun y hy z hz => h.coef y (s hy) z (s hz),fun y hy z hz => h.right y (s hy) z (s hz),
    fun y hy => h.eq y (s hy)⟩

/-- **Third differences of a solution**, at a scale `s` which is small compared with the distance `1` to the boundary. -/
theorem solution_third {l L β K : ℝ} (hl : 0 < l) (hL : 0 < L) (hβ : 0 < β) (hβ1 : β ≤ 1) (hK : 0 ≤ K) : ∃ C s₀ : ℝ, 0 < C ∧ 0 < s₀ ∧ s₀ ≤ 1 ∧
    ∀ (F M : ℝ) (z : Plane) (a : Plane → ℝ × ℝ × ℝ) (f w : Plane → ℝ), 0 ≤ F → solves l L β K F (ball z (1/2)) a f w →
      (∀ y ∈ ball z (1/2), ‖D2 w y‖ ≤ M) → ∀ s, 0 < s → s ≤ s₀ → ∀ b c h : Plane, ‖b‖ ≤ s → ‖c‖ ≤ s → ‖h‖ ≤ s →
        |secondDiff w b c (z+h)-secondDiff w b c z| ≤ C*(M+F)*s^(2+β/4) := by
  obtain ⟨C₀,hC₀,main⟩ := frozen_difference hl hL
  have c0 : 0 < C₀ := by linarith
  let s₀ := (1/(2*C₀))^(4/β)
  have b0 : 0 < 1/(2*C₀) := by positivity
  have b1 : 1/(2*C₀) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  refine ⟨C₀*(4+(1+8*K)),s₀,by positivity,Real.rpow_pos_of_pos b0 _,Real.rpow_le_one b0.le b1 (by positivity),
    fun F M z a f w hF H hM s hs hs₀ b c h hb hc hh => ?_⟩
  have s1 : s ≤ 1 := hs₀.trans (Real.rpow_le_one b0.le b1 (by positivity))
  have hz₀ : z ∈ ball z (1/2) := mem_ball_self (by norm_num)
  have M0 : 0 ≤ M := (norm_nonneg (D2 w z)).trans (hM z hz₀)
  set g := β/4 with hg
  have g0 : 0 < g := by positivity
  let R := s^(1-g)/2
  have p0 : 0 < s^(1-g) := Real.rpow_pos_of_pos hs _
  have p1 : s^(1-g) ≤ 1 := Real.rpow_le_one hs.le s1 (by linarith)
  have R0 : 0 < R := by positivity
  have R1 : R ≤ 1/2 := by simp only [R]; linarith
  have sub : ball z R ⊆ ball z (1/2) := ball_subset_ball R1
  -- the size of the steps
  have sg : s^g ≤ 1/(2*C₀) := by
    calc s^g ≤ s₀^g := Real.rpow_le_rpow hs.le hs₀ g0.le
      _ = 1/(2*C₀) := by
        simp only [s₀]
        rw [← Real.rpow_mul b0.le,show 4/β*g = 1 by rw [hg]; field_simp,Real.rpow_one]
  have split : s = s^g*s^(1-g) := by rw [← Real.rpow_add hs]; norm_num
  have step : C₀*s ≤ R := by
    calc C₀*s = C₀*(s^g*s^(1-g)) := by rw [← split]
      _ ≤ C₀*(1/(2*C₀)*s^(1-g)) := by gcongr
      _ = R := by simp only [R]; field_simp
  obtain ⟨v,cv,bv,dv,tv⟩ := taylor_two (M := 2*M) R0 (H.smooth.mono sub) fun y hy => by
    have := norm_sub_le (D2 w y) (D2 w z)
    linarith [hM y (sub hy),hM z hz₀]
  -- the equation of the difference with the Taylor polynomial
  have G : ∀ y ∈ ball z R, |form (a z) (D2 v y)| ≤ (F+4*K*M)*R^β := fun y hy => by
    have e : form (a z) (D2 v y) = (f y-f z)-form (a y-a z) (D2 w y) := by
      rw [dv y hy,form_sub_right,form_sub_left,H.eq y (sub hy),H.eq z hz₀]; ring
    have d : ‖y-z‖ ≤ R := by rw [mem_ball,dist_eq_norm] at hy; exact hy.le
    have dp : ‖y-z‖^β ≤ R^β := Real.rpow_le_rpow (norm_nonneg _) d hβ.le
    have rp : 0 ≤ R^β := by positivity
    have t₁ : |f y-f z| ≤ F*R^β := (H.right y (sub hy) z hz₀).trans (by gcongr)
    have t₂ : ‖a y-a z‖ ≤ K*R^β := (H.coef y (sub hy) z hz₀).trans (by gcongr)
    have t₃ : |form (a y-a z) (D2 w y)| ≤ 4*(K*R^β*M) := (form_le _ _).trans (by gcongr; exact hM y (sub hy))
    rw [e]
    calc _ ≤ |f y-f z|+|form (a y-a z) (D2 w y)| := abs_sub _ _
      _ ≤ _ := by linarith
  have e := main (a z) (H.ell z hz₀) v z R (2*M*R^2) ((F+4*K*M)*R^β) R0 cv bv G b c h ((mul_le_mul_of_nonneg_left hb c0.le).trans step)
    ((mul_le_mul_of_nonneg_left hc c0.le).trans step) ((mul_le_mul_of_nonneg_left hh c0.le).trans step)
  rw [tv] at e
  refine e.trans ?_
  -- the powers
  have q₁ : 2*M*R^2*(‖b‖*‖c‖*‖h‖)/R^3 ≤ 4*M*s^(2+g) := by
    have : s^3 = s^(2+g)*s^(1-g) := by rw [← Real.rpow_add hs]; norm_num
    calc 2*M*R^2*(‖b‖*‖c‖*‖h‖)/R^3 ≤ 2*M*R^2*(s*s*s)/R^3 := by gcongr
      _ = 2*M*s^3/R := by field_simp
      _ = _ := by rw [this]; simp only [R]; field_simp; ring
  have q₂ : R^2*R^β ≤ s^(2+g) := by
    have r₁ : R ≤ s^(1-g) := by simp only [R]; linarith
    calc R^2*R^β = R^(2+β) := by rw [Real.rpow_add R0]; norm_num
      _ ≤ (s^(1-g))^(2+β) := Real.rpow_le_rpow R0.le r₁ (by linarith)
      _ = s^((1-g)*(2+β)) := (Real.rpow_mul hs.le _ _).symm
      _ ≤ s^(2+g) := Real.rpow_le_rpow_of_exponent_ge hs s1 (by rw [hg]; nlinarith)
  have q₃ : R^2*((F+4*K*M)*R^β) ≤ (F+4*K*M)*s^(2+g) := by
    calc _ = (F+4*K*M)*(R^2*R^β) := by ring
      _ ≤ _ := by gcongr
  have sp : 0 ≤ s^(2+g) := by positivity
  have k₁ : 0 ≤ F*s^(2+g) := by positivity
  have k₂ : 0 ≤ M*s^(2+g) := by positivity
  have k₃ : 0 ≤ K*(F*s^(2+g)) := by positivity
  have k₄ : 0 ≤ K*(M*s^(2+g)) := by positivity
  calc _ ≤ C₀*(4*M*s^(2+g)+(F+4*K*M)*s^(2+g)) := by gcongr
    _ ≤ C₀*((4+(1+8*K))*(M+F)*s^(2+g)) := by gcongr; nlinarith
    _ = _ := by ring

/-- **The Hölder bound of the second derivative.** -/
theorem hessian_holder {l L β K : ℝ} (hl : 0 < l) (hL : 0 < L) (hβ : 0 < β) (hβ1 : β ≤ 1) (hK : 0 ≤ K) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ (F M : ℝ) (x : Plane) (a : Plane → ℝ × ℝ × ℝ) (f w : Plane → ℝ), 0 ≤ F → solves l L β K F (ball x 1) a f w →
      (∀ y ∈ ball x 1, ‖D2 w y‖ ≤ M) → ∀ y, ‖y-x‖ < 1/2 → ‖D2 w y-D2 w x‖ ≤ C*(M+F)*‖y-x‖^(β/4) := by
  obtain ⟨C,s₀,hC,hs₀,hs₁,main⟩ := solution_third hl hL hβ hβ1 hK
  have g0 : 0 < β/4 := by positivity
  have r1 : (1/2:ℝ)^(β/4) < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) g0
  have r0 : 0 < 1-(1/2:ℝ)^(β/4) := by linarith
  let P := 6*C/(1-(1/2:ℝ)^(β/4))+C
  have P0 : 0 < P := by positivity
  have sp : 0 < s₀^(β/4) := Real.rpow_pos_of_pos hs₀ _
  refine ⟨4*P+2/s₀^(β/4)+1,by have : 0 ≤ 4*P+2/s₀^(β/4) := by positivity
                              linarith,fun F M x a f w hF H hM y hy => ?_⟩
  have hx₀ : x ∈ ball x 1 := mem_ball_self one_pos
  have M0 : 0 ≤ M := (norm_nonneg (D2 w x)).trans (hM x hx₀)
  have hy₀ : y ∈ ball x 1 := by rw [mem_ball,dist_eq_norm]; linarith
  set s := ‖y-x‖ with hs
  have s0 : 0 ≤ s := norm_nonneg _
  have sb : 0 ≤ s^(β/4) := by positivity
  rcases eq_or_lt_of_le s0 with z | pos
  · have : y = x := sub_eq_zero.mp (norm_eq_zero.mp z.symm)
    rw [this,norm_diff_self (D2 w x)]; positivity
  have fin {A : ℝ} (hA : A ≤ 4*P+2/s₀^(β/4)+1) : A*(M+F)*s^(β/4) ≤ (4*P+2/s₀^(β/4)+1)*(M+F)*s^(β/4) := by gcongr
  rcases le_or_gt s s₀ with small | large
  · have sub₁ : ball x (1/2) ⊆ ball x 1 := ball_subset_ball (by norm_num)
    have sub₂ : ball y (1/2) ⊆ ball x 1 := ball_subset_ball' (by rw [dist_eq_norm]; linarith)
    have T₁ := main F M x a f w hF (H.mono sub₁) fun z hz => hM z (sub₁ hz)
    have T₂ := main F M y a f w hF (H.mono sub₂) fun z hz => hM z (sub₂ hz)
    set E := C*(M+F) with hE
    have entry (e e' : Plane) (he : ‖e‖ = 1) (he' : ‖e'‖ = 1) : |(D2 w y-D2 w x) e e'| ≤ P*(M+F)*s^(β/4) := by
      have n₁ : ‖s • e'‖ ≤ s := by rw [norm_smul,he',mul_one,Real.norm_of_nonneg s0]
      have n₂ : ‖s • e‖ ≤ s := by rw [norm_smul,he,mul_one,Real.norm_of_nonneg s0]
      have k₁ := secondDiff_dyadic (by norm_num : (0:ℝ) < 1/2) (H.smooth.mono sub₁) g0 T₁ pos small n₁ n₂
      have k₂ := secondDiff_dyadic (by norm_num : (0:ℝ) < 1/2) (H.smooth.mono sub₂) g0 T₂ pos small n₁ n₂
      have k₃ := T₁ s pos small _ _ (y-x) n₁ n₂ hs.symm.le
      rw [add_sub_cancel] at k₃
      have ex (z : Plane) : D2 w z (s • e) (s • e') = s^2*D2 w z e e' := by
        rw [bilinear_smul]; ring
      rw [ex] at k₁ k₂
      have pw : s^(2+β/4) = s^2*s^(β/4) := by rw [Real.rpow_add pos]; norm_num
      have val : 3*E*s^(2+β/4)/(1-(1/2:ℝ)^(β/4)) = s^2*(3*E/(1-(1/2:ℝ)^(β/4))*s^(β/4)) := by rw [pw]; ring
      rw [val] at k₁ k₂
      rw [pw] at k₃
      have sq : 0 < s^2 := by positivity
      rw [sub_apply,sub_apply]
      have tot : s^2*|D2 w y e e'-D2 w x e e'| ≤ s^2*(P*(M+F)*s^(β/4)) := by
        rw [← abs_of_pos sq,← abs_mul,abs_of_pos sq,mul_sub]
        have ePE : P*(M+F) = 3*E/(1-(1/2:ℝ)^(β/4))+3*E/(1-(1/2:ℝ)^(β/4))+E := by simp only [P,hE]; ring
        rw [ePE]
        have := abs_le.mp k₁
        have := abs_le.mp k₂
        have := abs_le.mp k₃
        rw [abs_le]
        constructor <;> linarith
      exact le_of_mul_le_mul_left tot sq
    have n₁ : ‖((1:ℝ),(0:ℝ))‖ = 1 := by simp
    have n₂ : ‖((0:ℝ),(1:ℝ))‖ = 1 := by simp
    have b := bilinear_le (D2 w y-D2 w x) (entry _ _ n₁ n₁) (entry _ _ n₁ n₂) (entry _ _ n₂ n₁) (entry _ _ n₂ n₂)
    calc _ ≤ 4*P*(M+F)*s^(β/4) := by linarith
      _ ≤ _ := fin (by have : 0 < 2/s₀^(β/4) := by positivity
                       linarith)
  · have q : 1 ≤ s^(β/4)/s₀^(β/4) := by
      rw [one_le_div sp]; exact Real.rpow_le_rpow hs₀.le large.le g0.le
    have b := norm_sub_le (D2 w y) (D2 w x)
    calc _ ≤ 2*(M+F)*1 := by linarith [hM y hy₀,hM x hx₀]
      _ ≤ 2*(M+F)*(s^(β/4)/s₀^(β/4)) := by gcongr
      _ = 2/s₀^(β/4)*(M+F)*s^(β/4) := by ring
      _ ≤ _ := fin (by linarith)

end SteklovLean.Realization.Assembly


