module

public import SteklovLean.Realization.Assembly.EllipticHolder

@[expose] public section

/-!
# Bounds of the second derivative by the solution

Rescaling of the equation, and the bound of `D²w` on a smaller ball by the supremum of `w` and the Hölder constant of the right side. The
weighted supremum of `D²w` is attained; near the maximum the Hölder bound and an interpolation give the estimate.
-/

noncomputable section
set_option autoImplicit false
namespace SteklovLean.Realization.Assembly
open Filter Set Topology Metric
open scoped ContDiff
set_option maxHeartbeats 1000000

local notation "Plane" => ℝ × ℝ
local notation:max "D2" v:max => fderiv ℝ (fderiv ℝ v)

theorem form_smul_right (q : ℝ × ℝ × ℝ) (t : ℝ) (B : Plane →L[ℝ] Plane →L[ℝ] ℝ) : form q (t • B) = t*form q B := by
  simp only [form,smul_apply,smul_eq_mul]; ring

/-- The second derivative after a homothety. -/
theorem second_scaled {w : Plane → ℝ} (x : Plane) (d : ℝ) {z : Plane} (h : ContDiffAt ℝ 2 w (x+d • z)) :
    D2 (fun y : Plane => w (x+d • y)) z = d^2 • D2 w (x+d • z) := by
  ext
  all_goals
    have e := fderiv_two_affine x (d • ContinuousLinearMap.id ℝ Plane) (z := z) (v := w) h
    simp only [smul_apply,ContinuousLinearMap.id_apply] at e
    simp only [ContinuousLinearMap.comp_apply,e,bilinear_smul,smul_apply,smul_eq_mul]
    ring

theorem scaled_mem {x : Plane} {d : ℝ} (hd : 0 < d) {z : Plane} (hz : z ∈ ball (0:Plane) 1) : x+d • z ∈ ball x d := by
  rw [mem_ball_zero_iff] at hz
  rw [mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg hd.le]
  nlinarith

/-- **Rescaling of the equation.** -/
theorem solves.scale {l L β K F : ℝ} (hβ : 0 < β) (hK : 0 ≤ K) (hF : 0 ≤ F) {x : Plane} {d : ℝ} (hd : 0 < d) (hd1 : d ≤ 1)
    {a : Plane → ℝ × ℝ × ℝ} {f w : Plane → ℝ} (h : solves l L β K F (ball x d) a f w) :
    solves l L β K F (ball 0 1) (fun z => a (x+d • z)) (fun z => d^2*f (x+d • z)) (fun z => w (x+d • z)) := by
  have at' {z : Plane} (hz : z ∈ ball (0:Plane) 1) : ContDiffAt ℝ 2 w (x+d • z) :=
    h.smooth.contDiffAt (isOpen_ball.mem_nhds (scaled_mem hd hz))
  have di (y z : Plane) : ‖x+d • y-(x+d • z)‖^β ≤ ‖y-z‖^β := by
    rw [add_sub_add_left_eq_sub,← smul_sub,norm_smul,Real.norm_of_nonneg hd.le]
    exact Real.rpow_le_rpow (by positivity) (mul_le_of_le_one_left (norm_nonneg _) hd1) hβ.le
  have d2 : d^2 ≤ 1 := pow_le_one₀ hd.le hd1
  refine ⟨fun z hz => ?_,fun z hz => h.ell _ (scaled_mem hd hz),fun y hy z hz => ?_,fun y hy z hz => ?_,fun z hz => ?_⟩
  · have c : ContDiff ℝ 2 fun z : Plane => x+d • z := contDiff_const.add (contDiff_id.const_smul d)
    exact ((at' hz).comp z c.contDiffAt).contDiffWithinAt
  · exact (h.coef _ (scaled_mem hd hy) _ (scaled_mem hd hz)).trans (mul_le_mul_of_nonneg_left (di y z) hK)
  · have k := (h.right _ (scaled_mem hd hy) _ (scaled_mem hd hz)).trans (mul_le_mul_of_nonneg_left (di y z) hF)
    rw [← mul_sub,abs_mul,abs_of_nonneg (sq_nonneg d)]
    calc _ ≤ 1*|f (x+d • y)-f (x+d • z)| := by gcongr
      _ ≤ _ := by rw [one_mul]; exact k
  · rw [second_scaled x d (at' hz),form_smul_right,h.eq _ (scaled_mem hd hz)]

section
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
theorem norm_scaled {t : ℝ} (ht : 0 ≤ t) (B : F) : ‖t • B‖ = t*‖B‖ := by rw [norm_smul,Real.norm_of_nonneg ht]
omit [NormedSpace ℝ F] in
theorem continuousAt_norm_of {E : Type*} [TopologicalSpace E] {g : E → F} {z : E} (h : ContinuousAt g z) : ContinuousAt (fun z => ‖g z‖) z := h.norm
end

theorem norm_scaled_form {t : ℝ} (ht : 0 ≤ t) (B : Plane →L[ℝ] Plane →L[ℝ] ℝ) : ‖t • B‖ = t*‖B‖ :=
  norm_scaled (F := Plane →L[ℝ] Plane →L[ℝ] ℝ) ht B

/-- **Interpolation.** -/
theorem second_interpolation_at {w : Plane → ℝ} {x : Plane} {A k s r : ℝ} (hs : 0 < s) (hs1 : 2*s < r) (cw : ContDiffOn ℝ 2 w (ball x r))
    (hA : ∀ y ∈ ball x r, |w y| ≤ A) (hk : ∀ y, ‖y-x‖ ≤ 2*s → ‖D2 w y-D2 w x‖ ≤ k) : ‖D2 w x‖ ≤ 4*(4*A/s^2+k) := by
  have entry (e e' : Plane) (he : ‖e‖ = 1) (he' : ‖e'‖ = 1) : |D2 w x e e'| ≤ 4*A/s^2+k := by
    have n₁ : ‖s • e'‖ = s := by rw [norm_smul,he',mul_one,Real.norm_of_nonneg hs.le]
    have n₂ : ‖s • e‖ = s := by rw [norm_smul,he,mul_one,Real.norm_of_nonneg hs.le]
    have b := secondDiff_near cw (a := s • e') (b := s • e) (by rw [n₁,n₂]; linarith) (κ := k)
      fun y hy => hk y (by rw [n₁,n₂] at hy; linarith)
    rw [bilinear_smul,n₁,n₂] at b
    have m {y : Plane} (hy : ‖y-x‖ ≤ 2*s) : |w y| ≤ A := hA y (by rw [mem_ball,dist_eq_norm]; linarith)
    have a₁ := abs_le.mp (m (y := x+s • e'+s • e) (by rw [add_assoc,add_sub_cancel_left]; linarith [norm_add_le (s • e') (s • e)]))
    have a₂ := abs_le.mp (m (y := x+s • e') (by rw [add_sub_cancel_left]; linarith))
    have a₃ := abs_le.mp (m (y := x+s • e) (by rw [add_sub_cancel_left]; linarith))
    have a₄ := abs_le.mp (m (y := x) (by rw [sub_self,norm_zero]; linarith))
    have sq : 0 < s^2 := by positivity
    have t : s^2*|D2 w x e e'| ≤ s^2*(4*A/s^2+k) := by
      rw [← abs_of_pos sq,← abs_mul,abs_of_pos sq]
      have e₁ : s^2*(4*A/s^2+k) = 4*A+s^2*k := by field_simp
      rw [e₁]
      have b' := abs_le.mp b
      unfold secondDiff at b'
      rw [abs_le]
      constructor <;> linarith
    exact le_of_mul_le_mul_left t sq
  have n₁ : ‖((1:ℝ),(0:ℝ))‖ = 1 := by simp
  have n₂ : ‖((0:ℝ),(1:ℝ))‖ = 1 := by simp
  exact bilinear_le _ (entry _ _ n₁ n₁) (entry _ _ n₁ n₂) (entry _ _ n₂ n₁) (entry _ _ n₂ n₂)

theorem second_interpolation {w : Plane → ℝ} {A k s : ℝ} (hs : 0 < s) (hs1 : 2*s < 1) (cw : ContDiffOn ℝ 2 w (ball 0 1))
    (hA : ∀ y ∈ ball (0:Plane) 1, |w y| ≤ A) (hk : ∀ y, ‖y‖ ≤ 2*s → ‖D2 w y-D2 w 0‖ ≤ k) : ‖D2 w 0‖ ≤ 4*(4*A/s^2+k) :=
  second_interpolation_at hs hs1 cw hA fun y hy => hk y (by rwa [sub_zero] at hy)

/-- **The supremum of the second derivative.** -/
theorem hessian_sup {l L β K : ℝ} (hl : 0 < l) (hL : 0 < L) (hβ : 0 < β) (hβ1 : β ≤ 1) (hK : 0 ≤ K) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ (F A : ℝ) (x : Plane) (a : Plane → ℝ × ℝ × ℝ) (f w : Plane → ℝ), 0 ≤ F → solves l L β K F (ball x 1) a f w →
      (∀ y ∈ ball x 1, |w y| ≤ A) → ∀ y ∈ ball x (1/2), ‖D2 w y‖ ≤ C*(A+F) := by
  obtain ⟨C,hC,main⟩ := hessian_holder hl hL hβ hβ1 hK
  have C0 : 0 < C := by linarith
  have g0 : 0 < β/4 := by positivity
  let ρ := min (1/4) ((1/(32*C))^(4/β))
  have b0 : 0 < 1/(32*C) := by positivity
  have ρ0 : 0 < ρ := lt_min (by norm_num) (Real.rpow_pos_of_pos b0 _)
  have ρ1 : ρ ≤ 1/4 := min_le_left _ _
  have ρ2 : ρ^(β/4) ≤ 1/(32*C) := by
    calc ρ^(β/4) ≤ ((1/(32*C))^(4/β))^(β/4) := Real.rpow_le_rpow ρ0.le (min_le_right _ _) g0.le
      _ = 1/(32*C) := by rw [← Real.rpow_mul b0.le,show 4/β*(β/4) = 1 by field_simp,Real.rpow_one]
  let s := ρ/2
  have s0 : 0 < s := by positivity
  refine ⟨16*(128/s^2+1),by have : 0 ≤ 128/s^2 := by positivity
                            linarith,fun F A x a f w hF H hA y hy => ?_⟩
  have A0 : 0 ≤ A := (abs_nonneg _).trans (hA x (mem_ball_self one_pos))
  have sub : closedBall x (3/4) ⊆ ball x 1 := closedBall_subset_ball (by norm_num)
  have at' {z : Plane} (hz : z ∈ ball x 1) : ContDiffAt ℝ 2 w z := H.smooth.contDiffAt (isOpen_ball.mem_nhds hz)
  let φ : Plane → ℝ := fun z => (3/4-‖z-x‖)^2*‖D2 w z‖
  have cφ : ContinuousOn φ (closedBall x (3/4)) := fun z hz => by
    have c2 : ContinuousAt (D2 w) z :=
      (((at' (sub hz)).fderiv_right (m := 1) (by norm_num)).fderiv_right (m := 0) (by norm_num)).continuousAt
    have cn : ContinuousAt (fun z => ‖D2 w z‖) z :=
      continuousAt_norm_of (F := Plane →L[ℝ] Plane →L[ℝ] ℝ) (g := D2 w) c2
    have c1 : ContinuousAt (fun z : Plane => (3/4-‖z-x‖)^2) z := by fun_prop
    exact (c1.mul cn).continuousWithinAt
  obtain ⟨p,hp,mx⟩ := (isCompact_closedBall x (3/4)).exists_isMaxOn ⟨x,mem_closedBall_self (by norm_num)⟩ cφ
  have mx' : ∀ z ∈ closedBall x (3/4), φ z ≤ φ p := fun z hz => mx hz
  set P := φ p with hP
  have P0 : 0 ≤ P := by simp only [hP,φ]; positivity
  -- the bound of the maximum
  have bound : P ≤ 128*A/s^2+F := by
    have np : ‖p-x‖ ≤ 3/4 := by rwa [mem_closedBall,dist_eq_norm] at hp
    rcases eq_or_lt_of_le np with e | lt
    · have : P = 0 := by simp only [hP,φ,e]; ring
      rw [this]; positivity
    set d := (3/4-‖p-x‖)/2 with hd
    have d0 : 0 < d := by linarith
    have d1 : d ≤ 1 := by linarith [norm_nonneg (p-x)]
    have near {z : Plane} (hz : z ∈ ball p d) : z ∈ closedBall x (3/4) ∧ d ≤ 3/4-‖z-x‖ := by
      rw [mem_ball,dist_eq_norm] at hz
      have := norm_add_le (z-p) (p-x)
      rw [sub_add_sub_cancel] at this
      rw [mem_closedBall,dist_eq_norm]
      constructor <;> linarith
    have H' := (H.mono fun z hz => sub (near hz).1).scale hβ hK hF d0 d1
    have at'' {z : Plane} (hz : z ∈ ball (0:Plane) 1) : ContDiffAt ℝ 2 w (p+d • z) := at' (sub (near (scaled_mem d0 hz)).1)
    have M : ∀ z ∈ ball (0:Plane) 1, ‖D2 (fun y : Plane => w (p+d • y)) z‖ ≤ P := fun z hz => by
      rw [second_scaled p d (at'' hz),norm_scaled_form (sq_nonneg d)]
      obtain ⟨m,k⟩ := near (scaled_mem d0 hz)
      refine le_trans ?_ (mx' _ m)
      simp only [φ]
      gcongr
    have h := main F P 0 _ _ _ hF H' M
    have it := second_interpolation (w := fun y : Plane => w (p+d • y)) (A := A) (k := C*(P+F)*ρ^(β/4)) (s := s) s0 (by simp only [s]; linarith)
      H'.smooth (fun z hz => hA _ (sub (near (scaled_mem d0 hz)).1)) fun z hz => by
        have e : 2*s = ρ := by simp only [s]; ring
        rw [e] at hz
        refine (h z (by rw [sub_zero]; linarith)).trans ?_
        rw [sub_zero]
        gcongr
    rw [second_scaled p d (at'' (mem_ball_self one_pos)),norm_scaled_form (sq_nonneg d),smul_zero,add_zero] at it
    have v : d^2*‖D2 w p‖ = P/4 := by simp only [hP,φ,hd]; ring
    rw [v] at it
    have k : C*(P+F)*ρ^(β/4) ≤ (P+F)/32 := by
      calc _ ≤ C*(P+F)*(1/(32*C)) := by gcongr
        _ = _ := by field_simp
    have e₁ : 128*A/s^2 = 8*(4*(4*A/s^2)) := by ring
    rw [e₁]
    linarith
  -- the smaller ball
  rw [mem_ball,dist_eq_norm] at hy
  have q := mx' y (by rw [mem_closedBall,dist_eq_norm]; linarith)
  have r : (1/4:ℝ)^2*‖D2 w y‖ ≤ φ y := by
    simp only [φ]
    gcongr
    linarith
  have e₂ : 16*(128/s^2+1)*(A+F) = 16*(128*A/s^2+F)+16*(A+128/s^2*F) := by ring
  have : 0 ≤ 16*(A+128/s^2*F) := by positivity
  rw [e₂]
  linarith

end SteklovLean.Realization.Assembly
