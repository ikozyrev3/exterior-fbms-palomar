module

public import SteklovLean.Realization.Assembly.EllipticSup

@[expose] public section

/-!
# The interior estimate

Bounds of `Dw`, `D²w` and the Hölder constant of `D²w` on a smaller ball by the supremum of `w` and the Hölder constant of the right side.
-/

noncomputable section
set_option autoImplicit false
namespace SteklovLean.Realization.Assembly
open Filter Set Topology Metric
open scoped ContDiff
set_option maxHeartbeats 1000000

local notation "Plane" => ℝ × ℝ
local notation:max "D2" v:max => fderiv ℝ (fderiv ℝ v)

/-- The first derivative through the function and the second derivative. -/
theorem gradient_interpolation {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {w : E → ℝ} {y : E} {A M t : ℝ} (ht : 0 < t)
    (at' : ∀ z ∈ closedBall y t, ContDiffAt ℝ 2 w z) (hA : ∀ z ∈ closedBall y t, |w z| ≤ A) (hM : ∀ z ∈ closedBall y t, ‖D2 w z‖ ≤ M) :
    ‖fderiv ℝ w y‖ ≤ 2*A/t+M*t := by
  have hy := mem_closedBall_self (x := y) ht.le
  have A0 : 0 ≤ A := (abs_nonneg _).trans (hA y hy)
  have M0 : 0 ≤ M := (norm_nonneg (D2 w y)).trans (hM y hy)
  have d₁ : ∀ z ∈ closedBall y t, ‖fderiv ℝ w z-fderiv ℝ w y‖ ≤ M*t := fun z hz => by
    have h := (convex_closedBall y t).norm_image_sub_le_of_norm_hasFDerivWithin_le (𝕜 := ℝ) (f := fderiv ℝ w) (C := M)
      (fun z hz => ((((at' z hz).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt).hasFDerivWithinAt) hM hy hz
    rw [mem_closedBall,dist_eq_norm] at hz
    exact h.trans (by gcongr)
  refine (fderiv ℝ w y).opNorm_le_of_unit_norm (by positivity) fun e he => ?_
  have nt : ‖t • e‖ = t := by rw [norm_smul,he,mul_one,Real.norm_of_nonneg ht.le]
  have m : y+t • e ∈ closedBall y t := by rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left,nt]
  have h := (convex_closedBall y t).norm_image_sub_le_of_norm_hasFDerivWithin_le (𝕜 := ℝ) (f := fun z => w z-fderiv ℝ w y z) (C := M*t)
    (fun z hz => (((at' z hz).differentiableAt (by norm_num)).hasFDerivAt.sub (fderiv ℝ w y).hasFDerivAt).hasFDerivWithinAt) d₁ hy m
  rw [add_sub_cancel_left,nt,map_add,map_smul,smul_eq_mul,Real.norm_eq_abs] at h
  have h' := abs_le.mp h
  have a₁ := abs_le.mp (hA _ m)
  have a₂ := abs_le.mp (hA _ hy)
  rw [Real.norm_eq_abs]
  have e₁ : t*(2*A/t+M*t) = 2*A+M*t*t := by field_simp
  refine le_of_mul_le_mul_left ?_ ht
  rw [e₁,← abs_of_pos ht,← abs_mul,abs_of_pos ht,abs_le]
  constructor <;> linarith

theorem norm_scaled_diff_of {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {t : ℝ} (ht : 0 ≤ t) (A B : F) : ‖t • A-t • B‖ = t*‖A-B‖ := by
  rw [← smul_sub,norm_smul,Real.norm_of_nonneg ht]

theorem norm_scaled_diff {t : ℝ} (ht : 0 ≤ t) (A B : Plane →L[ℝ] Plane →L[ℝ] ℝ) : ‖t • A-t • B‖ = t*‖A-B‖ :=
  norm_scaled_diff_of (F := Plane →L[ℝ] Plane →L[ℝ] ℝ) ht A B

/-- The Hölder bound of the second derivative in a ball of radius `d`. -/
theorem hessian_holder_scaled {l L β K : ℝ} (hl : 0 < l) (hL : 0 < L) (hβ : 0 < β) (hβ1 : β ≤ 1) (hK : 0 ≤ K) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ (F M d : ℝ) (z : Plane) (a : Plane → ℝ × ℝ × ℝ) (f w : Plane → ℝ), 0 ≤ F → 0 < d → d ≤ 1 → solves l L β K F (ball z d) a f w →
      (∀ y ∈ ball z d, ‖D2 w y‖ ≤ M) → ∀ y, ‖y-z‖ < d/2 → ‖D2 w y-D2 w z‖ ≤ C*(M+F)/d^3*‖y-z‖^(β/4) := by
  obtain ⟨C,hC,hol⟩ := hessian_holder hl hL hβ hβ1 hK
  refine ⟨C,hC,fun F M d z a f w hF hd hd1 H hM y hy => ?_⟩
  have M0 : 0 ≤ M := (norm_nonneg (D2 w z)).trans (hM z (mem_ball_self hd))
  have at' {u : Plane} (hu : u ∈ ball (0:Plane) 1) : ContDiffAt ℝ 2 w (z+d • u) :=
    H.smooth.contDiffAt (isOpen_ball.mem_nhds (scaled_mem hd hu))
  have d2 : d^2 ≤ 1 := pow_le_one₀ hd.le hd1
  set u := d⁻¹ • (y-z) with hu
  have nu : ‖u‖ = ‖y-z‖/d := by rw [hu,norm_smul,Real.norm_of_nonneg (by positivity)]; ring
  have u₂ : ‖u‖ < 1/2 := by rw [nu,div_lt_iff₀ hd]; linarith
  have u₁ : u ∈ ball (0:Plane) 1 := by rw [mem_ball_zero_iff]; linarith
  have zu : z+d • u = y := by rw [hu,smul_smul,mul_inv_cancel₀ hd.ne',one_smul,add_sub_cancel]
  have b := hol F M 0 _ _ _ hF (H.scale hβ hK hF hd hd1) (fun v hv => by
    rw [second_scaled z d (at' hv),norm_scaled_form (by positivity)]
    have := hM _ (scaled_mem hd hv)
    calc _ ≤ 1*‖D2 w (z+d • v)‖ := by gcongr
      _ ≤ _ := by rw [one_mul]; exact this) u (by rw [sub_zero]; exact u₂)
  rw [second_scaled z d (at' u₁),second_scaled z d (at' (mem_ball_self one_pos)),norm_scaled_diff (by positivity),
    sub_zero,smul_zero,add_zero,zu,nu,Real.div_rpow (norm_nonneg _) hd.le] at b
  have pd : d ≤ d^(β/4) := by
    calc d = d^(1:ℝ) := (Real.rpow_one d).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge hd hd1 (by linarith)
  have q : ‖y-z‖^(β/4)/d^(β/4) ≤ ‖y-z‖^(β/4)/d := by gcongr
  have e : d^2*(C*(M+F)/d^3*‖y-z‖^(β/4)) = C*(M+F)*(‖y-z‖^(β/4)/d) := by field_simp
  refine le_of_mul_le_mul_left ?_ (by positivity : 0 < d^2)
  rw [e]
  exact b.trans (by gcongr)

/-- The bounds of a `C²` function on `U`: value, first and second derivative, and the Hölder constant of the second derivative. -/
structure c2Bound (β B : ℝ) (U : Set Plane) (w : Plane → ℝ) : Prop where
  smooth : ContDiffOn ℝ 2 w U
  value : ∀ y ∈ U, |w y| ≤ B
  first : ∀ y ∈ U, ‖fderiv ℝ w y‖ ≤ B
  second : ∀ y ∈ U, ‖D2 w y‖ ≤ B
  osc : ∀ y ∈ U, ∀ z ∈ U, ‖D2 w y-D2 w z‖ ≤ B*‖y-z‖^β

/-- **The interior estimate** in the unit ball. -/
theorem interior_estimate {l L β K : ℝ} (hl : 0 < l) (hL : 0 < L) (hβ : 0 < β) (hβ1 : β ≤ 1) (hK : 0 ≤ K) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ (F A : ℝ) (a : Plane → ℝ × ℝ × ℝ) (f w : Plane → ℝ), 0 ≤ F → solves l L β K F (ball 0 1) a f w →
      (∀ y ∈ ball (0:Plane) 1, |w y| ≤ A) → c2Bound (β/4) (C*(A+F)) (ball 0 (1/16)) w := by
  obtain ⟨C₁,h₁,sup⟩ := hessian_sup hl hL hβ hβ1 hK
  obtain ⟨C₂,h₂,hol⟩ := hessian_holder_scaled hl hL hβ hβ1 hK
  have p₀ : 0 ≤ C₁+64*C₂*(C₁+1) := by positivity
  refine ⟨16+C₁+64*C₂*(C₁+1),by linarith,fun F A a f w hF H hA => ?_⟩
  have A0 : 0 ≤ A := (abs_nonneg _).trans (hA 0 (mem_ball_self one_pos))
  have M := sup F A 0 a f w hF H hA
  have T0 : 0 ≤ A+F := by positivity
  have t₁ : 0 ≤ C₁*(A+F) := by positivity
  have t₂ : 0 ≤ 64*C₂*(C₁+1)*(A+F) := by positivity
  have ex : (16+C₁+64*C₂*(C₁+1))*(A+F) = 16*(A+F)+C₁*(A+F)+64*C₂*(C₁+1)*(A+F) := by ring
  have sub : ball (0:Plane) (1/16) ⊆ ball 0 1 := ball_subset_ball (by norm_num)
  have s₂ : ball (0:Plane) (1/2) ⊆ ball 0 1 := ball_subset_ball (by norm_num)
  have at' {z : Plane} (hz : z ∈ ball (0:Plane) 1) : ContDiffAt ℝ 2 w z := H.smooth.contDiffAt (isOpen_ball.mem_nhds hz)
  refine ⟨H.smooth.mono sub,fun y hy => ?_,fun y hy => ?_,fun y hy => ?_,fun y hy z hz => ?_⟩
  · rw [ex]; linarith [hA y (sub hy)]
  · have s₁ : closedBall y (1/4) ⊆ ball 0 (1/2) := by
      refine closedBall_subset_ball' ?_
      rw [mem_ball] at hy; linarith
    have g := gradient_interpolation (by norm_num : (0:ℝ) < 1/4) (fun z hz => at' (s₂ (s₁ hz))) (fun z hz => hA z (s₂ (s₁ hz)))
      fun z hz => M z (s₁ hz)
    rw [ex]
    linarith
  · have := M y (ball_subset_ball (by norm_num) hy)
    rw [ex]; linarith
  · have hz' : ‖z‖ < 1/16 := mem_ball_zero_iff.mp hz
    have hy' : ‖y‖ < 1/16 := mem_ball_zero_iff.mp hy
    have s₁ : ball z (1/4) ⊆ ball 0 (1/2) := ball_subset_ball' (by rw [dist_zero_right]; linarith)
    have b := hol F (C₁*(A+F)) (1/4) z a f w hF (by norm_num) (by norm_num) (H.mono (s₁.trans s₂)) (fun u hu => M u (s₁ hu)) y
      (by linarith [norm_sub_le y z])
    refine b.trans ?_
    gcongr
    rw [ex]
    have : C₂*(C₁*(A+F)+F)/(1/4)^3 ≤ 64*C₂*(C₁+1)*(A+F) := by
      have : C₂*(C₁*(A+F)+F) ≤ C₂*(C₁*(A+F)+(A+F)) := by gcongr; linarith
      calc _ = 64*(C₂*(C₁*(A+F)+F)) := by ring
        _ ≤ 64*(C₂*(C₁*(A+F)+(A+F))) := by gcongr
        _ = _ := by ring
    linarith

/-- **The interior estimate** in a ball of radius `R`. -/
theorem interior_estimate_scaled {l L β K R : ℝ} (hl : 0 < l) (hL : 0 < L) (hβ : 0 < β) (hβ1 : β ≤ 1) (hK : 0 ≤ K) (hR : 0 < R)
    (hR1 : R ≤ 1) : ∃ C : ℝ, 1 ≤ C ∧ ∀ (F A : ℝ) (x : Plane) (a : Plane → ℝ × ℝ × ℝ) (f w : Plane → ℝ), 0 ≤ F →
      solves l L β K F (ball x R) a f w → (∀ y ∈ ball x R, |w y| ≤ A) → c2Bound (β/4) (C*(A+F)) (ball x (R/16)) w := by
  obtain ⟨C,hC,main⟩ := interior_estimate hl hL hβ hβ1 hK
  have r3 : R^3 ≤ 1 := pow_le_one₀ hR.le hR1
  have r3' : 0 < R^3 := by positivity
  refine ⟨C/R^3,by rw [le_div_iff₀ r3']; linarith,fun F A x a f w hF H hA => ?_⟩
  have A0 : 0 ≤ A := (abs_nonneg _).trans (hA x (mem_ball_self hR))
  obtain ⟨-,b₀,b₁,b₂,b₃⟩ := main F A _ _ _ hF (H.scale hβ hK hF hR hR1) fun y hy => hA _ (scaled_mem hR hy)
  set B := C*(A+F) with hB
  have B0 : 0 ≤ B := by positivity
  have eB : C/R^3*(A+F) = B/R^3 := by rw [hB]; ring
  rw [eB]
  have sub : ball x (R/16) ⊆ ball x R := ball_subset_ball (by linarith)
  have at' {y : Plane} (hy : y ∈ ball x R) : ContDiffAt ℝ 2 w y := H.smooth.contDiffAt (isOpen_ball.mem_nhds hy)
  let u (y : Plane) : Plane := R⁻¹ • (y-x)
  have xu (y : Plane) : x+R • u y = y := by simp only [u]; rw [smul_smul,mul_inv_cancel₀ hR.ne',one_smul,add_sub_cancel]
  have hu {y : Plane} (hy : y ∈ ball x (R/16)) : u y ∈ ball (0:Plane) (1/16) := by
    rw [mem_ball,dist_eq_norm] at hy
    rw [mem_ball_zero_iff]; simp only [u]
    rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_lt_iff₀ hR]
    linarith
  have R2 : R^3 ≤ R^2 := pow_le_pow_of_le_one hR.le hR1 (by norm_num)
  have R1 : R^3 ≤ R := by simpa using pow_le_pow_of_le_one hR.le hR1 (show 1 ≤ 3 by norm_num)
  have D (y : Plane) (hy : y ∈ ball x (R/16)) : D2 (fun z : Plane => w (x+R • z)) (u y) = R^2 • D2 w y := by
    rw [second_scaled x R (by rw [xu]; exact at' (sub hy)),xu]
  refine ⟨H.smooth.mono sub,fun y hy => ?_,fun y hy => ?_,fun y hy => ?_,fun y hy z hz => ?_⟩
  · have := b₀ _ (hu hy)
    rw [xu] at this
    exact this.trans (le_div_self B0 r3' r3)
  · have := b₁ _ (hu hy)
    have e := fderiv_affine (v := w) x (R • ContinuousLinearMap.id ℝ Plane) (z := u y) (by
      change DifferentiableAt ℝ w (x+R • u y); rw [xu]; exact (at' (sub hy)).differentiableAt (by norm_num))
    change fderiv ℝ (fun z : Plane => w (x+R • z)) (u y) = (fderiv ℝ w (x+R • u y)).comp _ at e
    rw [xu,ContinuousLinearMap.comp_smul,ContinuousLinearMap.comp_id] at e
    rw [e,norm_smul,Real.norm_of_nonneg hR.le] at this
    calc _ ≤ B/R := by rw [le_div_iff₀ hR]; linarith
      _ ≤ _ := by gcongr
  · have := b₂ _ (hu hy)
    rw [D y hy,norm_scaled_form (by positivity)] at this
    calc _ ≤ B/R^2 := by rw [le_div_iff₀ (by positivity)]; linarith
      _ ≤ _ := by gcongr
  · have := b₃ _ (hu hy) _ (hu hz)
    have e : ‖u y-u z‖ = ‖y-z‖/R := by
      simp only [u]; rw [← smul_sub,sub_sub_sub_cancel_right,norm_smul,Real.norm_of_nonneg (by positivity)]; ring
    rw [D y hy,D z hz,norm_scaled_diff (by positivity),e,Real.div_rpow (norm_nonneg _) hR.le] at this
    have pd : R ≤ R^(β/4) := by
      calc R = R^(1:ℝ) := (Real.rpow_one R).symm
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge hR hR1 (by linarith)
    have q : ‖y-z‖^(β/4)/R^(β/4) ≤ ‖y-z‖^(β/4)/R := by gcongr
    refine le_of_mul_le_mul_left ?_ (by positivity : 0 < R^2)
    calc _ ≤ _ := this
      _ ≤ B*(‖y-z‖^(β/4)/R) := by gcongr
      _ = _ := by field_simp

end SteklovLean.Realization.Assembly
