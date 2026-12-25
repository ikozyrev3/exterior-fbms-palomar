module

public import SteklovLean.Realization.Finite.BridgeUnitPatches

@[expose] public section

/-! The middle graph near its marked point, evaluated on a unit patch of the
neck.  After subtraction of the quadratic jet the remainder is cubic together
with its derivatives. -/
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff RealInnerProductSpace
namespace SteklovLean.Realization.Finite.BridgeCurvature
open AnnulusGraph ScaledHolder
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
local notation "Plane" => ℝ × ℝ

/-- The Hessian of `½k(x²-y²)+¼t(x²+y²)`. -/
def middleHessian (k t : ℝ) : Plane →L[ℝ] Plane →L[ℝ] ℝ :=
  (k+t/2) • (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (ContinuousLinearMap.fst ℝ ℝ ℝ) +
    (-k+t/2) • (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ContinuousLinearMap.snd ℝ ℝ ℝ)

def middleQuad (k t : ℝ) (w : Plane) : ℝ := 1/2*k*(w.1^2-w.2^2)+1/4*t*(w.1^2+w.2^2)

/-- The hypotheses on the middle graph in the bridge construction: smoothness
with bounded jets on a ball, vanishing value and slope at the centre, and the
diagonal Hessian which defines the coefficients `k` and `t`. -/
structure MiddleJet (B : Plane → ℝ) (R K k t : ℝ) : Prop where
  radius : 0 < R
  smooth : ContDiffOn ℝ ∞ B (ball 0 R)
  bound : ∀ j, 3 ≤ j → j ≤ 5 → ∀ w ∈ ball (0:Plane) R, ‖iteratedFDeriv ℝ j B w‖ ≤ K
  value : B 0 = 0
  slope : fderiv ℝ B 0 = 0
  hessian : fderiv ℝ (fderiv ℝ B) 0 = middleHessian k t

theorem middleQuad_fderiv (k t : ℝ) :
    fderiv ℝ (middleQuad k t) = fun w => middleHessian k t w := by
  funext w
  have h : HasFDerivAt (middleQuad k t) (middleHessian k t w) w := by
    have h₁ : HasFDerivAt (fun w : Plane => w.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) w := hasFDerivAt_fst
    have h₂ : HasFDerivAt (fun w : Plane => w.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) w := hasFDerivAt_snd
    refine ((((h₁.pow 2).sub (h₂.pow 2)).const_mul (1/2*k)).add
      (((h₁.pow 2).add (h₂.pow 2)).const_mul (1/4*t))).congr_fderiv ?_
    ext <;> simp [middleHessian] <;> ring
  exact h.fderiv

theorem middleQuad_smooth (k t : ℝ) : ContDiff ℝ ∞ (middleQuad k t) := by
  unfold middleQuad; fun_prop

theorem middleQuad_high (k t : ℝ) (j : ℕ) (w : Plane) :
    iteratedFDeriv ℝ (j+3) (middleQuad k t) w = 0 := by
  rw [← norm_eq_zero,← norm_iteratedFDeriv_fderiv,← norm_iteratedFDeriv_fderiv,middleQuad_fderiv]
  have h : fderiv ℝ (fun w => middleHessian k t w) = fun _ => middleHessian k t :=
    funext fun w => (middleHessian k t).fderiv
  rw [h,iteratedFDeriv_const_of_ne (Nat.succ_ne_zero j)]
  simp


/-- The remainder after the quadratic jet. -/
theorem MiddleJet.remainder {B : Plane → ℝ} {R K k t : ℝ} (h : MiddleJet B R K k t) :
    let G := fun w => B w-middleQuad k t w
    ∀ w ∈ ball (0:Plane) R, ContDiffAt ℝ ∞ G w ∧
      ∀ j ≤ 5, ‖iteratedFDeriv ℝ j G w‖ ≤ K*‖w‖^(3-j) := by
  intro G
  have o : (0:Plane) ∈ ball (0:Plane) R := mem_ball_self h.radius
  have sm (w) (hw : w ∈ ball (0:Plane) R) : ContDiffAt ℝ ∞ B w :=
    h.smooth.contDiffAt (isOpen_ball.mem_nhds hw)
  have sg (w) (hw : w ∈ ball (0:Plane) R) : ContDiffAt ℝ ∞ G w :=
    (sm w hw).sub (middleQuad_smooth k t).contDiffAt
  have high (j : ℕ) (h3 : 3 ≤ j) (h5 : j ≤ 5) (w) (hw : w ∈ ball (0:Plane) R) :
      ‖iteratedFDeriv ℝ j G w‖ ≤ K := by
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le' h3
    have e : iteratedFDeriv ℝ (i+3) G w = iteratedFDeriv ℝ (i+3) B w := by
      have := iteratedFDeriv_sub_apply ((sm w hw).of_le (by simp) : ContDiffAt ℝ (i+3 : ℕ) B w)
        ((middleQuad_smooth k t).contDiffAt.of_le (by simp))
      exact this.trans (by rw [middleQuad_high,sub_zero])
    rw [e]; exact h.bound _ h3 h5 w hw
  have fd (w) (hw : w ∈ ball (0:Plane) R) :
      fderiv ℝ G w = fderiv ℝ B w-middleHessian k t w := by
    have := fderiv_fun_sub ((sm w hw).differentiableAt (by simp))
      ((middleQuad_smooth k t).contDiffAt.differentiableAt (x := w) (by simp))
    rw [middleQuad_fderiv] at this
    exact this
  have z0 : ‖iteratedFDeriv ℝ 0 G 0‖ = 0 := by
    rw [norm_iteratedFDeriv_zero]; simp [G,h.value,middleQuad]
  have z1 : ‖iteratedFDeriv ℝ 1 G 0‖ = 0 := by
    rw [norm_iteratedFDeriv_one,fd 0 o,h.slope]; simp
  have z2 : ‖iteratedFDeriv ℝ 2 G 0‖ = 0 := by
    rw [← norm_iteratedFDeriv_fderiv (n := 1),norm_iteratedFDeriv_one]
    have e : fderiv ℝ G =ᶠ[𝓝 0] fun w => fderiv ℝ B w-middleHessian k t w :=
      Filter.mem_of_superset (isOpen_ball.mem_nhds o) fd
    rw [e.fderiv_eq]
    have d : DifferentiableAt ℝ (fderiv ℝ B) 0 :=
      ((sm 0 o).fderiv_right (m := 1) (by simp)).differentiableAt (by norm_num)
    rw [fderiv_fun_sub d (middleHessian k t).differentiableAt,h.hessian,
      (middleHessian k t).fderiv,sub_self,norm_zero]
  have step (j : ℕ) (z : ‖iteratedFDeriv ℝ j G 0‖ = 0) (m : ℕ) (hK : 0 ≤ K)
      (hh : ∀ w ∈ ball (0:Plane) R, ‖iteratedFDeriv ℝ (j+1) G w‖ ≤ K*‖w‖^m) :
      ∀ w ∈ ball (0:Plane) R, ‖iteratedFDeriv ℝ j G w‖ ≤ K*‖w‖^(m+1) := by
    intro w hw
    have hsub : closedBall (0:Plane) ‖w‖ ⊆ ball 0 R :=
      closedBall_subset_ball (by simpa using hw)
    have H := (convex_closedBall (0:Plane) ‖w‖).norm_image_sub_le_of_norm_fderiv_le
      (f := iteratedFDeriv ℝ j G) (C := K*‖w‖^m) (𝕜 := ℝ)
      (fun y hy => (sg y (hsub hy)).differentiableAt_iteratedFDeriv
        (by exact_mod_cast ENat.natCast_lt_top j))
      (fun y hy => by
        rw [norm_fderiv_iteratedFDeriv]
        exact (hh y (hsub hy)).trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _) (by simpa using hy) m) hK))
      (mem_closedBall_self (norm_nonneg _)) (by simp : w ∈ closedBall (0:Plane) ‖w‖)
    rw [norm_eq_zero.mp z,sub_zero,sub_zero] at H
    exact H.trans (le_of_eq (by ring))
  have hK : 0 ≤ K := (norm_nonneg _).trans (h.bound 3 le_rfl (by norm_num) 0 o)
  have s2 := step 2 z2 0 hK (fun w hw => by simpa using high 3 le_rfl (by norm_num) w hw)
  have s1 := step 1 z1 1 hK s2
  have s0 := step 0 z0 2 hK s1
  intro w hw
  refine ⟨sg w hw,?_⟩
  intro j hj
  interval_cases j
  · exact s0 w hw
  · exact s1 w hw
  · exact s2 w hw
  · simpa using high 3 (by norm_num) (by norm_num) w hw
  · simpa using high 4 (by norm_num) (by norm_num) w hw
  · simpa using high 5 (by norm_num) (by norm_num) w hw

/-- The horizontal position on the neck divided by the local scale. -/
def foot (q : ℝ) (x : Plane) : Plane :=
  (q*(Real.cosh x.1*Real.cos x.2),q*(Real.cosh x.1*Real.sin x.2))


theorem growth_upper {s x : ℝ} (h : |x-s| ≤ 1) : (Real.cosh s)⁻¹*Real.cosh x ≤ 3 := by
  rw [inv_mul_le_iff₀ (Real.cosh_pos s)]
  have e : Real.cosh x = Real.cosh s*Real.cosh (x-s)+Real.sinh s*Real.sinh (x-s) := by
    rw [← Real.cosh_add]; congr 1; ring
  have hs : |Real.sinh s| ≤ Real.cosh s := by
    rw [Real.abs_sinh,← Real.cosh_abs]; exact (Real.sinh_lt_cosh _).le
  have hp : Real.sinh s*Real.sinh (x-s) ≤ Real.cosh s*|Real.sinh (x-s)| :=
    (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_right hs (abs_nonneg _))
  have hc : Real.cosh (x-s)+|Real.sinh (x-s)| ≤ 3 := by
    rw [Real.abs_sinh,← Real.cosh_abs (x-s),Real.cosh_add_sinh]
    exact (Real.exp_le_exp.mpr h).trans (by linarith [Real.exp_one_lt_d9])
  rw [e]
  nlinarith [Real.cosh_pos s]

theorem foot_norm {x₀ x : Plane} (h : x ∈ ball x₀ 1) : ‖foot (Real.cosh x₀.1)⁻¹ x‖ ≤ 3 := by
  have hx : |x.1-x₀.1| ≤ 1 := (le_max_left _ _).trans (mem_ball.mp h).le
  have u := growth_upper hx
  have p : 0 ≤ (Real.cosh x₀.1)⁻¹*Real.cosh x.1 := by positivity
  have c (b : ℝ) (hb : |b| ≤ 1) : |(Real.cosh x₀.1)⁻¹*(Real.cosh x.1*b)| ≤ 3 := by
    rw [← mul_assoc,abs_mul,abs_of_nonneg p]
    exact (mul_le_of_le_one_right p hb).trans u
  exact max_le (c _ (Real.abs_cos_le_one _)) (c _ (Real.abs_sin_le_one _))

/-- Smoothness with jets of order at most five bounded by `M`. -/
def JetBound {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (T : Set Plane) (M : ℝ)
    (f : Plane → F) : Prop :=
  ∀ x ∈ T, ContDiffAt ℝ ∞ f x ∧ ∀ j ≤ 5, ‖iteratedFDeriv ℝ j f x‖ ≤ M

theorem JetBound.holder {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {x₀ : Plane}
    {M α : ℝ} {f : Plane → F} (h : JetBound (ball x₀ 1) M f) (ha : 0 < α) (ha1 : α < 1) :
    MemScaledHolder (ball x₀ 1) 4 α 1 f ∧ scaledHolderNorm (ball x₀ 1) 4 α 1 f ≤ 7*M := by
  have hM : 0 ≤ M := (norm_nonneg _).trans ((h x₀ (mem_ball_self one_pos)).2 0 (by norm_num))
  have res := scaled_holder_from_jets_uniform (k := 4) (B := M) (u := f)
    (convex_ball x₀ 1) isOpen_ball ha ha1 one_pos hM (fun x hx y hy => by
      linarith [mem_ball.mp hx,mem_ball.mp hy,dist_triangle_right x y x₀])
    (fun x hx => ((h x hx).1.of_le (by simp)).contDiffWithinAt) (by
      intro j hj x hx
      rw [one_pow,one_mul,iteratedFDerivWithin_of_isOpen _ isOpen_ball hx]
      exact (h x hx).2 j hj)
  refine ⟨res.1,res.2.trans (mul_le_mul_of_nonneg_right ?_ hM)⟩
  have h2 : (2:ℝ)^(1-α) ≤ 2 := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) (by linarith : 1-α ≤ 1)
  norm_num; linarith

theorem family_jets {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : Param × Plane → F}
    (hf : ∀ z : Param × Plane, |z.1.1| ≤ 1 → ContDiffAt ℝ ∞ f z) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ (x₀ : Plane), |x₀.2| ≤ 4 → ∀ g : Plane → F,
      (∀ y, g (x₀+y) = f (centre x₀.1 x₀.2,y)) → JetBound (ball x₀ 1) M g := by
  have hp {z : Param × Plane} (h : z ∈ paramSet ×ˢ closedBall (0:Plane) 1) : |z.1.1| ≤ 1 :=
    abs_le.mpr h.1.1
  obtain ⟨M,hM,h⟩ := BoundaryCollar.compact_bounds
    (paramSet_compact.prod (isCompact_closedBall (0:Plane) 1)) (fun z hz => hf z (hp hz)) 5
  refine ⟨M,hM,?_⟩
  intro x₀ ht g hg x hx
  let L := ContinuousLinearMap.inr ℝ Param Plane
  let p := centre x₀.1 x₀.2
  have pm : p ∈ paramSet := centre_mem x₀.1 ht
  have he (y : Plane) : (p,(0:Plane))+L y = (p,y) := by ext <;> simp [L]
  have eq : (fun y => f ((p,(0:Plane))+L y)) = fun y => g (x₀+y) := by
    funext y; rw [he,hg]
  have hy : x-x₀ ∈ closedBall (0:Plane) 1 := by
    rw [mem_closedBall,dist_zero_right,← dist_eq_norm]; exact (mem_ball.mp hx).le
  have hfy : ContDiffAt ℝ ∞ f ((p,(0:Plane))+L (x-x₀)) := by rw [he]; exact hf _ (abs_le.mpr pm.1)
  have hs : ContDiffAt ℝ ∞ (fun z => f ((p,(0:Plane))+z)) (L (x-x₀)) :=
    hfy.comp _ (f := fun z => (p,(0:Plane))+z) (by fun_prop)
  constructor
  · have hh := hs.comp (x-x₀) (f := L) L.contDiff.contDiffAt
    change ContDiffAt ℝ ∞ (fun y => f ((p,(0:Plane))+L y)) (x-x₀) at hh
    rw [eq] at hh
    have hs' : ContDiffAt ℝ ∞ (fun y => g (x₀+y)) (-x₀+x) := by rw [neg_add_eq_sub]; exact hh
    simpa only [Function.comp_def,add_neg_cancel_left] using hs'.comp x
      (f := fun y => -x₀+y) (by fun_prop)
  intro j hj
  have hh := linearPullback_iteratedFDeriv_norm_bound_at L j (x-x₀) hs
  rw [eq,iteratedFDeriv_comp_add_left,iteratedFDeriv_comp_add_left,he,add_sub_cancel] at hh
  exact hh.trans ((mul_le_of_le_one_right (norm_nonneg _)
    (pow_le_one₀ (norm_nonneg _) (ContinuousLinearMap.norm_inr_le_one ..))).trans
    (h (p,x-x₀) ⟨pm,hy⟩ j hj))

theorem JetBound.mono {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {T : Set Plane}
    {M N : ℝ} {f : Plane → F} (h : JetBound T M f) (hMN : M ≤ N) : JetBound T N f :=
  fun x hx => ⟨(h x hx).1,fun j hj => ((h x hx).2 j hj).trans hMN⟩

theorem JetBound.add {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {T : Set Plane}
    {M N : ℝ} {f g : Plane → F} (hf : JetBound T M f) (hg : JetBound T N g) :
    JetBound T (M+N) (fun x => f x+g x) := by
  intro x hx
  refine ⟨(hf x hx).1.add (hg x hx).1,fun j hj => ?_⟩
  have e := iteratedFDeriv_add_apply (i := j) ((hf x hx).1.of_le (by simp))
    ((hg x hx).1.of_le (by simp))
  change ‖iteratedFDeriv ℝ j (f+g) x‖ ≤ _
  rw [e]
  exact (norm_add_le _ _).trans (add_le_add ((hf x hx).2 j hj) ((hg x hx).2 j hj))

theorem JetBound.smul {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {T : Set Plane}
    {M : ℝ} {f : Plane → F} (hf : JetBound T M f) (c : ℝ) :
    JetBound T (|c| *M) (fun x => c • f x) := by
  intro x hx
  refine ⟨(hf x hx).1.const_smul c,fun j hj => ?_⟩
  have e := iteratedFDeriv_const_smul_apply (i := j) (a := c) ((hf x hx).1.of_le (by simp))
  change ‖iteratedFDeriv ℝ j (c • f) x‖ ≤ _
  rw [e,norm_smul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left ((hf x hx).2 j hj) (abs_nonneg _)

/-- Composition of bounded jets, on an open target set. -/
theorem JetBound.comp {F G : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {T : Set Plane} (hT : IsOpen T) {V : Set F}
    (hV : IsOpen V) {M C : ℝ} (hM : 1 ≤ M) {f : Plane → F} {g : F → G} (hf : JetBound T M f)
    (hg : ∀ y ∈ V, ContDiffAt ℝ ∞ g y) (hm : MapsTo f T V)
    (hC : ∀ x ∈ T, ∀ j ≤ 5, ‖iteratedFDeriv ℝ j g (f x)‖ ≤ C) :
    JetBound T (120*C*M^5) (g ∘ f) := by
  intro x hx
  refine ⟨(hg _ (hm hx)).comp x (hf x hx).1,fun j hj => ?_⟩
  have hc := norm_iteratedFDerivWithin_comp_le (n := j) (g := g) (f := f)
    (s := T) (t := V) (C := C) (D := M) (N := ∞)
    (fun w hw => (hg w hw).contDiffWithinAt) (fun w hw => (hf w hw).1.contDiffWithinAt)
    (by exact_mod_cast le_top) hV.uniqueDiffOn hT.uniqueDiffOn hm hx
    (fun i hi => by
      rw [iteratedFDerivWithin_of_isOpen _ hV (hm hx)]
      exact hC x hx i (hi.trans hj))
    (fun i hi hi' => by
      rw [iteratedFDerivWithin_of_isOpen _ hT hx]
      exact ((hf x hx).2 i (hi'.trans hj)).trans (le_self_pow₀ hM (by omega)))
  rw [iteratedFDerivWithin_of_isOpen _ hT hx] at hc
  have C0 : 0 ≤ C := (norm_nonneg _).trans (hC x hx 0 (by norm_num))
  have f1 : ((j.factorial : ℕ) : ℝ) ≤ 120 := by
    exact_mod_cast (Nat.factorial_le hj).trans (by decide)
  exact hc.trans (mul_le_mul (mul_le_mul_of_nonneg_right f1 C0)
    (pow_le_pow_right₀ hM hj) (by positivity) (by positivity))

theorem foot_jets : ∃ M : ℝ, 1 ≤ M ∧ ∀ (x₀ : Plane), |x₀.2| ≤ 4 →
    JetBound (ball x₀ 1) M (foot (Real.cosh x₀.1)⁻¹) := by
  obtain ⟨M,hM,h⟩ := family_jets (f := fun z : Param × Plane =>
    (growth z*Real.cos (angle z),growth z*Real.sin (angle z))) (fun z _ => by
      unfold growth angle; fun_prop)
  refine ⟨M,hM,fun x₀ ht => h x₀ ht _ fun y => ?_⟩
  rw [growth_eq]
  simp only [foot,angle,centre,Prod.fst_add,Prod.snd_add,mul_assoc]

/-- The cubic remainder of the middle graph on a unit patch at scale `ρ`. -/
theorem middle_patch :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {B : Plane → ℝ} {R K k t : ℝ}, MiddleJet B R K k t →
      ∀ (x₀ : Plane), |x₀.2| ≤ 4 → ∀ {ρ : ℝ}, 0 < ρ → ρ ≤ 1 → 3*ρ < R →
      JetBound (ball x₀ 1) (C*K*ρ^3) (fun x => B (ρ • foot (Real.cosh x₀.1)⁻¹ x)-
        middleQuad k t (ρ • foot (Real.cosh x₀.1)⁻¹ x)) := by
  obtain ⟨M,hM,hj⟩ := foot_jets
  refine ⟨120*27*M^5,by positivity,?_⟩
  intro B R K k t h x₀ ht ρ hρ hρ1 hR
  let q := (Real.cosh x₀.1)⁻¹
  let G := fun w => B w-middleQuad k t w
  have hG := h.remainder
  have hK : 0 ≤ K := (norm_nonneg _).trans (h.bound 3 le_rfl (by norm_num) 0 (mem_ball_self h.radius))
  let V := ball (0:Plane) (R/ρ)
  have hV (w : Plane) (hw : w ∈ V) : ρ • w ∈ ball (0:Plane) R := by
    rw [mem_ball_zero_iff,norm_smul,Real.norm_eq_abs,abs_of_pos hρ]
    have := (lt_div_iff₀ hρ).mp (mem_ball_zero_iff.mp hw)
    linarith
  let g := fun w : Plane => G (ρ • w)
  have hg (w) (hw : w ∈ V) : ContDiffAt ℝ ∞ g w :=
    (hG _ (hV w hw)).1.comp w (f := fun w : Plane => ρ • w) (by fun_prop)
  have jg (w) (hw : w ∈ V) (h3 : ‖w‖ ≤ 3) (j : ℕ) (h5 : j ≤ 5) :
      ‖iteratedFDeriv ℝ j g w‖ ≤ 27*K*ρ^3 := by
    let L : Plane →L[ℝ] Plane := ρ • ContinuousLinearMap.id ℝ Plane
    have hL : ‖L‖ ≤ ρ := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos hρ]
      exact mul_le_of_le_one_right hρ.le ContinuousLinearMap.norm_id_le
    have hh := linearPullback_iteratedFDeriv_norm_bound_at L j w (f := G) (hG _ (hV w hw)).1
    refine hh.trans ?_
    have h₁ := (hG _ (hV w hw)).2 j h5
    have h₂ : ‖ρ • w‖ ≤ 3*ρ := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos hρ]; nlinarith
    have h₃ : ‖iteratedFDeriv ℝ j G (L w)‖ ≤ K*(3*ρ)^(3-j) :=
      h₁.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h₂ _) hK)
    refine (mul_le_mul h₃ (pow_le_pow_left₀ (norm_nonneg _) hL j) (by positivity) (by positivity)).trans ?_
    have key : (3*ρ)^(3-j)*ρ^j ≤ 27*ρ^3 := by
      have p3 : 0 < ρ^3 := by positivity
      interval_cases j <;> norm_num <;> nlinarith [mul_le_mul_of_nonneg_left hρ1 p3.le,
        mul_le_mul_of_nonneg_left hρ1 (mul_nonneg p3.le hρ.le)]
    calc K*(3*ρ)^(3-j)*ρ^j = K*((3*ρ)^(3-j)*ρ^j) := by ring
      _ ≤ K*(27*ρ^3) := mul_le_mul_of_nonneg_left key hK
      _ = _ := by ring
  have map : MapsTo (foot q) (ball x₀ 1) V := by
    intro x hx
    rw [mem_ball_zero_iff]
    exact (foot_norm hx).trans_lt ((lt_div_iff₀ hρ).mpr hR)
  exact ((hj x₀ ht).comp isOpen_ball isOpen_ball hM hg map
    (fun x hx j h5 => jg _ (map hx) (foot_norm hx) j h5)).mono (le_of_eq (by ring))

end SteklovLean.Realization.Finite.BridgeCurvature
