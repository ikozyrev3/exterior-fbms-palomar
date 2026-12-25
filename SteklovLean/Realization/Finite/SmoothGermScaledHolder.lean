module

public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.RingTheory.RootsOfUnity.Lemmas
public import SteklovLean.Realization.Finite.ScaledHolderFromJets
public import SteklovLean.Realization.Finite.TaylorHessianNorm

@[expose] public section

/-! Scaled estimates for smooth germs vanishing at the origin. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
open Set Filter
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite

/-- A finite collection of actual derivatives of a smooth germ is bounded
on one common ball. -/
theorem smoothGerm_finite_jets_bound
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E → F)
    (hf : ContDiffAt ℝ ∞ f 0) (k : ℕ) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∀ x ∈ Metric.ball 0 ε,
      ContDiffAt ℝ (k+1) f x ∧ ∀ j ≤ k+1, ‖iteratedFDeriv ℝ j f x‖ ≤ C := by
  have hj (j : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ᶠ x in 𝓝 (0 : E),
      ‖iteratedFDeriv ℝ j f x‖ ≤ C := by
    have h := (hf.continuousAt_iteratedFDeriv (by simp : (j : ℕ∞ω) ≤ ∞)).norm
    refine ⟨‖iteratedFDeriv ℝ j f 0‖ + 1, by positivity, ?_⟩
    exact (h.eventually_lt_const (by linarith)).mono fun _ hx => hx.le
  have hall (n : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ᶠ x in 𝓝 (0 : E),
      ∀ j ≤ n, ‖iteratedFDeriv ℝ j f x‖ ≤ C := by
    induction n with
    | zero =>
      obtain ⟨C,hC,h⟩ := hj 0
      refine ⟨C,hC,?_⟩
      filter_upwards [h] with x hx j hj
      have : j = 0 := Nat.eq_zero_of_le_zero hj
      subst j
      exact hx
    | succ n ih =>
      obtain ⟨C,hC,h⟩ := ih
      obtain ⟨D,hD,hd⟩ := hj (n+1)
      refine ⟨max C D, lt_of_lt_of_le hC (le_max_left _ _), ?_⟩
      filter_upwards [h,hd] with x hx hx' j hj
      rcases Nat.lt_or_eq_of_le hj with hj | hj
      · exact (hx j (by omega)).trans (le_max_left _ _)
      · subst j
        exact hx'.trans (le_max_right _ _)
  obtain ⟨C,hC,h⟩ := hall (k+1)
  have hs := ((hf.of_le (by exact_mod_cast (show k+1 ≤ (⊤ : ℕ∞) from le_top))) :
    ContDiffAt ℝ (k+1) f 0).eventually (by simp)
  obtain ⟨ε,hε,hsub⟩ := Metric.mem_nhds_iff.mp (hs.and h)
  exact ⟨ε,C,hε,hC,fun x hx => hsub hx⟩

/-- Shrinking physical balls retain one power of the radius in the
original scaled Hölder norm of a smooth germ with zero value. -/
theorem smoothGerm_scaledHolder_vanishing
    {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E → F) (hf : ContDiffAt ℝ ∞ f 0) (h0 : f 0 = 0)
    (k : ℕ) {α : ℝ} (ha : 0 < α) (ha1 : α < 1) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∀ r : ℝ, 0 < r → r < ε →
      ScaledHolder.MemScaledHolder (Metric.ball 0 r) k α r f ∧
      ScaledHolder.scaledHolderNorm (Metric.ball 0 r) k α r f ≤ C*r := by
  obtain ⟨e,B,he,hB,hbd⟩ := smoothGerm_finite_jets_bound f hf k
  let ε := min e 1
  have hε : 0 < ε := lt_min he (by norm_num)
  refine ⟨ε, ((k:ℝ)+1 + (2:ℝ)^(1-α))*B, hε, by positivity, ?_⟩
  intro r hr hre
  have hr1 : r ≤ 1 := (hre.trans_le (min_le_right _ _)).le
  have hsub : Metric.ball (0 : E) r ⊆ Metric.ball 0 e :=
    Metric.ball_subset_ball (hre.le.trans (min_le_left _ _))
  have hdiff (x : E) (hx : x ∈ Metric.ball (0 : E) r) : DifferentiableAt ℝ f x :=
    ((hbd x (hsub hx)).1.differentiableAt (by norm_num))
  have hval (x : E) (hx : x ∈ Metric.ball (0 : E) r) : ‖f x‖ ≤ B*r := by
    have hder (y : E) (hy : y ∈ Metric.ball (0 : E) r) : ‖fderiv ℝ f y‖ ≤ B := by
      simpa only [norm_iteratedFDeriv_one] using
        (hbd y (hsub hy)).2 1 (by omega)
    have hh := (convex_ball (0 : E) r).norm_image_sub_le_of_norm_fderiv_le
      hdiff hder (Metric.mem_ball_self hr) hx
    rw [h0,sub_zero,sub_zero] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left
      (show ‖x‖ ≤ r by simpa [Metric.mem_ball,dist_zero_right] using (show x ∈ Metric.closedBall 0 r from
        Metric.ball_subset_closedBall hx)) hB.le)
  have hu : ContDiffOn ℝ (k+1) f (Metric.ball 0 r) := fun x hx =>
    (hbd x (hsub hx)).1.contDiffWithinAt
  have hjet (j : ℕ) (hj : j ≤ k+1) (x : E) (hx : x ∈ Metric.ball 0 r) :
      r^j * ‖iteratedFDerivWithin ℝ j f (Metric.ball 0 r) x‖ ≤ B*r := by
    rw [iteratedFDerivWithin_of_isOpen j Metric.isOpen_ball hx]
    cases j with
    | zero =>
      simpa only [pow_zero, one_mul, norm_iteratedFDeriv_zero] using hval x hx
    | succ j =>
      have hp : r^(j+1) ≤ r := by
        rw [pow_succ]
        exact mul_le_of_le_one_left hr.le (pow_le_one₀ hr.le hr1)
      exact (mul_le_mul hp ((hbd x (hsub hx)).2 _ hj)
        (norm_nonneg _) hr.le).trans_eq (mul_comm _ _)
  obtain ⟨hm,hn⟩ := ScaledHolder.scaled_holder_from_jets_uniform
    (convex_ball (0 : E) r) Metric.isOpen_ball ha ha1 hr
    (mul_nonneg hB.le hr.le)
    (show ∀ x ∈ Metric.ball (0 : E) r, ∀ y ∈ Metric.ball (0 : E) r, dist x y ≤ 2*r by
      intro x hx y hy
      have := dist_triangle x (0 : E) y
      have hx' : dist x 0 < r := hx
      have hy' : dist y 0 < r := hy
      rw [dist_comm (0 : E) y] at this
      linarith) hu hjet
  exact ⟨hm, hn.trans_eq (by ring)⟩


/-- Removing the actual first jet of a smooth germ gives a quadratic
scaled-Hölder bound on every sufficiently small ball. -/
theorem smoothGerm_scaledHolder_centered_quadratic
    {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E → F) (hf : ContDiffAt ℝ ∞ f 0) (k : ℕ)
    {α : ℝ} (ha : 0 < α) (ha1 : α < 1) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∀ r : ℝ, 0 < r → r < ε →
      ScaledHolder.MemScaledHolder (Metric.ball (0 : E) r) k α r (centeredAffineRemainder f) ∧
      ScaledHolder.scaledHolderNorm (Metric.ball (0 : E) r) k α r
        (centeredAffineRemainder f) ≤ C*r^2 := by
  have hdiff : ContDiffAt ℝ ∞ (fderiv ℝ (fderiv ℝ f)) 0 :=
    (hf.fderiv_right (m := ∞) (by simp)).fderiv_right (m := ∞) (by simp)
  obtain ⟨e,B,he,hB,hbd⟩ := smoothGerm_finite_jets_bound _ hdiff (k+1)
  have hf1 : ∀ᶠ x in 𝓝 (0 : E), DifferentiableAt ℝ f x :=
    ((hf.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).eventually (by simp)).mono
      (fun x hx => hx.differentiableAt (by norm_num))
  have hf2 : ∀ᶠ x in 𝓝 (0 : E), DifferentiableAt ℝ (fderiv ℝ f) x :=
    (((hf.fderiv_right (m := 1) (by simp)).eventually (by simp))).mono
      (fun x hx => hx.differentiableAt (by norm_num))
  obtain ⟨d,hd,hdsub⟩ := Metric.mem_nhds_iff.mp (hf1.and hf2)
  let ε := min (min e d) 1
  have hε : 0 < ε := lt_min (lt_min he hd) (by norm_num)
  refine ⟨ε, 27 * ((k:ℝ)+2 + (2:ℝ)^(1-α))*B, hε, by positivity, ?_⟩
  intro r hr hre
  let T := Metric.ball (0 : E) r
  have hTe : T ⊆ Metric.ball (0 : E) e :=
    Metric.ball_subset_ball (hre.le.trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hTd : T ⊆ Metric.ball (0 : E) d :=
    Metric.ball_subset_ball (hre.le.trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hT0 : (0 : E) ∈ T := Metric.mem_ball_self hr
  have hdiam : ∀ x ∈ T, ∀ y ∈ T, dist x y ≤ 2*r := by
    intro x hx y hy
    have hh := dist_triangle x (0 : E) y
    rw [dist_comm (0 : E) y] at hh
    have hx' : dist x 0 < r := hx
    have hy' : dist y 0 < r := hy
    linarith
  have hh : ScaledHolder.MemScaledHolder T (k+1) α r
      (fderiv ℝ (fderiv ℝ f)) ∧
      ScaledHolder.scaledHolderNorm T (k+1) α r (fderiv ℝ (fderiv ℝ f)) ≤
        ((k:ℝ)+2 + (2:ℝ)^(1-α))*B := by
    have hu : ContDiffOn ℝ ((k+1)+1) (fderiv ℝ (fderiv ℝ f)) (Metric.ball (0 : E) r) :=
      fun x hx => (hbd x (hTe hx)).1.contDiffWithinAt
    have hjj : ∀ j ≤ (k+1)+1, ∀ x ∈ Metric.ball (0 : E) r,
        r^j * ‖iteratedFDerivWithin ℝ j (fderiv ℝ (fderiv ℝ f)) (Metric.ball 0 r) x‖ ≤ B := by
      intro j hj x hx
      rw [iteratedFDerivWithin_of_isOpen j Metric.isOpen_ball hx]
      have hr1 : r ≤ 1 := (hre.trans_le (min_le_right _ _)).le
      have hp : r^j ≤ 1 := pow_le_one₀ hr.le hr1
      exact (mul_le_mul hp ((hbd x (hTe hx)).2 j hj)
        (norm_nonneg _) (by norm_num)).trans_eq (one_mul _)
    obtain ⟨hm,hn⟩ := ScaledHolder.scaled_holder_from_jets_uniform
      (k := k+1) (convex_ball (0 : E) r) Metric.isOpen_ball ha ha1 hr hB.le hdiam hu hjj
    exact ⟨hm,hn.trans_eq (by push_cast; ring)⟩
  obtain ⟨hm,hn⟩ := centeredAffineRemainder_scaled_bound
    Metric.isOpen_ball (convex_ball _ _) hT0 ha ha1 hr (by positivity)
    hdiam f (fun x hx => (hdsub (hTd hx)).1.differentiableWithinAt)
    (fun x hx => (hdsub (hTd hx)).2.differentiableWithinAt) hh.1 hh.2
  refine ⟨hm.of_order_le (by omega : k ≤ k+3) (convex_ball _ _)
    Metric.isOpen_ball.uniqueDiffOn (by positivity : 0 < 2*r) hdiam, ?_⟩
  have hl := hm.norm_lower_order_le_three (by omega : k < k+3)
    (convex_ball _ _) Metric.isOpen_ball.uniqueDiffOn hdiam
  exact hl.trans (by
    calc
      _ ≤ 3 * (9 * (((k:ℝ)+2 + (2:ℝ)^(1-α))*B) * r^2) := by gcongr
      _ = _ := by ring)


end SteklovLean.Realization.Finite


