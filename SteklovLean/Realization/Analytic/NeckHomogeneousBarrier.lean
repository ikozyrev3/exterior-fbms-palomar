module

public import SteklovLean.Realization.Analytic.NeckHigherMaximum

@[expose] public section

/-! # Exponential interior damping of genuine higher homogeneous modes
A proved supersolution barrier avoids any lower neck-length restriction.
-/
open scoped Topology
noncomputable section
namespace Steklov.Realization.Analytic.Neck

def modeExponentialBarrier (k S A B t : ℝ) : ℝ :=
  A * Real.exp ((-k / 2) * (t + S)) + B * Real.exp ((k / 2) * (t - S))

def modeExponentialBarrierDerivative (k S A B t : ℝ) : ℝ :=
  ((-k / 2) * A) * Real.exp ((-k / 2) * (t + S)) + ((k / 2) * B) * Real.exp ((k / 2) * (t - S))

theorem hasDerivAt_modeExponentialBarrier (k S A B t : ℝ) :
    HasDerivAt (modeExponentialBarrier k S A B) (modeExponentialBarrierDerivative k S A B t) t := by
  apply (((((hasDerivAt_id t).add_const S).const_mul (-k / 2)).exp.const_mul A).add
    ((((hasDerivAt_id t).sub_const S).const_mul (k / 2)).exp.const_mul B)).congr_deriv
  dsimp [modeExponentialBarrierDerivative]
  ring

theorem hasDerivAt_modeExponentialBarrierDerivative (k S A B t : ℝ) :
    HasDerivAt (modeExponentialBarrierDerivative k S A B) ((k ^ 2 / 4) * modeExponentialBarrier k S A B t) t := by
  apply (((((hasDerivAt_id t).add_const S).const_mul (-k / 2)).exp.const_mul ((-k / 2) * A)).add
    ((((hasDerivAt_id t).sub_const S).const_mul (k / 2)).exp.const_mul ((k / 2) * B))).congr_deriv
  dsimp [modeExponentialBarrier]
  ring

theorem contDiff_two_modeExponentialBarrier (k S A B : ℝ) :
    ContDiff ℝ 2 (modeExponentialBarrier k S A B) := by
  change ContDiff ℝ 2 (fun t : ℝ => A * Real.exp ((-k / 2) * (t + S)) + B * Real.exp ((k / 2) * (t - S)))
  exact (contDiff_const.mul (contDiff_const.mul (contDiff_id.add contDiff_const)).exp).add
    (contDiff_const.mul (contDiff_const.mul (contDiff_id.sub contDiff_const)).exp)

theorem modeJacobi_exponentialBarrier (k S A B t : ℝ) :
    modeJacobi k (modeExponentialBarrier k S A B) t =
      (2 * neckPotential t - 3 * k ^ 2 / 4) * modeExponentialBarrier k S A B t := by
  have hd : deriv (modeExponentialBarrier k S A B) = modeExponentialBarrierDerivative k S A B :=
    funext fun t => (hasDerivAt_modeExponentialBarrier k S A B t).deriv
  rw [modeJacobi, hd, (hasDerivAt_modeExponentialBarrierDerivative k S A B t).deriv]
  ring

theorem modeJacobi_exponentialBarrier_nonpos {k A B : ℝ} (hk : 2 ≤ k) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (S t : ℝ) : modeJacobi k (modeExponentialBarrier k S A B) t ≤ 0 := by
  rw [modeJacobi_exponentialBarrier]
  have hv : neckPotential t ≤ 1 := (le_abs_self _).trans (abs_neckPotential_le t)
  have hc : 2 * neckPotential t - 3 * k ^ 2 / 4 ≤ 0 := by nlinarith
  apply mul_nonpos_of_nonpos_of_nonneg hc
  unfold modeExponentialBarrier
  positivity

theorem mode_nonpositive_of_nonnegJacobi {k S : ℝ} (hk : 2 ≤ k) (hS : 0 < S)
    {u : ℝ → ℝ} (hu : ContDiff ℝ 2 u)
    (heq : ∀ t ∈ Set.Icc (-S) S, 0 ≤ modeJacobi k u t)
    (hl : u (-S) ≤ 0) (hr : u S ≤ 0) : ∀ t ∈ Set.Icc (-S) S, u t ≤ 0 := by
  obtain ⟨c, hc, hm⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.mpr (show -S ≤ S by linarith)) hu.continuous.continuousOn
  intro t ht
  by_contra hn
  have hp : 0 < u c := lt_of_lt_of_le (lt_of_not_ge hn) (hm ht)
  have hcl : -S < c := by
    by_contra hn
    have he : c = -S := by linarith [hc.1]
    rw [he] at hp
    linarith
  have hcr : c < S := by
    by_contra hn
    have he : c = S := by linarith [hc.2]
    rw [he] at hp
    linarith
  have hd := second_deriv_nonpos_of_localMax (hm.isLocalMax (Icc_mem_nhds hcl hcr)) hu.continuous.continuousAt
  have hpos := mul_pos (modeCoercivePotential_pos hk c) hp
  have h := heq c hc
  unfold modeJacobi at h
  nlinarith

theorem mode_homogeneous_le_exponentialBarrier {k S A B : ℝ} (hk : 2 ≤ k) (hS : 0 < S)
    (hA : 0 ≤ A) (hB : 0 ≤ B) {u : ℝ → ℝ} (hu : ContDiff ℝ 2 u)
    (heq : ∀ t ∈ Set.Icc (-S) S, modeJacobi k u t = 0)
    (hl : u (-S) ≤ A) (hr : u S ≤ B) :
    ∀ t ∈ Set.Icc (-S) S, u t ≤ modeExponentialBarrier k S A B t := by
  have hb := contDiff_two_modeExponentialBarrier k S A B
  have hleft : A ≤ modeExponentialBarrier k S A B (-S) := by
    simp only [modeExponentialBarrier, neg_add_cancel, mul_zero, Real.exp_zero, mul_one]
    linarith [mul_nonneg hB (Real.exp_pos ((k / 2) * (-S - S))).le]
  have hright : B ≤ modeExponentialBarrier k S A B S := by
    simp only [modeExponentialBarrier, sub_self, mul_zero, Real.exp_zero, mul_one]
    linarith [mul_nonneg hA (Real.exp_pos ((-k / 2) * (S + S))).le]
  have h := mode_nonpositive_of_nonnegJacobi hk hS (hu.sub hb)
    (by intro t ht; rw [modeJacobi_sub k hu hb, heq t ht, zero_sub]; linarith [modeJacobi_exponentialBarrier_nonpos hk hA hB S t])
    (by change u (-S) - modeExponentialBarrier k S A B (-S) ≤ 0; linarith)
    (by change u S - modeExponentialBarrier k S A B S ≤ 0; linarith)
  intro t ht
  have hx := h t ht
  change u t - modeExponentialBarrier k S A B t ≤ 0 at hx
  linarith

theorem abs_modeDirichlet_le_exponentialBarrier {k S : ℝ} (hk : 2 ≤ k) (hS : 0 < S)
    (a b : ℝ) (t : Set.Icc (-S) S) :
    |modeDirichlet k S a b t| ≤ modeExponentialBarrier k S |a| |b| t := by
  have hu := contDiff_two_modeDirichlet k S a b
  have heq : ∀ t ∈ Set.Icc (-S) S, modeJacobi k (modeDirichlet k S a b) t = 0 := fun t _ => modeJacobi_dirichlet k S a b t
  have hp := mode_homogeneous_le_exponentialBarrier hk hS (abs_nonneg a) (abs_nonneg b) hu heq
    (by rw [modeDirichlet_left hk hS]; exact le_abs_self a)
    (by rw [modeDirichlet_right hk hS]; exact le_abs_self b)
  have hn := mode_homogeneous_le_exponentialBarrier hk hS (abs_nonneg a) (abs_nonneg b) hu.neg
    (by intro t ht; rw [modeJacobi_neg k hu, heq t ht, neg_zero])
    (by change -modeDirichlet k S a b (-S) ≤ _; rw [modeDirichlet_left hk hS]; exact neg_le_abs a)
    (by change -modeDirichlet k S a b S ≤ _; rw [modeDirichlet_right hk hS]; exact neg_le_abs b)
  exact abs_le.mpr ⟨by have h := hn t t.property; change -modeDirichlet k S a b t ≤ _ at h; linarith, hp t t.property⟩

theorem abs_modeDirichlet_interior_decay {k S δ t : ℝ} (hk : 2 ≤ k) (hS : 0 < S) (hδ : 0 ≤ δ)
    (ht : t ∈ Set.Icc (-S + δ) (S - δ)) (a b : ℝ) :
    |modeDirichlet k S a b t| ≤ (|a| + |b|) * Real.exp (-k * δ / 2) := by
  have htS : t ∈ Set.Icc (-S) S := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  apply (abs_modeDirichlet_le_exponentialBarrier hk hS a b ⟨t, htS⟩).trans
  have hL : Real.exp ((-k / 2) * (t + S)) ≤ Real.exp (-k * δ / 2) := by
    apply Real.exp_le_exp.mpr
    nlinarith [ht.1]
  have hR : Real.exp ((k / 2) * (t - S)) ≤ Real.exp (-k * δ / 2) := by
    apply Real.exp_le_exp.mpr
    nlinarith [ht.2]
  unfold modeExponentialBarrier
  nlinarith [mul_le_mul_of_nonneg_left hL (abs_nonneg a), mul_le_mul_of_nonneg_left hR (abs_nonneg b)]

end Steklov.Realization.Analytic.Neck
