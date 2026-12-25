module

public import SteklovLean.Realization.Finite.InteriorBoundaryModeDecay

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology
namespace SteklovLean.Realization.Finite

/-- Exponential decay in the distance to an interior pole, uniformly
on the physical left branch, including its first radial derivative. -/
theorem robinGreenLeftBranch_value_deriv_decay {c s t : ℝ} (hc : 0 < c) (hc1 : c < 1)
    {n : ℕ} (hn : 2 ≤ n) (ht : Real.artanh c ≤ t) (_hts : t ≤ s) :
    |robinGreenLeftBranch c n s t| ≤ 40 * Real.exp (-(n : ℝ)*(s-t)) ∧
    |deriv (robinGreenLeftBranch c n s) t| ≤ 40 * Real.exp (-(n : ℝ)*(s-t)) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hden : 0 < 2*(n:ℝ)*((n:ℝ)^2-1) := by
    have : 0 < (n:ℝ)^2-1 := by nlinarith
    positivity
  have hy : |greenDecayingMode c n s| ≤ Real.exp (-(n:ℝ)*(s-Real.artanh c)) * (2*n) :=
    (greenDecayingMode_bound c n s).trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  have hcoef : |-(greenDecayingMode c n s) / (2*(n:ℝ)*((n:ℝ)^2-1))| *
      (20*(n:ℝ)^2*Real.exp ((n:ℝ)*(t-Real.artanh c))) ≤ 40 * Real.exp (-(n:ℝ)*(s-t)) := by
    rw [abs_div, abs_neg, abs_of_pos hden]
    have he : Real.exp (-(n:ℝ)*(s-Real.artanh c)) * Real.exp ((n:ℝ)*(t-Real.artanh c)) =
        Real.exp (-(n:ℝ)*(s-t)) := by rw [← Real.exp_add]; congr 1; ring
    have hnum : 20 * (n:ℝ)^2 ≤ 40 * ((n:ℝ)^2-1) := by nlinarith
    calc
      _ ≤ (Real.exp (-(n:ℝ)*(s-Real.artanh c)) * (2*n) /
        (2*(n:ℝ)*((n:ℝ)^2-1))) * (20*(n:ℝ)^2*Real.exp ((n:ℝ)*(t-Real.artanh c))) := by
          gcongr
      _ ≤ _ := by
        rw [← he]
        have hpos : 0 < (n:ℝ)^2-1 := by nlinarith
        have hle := mul_le_mul_of_nonneg_left hnum
          (show 0 ≤ Real.exp (-(n:ℝ)*(s-Real.artanh c)) *
            Real.exp ((n:ℝ)*(t-Real.artanh c)) by positivity)
        have he' : (-(n:ℝ)*(s-t)) = -(n:ℝ)*(s-Real.artanh c) + (n:ℝ)*(t-Real.artanh c) := by ring
        have hn0 : (0:ℝ) < n := by linarith
        apply (le_of_sub_nonneg ?_)
        field_simp
        ring_nf at hle ⊢
        nlinarith [hle]
  have hsol := greenRobinSolution_value_deriv_bound hc hc1 hn ht
  have heq : robinGreenLeftBranch c n s = fun u =>
      (-(greenDecayingMode c n s) / (2*(n:ℝ)*((n:ℝ)^2-1))) * greenRobinSolution c n u := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    simp only [Nat.cast_add, Nat.cast_ofNat]
    funext u
    have he : 2 + k = k + 2 := by omega
    rw [he]
    simp only [robinGreenLeftBranch]
    rw [show (2:ℝ) + ↑k = ↑k + 2 by ring]
  rw [heq]
  have hder := (greenRobinSolution_derivative c n t).const_mul
    (-(greenDecayingMode c n s) / (2*(n:ℝ)*((n:ℝ)^2-1)))
  constructor
  · rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left hsol.1 (abs_nonneg _)).trans hcoef
  · rw [hder.deriv, abs_mul]
    rw [← (greenRobinSolution_derivative c n t).deriv]
    exact (mul_le_mul_of_nonneg_left hsol.2 (abs_nonneg _)).trans hcoef

end SteklovLean.Realization.Finite


