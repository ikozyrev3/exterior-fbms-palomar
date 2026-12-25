module

public import Mathlib.NumberTheory.Harmonic.Bounds
public import SteklovLean.Realization.Finite.GreenDirectFarCubic
public import SteklovLean.Realization.Finite.GreenDirectSeries

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology
namespace SteklovLean.Realization.Finite.BridgeScale

/-- Both low- and high-frequency angular bounds retain the exponential
decay of the source and target heights. -/
theorem far_angular_mode_bounds {n : ℕ} (hn : 2 ≤ n) (a s t φ : ℝ)
    (ht : a ≤ t) (hs : a ≤ s) :
    |greenDirectMode n s (t,φ) - greenDirectMode n s (t,0)| ≤
        (4*Real.exp (-2*a)*φ^2)/(n : ℝ) ∧
    |greenDirectMode n s (t,φ) - greenDirectMode n s (t,0)| ≤
        (16*Real.exp (-2*a))/(n : ℝ)^3 := by
  have hn' : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hcoeff := greenDirectRemainder_far_cubic_bound hn ht hs
  have hcos : |Real.cos ((n:ℝ)*φ)-1| ≤ ((n:ℝ)*φ)^2/2 := by
    rw [abs_of_nonpos (sub_nonpos.mpr (Real.cos_le_one _))]
    linarith [Real.one_sub_sq_div_two_le_cos (x := (n:ℝ)*φ)]
  have hcos2 : |Real.cos ((n:ℝ)*φ)-1| ≤ 2 := by
    rw [abs_of_nonpos (sub_nonpos.mpr (Real.cos_le_one _))]
    linarith [Real.neg_one_le_cos ((n:ℝ)*φ)]
  have he : greenDirectMode n s (t,φ)-greenDirectMode n s (t,0) =
      greenDirectRemainder n t s*(Real.cos ((n:ℝ)*φ)-1) := by
    simp [greenDirectMode]
    ring
  rw [he,abs_mul]
  constructor
  · calc
      _ ≤ ((8/(n:ℝ)^3)*Real.exp (-2*a))*(((n:ℝ)*φ)^2/2) :=
        mul_le_mul hcoeff hcos (abs_nonneg _) (by positivity)
      _ = _ := by field_simp <;> ring
  · calc
      _ ≤ ((8/(n:ℝ)^3)*Real.exp (-2*a))*2 := mul_le_mul hcoeff hcos2 (abs_nonneg _) (by positivity)
      _ = _ := by ring

/-- Low angular frequencies contribute a quadratic displacement times a
harmonic sum and the common far-height decay. -/
theorem far_angular_low_frequencies (N : ℕ) (a s t φ : ℝ)
    (ht : a ≤ t) (hs : a ≤ s) :
    |∑ k ∈ Finset.range N, (greenDirectMode (k+2) s (t,φ) - greenDirectMode (k+2) s (t,0))| ≤
      (4*Real.exp (-2*a)*φ^2) * ∑ k ∈ Finset.range N, (1/((k+2 : ℕ):ℝ)) := by
  calc
    _ ≤ ∑ k ∈ Finset.range N, |greenDirectMode (k+2) s (t,φ) - greenDirectMode (k+2) s (t,0)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Finset.range N, (4*Real.exp (-2*a)*φ^2)/(((k+2 : ℕ):ℝ)) := by
      apply Finset.sum_le_sum
      intro k _
      exact (far_angular_mode_bounds (by omega) a s t φ ht hs).1
    _ = _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      ring

end SteklovLean.Realization.Finite.BridgeScale


