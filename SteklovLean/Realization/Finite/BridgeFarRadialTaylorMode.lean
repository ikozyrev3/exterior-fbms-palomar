module

public import Mathlib.NumberTheory.Harmonic.Bounds
public import SteklovLean.Realization.Finite.BridgeFarRadialDerivative

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology
namespace SteklovLean.Realization.Finite.BridgeScale

/-- A single radial mode has a quadratic Taylor remainder with an
inverse-frequency coefficient and a common far-height factor. -/
theorem far_radial_mode_taylor_remainder {n : ℕ} (hn : 2 ≤ n) (a t s : ℝ)
    (ht : a ≤ t) (hs : a ≤ s) :
    |greenDirectRemainder n t s - greenDirectRemainder n s s -
      greenDirectDerivative n s s * (t-s)| ≤ 12 * Real.exp (-2*a) * |t-s|^2 / (n : ℝ) := by
  let h := t-s
  let f : ℝ → ℝ := fun z => greenDirectRemainder n (s+z*h) s -
      greenDirectRemainder n s s - greenDirectDerivative n s s * (z*h)
  let f' : ℝ → ℝ := fun z => (greenDirectDerivative n (s+z*h) s - greenDirectDerivative n s s)*h
  have hd : ∀ z ∈ Icc (0:ℝ) 1, HasDerivWithinAt f (f' z) (Icc (0:ℝ) 1) z := by
    intro z _
    have hc : HasDerivAt (fun z : ℝ => s+z*h) h z := by
      convert (hasDerivAt_id z).mul_const h |>.const_add s using 1 <;> simp
    have hf := (greenDirectRemainder_hasDerivAt n s (s+z*h)).comp z hc
    have hh : HasDerivAt (fun z : ℝ => greenDirectDerivative n s s * (z*h)) (greenDirectDerivative n s s*h) z :=
      by simpa using ((hasDerivAt_id z).mul_const h).const_mul (greenDirectDerivative n s s)
    dsimp [f, f']
    convert ((hf.sub_const (greenDirectRemainder n s s)).sub hh).hasDerivWithinAt using 1
    · rfl
    · ring
  have hb : ∀ z ∈ Ico (0:ℝ) 1, ‖f' z‖ ≤ 12 * Real.exp (-2*a) * |h|^2 / (n : ℝ) := by
    intro z hz
    have hz0 : 0 ≤ z := hz.1
    have hz1 : z ≤ 1 := hz.2.le
    have hn0 : (0:ℝ) ≤ n := by exact_mod_cast (Nat.zero_le n)
    have hdist : |(s+z*h)-s| ≤ |h| := by
      rw [show (s+z*h)-s = z*h by ring, abs_mul, abs_of_nonneg hz0]
      exact mul_le_of_le_one_left (abs_nonneg h) hz1
    have hfarl : a ≤ s+z*h := by
      dsimp [h]
      nlinarith [mul_nonneg hz0 (sub_nonneg.mpr ht), mul_nonneg (sub_nonneg.mpr hz1) (sub_nonneg.mpr hs)]
    have he := green_direct_derivative_far_increment hn a (s+z*h) s hfarl hs
    have he' : |greenDirectDerivative n (s+z*h) s - greenDirectDerivative n s s| ≤
        12*Real.exp (-2*a)*|h|/(n:ℝ) := he.trans (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hdist (by positivity)) hn0)
    dsimp [f']
    rw [abs_mul]
    calc
      _ ≤ (12*Real.exp (-2*a)*|h|/(n:ℝ))*|h| := mul_le_mul_of_nonneg_right he' (abs_nonneg _)
      _ = _ := by ring
  have hh := norm_image_sub_le_of_norm_deriv_le_segment_01' hd hb
  simpa [f, h, Real.norm_eq_abs] using hh

end SteklovLean.Realization.Finite.BridgeScale


