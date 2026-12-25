module

public import SteklovLean.Realization.Finite.StackingForceNormalization
public import SteklovLean.Realization.Finite.StackingRadialGrowth

@[expose] public section

noncomputable section
open scoped BigOperators
namespace SteklovLean.Realization.Finite
set_option backward.isDefEq.respectTransparency false

/-- Physical source half heights for arbitrary interface offsets. -/
def stackingPhysicalHalfHeights (rho offset : ℕ → ℝ) (s : ℝ) (r : ℕ) : ℝ :=
  Real.exp (-s) * rho r * (s + offset r)

/-- Radial growth satisfying the exact sheet gauge, without assuming height equations. -/
def stackingPhysicalRadialGrowth (ell : ℕ) (rho offset : ℕ → ℝ) (s : ℝ) : ℕ → ℝ :=
  stackingGrowthFromHeights ell (stackingPhysicalHalfHeights rho offset s)

theorem stackingPhysicalRadialGrowth_sum (ell : ℕ) (hell : 0 < ell)
    (rho offset : ℕ → ℝ) (s : ℝ) :
    ∑ k ∈ Finset.Icc 1 ell, stackingPhysicalRadialGrowth ell rho offset s k = 0 :=
  stackingGrowthFromHeights_sum ell hell _

theorem stackingPhysicalRadialGrowth_halfGap (ell : ℕ) (rho offset : ℕ → ℝ)
    (s : ℝ) (i : ℕ) (hi : 1 ≤ i) :
    stackingHalfGapHeight (stackingPhysicalRadialGrowth ell rho offset s) i =
      Real.exp (-s) * rho i * (s + offset i) :=
  stackingGrowthFromHeights_halfGap ell _ i hi

/-- The physical radial realization gives exactly the offset in the normalized chart. -/
theorem stackingPhysicalRadialGrowth_normalized (ell : ℕ) (rho offset : ℕ → ℝ)
    (s : ℝ) (i : ℕ) (hi : 1 ≤ i) (hrho : rho i ≠ 0) :
    stackingHalfGapHeight (stackingPhysicalRadialGrowth ell rho offset s) i /
      (Real.exp (-s) * rho i) - s = offset i := by
  rw [stackingPhysicalRadialGrowth_halfGap ell rho offset s i hi]
  have he : Real.exp (-s) * rho i ≠ 0 := mul_ne_zero (Real.exp_ne_zero _) hrho
  field_simp
  ring

/-- Original geometric heights agree exactly with the smooth normalized extension
at the explicitly reconstructed, zero-sum radial growth. -/
theorem stackingPhysicalHeightResidual_normalization (ell : ℕ) (n : ℕ → ℕ)
    (angle : (i : ℕ) → Fin (n i) → Real.Angle) (rho offset : ℕ → ℝ)
    (xi : (i : ℕ) → Fin (n i) → ℝ) (s : ℝ) (hs : s ≠ 0)
    (i : ℕ) (j : Fin (n i)) (hi : 0 < i ∧ i < ell) (hrho : rho i ≠ 0) :
    stackingHeightResidual ell n angle
      (fun r k => Real.exp (-s) * (rho r * Real.exp (xi r k / s)))
      (stackingPhysicalRadialGrowth ell rho offset s) i j /
      (Real.exp (-s) * rho i) =
    stackingHeightExtension ell n angle rho xi i j (1/s) (offset i) := by
  rw [stackingHeightResidual_eq_heightExtension ell n angle rho xi _ s hs i j hi hrho,
    stackingPhysicalRadialGrowth_normalized ell rho offset s i hi.1 hrho]


/-- Source-indexed height offsets read from the actual finite chart. -/
def stackingPhysicalHeightOffset (n : ℕ → ℕ) (m : ℕ)
    (v : (i : ℕ) → Fin (n i+1) → Real.Angle) (p : StackingNormalizedHeightInput n m)
    (r : ℕ) : ℝ :=
  if hr : r < m+3 then (stackingNormalizedHeightEmbedding n m v p).2 ⟨r,hr⟩ |>.1 else 0

/-- Exact native height normalization on the same physical waists as the force adapter. -/
theorem stackingNormalizedHeightRows_eq_native (n : ℕ → ℕ) (m : ℕ)
    (v : (i : ℕ) → Fin (n i+1) → Real.Angle) (q s : ℝ)
    (p : StackingNormalizedHeightInput n m) (hs : s ≠ 0) (hd : p.1 = 1/s)
    (hq : q ≠ 0) (i : Fin (m+1)) (j : Fin (n i.val+1)) :
    stackingHeightResidual (m+2) (stackingHeightSourceCount n)
      (stackingPhysicalAngle n m v p) (stackingPhysicalWaist n m v q (Real.exp (-s)) p)
      (stackingPhysicalRadialGrowth (m+2) (fun r => q^(r-1))
        (stackingPhysicalHeightOffset n m v p) s) (i.val+1) j /
      (Real.exp (-s)*q^i.val) =
    stackingNormalizedHeightRows n m v (fun r => q^(r-1)) p i j := by
  have hw : stackingPhysicalWaist n m v q (Real.exp (-s)) p =
      (fun r k => Real.exp (-s)*(q^(r-1)*Real.exp
        (stackingHeightChartXi (stackingHeightSourceCount n) (m+2) r k
          (stackingNormalizedHeightEmbedding n m v p)/s))) := by
    funext r k
    unfold stackingPhysicalWaist
    rw [hd]
    congr 3
    ring
  rw [hw]
  have H := stackingPhysicalHeightResidual_normalization (m+2) (stackingHeightSourceCount n)
    (stackingPhysicalAngle n m v p) (fun r => q^(r-1))
    (stackingPhysicalHeightOffset n m v p)
    (fun r k => stackingHeightChartXi (stackingHeightSourceCount n) (m+2) r k
      (stackingNormalizedHeightEmbedding n m v p)) s hs (i.val+1) j
    (by constructor <;> have := i.isLt <;> omega) (pow_ne_zero _ hq)
  have hp : (stackingNormalizedHeightEmbedding n m v p).1 = p.1 := rfl
  have ho : stackingPhysicalHeightOffset n m v p (i.val+1) =
      ((stackingNormalizedHeightEmbedding n m v p).2 ⟨i.val+1,by omega⟩).1 := by
    simp only [stackingPhysicalHeightOffset,show i.val+1 < m+3 by have := i.isLt; omega,
      dite_true]
  rw [ho, ← hd] at H
  simp only [Nat.add_sub_cancel_right] at H
  unfold stackingNormalizedHeightRows stackingFiniteHeightRow
  rw [hp]
  convert! H using 1

theorem stackingNormalizedHeightRows_zero_iff_native (n : ℕ → ℕ) (m : ℕ)
    (v : (i : ℕ) → Fin (n i+1) → Real.Angle) (q s : ℝ)
    (p : StackingNormalizedHeightInput n m) (hs : s ≠ 0) (hd : p.1 = 1/s)
    (hq : q ≠ 0) (i : Fin (m+1)) (j : Fin (n i.val+1)) :
    stackingNormalizedHeightRows n m v (fun r => q^(r-1)) p i j = 0 ↔
    stackingHeightResidual (m+2) (stackingHeightSourceCount n)
      (stackingPhysicalAngle n m v p) (stackingPhysicalWaist n m v q (Real.exp (-s)) p)
      (stackingPhysicalRadialGrowth (m+2) (fun r => q^(r-1))
        (stackingPhysicalHeightOffset n m v p) s) (i.val+1) j = 0 := by
  rw [← stackingNormalizedHeightRows_eq_native n m v q s p hs hd hq i j]
  simp only [div_eq_zero_iff, mul_ne_zero (Real.exp_ne_zero _) (pow_ne_zero _ hq),or_false]


end SteklovLean.Realization.Finite
