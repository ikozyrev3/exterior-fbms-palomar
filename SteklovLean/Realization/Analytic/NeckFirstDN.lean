module

public import SteklovLean.Realization.Analytic.NeckFirstEndValues

@[expose] public section

/-! # Exact first-mode outgoing derivative matrix
The even and odd normalized solutions diagonalize the scalar two-end trace
map. The left outgoing derivative has the required minus sign. Angular
reconstruction and operator estimates on circle Hölder spaces remain separate.
-/

noncomputable section
namespace Steklov.Realization.Analytic.Neck
open Interface

@[simp] theorem firstDerivative_neg (t : ℝ) : firstDerivative (-t) = -firstDerivative t := by
  simp [firstDerivative, zeroField, firstField]

@[simp] theorem firstGrowingDerivative_neg (t : ℝ) :
    firstGrowingDerivative (-t) = firstGrowingDerivative t := by
  simp [firstGrowingDerivative]

theorem firstCauchyDerivative_odd {q : ℝ → ℝ} (hq : Function.Even q) :
    Function.Odd (firstCauchyDerivative q) := by
  intro t
  simp only [firstCauchyDerivative, firstGrowingDerivative_neg, firstDerivative_neg,
    firstCauchyA_neg hq, firstCauchyB_neg hq]
  ring

def firstEvenDN (χ : ForceProfileCutoff) (S : ℝ) : ℝ :=
  firstCauchyDerivative (fullCoreSource χ) S / firstCoreCauchy χ S

def firstOddDN (S : ℝ) : ℝ := firstGrowingDerivative S / firstGrowing S

def firstDNDiagonal (χ : ForceProfileCutoff) (S : ℝ) : ℝ :=
  (firstEvenDN χ S + firstOddDN S) / 2

def firstDNOffDiagonal (χ : ForceProfileCutoff) (S : ℝ) : ℝ :=
  (firstEvenDN χ S - firstOddDN S) / 2

theorem firstDN_right (χ : ForceProfileCutoff) (S a b : ℝ) :
    deriv (firstEndSolution χ S a b) S =
      firstDNOffDiagonal χ S * a + firstDNDiagonal χ S * b := by
  rw [(hasDerivAt_firstEndSolution χ S a b S).deriv]
  unfold firstEndSolutionDerivative firstEndCoefficient firstEndOddCoefficient
    firstDNOffDiagonal firstDNDiagonal firstEvenDN firstOddDN
  ring

theorem firstDN_left (χ : ForceProfileCutoff) (S a b : ℝ) :
    -deriv (firstEndSolution χ S a b) (-S) =
      firstDNDiagonal χ S * a + firstDNOffDiagonal χ S * b := by
  rw [(hasDerivAt_firstEndSolution χ S a b (-S)).deriv]
  unfold firstEndSolutionDerivative
  rw [firstCauchyDerivative_odd (fullCoreSource_even χ) S, firstGrowingDerivative_neg]
  unfold firstEndCoefficient firstEndOddCoefficient
    firstDNOffDiagonal firstDNDiagonal firstEvenDN firstOddDN
  ring

/-- This algebraic estimate is instantiated with proved exponential ratio
bounds in the next step; no bound on the trace operator is an input here. -/
theorem firstDN_pair_error (χ : ForceProfileCutoff) (S a b : ℝ) :
    |-deriv (firstEndSolution χ S a b) (-S) - a| +
      |deriv (firstEndSolution χ S a b) S - b| ≤
      (|firstEvenDN χ S - 1| + |firstOddDN S - 1|) * (|a| + |b|) := by
  have hl : -deriv (firstEndSolution χ S a b) (-S) - a =
      (firstEvenDN χ S - 1) * ((a + b) / 2) -
        (firstOddDN S - 1) * ((b - a) / 2) := by
    rw [firstDN_left]
    unfold firstDNDiagonal firstDNOffDiagonal
    ring
  have hr : deriv (firstEndSolution χ S a b) S - b =
      (firstEvenDN χ S - 1) * ((a + b) / 2) +
        (firstOddDN S - 1) * ((b - a) / 2) := by
    rw [firstDN_right]
    unfold firstDNDiagonal firstDNOffDiagonal
    ring
  rw [hl, hr]
  have hab : |a + b| ≤ |a| + |b| := abs_add_le a b
  have hba : |b - a| ≤ |a| + |b| := by
    simpa only [sub_eq_add_neg, abs_neg, add_comm] using abs_add_le b (-a)
  have he := mul_le_mul_of_nonneg_left hab (abs_nonneg (firstEvenDN χ S - 1))
  have ho := mul_le_mul_of_nonneg_left hba (abs_nonneg (firstOddDN S - 1))
  have hleft := abs_add_le ((firstEvenDN χ S - 1) * ((a + b) / 2))
    (-((firstOddDN S - 1) * ((b - a) / 2)))
  simp only [← sub_eq_add_neg, abs_neg] at hleft
  have hright := abs_add_le ((firstEvenDN χ S - 1) * ((a + b) / 2))
    ((firstOddDN S - 1) * ((b - a) / 2))
  simp only [abs_mul, abs_div, abs_of_pos (show (0 : ℝ) < 2 by norm_num)] at hleft hright
  nlinarith only [hleft, hright, he, ho]

end Steklov.Realization.Analytic.Neck
