module

public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import SteklovLean.Realization.Analytic.FilledDoublingGlobalJacobi
public import SteklovLean.Realization.Analytic.SheetCutoffGreen
public import SteklovLean.Realization.Analytic.SheetHoleCutoff

@[expose] public section

/-! Green's formula on the sheet with half holes in terms of the value and normal traces on the cuts. This also fixes the
class of fields used for the uniqueness part of lem:sheet. -/

noncomputable section
open scoped Topology
open Set Filter MeasureTheory
namespace Steklov.Realization.Analytic

/-- A field on the sheet outside the half holes of radius `Sₕ` (in the coordinates `(t, θ)`) around `(a, c j)`: `C²` inside,
`C¹` up to the boundary, periodic, with the Neumann condition, `k² J u = g`, and bounded for `t ≥ T₁`. -/
structure IsSheetField {ι : Type*} {d : ℝ} (hd0 : FilledRange d) (hd : d ≤ 1 / 2) (c : ι → ℝ) (Sh T1 : ℝ)
    (u g : ℝ × ℝ → ℝ) : Prop where
  regular : ∀ p : ℝ × ℝ, filledDoublingA d ≤ p.1 → (∀ j, Sh < holeDist (filledDoublingA d) (c j) p) →
    RegularAt (filledDoublingA d) u p
  source : ∀ p : ℝ × ℝ, filledDoublingA d ≤ p.1 → (∀ j, Sh < holeDist (filledDoublingA d) (c j) p) →
    ContinuousWithinAt g {q | filledDoublingA d ≤ q.1} p
  equation : ∀ p : ℝ × ℝ, filledDoublingA d < p.1 → (∀ j, Sh < holeDist (filledDoublingA d) (c j) p) →
    (filledDoublingScale d p.1) ^ 2 * filledDoublingNativeGlobalConjugatedJacobi hd0 hd u p = g p
  neumann : ∀ θ, (∀ j, Sh < holeDist (filledDoublingA d) (c j) (filledDoublingA d, θ)) →
    radialD (filledDoublingA d) u (filledDoublingA d, θ) = 0
  periodic : ∀ t θ, u (t, θ + 2 * Real.pi) = u (t, θ)
  bounded : ∃ M : ℝ, ∀ p : ℝ × ℝ, T1 ≤ p.1 → |u p| ≤ M

/-- The derivative of `u` in the distance from `(a, c)`, in flat coordinates. -/
def flatRadial (a c : ℝ) (u : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  (z.1 * radialD a u (a + z.1, c + z.2) + z.2 * angularD u (a + z.1, c + z.2)) / √(z.1 ^ 2 + z.2 ^ 2)

/-- `U` and `D` are the continuous extensions of `u` and of its radial derivative to the closed half annulus, so that their
restrictions to the half circle of radius `Sₕ` are the traces on the cut. -/
structure HasCutTraces (a c Sh S0 : ℝ) (u U D : ℝ × ℝ → ℝ) : Prop where
  value_cont : ContinuousOn U (halfAnnulus Sh S0)
  radial_cont : ContinuousOn D (halfAnnulus Sh S0)
  value_eq : ∀ z ∈ halfAnnulus Sh S0, Sh < √(z.1 ^ 2 + z.2 ^ 2) → U z = u (a + z.1, c + z.2)
  radial_eq : ∀ z ∈ halfAnnulus Sh S0, Sh < √(z.1 ^ 2 + z.2 ^ 2) → D z = flatRadial a c u z


end Steklov.Realization.Analytic
