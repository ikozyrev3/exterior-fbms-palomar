module

public import SteklovLean.Realization.Finite.BridgeRadialDerivativeSum
public import SteklovLean.Realization.Finite.GreenDirectSeries

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology
namespace SteklovLean.Realization.Finite.BridgeScale


/-- Radial Taylor remainders form an absolutely convergent series. -/
theorem radial_taylor_summable (t s : ℝ) :
    Summable (fun k : ℕ => greenDirectRemainder (k+2) t s - greenDirectRemainder (k+2) s s -
      greenDirectDerivative (k+2) s s * (t-s)) := by
  have h1 : Summable (fun k : ℕ => greenDirectRemainder (k+2) t s) := by
    simpa [greenDirectMode] using (greenDirectMode_summable_norm s (t,0)).of_norm
  have h2 : Summable (fun k : ℕ => greenDirectRemainder (k+2) s s) := by
    simpa [greenDirectMode] using (greenDirectMode_summable_norm s (s,0)).of_norm
  exact (h1.sub h2).sub ((radial_derivative_summable s s).mul_right (t-s))


end SteklovLean.Realization.Finite.BridgeScale


