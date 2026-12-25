module

public import Mathlib.Analysis.Distribution.Distribution
public import SteklovLean.Realization.Finite.RobinGreenGlobalWeak

@[expose] public section

/-! The actual weak Green identity against Mathlib's native test functions
and native Dirac distribution, including explicit pairing integrability. -/
noncomputable section
set_option backward.isDefEq.respectTransparency true
open Set Filter Topology MeasureTheory TopologicalSpace
open scoped ContDiff Distributions
namespace SteklovLean.Realization.Finite

/-- The integral pairing is a genuine Lebesgue integral for EVERY native
test function, including tests on the physical open half-line. -/
theorem robinGreenCoefficient_testFunction_integrable {Ω : Opens ℝ}
    (c : ℝ) (n : ℕ) (s : ℝ) (φ : 𝓓(Ω, ℝ)) :
    Integrable (fun t => robinGreenCoefficient c n t s * fourierJacobi (n : ℝ) φ t) :=
  robinGreenCoefficient_test_integrable c n s φ.contDiff φ.hasCompactSupport

/-- L_n G_n=δ_s in explicit weak form, for EVERY native smooth test in
EVERY open domain Ω. No artificial endpoint-zero conditions remain. -/
theorem robinGreenCoefficient_testFunction_delta {Ω : Opens ℝ}
    {c : ℝ} (hc : 0 < c) (hc1 : c < 1) (hd : criticality c ≠ 0)
    (n : ℕ) (s : ℝ) (φ : 𝓓(Ω, ℝ)) :
    (∫ t : ℝ, robinGreenCoefficient c n t s * fourierJacobi (n : ℝ) φ t) =
      (Distribution.delta s : 𝓓'(Ω, ℝ)) φ := by
  rw [Distribution.delta_apply]
  exact robinGreenCoefficient_weak_global hc hc1 hd n s φ.contDiff φ.hasCompactSupport


/-- The SAME identity with the integration domain explicitly restricted to
Ω, hence in particular to the physical open half-line (t0,∞). -/
theorem robinGreenCoefficient_testFunction_set_delta {Ω : Opens ℝ}
    {c : ℝ} (hc : 0 < c) (hc1 : c < 1) (hd : criticality c ≠ 0)
    (n : ℕ) (s : ℝ) (φ : 𝓓(Ω, ℝ)) :
    (∫ t in (Ω : Set ℝ), robinGreenCoefficient c n t s * fourierJacobi (n : ℝ) φ t) =
      (Distribution.delta s : 𝓓'(Ω, ℝ)) φ := by
  have hsupp : Function.support (fun t => robinGreenCoefficient c n t s *
      fourierJacobi (n : ℝ) φ t) ⊆ (Ω : Set ℝ) := by
    intro t ht
    apply φ.tsupport_subset
    apply fourierJacobi_support_subset (n : ℝ) φ
    intro he
    apply ht
    change robinGreenCoefficient c n t s * fourierJacobi (n : ℝ) φ t = 0
    rw [he, mul_zero]
  rw [← integral_indicator Ω.isOpen.measurableSet, Set.indicator_eq_self.2 hsupp]
  exact robinGreenCoefficient_testFunction_delta hc hc1 hd n s φ

end SteklovLean.Realization.Finite


