module

public import SteklovLean.Realization.Finite.NativeFiniteJetBounds
public import SteklovLean.Realization.Finite.NativeQuadraticPhysical

@[expose] public section

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite
open ScaledHolder
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000

/-- The actual inverse-(m+2) cosine mode centered by its within-gradient. -/
def boundaryPowerCenteredCosine (m : ℕ) : ℝ × ℝ → ℝ :=
  nativeCenteredAffine (fun q => boundaryDampedCosinePowerSeries (m+2) q.1 q.2)

/-- Its signed sine companion centered by its own within-gradient. -/
def boundaryPowerCenteredSine (m : ℕ) : ℝ × ℝ → ℝ :=
  nativeCenteredAffine (fun q => boundaryDampedSinePowerSeries (m+2) q.1 q.2)

/-- Both actual centered inverse-power modes meet the weighted native and
punctured closed-side regularity conditions. -/
theorem boundaryPowerCentered_native_quadratic_jets {m : ℕ} (hm : 2 ≤ m) :
    NativeQuadraticJets (boundaryPowerCenteredCosine m) ∧ NativeQuadraticJets (boundaryPowerCenteredSine m) ∧
    NativePuncturedSmooth (boundaryPowerCenteredCosine m) ∧ NativePuncturedSmooth (boundaryPowerCenteredSine m) := by
  have hjet : ∀ n : ℕ, ∃ B : ℝ, 0 < B ∧ ∀ᶠ q : ℝ × ℝ in 𝓝 0, 0 < q.1 →
      ContDiffAt ℝ n (boundaryPowerCenteredCosine m) q ∧ ContDiffAt ℝ n (boundaryPowerCenteredSine m) q ∧
      ∀ j ≤ n, ‖q‖^j * (‖iteratedFDeriv ℝ j (boundaryPowerCenteredCosine m) q‖ +
        ‖iteratedFDeriv ℝ j (boundaryPowerCenteredSine m) q‖) ≤ B*‖q‖^2*(1+|Real.log ‖q‖|) :=
    boundaryDampedPowerSeries_centered_open_weighted_jets hm
  have hclosed : ∀ n : ℕ, ∀ᶠ q : ℝ × ℝ in 𝓝 0, q ≠ 0 → 0 ≤ q.1 →
      ContDiffWithinAt ℝ n (boundaryPowerCenteredCosine m) {x | 0 ≤ x.1} q ∧
      ContDiffWithinAt ℝ n (boundaryPowerCenteredSine m) {x | 0 ≤ x.1} q :=
    boundaryDampedPowerSeries_centered_punctured_contDiffWithin m
  refine ⟨?_,?_,?_,?_⟩
  · intro n
    obtain ⟨B,hB,hbound⟩ := hjet n
    refine ⟨B,hB,?_⟩
    filter_upwards [hbound] with q hq hpos
    obtain ⟨hc,ha,hj⟩ := hq hpos
    refine ⟨hc,?_⟩
    intro j hjn
    have hh := hj j hjn
    have hnon := norm_nonneg (iteratedFDeriv ℝ j (boundaryPowerCenteredSine m) q)
    nlinarith [mul_nonneg (pow_nonneg (norm_nonneg q) j) hnon]
  · intro n
    obtain ⟨B,hB,hbound⟩ := hjet n
    refine ⟨B,hB,?_⟩
    filter_upwards [hbound] with q hq hpos
    obtain ⟨hc,ha,hj⟩ := hq hpos
    refine ⟨ha,?_⟩
    intro j hjn
    have hh := hj j hjn
    have hnon := norm_nonneg (iteratedFDeriv ℝ j (boundaryPowerCenteredCosine m) q)
    nlinarith [mul_nonneg (pow_nonneg (norm_nonneg q) j) hnon]
  · intro n
    filter_upwards [hclosed n] with q hq hne hside
    exact (hq hne hside).1
  · intro n
    filter_upwards [hclosed n] with q hq hne hside
    exact (hq hne hside).2


end SteklovLean.Realization.Finite
