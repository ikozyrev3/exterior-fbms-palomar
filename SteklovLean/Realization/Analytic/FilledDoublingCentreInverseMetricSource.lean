module

public import SteklovLean.Realization.Analytic.FilledDoublingCentreInverseMetric
public import SteklovLean.Realization.Analytic.HoleDyadicProfileCoordinates
public import SteklovLean.Realization.Analytic.HolePhysicalPoissonSource

@[expose] public section

/-! Reciprocal physical metric ratio as a uniformly bounded joint Holder source. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set
local instance localInstance_4ad2622f_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩

theorem holeDyadicProfileMap_offset_le_four {κ : ℝ} (hκ : 0≤κ) (hκ2 : κ≤2)
    (t : ℝ) (p : HoleDyadicCylinder) : |holeDyadicProfileMap t κ p-t|≤4 := by
  change |t+κ*(p.1.val*circleCosine (2*Real.pi) 1 p.2)-t|≤4
  rw [add_sub_cancel_left,abs_mul,abs_of_nonneg hκ,abs_mul,
    abs_of_nonneg (show 0≤p.1.val by linarith [p.1.property.1])]
  have hc := mul_le_mul_of_nonneg_left (abs_circleCosine_le_one (2*Real.pi) 1 p.2)
    (show 0≤p.1.val by linarith [p.1.property.1])
  have hb : p.1.val*|circleCosine (2*Real.pi) 1 p.2|≤2 := by nlinarith [p.1.property.2]
  nlinarith [mul_le_mul_of_nonneg_left hb hκ]

def filledDoublingCentreInverseMetricContinuous {d : ℝ} (hd0 : FilledRange d) (hd : d≤1/2) (t0 : ℝ) : C(ℝ,ℝ) :=
  ⟨filledDoublingCentreInverseMetricProfile d t0,
    continuous_iff_continuousAt.mpr (fun t => (filledDoublingCentreInverseMetricProfile_hasDerivAt hd0 hd t0 t).continuousAt)⟩

theorem filledDoublingCentreInverseMetric_joint_lipschitz {d κ : ℝ} (hd0 : FilledRange d) (hd : d≤1/2)
    (hκ : 0≤κ) (hκ2 : κ≤2) (t0 : ℝ) (p q : HoleDyadicCylinder) :
    |filledDoublingCentreInverseMetricProfile d t0 (holeDyadicProfileMap t0 κ p)-
      filledDoublingCentreInverseMetricProfile d t0 (holeDyadicProfileMap t0 κ q)|≤12*Real.exp 8*dist p q := by
  have hp := holeDyadicProfileMap_offset_le_four hκ hκ2 t0 p
  have hq := holeDyadicProfileMap_offset_le_four hκ hκ2 t0 q
  have h := filledDoublingCentreInverseMetricProfile_lipschitz hd0 hd
    (show holeDyadicProfileMap t0 κ p∈Icc (t0-4) (t0+4) by
      rw [abs_le] at hp; constructor <;> linarith [hp.1,hp.2])
    (show holeDyadicProfileMap t0 κ q∈Icc (t0-4) (t0+4) by
      rw [abs_le] at hq; constructor <;> linarith [hq.1,hq.2])
  have hc : |holeDyadicProfileMap t0 κ p-holeDyadicProfileMap t0 κ q|≤6*dist p q :=
    (holeDyadicProfileMap_lipschitz hκ t0 p q).trans (by nlinarith [dist_nonneg (x := p) (y := q)])
  exact h.trans (by nlinarith [mul_le_mul_of_nonneg_left hc (by positivity : 0≤2*Real.exp 8)])

def filledDoublingCentreInverseMetricSource {d κ : ℝ} (hd0 : FilledRange d) (hd : d≤1/2)
    (hκ : 0≤κ) (hκ2 : κ≤2) (t0 : ℝ) {α : ℝ≥0} (hα1 : (α : ℝ)≤1) : Source HoleDyadicCylinder α :=
  boundedLipschitzHolderSource hα1
    ((filledDoublingCentreInverseMetricContinuous hd0 hd t0).comp (holeDyadicProfileMap t0 κ))
    (Real.exp 8) (12*Real.exp 8)
    (fun p => by
      change |filledDoublingCentreInverseMetricProfile d t0 (holeDyadicProfileMap t0 κ p)|≤Real.exp 8
      rw [abs_of_pos (filledDoublingCentreInverseMetricProfile_pos hd0 hd t0 _)]
      exact filledDoublingCentreInverseMetricProfile_le hd0 hd (holeDyadicProfileMap_offset_le_four hκ hκ2 t0 p))
    (by positivity) (filledDoublingCentreInverseMetric_joint_lipschitz hd0 hd hκ hκ2 t0)

theorem filledDoublingCentreInverseMetricSource_values {d κ : ℝ} (hd0 : FilledRange d) (hd : d≤1/2)
    (hκ : 0≤κ) (hκ2 : κ≤2) (t0 : ℝ) {α : ℝ≥0} (hα1 : (α : ℝ)≤1) (p : HoleDyadicCylinder) :
    values (filledDoublingCentreInverseMetricSource hd0 hd hκ hκ2 t0 hα1) p=
      filledDoublingCentreInverseMetricProfile d t0 (holeDyadicProfileMap t0 κ p) := rfl

theorem norm_filledDoublingCentreInverseMetricSource_le {d κ : ℝ} (hd0 : FilledRange d) (hd : d≤1/2)
    (hκ : 0≤κ) (hκ2 : κ≤2) (t0 : ℝ) {α : ℝ≥0} (hα1 : (α : ℝ)≤1) :
    ‖filledDoublingCentreInverseMetricSource hd0 hd hκ hκ2 t0 hα1‖≤12*Real.exp 8 := by
  apply (norm_boundedLipschitzHolderSource_le hα1 _ _ _ (Real.exp_pos _).le _ _ _).trans
  apply max_le
  · nlinarith [Real.exp_pos (8 : ℝ)]
  · exact le_rfl

theorem filledDoublingCentreInverseMetricSource_physical_norm_le {d κ s : ℝ} (hd0 : FilledRange d) (hd : d≤1/2)
    (hκ : 0≤κ) (hκ2 : κ≤2) (t0 : ℝ) (hs : 0<s) {α : ℝ≥0} (hα1 : (α : ℝ)≤1) :
    sourceScaledHolderNorm s (holePhysicalSource hs (filledDoublingCentreInverseMetricSource hd0 hd hκ hκ2 t0 hα1))≤
      (1+Real.pi^(α : ℝ))*(12*Real.exp 8) := by
  exact (holePhysicalSource_scaled_norm_le _ _).trans
    (mul_le_mul_of_nonneg_left (norm_filledDoublingCentreInverseMetricSource_le hd0 hd hκ hκ2 t0 hα1) (by positivity))

end Steklov.Realization.Analytic
