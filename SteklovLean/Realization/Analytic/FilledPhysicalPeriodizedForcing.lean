module

public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import SteklovLean.Realization.Analytic.FilledDoublingAnnulusMetric
public import SteklovLean.Realization.Analytic.PhysicalCentrePeriodization

@[expose] public section

/-! The actual compact physical source produces a continuous compactly
supported scalar on the true filled-cylinder angular quotient. Holder
and native operator commutation estimates are separate obligations. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set
local instance localInstance_09c70df2_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩

def filledPhysicalPeriodizedForcing {d : ℝ} {α : ℝ≥0}
    (t0 : Ici (filledDoublingA d)) (θ0 : ℝ) (q : Source ℂ α)
    (p : FilledCylinder (filledDoublingA d)) : ℝ :=
  physicalCentreQuotientPeriodization (filledDoublingScale d t0.val) (t0.val,θ0) (values q) (p.1.val,p.2)

theorem filledPhysicalPeriodizedForcing_real {d : ℝ} {α : ℝ≥0}
    (t0 t : Ici (filledDoublingA d)) (θ0 θ : ℝ) (q : Source ℂ α) :
    filledPhysicalPeriodizedForcing t0 θ0 q (t,(θ : AddCircle (2*Real.pi)))=
      ∑' n : ℤ, values q ((⟨filledDoublingScale d t0.val*(t.val-t0.val),
        filledDoublingScale d t0.val*(θ-θ0)⟩ : ℂ)+
        (((n : ℝ)*(2*Real.pi*filledDoublingScale d t0.val) : ℝ) : ℂ)*Complex.I) := rfl

theorem continuous_filledPhysicalPeriodizedForcing {d : ℝ} {α : ℝ≥0}
    (hd0 : FilledRange d) (hd : d≤1/2) (t0 : Ici (filledDoublingA d)) (θ0 : ℝ) (q : Source ℂ α)
    (hq : ∀ z : ℂ, 4≤‖z‖ → values q z=0) :
    Continuous (filledPhysicalPeriodizedForcing t0 θ0 q) := by
  exact (continuous_physicalCentreQuotientPeriodization (filledDoublingScale_pos hd0 hd t0.property)
    (t0.val,θ0) (values q) (values q).continuous hq).comp
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)

theorem filledPhysicalPeriodizedForcing_summable {d : ℝ} {α : ℝ≥0}
    (hd0 : FilledRange d) (hd : d≤1/2) (t0 t : Ici (filledDoublingA d)) (θ0 θ : ℝ) (q : Source ℂ α)
    (hq : ∀ z : ℂ, 4≤‖z‖ → values q z=0) :
    Summable (fun n : ℤ => values q ((⟨filledDoublingScale d t0.val*(t.val-t0.val),
        filledDoublingScale d t0.val*(θ-θ0)⟩ : ℂ)+
        (((n : ℝ)*(2*Real.pi*filledDoublingScale d t0.val) : ℝ) : ℂ)*Complex.I)) :=
  vertical_periodization_summable (mul_pos (mul_pos (by norm_num) Real.pi_pos)
    (filledDoublingScale_pos hd0 hd t0.property)) (values q) hq _

theorem filledPhysicalPeriodizedForcing_zero_far {d : ℝ} {α : ℝ≥0}
    (hd0 : FilledRange d) (hd : d≤1/2) (t0 : Ici (filledDoublingA d)) (θ0 : ℝ) (q : Source ℂ α)
    (hq : ∀ z : ℂ, 4≤‖z‖ → values q z=0)
    (p : FilledCylinder (filledDoublingA d)) (hp : t0.val+8≤p.1.val) :
    filledPhysicalPeriodizedForcing t0 θ0 q p=0 := by
  have hk := (filledDoublingC_lower hd).trans (filledDoublingScale_lower hd0 hd t0.property)
  apply physicalCentreQuotientPeriodization_zero_radial (t0.val,θ0) (values q) hq
  have hprod : 4≤filledDoublingScale d t0.val*(p.1.val-t0.val) := by nlinarith
  exact hprod.trans (le_abs_self _)

theorem hasCompactSupport_filledPhysicalPeriodizedForcing {d : ℝ} {α : ℝ≥0}
    (hd0 : FilledRange d) (hd : d≤1/2) (t0 : Ici (filledDoublingA d)) (θ0 : ℝ) (q : Source ℂ α)
    (hq : ∀ z : ℂ, 4≤‖z‖ → values q z=0) :
    HasCompactSupport (filledPhysicalPeriodizedForcing t0 θ0 q) := by
  let l : Ici (filledDoublingA d) := ⟨filledDoublingA d,by change filledDoublingA d≤filledDoublingA d; exact le_rfl⟩
  let u : Ici (filledDoublingA d) := ⟨t0.val+8,by
    change filledDoublingA d≤t0.val+8
    have ht0 : filledDoublingA d≤t0.val := t0.property
    linarith⟩
  let K : Set (FilledCylinder (filledDoublingA d)) := Icc l u ×ˢ Set.univ
  have hI : IsCompact (Icc l u : Set (Ici (filledDoublingA d))) := by
    change IsCompact (((↑) : Ici (filledDoublingA d) → ℝ) ⁻¹' Icc (filledDoublingA d) (t0.val+8))
    exact (isClosed_Ici : IsClosed (Ici (filledDoublingA d))).isClosedEmbedding_subtypeVal.isCompact_preimage isCompact_Icc
  have hK : IsCompact K := hI.prod isCompact_univ
  apply HasCompactSupport.intro hK
  intro p hp
  have hnot : ¬p.1≤u := by
    intro h
    exact hp ⟨⟨show l≤p.1 from p.1.property,h⟩,Set.mem_univ p.2⟩
  exact filledPhysicalPeriodizedForcing_zero_far hd0 hd t0 θ0 q hq p (le_of_lt (lt_of_not_ge hnot))

end Steklov.Realization.Analytic
