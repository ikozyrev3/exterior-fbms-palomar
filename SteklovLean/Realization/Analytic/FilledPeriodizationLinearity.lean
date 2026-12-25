module

public import SteklovLean.Realization.Analytic.FilledPeriodizedHolderSource

@[expose] public section

/-! Linearity of genuine periodization uses proved finite-support summability,
not an unconditional additivity assertion for arbitrary infinite sums. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set

theorem filledPhysicalPeriodizedForcing_add {d : ℝ} {α : ℝ≥0}
    (hd0 : FilledRange d) (hd : d≤1/2) (t : Ici (filledDoublingA d)) (θ0 : ℝ)
    (q r : Source ℂ α) (hq : ∀ z, 4≤‖z‖ → values q z=0)
    (hr : ∀ z, 4≤‖z‖ → values r z=0) (p : FilledCylinder (filledDoublingA d)) :
    filledPhysicalPeriodizedForcing t θ0 (q+r) p=
      filledPhysicalPeriodizedForcing t θ0 q p+filledPhysicalPeriodizedForcing t θ0 r p := by
  obtain ⟨θ,hθ⟩ := QuotientAddGroup.mk_surjective p.2
  rcases p with ⟨s,φ⟩
  dsimp at hθ
  subst φ
  simp only [filledPhysicalPeriodizedForcing_real]
  exact (filledPhysicalPeriodizedForcing_summable hd0 hd t s θ0 θ q hq).tsum_add
    (filledPhysicalPeriodizedForcing_summable hd0 hd t s θ0 θ r hr)

theorem filledPhysicalPeriodizedForcing_smul {d : ℝ} {α : ℝ≥0}
    (t : Ici (filledDoublingA d)) (θ0 c : ℝ) (q : Source ℂ α)
    (p : FilledCylinder (filledDoublingA d)) :
    filledPhysicalPeriodizedForcing t θ0 (c • q) p=c*filledPhysicalPeriodizedForcing t θ0 q p := by
  obtain ⟨θ,hθ⟩ := QuotientAddGroup.mk_surjective p.2
  rcases p with ⟨s,φ⟩
  dsimp at hθ
  subst φ
  simp only [filledPhysicalPeriodizedForcing_real]
  exact tsum_mul_left

theorem filledPeriodizedHolderSource_add {d : ℝ} {α : ℝ≥0}
    (hd0 : FilledRange d) (hd : d≤1/2) (t : Ici (filledDoublingA d)) (θ0 : ℝ)
    (q r : Source ℂ α) (hq : ∀ z, 4≤‖z‖ → values q z=0)
    (hr : ∀ z, 4≤‖z‖ → values r z=0)
    (hqr : ∀ z, 4≤‖z‖ → values (q+r) z=0) :
    filledPeriodizedHolderSource hd0 hd t θ0 (q+r) hqr=
      filledPeriodizedHolderSource hd0 hd t θ0 q hq+filledPeriodizedHolderSource hd0 hd t θ0 r hr := by
  apply source_ext
  intro p
  exact filledPhysicalPeriodizedForcing_add hd0 hd t θ0 q r hq hr p

theorem filledPeriodizedHolderSource_smul {d : ℝ} {α : ℝ≥0}
    (hd0 : FilledRange d) (hd : d≤1/2) (t : Ici (filledDoublingA d)) (θ0 c : ℝ)
    (q : Source ℂ α) (hq : ∀ z, 4≤‖z‖ → values q z=0)
    (hcq : ∀ z, 4≤‖z‖ → values (c • q) z=0) :
    filledPeriodizedHolderSource hd0 hd t θ0 (c • q) hcq=
      c • filledPeriodizedHolderSource hd0 hd t θ0 q hq := by
  apply source_ext
  intro p
  exact filledPhysicalPeriodizedForcing_smul t θ0 c q p

end Steklov.Realization.Analytic
