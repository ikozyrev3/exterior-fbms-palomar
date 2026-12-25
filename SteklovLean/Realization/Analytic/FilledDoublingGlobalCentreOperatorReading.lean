module

public import SteklovLean.Realization.Analytic.FilledDoublingCentreGlobalOperator
public import SteklovLean.Realization.Analytic.FilledDoublingGlobalCentreNativeOperator
public import SteklovLean.Realization.Analytic.FilledDoublingGlobalCentreProfiles

@[expose] public section

/-! Exact Cartesian native global operator with actual admissible coefficient values. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set
local instance localInstance_223e961f_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩

theorem filledDoublingCentreNativeGlobalPhysicalOperator_formula {d k : ℝ} (hd0 : FilledRange d) (hd : d≤1/2)
    (hk : 0<k) (base z : ℝ × ℝ) {u : (ℝ × ℝ) → ℝ} (hu : ContDiffAt ℝ 2 u z) :
    filledDoublingCentreNativeGlobalPhysicalOperator (k := k) hd0 hd base u z=
      deriv (fun s => deriv (fun r => u (r,z.2)) s) z.1+
      deriv (fun φ => deriv (fun θ => u (z.1,θ)) φ) z.2+
      (filledDoublingGlobalDrift d (base.1+z.1/k)/k)*deriv (fun r => u (r,z.2)) z.1+
      (filledDoublingGlobalPotential d (base.1+z.1/k)/k^2)*u z := by
  have hreg : ContDiffAt ℝ 2 u
      (filledDoublingCentreCoordinates k base (filledDoublingCentreCover k base z)) := by
    rw [filledDoublingCentreCoordinates_cover hk]
    exact hu
  have h := filledDoublingCentreGlobalNativeOperator_formula hd0 hd hk base
    (filledDoublingCentreCover k base z) hreg
  change filledDoublingCentreNativeGlobalPhysicalOperator hd0 hd base u z=_ at h
  unfold filledDoublingCentreGlobalFlatOperator at h
  rw [filledDoublingCentreCoordinates_cover hk] at h
  exact h

theorem filledDoublingCentreNativeGlobalPhysicalOperator_source_formula {d s : ℝ} (hd0 : FilledRange d) (hd : d≤1/2)
    (t : Ici (filledDoublingA d)) (θ : ℝ) (hs : 0≤s) {α : ℝ≥0} (hα1 : (α : ℝ)≤1)
    (p : HoleDyadicCylinder) {u : (ℝ × ℝ) → ℝ} (hu : ContDiffAt ℝ 2 u (holeDyadicPhysicalCoordinates s p))
    (hp : filledDoublingA d≤holeDyadicProfileMap t.val (s/filledDoublingScale d t.val) p) :
    let z := holeDyadicPhysicalCoordinates s p
    filledDoublingCentreNativeGlobalPhysicalOperator (k := filledDoublingScale d t.val) hd0 hd (t.val,θ) u z=
      deriv (fun x => deriv (fun y => u (y,z.2)) x) z.1+
      deriv (fun x => deriv (fun y => u (z.1,y)) x) z.2+
      values (filledDoublingGlobalCentreDriftSource hd0 hd t hs hα1) p*deriv (fun x => u (x,z.2)) z.1+
      values (filledDoublingGlobalCentrePotentialSource hd0 hd t hs hα1) p*u z := by
  dsimp only
  rw [filledDoublingCentreNativeGlobalPhysicalOperator_formula hd0 hd
    (filledDoublingScale_pos hd0 hd t.property) _ _ hu,
    filledDoublingGlobalCentreDriftSource_values hd0 hd t hs hα1 p hp,
    filledDoublingGlobalCentrePotentialSource_values hd0 hd t hs hα1 p hp]
  have he : t.val+(holeDyadicPhysicalCoordinates s p).1/filledDoublingScale d t.val=
      holeDyadicProfileMap t.val (s/filledDoublingScale d t.val) p := by
    change t.val+(s*p.1.val*circleCosine (2*Real.pi) 1 p.2)/filledDoublingScale d t.val=
      t.val+(s/filledDoublingScale d t.val)*(p.1.val*circleCosine (2*Real.pi) 1 p.2)
    ring
  rw [he]

end Steklov.Realization.Analytic
