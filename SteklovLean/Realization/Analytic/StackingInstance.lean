module

public import Mathlib
public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.Analysis.Calculus.FDeriv.Partial
public import Mathlib.Analysis.Complex.Harmonic.Poisson
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Complex
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Topology.MetricSpace.HolderNorm
public import Mathlib.Topology.MetricSpace.Snowflaking
public import Mathlib.Topology.Order.Filter
public import Mathlib.Topology.Order.IsLocallyClosed
public import SteklovLean.Realization.Finite.StackingPhysicalFamily

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace Steklov.Realization.Analytic.Holder
end Steklov.Realization.Analytic.Holder
namespace Steklov.Realization.Analytic.Interface
end Steklov.Realization.Analytic.Interface
namespace Steklov.Realization.Analytic.Neck
end Steklov.Realization.Analytic.Neck

@[expose] public section

/-! **The stacking, without hypotheses on the data.** The balanced data of thm:finitestacking, which are constructed in the modules `Realization.Finite`, satisfy items (1) and (4) in the
form used here: the waists are `a_e = w_e e^{-s}` with `w_e` between two positive constants, and the angles of the bridges on one sheet have a
uniform gap. Hence lem:sheet, prop:matrixstack and thm:reference apply to them. -/
noncomputable section
open scoped NNReal Topology
open Filter
namespace Steklov.Realization.Analytic
open Holder Neck Set Interface
open SteklovLean.Realization.Finite (stackingPhaseCountExcess StackingFinitePhases StackingHeightVariables StackingNormalizedHeightInput
  stackingPhaseMetricSeparated stackingShiftedPhase stackingPhysicalWaist stackingPhysicalExactEquations)
local instance localInstance_405ea06d_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

variable {n : ℕ → ℕ} {m : ℕ}

/-- The bridges: bridge `j` of the interface between the sheets `i` and `i + 1`. -/
abbrev StackBridge (n : ℕ → ℕ) (m : ℕ) : Type := Σ i : Fin (m + 1), Fin (n i.val + 1)

/-- The sheet on which an end of a bridge lies. -/
def endSheet (e : StackBridge n m × Bool) : Fin (m + 2) := if e.2 then e.1.1.succ else e.1.1.castSucc

/-- The number of holes of a sheet. -/
def stackHoles (n : ℕ → ℕ) (m : ℕ) (i : Fin (m + 2)) : ℕ := Fintype.card {e : StackBridge n m × Bool // endSheet e = i}

/-- The ends of the bridges are the holes of the sheets. -/
def stackEnds (n : ℕ → ℕ) (m : ℕ) : StackBridge n m × Bool ≃ Σ i, Fin (stackHoles n m i) :=
  (Equiv.sigmaFiberEquiv (endSheet (n := n) (m := m))).symm.trans (Equiv.sigmaCongrRight fun _ => Fintype.equivFin _)

theorem endSheet_stackEnds_symm (x : Σ i, Fin (stackHoles n m i)) : endSheet ((stackEnds n m).symm x) = x.1 :=
  ((Fintype.equivFin {e : StackBridge n m × Bool // endSheet e = x.1}).symm x.2).2

/-- There are no full bridges. -/
def noFullEnds (I : Type) : Empty × Bool ≃ Σ _ : I, Fin 0 where
  toFun := fun x => x.1.elim
  invFun := fun x => x.2.elim0
  left_inv := fun x => x.1.elim
  right_inv := fun x => x.2.elim0

variable (v : (i : ℕ) → Fin (n i + 1) → Real.Angle)

/-- The angle of a bridge, the same on both sheets. -/
def bridgePhase (x : StackingFinitePhases n m) (e : StackBridge n m) : Real.Angle := stackingShiftedPhase n m v x e.1 e.2

/-- The angles of the holes of a sheet. -/
def stackAngles (x : StackingFinitePhases n m) (i : Fin (m + 2)) (j : Fin (stackHoles n m i)) : ℝ :=
  (bridgePhase v x ((stackEnds n m).symm ⟨i, j⟩).1).toReal

/-- Item (4): different ends on one sheet have angles at distance at least `δ`. -/
theorem dist_bridgePhase {x : StackingFinitePhases n m} {delta : ℝ} (h : stackingPhaseMetricSeparated n m v x delta)
    {e e' : StackBridge n m × Bool} (hne : e ≠ e') (hs : endSheet e = endSheet e') : delta ≤ dist (bridgePhase v x e.1) (bridgePhase v x e'.1) := by
  obtain ⟨⟨i, j⟩, c⟩ := e
  obtain ⟨⟨i', j'⟩, c'⟩ := e'
  have hv : (endSheet ((⟨i, j⟩, c) : StackBridge n m × Bool)).val = (endSheet ((⟨i', j'⟩, c') : StackBridge n m × Bool)).val := congrArg Fin.val hs
  cases c <;> cases c' <;> simp only [endSheet, ite_true, Bool.false_eq_true, ite_false, Fin.val_succ, Fin.val_castSucc] at hv
  · obtain rfl : i = i' := Fin.ext hv
    exact (h.1 i j j' fun hj => hne (by rw [hj])).le
  · obtain ⟨k, hk⟩ := i
    obtain ⟨k', hk'⟩ := i'
    obtain rfl : k = k' + 1 := hv
    exact (h.2 ⟨k', by omega⟩ j j').le
  · obtain ⟨k, hk⟩ := i
    obtain ⟨k', hk'⟩ := i'
    obtain rfl : k + 1 = k' := hv
    rw [dist_comm]
    exact (h.2 ⟨k, by omega⟩ j' j).le
  · obtain rfl : i = i' := Fin.ext (Nat.succ_injective hv)
    exact (h.1 i j j' fun hj => hne (by rw [hj])).le

theorem dist_stackAngles {x : StackingFinitePhases n m} {delta : ℝ} (h : stackingPhaseMetricSeparated n m v x delta) (i : Fin (m + 2))
    (j k : Fin (stackHoles n m i)) (hjk : j ≠ k) :
    delta ≤ dist (stackAngles v x i j : AddCircle (2 * Real.pi)) (stackAngles v x i k : AddCircle (2 * Real.pi)) := by
  have hc (y : Real.Angle) : ((y.toReal : ℝ) : AddCircle (2 * Real.pi)) = y := Real.Angle.coe_toReal y
  unfold stackAngles
  rw [hc, hc]
  refine dist_bridgePhase v h (fun he => hjk ?_) ((endSheet_stackEnds_symm ⟨i, j⟩).trans (endSheet_stackEnds_symm ⟨i, k⟩).symm)
  exact eq_of_heq (Sigma.mk.inj ((stackEnds n m).symm.injective he)).2

/-- The waist of a bridge in units of `τ = e^{-s}`. -/
def bridgeWeight (q tau : ℝ) (p : StackingNormalizedHeightInput n m) (e : StackBridge n m) : ℝ :=
  stackingPhysicalWaist n m v q tau p (e.1.val + 1) e.2 / tau

/-- Item (1): the weights lie between `q^m / 2` and `2`. -/
theorem bridgeWeight_mem {q tau s C : ℝ} {p : StackingNormalizedHeightInput n m} (hq : 0 < q) (hq1 : q < 1) (hs : 0 < s) (hC : 4 * C ≤ s)
    (h : ∀ (i : Fin (m + 1)) (j : Fin (n i.val + 1)), |stackingPhysicalWaist n m v q tau p (i.val + 1) j / (tau * q ^ i.val) - 1| ≤ 2 * C / s)
    (e : StackBridge n m) : q ^ m / 2 ≤ bridgeWeight v q tau p e ∧ bridgeWeight v q tau p e ≤ 2 := by
  have h1 : 2 * C / s ≤ 1 / 2 := by
    rw [div_le_iff₀ hs]
    linarith
  have h2 := abs_le.mp ((h e.1 e.2).trans h1)
  have hqi : 0 < q ^ e.1.val := pow_pos hq _
  have h3 : stackingPhysicalWaist n m v q tau p (e.1.val + 1) e.2 / (tau * q ^ e.1.val) = bridgeWeight v q tau p e / q ^ e.1.val := by
    unfold bridgeWeight
    rw [div_div]
  rw [h3] at h2
  have h4 : q ^ e.1.val ≤ 1 := pow_le_one₀ hq.le hq1.le
  have h5 : q ^ m ≤ q ^ e.1.val := pow_le_pow_of_le_one hq.le hq1.le (Nat.lt_succ_iff.mp e.1.isLt)
  have h6 : 1 / 2 ≤ bridgeWeight v q tau p e / q ^ e.1.val := by linarith [h2.1]
  have h7 : bridgeWeight v q tau p e / q ^ e.1.val ≤ 3 / 2 := by linarith [h2.2]
  rw [le_div_iff₀ hqi] at h6
  rw [div_le_iff₀ hqi] at h7
  constructor <;> nlinarith


end Steklov.Realization.Analytic
