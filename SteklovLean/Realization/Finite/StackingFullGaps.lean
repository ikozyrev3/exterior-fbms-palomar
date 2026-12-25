module

public import SteklovLean.Realization.Finite.StackingGapPersistence

@[expose] public section

noncomputable section
open scoped ContDiff Topology
namespace SteklovLean.Realization.Finite
set_option backward.isDefEq.respectTransparency false

/-- Native distinct-gap structure is open at ANY finite phase configuration,
using actual moving lifts rather than a fixed representative cut. -/
theorem stackingShiftedPhase_gapPlacement_eventually_at (n : ℕ → ℕ) (m : ℕ)
    (v : (i : ℕ) → Fin (n i+1) → Real.Angle) (x : StackingFinitePhases n m)
    (hgap : ∀ i : Fin m, stackingLiftedDistinctGapPlacement
      (fun k => stackingShiftedPhase n m v x ⟨i.val,by omega⟩ k)
      (fun j => stackingShiftedPhase n m v x ⟨i.val+1,by omega⟩ j)) :
    ∀ᶠ y in 𝓝 x, ∀ i : Fin m, stackingLiftedDistinctGapPlacement
      (fun k => stackingShiftedPhase n m v y ⟨i.val,by omega⟩ k)
      (fun j => stackingShiftedPhase n m v y ⟨i.val+1,by omega⟩ j) := by
  apply Filter.eventually_all.mpr
  intro i
  let P (r : Fin (m+1)) : StackingFinitePhases n m →L[ℝ] (Fin (n r.val+1) → ℝ) :=
    (ContinuousLinearMap.proj r).comp (StackingFinitePhases n m).subtypeL
  let a : Fin (m+1) := ⟨i.val,by omega⟩
  let b : Fin (m+1) := ⟨i.val+1,by omega⟩
  let T (y : StackingFinitePhases n m) := (P a y-P a x,P b y-P b x)
  have hc : Continuous T :=
    ((P a).continuous.sub continuous_const).prodMk ((P b).continuous.sub continuous_const)
  have hx : T x = 0 := by simp [T]
  have hh := stackingLiftedDistinctGapPlacement_eventually _ _ (hgap i)
  have hp : Filter.Tendsto T (𝓝 x) (𝓝 (T x)) := hc.continuousAt
  rw [hx] at hp
  filter_upwards [hp.eventually hh] with y hy
  change stackingLiftedDistinctGapPlacement
    (fun k => stackingShiftedPhase n m v x ⟨i.val,by omega⟩ k +
      ((y.val ⟨i.val,by omega⟩ k-x.val ⟨i.val,by omega⟩ k : ℝ) : Real.Angle))
    (fun j => stackingShiftedPhase n m v x ⟨i.val+1,by omega⟩ j +
      ((y.val ⟨i.val+1,by omega⟩ j-x.val ⟨i.val+1,by omega⟩ j : ℝ) : Real.Angle)) at hy
  have he (r : Fin (m+1)) (k : Fin (n r.val+1)) :
      stackingShiftedPhase n m v x r k + ((y.val r k-x.val r k : ℝ) : Real.Angle) =
        stackingShiftedPhase n m v y r k := by
    unfold stackingShiftedPhase
    rw [Real.Angle.coe_sub]
    abel
  simpa only [he] using hy

/-- All source gap placements persist along a continuous full solution. -/
theorem stackingFullFamily_gapPlacement {P : Type*} [TopologicalSpace P]
    (z : P) (n : ℕ → ℕ) (m : ℕ) (v : (i : ℕ) → Fin (n i+1) → Real.Angle)
    (psi : P → StackingFinitePhases n m) (hc : ContinuousAt psi z)
    (hgap : ∀ i : Fin m, stackingLiftedDistinctGapPlacement
      (fun k => stackingShiftedPhase n m v (psi z) ⟨i.val,by omega⟩ k)
      (fun j => stackingShiftedPhase n m v (psi z) ⟨i.val+1,by omega⟩ j)) :
    ∀ᶠ p in 𝓝 z, ∀ i : Fin m, stackingLiftedDistinctGapPlacement
      (fun k => stackingShiftedPhase n m v (psi p) ⟨i.val,by omega⟩ k)
      (fun j => stackingShiftedPhase n m v (psi p) ⟨i.val+1,by omega⟩ j) :=
  hc.eventually (stackingShiftedPhase_gapPlacement_eventually_at n m v (psi z) hgap)


end SteklovLean.Realization.Finite
