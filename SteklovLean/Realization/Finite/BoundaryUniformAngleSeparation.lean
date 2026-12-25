module

public import SteklovLean.Realization.Finite.DoublingCoordinateAsymptotics
public import SteklovLean.Realization.Finite.StackingPhaseSeparation

@[expose] public section

noncomputable section
open Set Filter Metric
open scoped Topology
namespace SteklovLean.Realization.Finite
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

/-- For a finite injective boundary configuration, one compact positive-angle
interval and one displacement radius work for every pair, every nearby
configuration and every small boundary shift. The circle representatives
are constructed from the actual source and observation angles. -/
theorem finiteBoundaryAngles_uniform_positive_representatives
    {I J : Type*} [Fintype I] [Fintype J]
    (y₀ : FiniteDoublingCoordinates I J)
    (hinj : Function.Injective (fun j => (doublingBoundaryAngle y₀ j : Real.Angle))) :
    ∃ ε a b : ℝ, 0 < ε ∧ 0 < a ∧ b < 2*Real.pi ∧
      ∀ y : FiniteDoublingCoordinates I J, ‖y-y₀‖ ≤ ε → ∀ j : J,
      ∃ theta : J → ℝ, ∀ k : J, j ≠ k →
        (theta k : Real.Angle) =
          (doublingBoundaryAngle y j : Real.Angle)-(doublingBoundaryAngle y k : Real.Angle) ∧
        theta k ∈ Icc a b ∧ ∀ s : ℝ, |s| ≤ ε → theta k+s ∈ Icc a b := by
  classical
  let P := {p : J × J // p.1 ≠ p.2}
  have hp (p : P) : ∃ θ : ℝ, θ ∈ Ioo (0:ℝ) (2*Real.pi) ∧
      (θ : Real.Angle) = (doublingBoundaryAngle y₀ p.1.1 : Real.Angle)-
        (doublingBoundaryAngle y₀ p.1.2 : Real.Angle) :=
    angle_exists_positive_representative _ (sub_ne_zero.mpr (fun he => p.2 (hinj he)))
  choose angle hangle hco using hp
  let f : P → Unit → ℝ := fun p _ => min (angle p) (2*Real.pi-angle p)
  have hf (p : P) : ContinuousAt (f p) () := continuousAt_const
  have hfp (p : P) : 0 < f p () := by dsimp [f]; exact lt_min (hangle p).1 (sub_pos.mpr (hangle p).2)
  obtain ⟨h,hh,hm⟩ := finite_positive_continuous_uniform_lower () f hf hfp
  have hmargin (p : P) : h < angle p ∧ h < 2*Real.pi-angle p := by
    have h := (mem_of_mem_nhds hm) p
    exact lt_min_iff.mp h
  let ε := h/16
  let a := h/4
  let b := 2*Real.pi-h/4
  have hε : 0 < ε := by dsimp [ε]; positivity
  have ha : 0 < a := by dsimp [a]; positivity
  have hb : b < 2*Real.pi := by dsimp [b]; linarith
  refine ⟨ε,a,b,hε,ha,hb,?_⟩
  intro y hy j
  let theta : J → ℝ := fun k => if hk : j ≠ k then
    angle ⟨(j,k),hk⟩ + (doublingBoundaryAngle y j-doublingBoundaryAngle y₀ j) -
      (doublingBoundaryAngle y k-doublingBoundaryAngle y₀ k) else 0
  refine ⟨theta,?_⟩
  intro k hjk
  let p : P := ⟨(j,k),hjk⟩
  have hj := (doublingCoordinateDifference_abs_le y y₀).2.2.2.2.2.2 j
  have hk := (doublingCoordinateDifference_abs_le y y₀).2.2.2.2.2.2 k
  have hj' : |doublingBoundaryAngle y j-doublingBoundaryAngle y₀ j| ≤ ε := hj.trans hy
  have hk' : |doublingBoundaryAngle y k-doublingBoundaryAngle y₀ k| ≤ ε := hk.trans hy
  have hθ : theta k = angle p + (doublingBoundaryAngle y j-doublingBoundaryAngle y₀ j)-
      (doublingBoundaryAngle y k-doublingBoundaryAngle y₀ k) := by simp [theta,hjk,p]
  have hθbounds : a+ε ≤ theta k ∧ theta k ≤ b-ε := by
    rw [hθ]
    have hp' := hmargin p
    have hj'' := abs_le.mp hj'
    have hk'' := abs_le.mp hk'
    dsimp [a,b,ε] at *
    constructor <;> linarith
  refine ⟨?_,⟨by linarith [hθbounds.1],by linarith [hθbounds.2]⟩,?_⟩
  · rw [hθ]
    simp only [Real.Angle.coe_sub,Real.Angle.coe_add,hco p]
    abel
  · intro s hs
    have hss := abs_le.mp hs
    exact ⟨by linarith [hθbounds.1],by linarith [hθbounds.2]⟩


end SteklovLean.Realization.Finite
