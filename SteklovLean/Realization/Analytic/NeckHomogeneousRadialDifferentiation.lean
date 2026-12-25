module

public import SteklovLean.Realization.Analytic.NeckHomogeneousC0Series
public import SteklovLean.Realization.Analytic.NeckHomogeneousInteriorSeries
public import SteklovLean.Realization.Analytic.NeckWeakPairing

@[expose] public section

/-! # Actual radial differentiation of the higher homogeneous reconstruction
All identities are local to the open cylinder. No endpoint normal trace or
angular regularity of the infinite reconstruction is asserted here.
-/
open scoped NNReal Topology
noncomputable section
namespace Steklov.Realization.Analytic.Neck
open Holder

def homogeneousHeightRadialLift (S : ℝ) {α : ℝ≥0} (f g : CircleC2Jet α)
    (sine : Bool) (θ : AddCircle (2 * Real.pi)) (t : ℝ) : ℝ :=
  ∑' k : ℕ, harmonicDirichlet (k + 2) S (circleC2RealCoefficient f sine (k + 2))
    (circleC2RealCoefficient g sine (k + 2)) sine (t, θ)

def homogeneousFirstRadialLift (S : ℝ) {α : ℝ≥0} (f g : CircleC2Jet α)
    (sine : Bool) (θ : AddCircle (2 * Real.pi)) (t : ℝ) : ℝ :=
  ∑' k : ℕ, harmonicDirichletRadial (k + 2) S (circleC2RealCoefficient f sine (k + 2))
    (circleC2RealCoefficient g sine (k + 2)) sine (t, θ)

def homogeneousSecondRadialLift (S : ℝ) {α : ℝ≥0} (f g : CircleC2Jet α)
    (sine : Bool) (θ : AddCircle (2 * Real.pi)) (t : ℝ) : ℝ :=
  ∑' k : ℕ, harmonicDirichletSecond (k + 2) S (circleC2RealCoefficient f sine (k + 2))
    (circleC2RealCoefficient g sine (k + 2)) sine (t, θ)

theorem homogeneousHeightRadialLift_eq {S : ℝ} (hS : 0 < S) {α : ℝ≥0}
    (hα : (α : ℝ) ≤ 1) (f g : CircleC2Jet α) (sine : Bool)
    (θ : AddCircle (2 * Real.pi)) (t : Set.Icc (-S) S) :
    homogeneousHeightRadialLift S f g sine θ t = homogeneousHigherSum S f g sine (t, θ) := by
  have hs := (ContinuousMap.evalCLM ℝ (t, θ)).hasSum (hasSum_homogeneousHigherTerm hS hα f g sine)
  change HasSum (fun k : ℕ => harmonicDirichlet (k + 2) S
    (circleC2RealCoefficient f sine (k + 2)) (circleC2RealCoefficient g sine (k + 2)) sine ((t : ℝ), θ))
    (homogeneousHigherSum S f g sine (t, θ)) at hs
  exact hs.tsum_eq

theorem hasDerivAt_homogeneousHeightRadialLift {S δ : ℝ} (hS : 0 < S) (hδ : 0 < δ)
    {α : ℝ≥0} (hα : (α : ℝ) ≤ 1) (f g : CircleC2Jet α) (sine : Bool)
    (θ : AddCircle (2 * Real.pi)) {t : ℝ} (ht : t ∈ Set.Ioo (-S + δ) (S - δ)) :
    HasDerivAt (homogeneousHeightRadialLift S f g sine θ)
      (homogeneousFirstRadialLift S f g sine θ t) t := by
  have htS : t ∈ Set.Icc (-S) S := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hs := (ContinuousMap.evalCLM ℝ (⟨t, htS⟩, θ)).hasSum
    (hasSum_homogeneousHigherTerm hS hα f g sine)
  change HasSum (fun k : ℕ => harmonicDirichlet (k + 2) S
    (circleC2RealCoefficient f sine (k + 2)) (circleC2RealCoefficient g sine (k + 2)) sine (t, θ)) _ at hs
  apply hasDerivAt_tsum_of_isPreconnected
    (summable_norm_homogeneousHigherRadialOnStrip hS hδ hα f g sine)
    isOpen_Ioo (convex_Ioo _ _).isPreconnected
    (fun k x _ => harmonicDirichlet_radial (k + 2) S _ _ sine θ x) _ ht hs.summable ht
  intro k x hx
  let p : AngularCylinder (S - δ) := (⟨x, ⟨by linarith [hx.1], hx.2.le⟩⟩, θ)
  exact (homogeneousHigherRadialOnStrip S δ f g sine k).norm_coe_le_norm p

theorem hasDerivAt_homogeneousFirstRadialLift {S δ : ℝ} (hS : 0 < S) (hδ : 0 < δ)
    {α : ℝ≥0} (hα : (α : ℝ) ≤ 1) (f g : CircleC2Jet α) (sine : Bool)
    (θ : AddCircle (2 * Real.pi)) {t : ℝ} (ht : t ∈ Set.Ioo (-S + δ) (S - δ)) :
    HasDerivAt (homogeneousFirstRadialLift S f g sine θ)
      (homogeneousSecondRadialLift S f g sine θ t) t := by
  let p : AngularCylinder (S - δ) := (⟨t, ⟨by linarith [ht.1], ht.2.le⟩⟩, θ)
  have hs := (ContinuousMap.evalCLM ℝ p).hasSum
    (Summable.of_norm (summable_norm_homogeneousHigherRadialOnStrip hS hδ hα f g sine)).hasSum
  change HasSum (fun k : ℕ => harmonicDirichletRadial (k + 2) S
    (circleC2RealCoefficient f sine (k + 2)) (circleC2RealCoefficient g sine (k + 2)) sine (t, θ)) _ at hs
  apply hasDerivAt_tsum_of_isPreconnected
    (summable_norm_homogeneousHigherSecondOnStrip hS hδ hα f g sine)
    isOpen_Ioo (convex_Ioo _ _).isPreconnected
    (fun k x _ => harmonicDirichlet_radial_second (k + 2) S _ _ sine θ x) _ ht hs.summable ht
  intro k x hx
  let q : AngularCylinder (S - δ) := (⟨x, ⟨by linarith [hx.1], hx.2.le⟩⟩, θ)
  exact (homogeneousHigherSecondOnStrip S δ f g sine k).norm_coe_le_norm q

theorem hasDerivAt_continued_homogeneousHigherSum {S δ : ℝ} (hS : 0 < S) (hδ : 0 < δ)
    {α : ℝ≥0} (hα : (α : ℝ) ≤ 1) (f g : CircleC2Jet α) (sine : Bool)
    (θ : AddCircle (2 * Real.pi)) {t : ℝ} (ht : t ∈ Set.Ioo (-S + δ) (S - δ)) :
    HasDerivAt (fun x => continuedCylinderMap hS.le (homogeneousHigherSum S f g sine) x θ)
      (homogeneousFirstRadialLift S f g sine θ t) t := by
  apply (hasDerivAt_homogeneousHeightRadialLift hS hδ hα f g sine θ ht).congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with x hx
  have hxS : x ∈ Set.Icc (-S) S := ⟨by linarith [hx.1], by linarith [hx.2]⟩
  unfold continuedCylinderMap
  rw [Set.projIcc_of_mem _ hxS]
  exact (homogeneousHeightRadialLift_eq hS hα f g sine θ ⟨x, hxS⟩).symm

theorem hasDerivAt_deriv_continued_homogeneousHigherSum {S δ : ℝ} (hS : 0 < S) (hδ : 0 < δ)
    {α : ℝ≥0} (hα : (α : ℝ) ≤ 1) (f g : CircleC2Jet α) (sine : Bool)
    (θ : AddCircle (2 * Real.pi)) {t : ℝ} (ht : t ∈ Set.Ioo (-S + δ) (S - δ)) :
    HasDerivAt (deriv (fun x => continuedCylinderMap hS.le (homogeneousHigherSum S f g sine) x θ))
      (homogeneousSecondRadialLift S f g sine θ t) t := by
  apply (hasDerivAt_homogeneousFirstRadialLift hS hδ hα f g sine θ ht).congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with x hx
  exact (hasDerivAt_continued_homogeneousHigherSum hS hδ hα f g sine θ hx).deriv

end Steklov.Realization.Analytic.Neck
