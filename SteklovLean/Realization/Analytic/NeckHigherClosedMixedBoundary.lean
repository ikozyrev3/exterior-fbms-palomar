module

public import SteklovLean.Realization.Analytic.NeckConjugateBoundaryMoments
public import SteklovLean.Realization.Analytic.NeckInteriorStripContinuity

@[expose] public section

/-! Exact original mixed boundary correction has the constructed closed Holder representative. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Neck
open Holder Set
local instance localInstance_9e906e5c_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

theorem higherConjugateBoundarySuperpositionSource_moment {S : ℝ} (hS : 1 ≤ S) {α : ℝ≥0}
    (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) (q : AngularSource S α) (s : Icc (-S) S)
    (hs : s.val ∈ Ioo (-S) S) (sine : Bool) (k : ℕ) :
    continuousAngularMomentCLM sine ((k+2 : ℕ) : ℤ)
      (cylinderCircleSliceAt (sourceToContinuousCLM α (higherConjugateBoundarySuperpositionSource hS hα0 hα1 q)) s) =
      globalFlatMixedBoundaryAmplitude S (higherInteriorGlobalFlatSource hS hα0 hα1.le q) sine k s.val/2 := by
  change continuousAngularMomentCLM sine ((k+2 : ℕ) : ℤ)
    (cylinderCircleSliceAt (sourceToContinuousCLM α (neckConjugateBoundarySuperpositionCLM S hα0 hα1
      (neckBoundaryPoissonInverseCLM hS α (higherHessianBoundaryDataPair hS hα0 hα1 q)))) s) = _
  rw [neckConjugateBoundaryDirichlet_moment hS hα0 hα1 _ s.val hs sine (by omega)]
  change (-(if sine then 1 else (-1 : ℝ))/((k+2 : ℕ) : ℝ))*flatBoundaryCorrectionFirst ((k+2 : ℕ) : ℝ) S
    (continuousAngularMomentCLM (!sine) ((k+2 : ℕ) : ℤ) (sourceToContinuousCLM α
      (globalFlatHessianBoundaryTrace hα0 hα1 (higherInteriorGlobalFlatSource hS hα0 hα1.le q) (-S))))
    (continuousAngularMomentCLM (!sine) ((k+2 : ℕ) : ℤ) (sourceToContinuousCLM α
      (globalFlatHessianBoundaryTrace hα0 hα1 (higherInteriorGlobalFlatSource hS hα0 hα1.le q) S))) s.val = _
  rw [globalFlatHessianBoundaryTrace_moment hα0 hα1 _ (-S) (!sine) (by omega),
    globalFlatHessianBoundaryTrace_moment hα0 hα1 _ S (!sine) (by omega)]
  have hn : ((k+2 : ℕ) : ℝ) ≠ 0 := ne_of_gt (by positivity)
  have hd : Real.sinh (2*((k+2 : ℕ) : ℝ)*S) ≠ 0 := ne_of_gt (Real.sinh_pos_iff.mpr (by positivity))
  unfold globalFlatMixedBoundaryAmplitude flatBoundaryCorrectionFirst
  cases sine <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> field_simp [hn,hd]

theorem higherConjugateBoundarySuperpositionSource_low_moment {S : ℝ} (hS : 1 ≤ S) {α : ℝ≥0}
    (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) (q : AngularSource S α) (s : Icc (-S) S)
    (sine : Bool) (n : Fin 2) :
    continuousAngularMomentCLM sine (n.val : ℤ)
      (cylinderCircleSliceAt (sourceToContinuousCLM α (higherConjugateBoundarySuperpositionSource hS hα0 hα1 q)) s) = 0 := by
  let d := higherHessianBoundaryDensityPair hS hα0 hα1 q
  change continuousAngularMomentCLM sine (n.val : ℤ)
    (cylinderCircleSliceAt (sourceToContinuousCLM α (neckConjugateBoundarySuperpositionCLM S hα0 hα1 d)) s) = 0
  obtain ⟨j,hj⟩ := n
  have hj' : j=0 ∨ j=1 := by omega
  rcases hj' with rfl | rfl
  · have he : cylinderCircleSliceAt (sourceToContinuousCLM α (neckConjugateBoundarySuperpositionCLM S hα0 hα1 d)) s =
        (halfCylinderConjugate hα0 d.1.val).curry ⟨S+s.val,by change 0 ≤ S+s.val; linarith [s.property.1]⟩-
        (halfCylinderConjugate hα0 d.2.val).curry ⟨S-s.val,sub_nonneg.mpr s.property.2⟩ := by
      ext θ
      exact neckConjugateBoundarySuperpositionCLM_values S hα0 hα1 d (s,θ)
    simp only [Nat.cast_zero]
    rw [he,map_sub,halfCylinderConjugate_continuousMoment_zero,halfCylinderConjugate_continuousMoment_zero,sub_self]
  · rw [neckConjugateBoundarySuperpositionCLM_moment S hα0 hα1 d s sine (by decide : 0 < 1)]
    have hz := higherHessianBoundaryDensityPair_first_moments hS hα0 hα1 q (!sine)
    simp only [Nat.cast_one]
    change (-(if sine then 1 else (-1 : ℝ))/(1 : ℝ))*flatPoissonBlendFirst 1 S
      (continuousAngularMomentCLM (!sine) 1 (sourceToContinuousCLM α d.1.val))
      (continuousAngularMomentCLM (!sine) 1 (sourceToContinuousCLM α d.2.val)) s.val = 0
    unfold flatPoissonBlendFirst
    rw [hz.1,hz.2]
    ring

theorem higherConjugateBoundarySuperpositionSource_eq_interior_series {S δ : ℝ} (hS : 1 ≤ S)
    (hδ : 0 < δ) {α : ℝ≥0} (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1)
    (q : AngularSource S α) (s : Icc (-S) S) (hs : s.val ∈ Icc (-S+δ) (S-δ)) :
    cylinderCircleSliceAt (sourceToContinuousCLM α (higherConjugateBoundarySuperpositionSource hS hα0 hα1 q)) s =
      globalFlatMixedBoundaryCircle S (higherInteriorGlobalFlatSource hS hα0 hα1.le q) s.val := by
  apply sub_eq_zero.mp
  apply circleReal_eq_zero_of_angularMoments (2*Real.pi)
  intro sine n
  change continuousAngularMomentCLM sine (n : ℤ) (_-_) = 0
  rw [map_sub]
  by_cases hn : n < 2
  · rw [higherConjugateBoundarySuperpositionSource_low_moment hS hα0 hα1 q s sine ⟨n,hn⟩,
      globalFlatMixedBoundaryCircle_low_moment hS hδ hs _ sine ⟨n,hn⟩,sub_self]
  · obtain ⟨k,rfl⟩ : ∃ k, n=k+2 := ⟨n-2,by omega⟩
    have hsi : s.val ∈ Ioo (-S) S := ⟨by linarith [hs.1],by linarith [hs.2]⟩
    rw [higherConjugateBoundarySuperpositionSource_moment hS hα0 hα1 q s hsi sine k,
      globalFlatMixedBoundaryCircle_moment hS hδ hs]
    unfold globalFlatMixedBoundaryAmplitude
    ring

theorem higherConjugateBoundarySuperpositionSource_value_interior {S : ℝ} (hS : 1 ≤ S) {α : ℝ≥0}
    (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) (q : AngularSource S α)
    (p : AngularCylinder S) (hp : p.1.val ∈ Ioo (-S) S) :
    values (higherConjugateBoundarySuperpositionSource hS hα0 hα1 q) p =
      globalFlatMixedBoundaryCircle S (higherInteriorGlobalFlatSource hS hα0 hα1.le q) p.1.val p.2 := by
  obtain ⟨δ,hδ,_hδS,ht⟩ := exists_neck_interior_margin (show 0 < S by linarith) hp
  exact congrArg (fun F : C(AddCircle (2*Real.pi),ℝ) => F p.2)
    (higherConjugateBoundarySuperpositionSource_eq_interior_series hS hδ hα0 hα1 q p.1 ⟨ht.1.le,ht.2.le⟩)


end Steklov.Realization.Analytic.Neck
