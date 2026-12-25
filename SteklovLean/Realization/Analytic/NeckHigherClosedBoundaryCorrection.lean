module

public import SteklovLean.Realization.Analytic.NeckClosedPoissonMoments

@[expose] public section

/-! The actual original boundary Hessian correction extends to a uniformly bounded closed Holder source. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Neck
open Holder Set
local instance localInstance_255bfc0a_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

def higherClosedBoundaryCorrectionSource {S : ℝ} (hS : 1 ≤ S) {α : ℝ≥0}
    (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) (q : AngularSource S α) : AngularSource S α :=
  neckClosedPoissonDirichletCLM hS hα1 (higherHessianBoundaryDataPair hS hα0 hα1 q)

theorem norm_higherClosedBoundaryCorrectionSource_le {S : ℝ} (hS : 1 ≤ S) {α : ℝ≥0}
    (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) (q : AngularSource S α) :
    ‖higherClosedBoundaryCorrectionSource hS hα0 hα1 q‖ ≤
      ((4*poissonJointHolderConstant α)*((max (globalPoissonDefectBound α) (globalPoissonJointHolderConstant α)+1)*
        (14+8*max (2*higherAngularC0Constant) (2*higherAngularRadialC1Constant α))))*‖q‖ := by
  have hd : ‖higherHessianBoundaryDataPair hS hα0 hα1 q‖ ≤
      ((max (globalPoissonDefectBound α) (globalPoissonJointHolderConstant α)+1)*
        (14+8*max (2*higherAngularC0Constant) (2*higherAngularRadialC1Constant α)))*‖q‖ := by
    change max ‖higherHessianBoundaryTrace hS hα0 hα1 q (-S)‖ ‖higherHessianBoundaryTrace hS hα0 hα1 q S‖ ≤ _
    exact max_le (norm_higherHessianBoundaryTrace_le hS hα0 hα1 q (-S)) (norm_higherHessianBoundaryTrace_le hS hα0 hα1 q S)
  calc
    _ ≤ (4*poissonJointHolderConstant α)*‖higherHessianBoundaryDataPair hS hα0 hα1 q‖ :=
      norm_neckClosedPoissonDirichletCLM_apply_le hS hα1 _
    _ ≤ (4*poissonJointHolderConstant α)*(((max (globalPoissonDefectBound α) (globalPoissonJointHolderConstant α)+1)*
        (14+8*max (2*higherAngularC0Constant) (2*higherAngularRadialC1Constant α)))*‖q‖) :=
      mul_le_mul_of_nonneg_left hd (by positivity [poissonJointHolderConstant_nonneg α])
    _ = _ := by ring


theorem higherClosedBoundaryCorrectionSource_moment {S : ℝ} (hS : 1 ≤ S) {α : ℝ≥0}
    (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) (q : AngularSource S α) (s : Icc (-S) S) (sine : Bool) (k : ℕ) :
    continuousAngularMomentCLM sine ((k+2 : ℕ) : ℤ)
      (cylinderCircleSliceAt (sourceToContinuousCLM α (higherClosedBoundaryCorrectionSource hS hα0 hα1 q)) s) =
      globalFlatBoundaryHessianAmplitude S (higherInteriorGlobalFlatSource hS hα0 hα1.le q) sine k s.val/2 := by
  rw [higherClosedBoundaryCorrectionSource,neckClosedPoissonDirichletCLM_moment hS hα1 _ s sine (by omega)]
  change flatBoundaryCorrection ((k+2 : ℕ) : ℝ) S
    (continuousAngularMomentCLM sine ((k+2 : ℕ) : ℤ) (sourceToContinuousCLM α
      (globalFlatHessianBoundaryTrace hα0 hα1 (higherInteriorGlobalFlatSource hS hα0 hα1.le q) (-S))))
    (continuousAngularMomentCLM sine ((k+2 : ℕ) : ℤ) (sourceToContinuousCLM α
      (globalFlatHessianBoundaryTrace hα0 hα1 (higherInteriorGlobalFlatSource hS hα0 hα1.le q) S))) s.val = _
  rw [globalFlatHessianBoundaryTrace_moment hα0 hα1 _ (-S) sine (by omega),
    globalFlatHessianBoundaryTrace_moment hα0 hα1 _ S sine (by omega)]
  unfold globalFlatBoundaryHessianAmplitude globalFlatBoundaryAmplitude flatBoundaryCorrection
  ring

theorem higherClosedBoundaryCorrectionSource_low_moment {S : ℝ} (hS : 1 ≤ S) {α : ℝ≥0}
    (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) (q : AngularSource S α) (s : Icc (-S) S) (sine : Bool) (n : Fin 2) :
    continuousAngularMomentCLM sine (n.val : ℤ)
      (cylinderCircleSliceAt (sourceToContinuousCLM α (higherClosedBoundaryCorrectionSource hS hα0 hα1 q)) s) = 0 := by
  change continuousAngularMomentCLM sine (n.val : ℤ)
    (cylinderCircleSliceAt (sourceToContinuousCLM α (neckPoissonSuperpositionCLM S hα1 (higherHessianBoundaryDensityPair hS hα0 hα1 q))) s) = 0
  rw [neckPoissonSuperpositionCLM_moment]
  obtain ⟨j,hj⟩ := n
  have hj' : j=0 ∨ j=1 := by omega
  rcases hj' with rfl | rfl
  · have hz (v : CircleHolderMeanZero α) : continuousAngularMomentCLM sine 0 (sourceToContinuousCLM α v.val) = 0 := by
      cases sine
      · exact v.property
      · change angularMoment (2*Real.pi) (sourceToContinuousCLM α v.val) true 0 = 0
        simp [angularMoment,realAngularMode,circleSine]
    simp only [Nat.cast_zero]
    unfold flatPoissonBlend
    rw [hz,hz,zero_mul,zero_mul,zero_add]
  · have hz := higherHessianBoundaryDensityPair_first_moments hS hα0 hα1 q sine
    simp only [Nat.cast_one]
    unfold flatPoissonBlend
    rw [hz.1,hz.2,zero_mul,zero_mul,zero_add]

theorem higherClosedBoundaryCorrectionSource_eq_interior_series {S δ : ℝ} (hS : 1 ≤ S)
    (hδ : 0 < δ) {α : ℝ≥0} (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1)
    (q : AngularSource S α) (s : Icc (-S) S) (hs : s.val ∈ Icc (-S+δ) (S-δ)) :
    cylinderCircleSliceAt (sourceToContinuousCLM α (higherClosedBoundaryCorrectionSource hS hα0 hα1 q)) s =
      globalFlatBoundaryHessianCircle S (higherInteriorGlobalFlatSource hS hα0 hα1.le q) s.val := by
  apply sub_eq_zero.mp
  apply circleReal_eq_zero_of_angularMoments (2*Real.pi)
  intro sine n
  change continuousAngularMomentCLM sine (n : ℤ) (_-_) = 0
  rw [map_sub]
  by_cases hn : n < 2
  · rw [higherClosedBoundaryCorrectionSource_low_moment hS hα0 hα1 q s sine ⟨n,hn⟩,
      globalFlatBoundaryHessianCircle_low_moment (show 0 < S by linarith) hδ hs _ sine ⟨n,hn⟩,sub_self]
  · obtain ⟨k,rfl⟩ : ∃ k, n=k+2 := ⟨n-2,by omega⟩
    rw [higherClosedBoundaryCorrectionSource_moment hS hα0 hα1 q s sine k,
      globalFlatBoundaryHessianCircle_moment (show 0 < S by linarith) hδ hs]
    unfold globalFlatBoundaryHessianAmplitude
    ring

end Steklov.Realization.Analytic.Neck
