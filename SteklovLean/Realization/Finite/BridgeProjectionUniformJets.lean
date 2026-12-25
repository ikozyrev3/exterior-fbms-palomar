module

public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.Analysis.Calculus.FDeriv.WithLp
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
public import Mathlib.LinearAlgebra.Complex.Determinant
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.NumberTheory.Harmonic.Bounds
public import Mathlib.Order.KonigLemma
public import Mathlib.RingTheory.Complex
public import Mathlib.RingTheory.RootsOfUnity.Lemmas
public import SteklovLean.Realization.Finite.BoundaryCollarJets
public import SteklovLean.Realization.Finite.BridgeRadiusUniformQuartic

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite.BridgeScale

/-- All target jets of the actual normalized projection error are bounded
uniformly over every pole height and the unit displacement ball. -/
theorem physicalRadiusNormalizedError_uniform_jets (n : ℕ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ t : ℝ, ∀ h : ℝ × ℝ, ‖h‖ ≤ 1 →
      ContDiffAt ℝ ∞ (fun x => physicalRadiusNormalizedCoordinates t x-x) h ∧
      ∀ j ≤ n, ‖iteratedFDeriv ℝ j (fun x => physicalRadiusNormalizedCoordinates t x-x) h‖ ≤ B := by
  let f : ℝ × (ℝ × ℝ) → (ℝ × ℝ) := fun z => radiusProjectionParameter z.1 z.2-z.2
  let K : Set (ℝ × (ℝ × ℝ)) := Icc (-1) 1 ×ˢ Metric.closedBall 0 1
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_closedBall _ _)
  have hf : ContDiff ℝ ∞ f := by dsimp [f,radiusProjectionParameter]; fun_prop
  obtain ⟨B,hB,hbound⟩ := BoundaryCollar.compact_bounds hK (fun x _ => hf.contDiffAt) n
  refine ⟨B,hB,?_⟩
  intro t h hh
  let u := Real.tanh t
  have hu : |u| ≤ 1 := (Real.abs_tanh_lt_one t).le
  have hk : (u,h) ∈ K := ⟨abs_le.mp hu,by simpa [Metric.mem_closedBall,dist_zero_right] using hh⟩
  have hslice : (fun x : ℝ × ℝ => f (u,x)) = fun x => physicalRadiusNormalizedCoordinates t x-x := by
    funext x
    simp [f,u,radiusProjectionParameter_tanh]
  constructor
  · rw [← hslice]
    exact hf.contDiffAt.comp h (show ContDiffAt ℝ ∞ (fun x : ℝ × ℝ => (u,x)) h by fun_prop)
  · intro j hj
    have hh := parameterSlice_iteratedFDeriv_norm_le u h j (hf.contDiffAt (x := (u,h)))
    rw [hslice] at hh
    exact hh.trans (hbound (u,h) hk j hj)

/-- The first derivative of the normalized projection error vanishes
linearly and uniformly with the cylinder displacement. -/
theorem physicalRadiusNormalizedError_uniform_first_jet :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ t : ℝ, ∀ h : ℝ × ℝ, ‖h‖ ≤ 1 →
      ‖fderiv ℝ (fun x => physicalRadiusNormalizedCoordinates t x-x) h‖ ≤ B*‖h‖ := by
  obtain ⟨B,hB,hjets⟩ := physicalRadiusNormalizedError_uniform_jets 2
  refine ⟨B,hB,?_⟩
  intro t h hh
  let f : ℝ × ℝ → ℝ × ℝ := fun x => physicalRadiusNormalizedCoordinates t x-x
  let S : Set (ℝ × ℝ) := Metric.closedBall 0 1
  have hS : Convex ℝ S := convex_closedBall _ _
  have hzero : fderiv ℝ f 0 = 0 := by
    have hd := (physicalRadiusNormalizedCoordinates_hasFDerivAt_zero t).sub (hasFDerivAt_id (𝕜 := ℝ) (0 : ℝ × ℝ))
    change HasFDerivAt f ((ContinuousLinearMap.id ℝ (ℝ × ℝ))-(ContinuousLinearMap.id ℝ (ℝ × ℝ))) 0 at hd
    simpa using hd.fderiv
  have hdiff (x : ℝ × ℝ) (hx : x ∈ S) : DifferentiableAt ℝ (fun y => fderiv ℝ f y) x := by
    have hc := (hjets t x (by simpa [S,Metric.mem_closedBall,dist_zero_right] using hx)).1
    exact (hc.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hb (x : ℝ × ℝ) (hx : x ∈ S) : ‖fderiv ℝ (fun y => fderiv ℝ f y) x‖ ≤ B := by
    have he : ‖fderiv ℝ (fun y => fderiv ℝ f y) x‖ = ‖iteratedFDeriv ℝ 2 f x‖ := by
      rw [← norm_iteratedFDeriv_one,norm_iteratedFDeriv_fderiv]
    rw [he]
    exact (hjets t x (by simpa [S,Metric.mem_closedBall,dist_zero_right] using hx)).2 2 (by norm_num)
  have hhS : h ∈ S := by simpa [S,Metric.mem_closedBall,dist_zero_right] using hh
  have hzeroS : (0 : ℝ × ℝ) ∈ S := by simp [S]
  have ht := hS.norm_image_sub_le_of_norm_fderiv_le hdiff hb hzeroS hhS
  rw [hzero,sub_zero,sub_zero] at ht
  exact ht

end SteklovLean.Realization.Finite.BridgeScale


