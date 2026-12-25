module

public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import SteklovLean.Realization.Analytic.NeckHomogeneousClassicalEquation
public import SteklovLean.Realization.Analytic.NeckHomogeneousClosedRadialSeries

@[expose] public section

/-! # Genuine one-sided radial derivatives at both ends
Uniform convergence gives a continuous closed-cylinder radial field. Its
interior derivative interpretation and the boundary extension theorem prove
the actual one-sided derivatives; these are not assigned as trace data.
-/
open scoped NNReal Topology
noncomputable section
namespace Steklov.Realization.Analytic.Neck
open Holder

theorem deriv_homogeneousHigherSum_eq_closed_radial {S t : ℝ} (hS : 1 ≤ S)
    {α : ℝ≥0} (hα0 : 0 < (α : ℝ)) (hα : (α : ℝ) ≤ 1) (f g : CircleC2Jet α)
    (sine : Bool) (θ : AddCircle (2 * Real.pi)) (ht : t ∈ Set.Ioo (-S) S) :
    deriv (fun x => continuedCylinderMap (show 0 ≤ S by linarith) (homogeneousHigherSum S f g sine) x θ) t =
      continuedCylinderMap (show 0 ≤ S by linarith) (homogeneousHigherRadialSum S f g sine) t θ := by
  obtain ⟨δ, hδ, htδ⟩ := exists_strict_neck_margin ht
  rw [(hasDerivAt_continued_homogeneousHigherSum (show 0 < S by linarith) hδ hα f g sine θ htδ).deriv]
  unfold continuedCylinderMap
  rw [Set.projIcc_of_mem _ ⟨ht.1.le, ht.2.le⟩]
  exact homogeneousFirstRadialLift_eq_closed_sum hS hα0 hα f g sine ⟨t, ht.1.le, ht.2.le⟩ θ

theorem hasDerivWithinAt_homogeneousHigherSum_left {S : ℝ} (hS : 1 ≤ S)
    {α : ℝ≥0} (hα0 : 0 < (α : ℝ)) (hα : (α : ℝ) ≤ 1) (f g : CircleC2Jet α)
    (sine : Bool) (θ : AddCircle (2 * Real.pi)) :
    HasDerivWithinAt
      (fun x => continuedCylinderMap (show 0 ≤ S by linarith) (homogeneousHigherSum S f g sine) x θ)
      (continuedCylinderMap (show 0 ≤ S by linarith) (homogeneousHigherRadialSum S f g sine) (-S) θ)
      (Set.Icc (-S) S) (-S) := by
  have hc : Continuous (fun x => continuedCylinderMap (show 0 ≤ S by linarith)
      (homogeneousHigherSum S f g sine) x θ) :=
    (homogeneousHigherSum S f g sine).continuous.comp (continuous_projIcc.prodMk continuous_const)
  have hd : DifferentiableOn ℝ (fun x => continuedCylinderMap (show 0 ≤ S by linarith)
      (homogeneousHigherSum S f g sine) x θ) (Set.Ioo (-S) S) := by
    intro x hx
    obtain ⟨δ, hδ, hxδ⟩ := exists_strict_neck_margin hx
    exact (hasDerivAt_continued_homogeneousHigherSum (show 0 < S by linarith) hδ hα f g sine θ hxδ).differentiableAt.differentiableWithinAt
  have hcr : Continuous (fun x => continuedCylinderMap (show 0 ≤ S by linarith)
      (homogeneousHigherRadialSum S f g sine) x θ) :=
    (homogeneousHigherRadialSum S f g sine).continuous.comp (continuous_projIcc.prodMk continuous_const)
  have he : (fun x => continuedCylinderMap (show 0 ≤ S by linarith) (homogeneousHigherRadialSum S f g sine) x θ) =ᶠ[𝓝[>] (-S)]
      deriv (fun x => continuedCylinderMap (show 0 ≤ S by linarith) (homogeneousHigherSum S f g sine) x θ) := by
    filter_upwards [Ioo_mem_nhdsGT (show -S < S by linarith)] with x hx
    exact (deriv_homogeneousHigherSum_eq_closed_radial hS hα0 hα f g sine θ hx).symm
  have hl := hasDerivWithinAt_Ici_of_tendsto_deriv hd hc.continuousAt.continuousWithinAt
    (Ioo_mem_nhdsGT (show -S < S by linarith))
    ((hcr.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' he)
  exact hl.mono Set.Icc_subset_Ici_self

theorem hasDerivWithinAt_homogeneousHigherSum_right {S : ℝ} (hS : 1 ≤ S)
    {α : ℝ≥0} (hα0 : 0 < (α : ℝ)) (hα : (α : ℝ) ≤ 1) (f g : CircleC2Jet α)
    (sine : Bool) (θ : AddCircle (2 * Real.pi)) :
    HasDerivWithinAt
      (fun x => continuedCylinderMap (show 0 ≤ S by linarith) (homogeneousHigherSum S f g sine) x θ)
      (continuedCylinderMap (show 0 ≤ S by linarith) (homogeneousHigherRadialSum S f g sine) S θ)
      (Set.Icc (-S) S) S := by
  have hc : Continuous (fun x => continuedCylinderMap (show 0 ≤ S by linarith)
      (homogeneousHigherSum S f g sine) x θ) :=
    (homogeneousHigherSum S f g sine).continuous.comp (continuous_projIcc.prodMk continuous_const)
  have hd : DifferentiableOn ℝ (fun x => continuedCylinderMap (show 0 ≤ S by linarith)
      (homogeneousHigherSum S f g sine) x θ) (Set.Ioo (-S) S) := by
    intro x hx
    obtain ⟨δ, hδ, hxδ⟩ := exists_strict_neck_margin hx
    exact (hasDerivAt_continued_homogeneousHigherSum (show 0 < S by linarith) hδ hα f g sine θ hxδ).differentiableAt.differentiableWithinAt
  have hcr : Continuous (fun x => continuedCylinderMap (show 0 ≤ S by linarith)
      (homogeneousHigherRadialSum S f g sine) x θ) :=
    (homogeneousHigherRadialSum S f g sine).continuous.comp (continuous_projIcc.prodMk continuous_const)
  have he : (fun x => continuedCylinderMap (show 0 ≤ S by linarith) (homogeneousHigherRadialSum S f g sine) x θ) =ᶠ[𝓝[<] S]
      deriv (fun x => continuedCylinderMap (show 0 ≤ S by linarith) (homogeneousHigherSum S f g sine) x θ) := by
    filter_upwards [Ioo_mem_nhdsLT (show -S < S by linarith)] with x hx
    exact (deriv_homogeneousHigherSum_eq_closed_radial hS hα0 hα f g sine θ hx).symm
  have hl := hasDerivWithinAt_Iic_of_tendsto_deriv hd hc.continuousAt.continuousWithinAt
    (Ioo_mem_nhdsLT (show -S < S by linarith))
    ((hcr.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' he)
  exact hl.mono Set.Icc_subset_Iic_self

end Steklov.Realization.Analytic.Neck
