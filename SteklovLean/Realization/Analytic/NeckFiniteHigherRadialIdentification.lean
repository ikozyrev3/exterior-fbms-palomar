module

public import SteklovLean.Realization.Analytic.NeckC2HolderJetDerivatives
public import SteklovLean.Realization.Analytic.NeckFiniteHigherIdentification
public import SteklovLean.Realization.Analytic.NeckHomogeneousClassicalEquation
public import SteklovLean.Realization.Analytic.NeckHomogeneousClosedRadialSeries

@[expose] public section

/-! # The genuine closed radial derivative equals the original radial Fourier sum -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Neck
open Holder Set
local instance localInstance_39c87bbe_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

theorem neckRadialExtension_eq_continued {S : ℝ} (hS : 0 ≤ S) {α : ℝ≥0}
    (q : Source (AngularCylinder S) α) (θ : AddCircle (2 * Real.pi)) (x : ℝ) :
    neckRadialExtension hS q θ x =
      continuedCylinderMap hS ⟨values q,(values q).continuous⟩ x θ := rfl

theorem finiteHigherPoissonAssembly_radial_value {S : ℝ} (hS : 1 ≤ S) {α : ℝ≥0}
    (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) (f g : CircleC2Jet α)
    (hf : ∀ (sine : Bool) (n : Fin 2), angularMoment (2 * Real.pi) f.val.1 sine (n.val : ℤ) = 0)
    (hg : ∀ (sine : Bool) (n : Fin 2), angularMoment (2 * Real.pi) g.val.1 sine (n.val : ℤ) = 0)
    (t : Icc (-S) S) (θ : AddCircle (2 * Real.pi)) :
    values (finiteHigherPoissonAssemblyCLM hS hα0 hα1 (f,g)).val.2.1 (t,θ) =
      homogeneousHigherRadialSum S f g false (t,θ) + homogeneousHigherRadialSum S f g true (t,θ) := by
  let U := finiteHigherPoissonAssemblyCLM hS hα0 hα1 (f,g)
  have hSpos : 0 < S := lt_of_lt_of_le zero_lt_one hS
  have he : neckRadialExtension (zero_le_one.trans hS) U.val.1 θ =
      fun x => continuedCylinderMap hSpos.le (homogeneousHigherSum S f g false) x θ +
        continuedCylinderMap hSpos.le (homogeneousHigherSum S f g true) x θ := by
    funext x
    exact finiteHigherPoissonAssemblyCLM_value hS hα0 hα1 f g hf hg
      (projIcc (-S) S (by linarith) x,θ)
  have ho : EqOn (neckRadialExtension (zero_le_one.trans hS) U.val.2.1 θ)
      (fun x => continuedCylinderMap hSpos.le
        (homogeneousHigherRadialSum S f g false + homogeneousHigherRadialSum S f g true) x θ)
      (Ioo (-S) S) := by
    intro x hx
    obtain ⟨δ,hδ,hxδ⟩ := exists_strict_neck_margin hx
    have hnew := (neckC2HolderJet_radial_hasDerivWithinAt U ⟨x,hx.1.le,hx.2.le⟩ θ).hasDerivAt
      (Icc_mem_nhds hx.1 hx.2)
    rw [he] at hnew
    have hold := (hasDerivAt_continued_homogeneousHigherSum hSpos hδ hα1.le f g false θ hxδ).add
      (hasDerivAt_continued_homogeneousHigherSum hSpos hδ hα1.le f g true θ hxδ)
    have hd := hnew.unique hold
    rw [homogeneousFirstRadialLift_eq_closed_sum hS hα0 hα1.le f g false ⟨x,hx.1.le,hx.2.le⟩ θ,
      homogeneousFirstRadialLift_eq_closed_sum hS hα0 hα1.le f g true ⟨x,hx.1.le,hx.2.le⟩ θ] at hd
    change values U.val.2.1 (⟨x,hx.1.le,hx.2.le⟩,θ) = _ at hd
    simpa only [neckRadialExtension_eq_continued,continuedCylinderMap,projIcc_of_mem _ ⟨hx.1.le,hx.2.le⟩,
      ContinuousMap.add_apply] using! hd
  have hc := ho.closure
    (continuous_intervalExtension (show -S ≤ S by linarith) (neckSourceHeightSliceCLM S α θ U.val.2.1))
    ((continuous_continuedCylinderMap hSpos.le _).comp (continuous_id.prodMk continuous_const))
  rw [closure_Ioo (show -S ≠ S by linarith)] at hc
  have ht := hc t.property
  simpa only [neckRadialExtension_eq_continued,continuedCylinderMap,projIcc_of_mem _ t.property,
    ContinuousMap.add_apply] using! ht

end Steklov.Realization.Analytic.Neck
