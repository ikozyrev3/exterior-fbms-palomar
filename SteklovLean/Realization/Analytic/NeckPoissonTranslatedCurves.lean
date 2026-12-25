module

public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import SteklovLean.Realization.Analytic.Holder.CirclePoissonClosedMixed

@[expose] public section

/-! # Actual translated Poisson fields and their interior radial derivatives -/
noncomputable section
open scoped NNReal Topology
namespace Steklov.Realization.Analytic.Neck
open Holder Set Filter
local instance localInstance_d237120e_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- Constant continuation below height zero is solely a continuous real
representative; no derivative there is used for the finite neck. -/
def halfCylinderTranslatedCurve (F : C(Ici (0 : ℝ) × AddCircle (2 * Real.pi),ℝ))
    (S : ℝ) (θ : AddCircle (2 * Real.pi)) : C(ℝ,ℝ) :=
  F.comp ⟨fun x => (⟨max (S+x) 0,by exact le_max_right (S+x) 0⟩,θ),
    ((((continuous_const.add continuous_id).max continuous_const).subtype_mk _).prodMk continuous_const)⟩

theorem halfCylinderTranslatedCurve_eq_field
    (F : C(Ici (0 : ℝ) × AddCircle (2 * Real.pi),ℝ)) (S : ℝ) (θ : AddCircle (2 * Real.pi))
    {x : ℝ} (hx : 0 ≤ S+x) :
    halfCylinderTranslatedCurve F S θ x = F (⟨S+x,hx⟩,θ) := by
  have he : (⟨max (S+x) 0,by exact le_max_right (S+x) 0⟩ : Ici (0 : ℝ)) = ⟨S+x,hx⟩ :=
    Subtype.ext (max_eq_left hx)
  change F (⟨max (S+x) 0,by exact le_max_right (S+x) 0⟩,θ) = _
  rw [he]

theorem halfCylinderTranslatedCurve_eq_logValue (F : C(AddCircle (2 * Real.pi),ℝ))
    (S : ℝ) (θ : AddCircle (2 * Real.pi)) {x : ℝ} (hx : 0 ≤ S+x) :
    halfCylinderTranslatedCurve (halfCylinderPoisson F) S θ x = logarithmicPoissonValue F (S+x) θ := by
  rw [halfCylinderTranslatedCurve_eq_field _ S θ hx]
  rfl

theorem hasDerivAt_translatedPoissonValue (F : C(AddCircle (2 * Real.pi),ℝ))
    (S : ℝ) (θ : AddCircle (2 * Real.pi)) {x : ℝ} (hx : 0 < S+x) :
    HasDerivAt (halfCylinderTranslatedCurve (halfCylinderPoisson F) S θ)
      (logarithmicPoissonRadial F (S+x) θ) x := by
  have h := HasDerivAt.comp_const_add S x (hasDerivAt_logarithmicPoissonValue F hx θ)
  apply h.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds (show -S < x by linarith)] with y hy
  exact halfCylinderTranslatedCurve_eq_logValue F S θ (by have hpos : -S < y := hy; linarith)

theorem hasDerivAt_translatedPoissonJetValue {α : ℝ≥0} (f : CircleC2Jet α)
    (S : ℝ) (θ : AddCircle (2 * Real.pi)) {x : ℝ} (hx : 0 < S+x) :
    HasDerivAt (halfCylinderTranslatedCurve (halfCylinderPoisson f.val.1) S θ)
      (halfCylinderTranslatedCurve (halfCylinderPoissonJetRadial f) S θ x) x := by
  rw [halfCylinderTranslatedCurve_eq_field _ S θ hx.le,
    halfCylinderPoissonJetRadial_eq f ⟨S+x,hx.le⟩ hx θ]
  exact hasDerivAt_translatedPoissonValue f.val.1 S θ hx

theorem hasDerivAt_translatedPoissonJetRadial {α : ℝ≥0} (f : CircleC2Jet α)
    (S : ℝ) (θ : AddCircle (2 * Real.pi)) {x : ℝ} (hx : 0 < S+x) :
    HasDerivAt (halfCylinderTranslatedCurve (halfCylinderPoissonJetRadial f) S θ)
      (halfCylinderTranslatedCurve (halfCylinderPoissonJetSecondRadial f) S θ x) x := by
  have hd := (ContinuousMap.evalCLM (R := ℝ) θ).hasFDerivAt.comp_hasDerivAt (S+x)
    (hasDerivAt_poissonJetRadialPrimitive f (S+x))
  change HasDerivAt (fun y : ℝ => poissonJetRadialPrimitive f y θ) (poissonJetSecondCurve f (S+x) θ) (S+x) at hd
  have h := HasDerivAt.comp_const_add S x hd
  change HasDerivAt (fun y : ℝ => poissonJetRadialPrimitive f (S+y) θ)
    (halfCylinderTranslatedCurve (halfCylinderPoissonJetSecondRadial f) S θ x) x at h
  apply h.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds (show -S < x by linarith)] with y hy
  have hpos : 0 ≤ S+y := by have hypos : -S < y := hy; linarith
  change poissonJetRadialPrimitive f (max (S+y) 0) θ = poissonJetRadialPrimitive f (S+y) θ
  rw [max_eq_left hpos]

theorem hasDerivAt_translatedPoissonJetFirst {α : ℝ≥0} (hα0 : 0 < (α : ℝ)) (f : CircleC2Jet α)
    (S : ℝ) (θ : AddCircle (2 * Real.pi)) {x : ℝ} (hx : 0 < S+x) :
    HasDerivAt (halfCylinderTranslatedCurve (halfCylinderPoisson f.val.2.1) S θ)
      (halfCylinderTranslatedCurve (halfCylinderPoissonJetMixed hα0 f) S θ x) x := by
  rw [halfCylinderTranslatedCurve_eq_field _ S θ hx.le,
    halfCylinderPoissonJetMixed_eq hα0 f ⟨S+x,hx.le⟩ hx θ]
  exact hasDerivAt_translatedPoissonValue f.val.2.1 S θ hx

end Steklov.Realization.Analytic.Neck
