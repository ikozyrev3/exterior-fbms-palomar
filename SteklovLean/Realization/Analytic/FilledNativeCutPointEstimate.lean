module

public import SteklovLean.Realization.Analytic.FilledNativeCorrectionC2Jet
public import SteklovLean.Realization.Analytic.FilledPhysicalCoordinateSource
public import SteklovLean.Realization.Analytic.HomogeneousCutNormalIdentity

@[expose] public section

/-! The actual native radial cut derivative is the physical gradient
contracted with the unit radial vector, controlled by the full patch norm. -/
noncomputable section
open scoped NNReal Topology
namespace Steklov.Realization.Analytic
open Holder Neck Set Filter

theorem filledNativeCorrectionRadialTrace_hasDerivAt_coordinates {d δ R : ℝ} {α : ℝ≥0}
    (hd0 : FilledRange d) (hd : d≤1/2) (hα1 : (α : ℝ)≤1) (hδ : 0≤δ) (hδ1 : δ≤1)
    (t0 : Ici (filledDoublingA d)) (θ0 C : ℝ) (U : FilledC2HolderJet (filledDoublingA d) α)
    (θ : AddCircle (2*Real.pi))
    (hinterior : filledDoublingA d<
      (filledPhysicalRadialCurve (filledDoublingScale d t0.val) (t0.val,θ0) θ R).1)
    (hz : holePolarPoint R 1 θ∈filledDoublingComplexEndDomain d (filledDoublingScale d t0.val) (t0.val,θ0)) :
    let k := filledDoublingScale d t0.val
    let J := filledNativeCorrectionC2Jet hd0 hd hα1 hδ hδ1 C U
    let z : filledDoublingComplexEndDomain d k (t0.val,θ0) := ⟨holePolarPoint R 1 θ,hz⟩
    HasDerivAt (filledNativeCorrectionRadialTrace hd hα1 hδ hδ1 t0 θ0 C U θ)
      (values (filledPhysicalCoordinateSource d (filledDoublingScale_pos hd0 hd t0.property) (t0.val,θ0) 1 (J.val 1)) z*
        circleCosine (2*Real.pi) 1 θ+
       values (filledPhysicalCoordinateSource d (filledDoublingScale_pos hd0 hd t0.property) (t0.val,θ0) 1 (J.val 2)) z*
        circleSine (2*Real.pi) 1 θ) R := by
  let k := filledDoublingScale d t0.val
  let J := filledNativeCorrectionC2Jet hd0 hd hα1 hδ hδ1 C U
  let curve := filledPhysicalRadialCurve k (t0.val,θ0) θ
  have hdJ := (hasFDerivAt_filledUnitHeight J 0 hinterior).comp_hasDerivAt R
    (filledPhysicalRadialCurve_hasDerivAt k (t0.val,θ0) θ R)
  have he : (fun r => filledUnitCoordinateLift J 0 0 (curve r)) =ᶠ[𝓝 R]
      filledNativeCorrectionRadialTrace hd hα1 hδ hδ1 t0 θ0 C U θ := by
    have hc := ((contDiff_filledPhysicalRadialCurve k (t0.val,θ0) θ).continuous.fst.tendsto R).eventually
      (Ioi_mem_nhds hinterior)
    filter_upwards [hc] with r hr
    change values (J.val 0) (halfLineRetraction (filledDoublingA d) (curve r).1,
      ((0+(curve r).2 : ℝ) : AddCircle (2*Real.pi)))=_
    rw [zero_add]
    exact filledNativeCorrectionC2Jet_value hd0 hd hα1 hδ hδ1 C U (curve r) hr.le
  have hn := hdJ.congr_of_eventuallyEq he.symm
  let z : filledDoublingComplexEndDomain d k (t0.val,θ0) := ⟨holePolarPoint R 1 θ,hz⟩
  have hr : halfLineRetraction (filledDoublingA d) (curve R).1=
      (filledDoublingPhysicalEndCylinderMap d k (t0.val,θ0) z).1 :=
    Subtype.ext (halfLineRetraction_eq hz)
  apply hn.congr_deriv
  simp only [realCoordinateDifferential,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
    smul_eq_mul,
    filledPhysicalCoordinateSource_values,filledUnitCoordinateLift,zero_add,pow_one]
  change values (J.val 1) (halfLineRetraction (filledDoublingA d) (curve R).1,
      ((curve R).2 : AddCircle (2*Real.pi)))*(circleCosine (2*Real.pi) 1 θ/k)+
    values (J.val 2) (halfLineRetraction (filledDoublingA d) (curve R).1,
      ((curve R).2 : AddCircle (2*Real.pi)))*(circleSine (2*Real.pi) 1 θ/k)=_
  rw [hr]
  dsimp only [J,k,z,curve,filledDoublingPhysicalEndCylinderMap,filledPhysicalRadialCurve]
  ring


end Steklov.Realization.Analytic
