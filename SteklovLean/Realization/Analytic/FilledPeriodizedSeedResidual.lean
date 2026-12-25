module

public import SteklovLean.Realization.Analytic.HoleResidualPeriodizedForcing
public import SteklovLean.Realization.Analytic.HoleSeedPeriodizedOperator
public import SteklovLean.Realization.Analytic.HoleSeedShiftedResidual

@[expose] public section

/-! The genuine periodized Poisson seed has exactly the constructed
periodized native forcing as its Jacobi residual outside every hole. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set

def filledPhysicalPeriodizedSeed {d : ℝ} (t0 : Ici (filledDoublingA d)) (θ0 R : ℝ)
    {α : ℝ≥0} (f : CircleC2Jet α) (p : ℝ×ℝ) : ℝ :=
  physicalCentrePeriodization (filledDoublingScale d t0.val) (t0.val,θ0)
    (holeCartesianFixedCutoffComplexValue R f) p

theorem filledPhysicalPeriodizedSeed_native_residual {d R : ℝ} {α : ℝ≥0}
    (hd0 : FilledRange d) (hd : d≤1/2) (t0 t : Ici (filledDoublingA d)) (θ0 θ : ℝ) (hR : 0<R)
    (f : CircleC2Jet α) (q : Source ℂ α) (hqzero : ∀ z : ℂ, 4≤‖z‖ → values q z=0)
    (hq : ∀ z∈filledDoublingComplexEndDomain d (filledDoublingScale d t0.val) (t0.val,θ0),
      R<‖z‖ → values q z=holeGlobalResidualPointValue hd0 hd t0 θ0 R f z)
    (hout : ∀ n : ℤ, R<‖(⟨filledDoublingScale d t0.val*(t.val-t0.val),
        filledDoublingScale d t0.val*(θ-θ0)⟩ : ℂ)+
        (((n : ℝ)*(2*Real.pi*filledDoublingScale d t0.val) : ℝ) : ℂ)*Complex.I‖) :
    ContDiffAt ℝ 2 (filledPhysicalPeriodizedSeed t0 θ0 R f) (t.val,θ) ∧
    filledDoublingNativeGlobalConjugatedJacobi hd0 hd (filledPhysicalPeriodizedSeed t0 θ0 R f) (t.val,θ)=
      filledPhysicalPeriodizedForcing t0 θ0 q (t,(θ : AddCircle (2*Real.pi))) := by
  let k := filledDoublingScale d t0.val
  let base := (t0.val,θ0)
  let p := (t.val,θ)
  let L := 2*Real.pi*k
  let φ : C(ℝ×ℝ,ℂ) :=
    ⟨fun x ↦ Complex.equivRealProdCLM.symm (filledDoublingCentreCoordinates k base x),
      Complex.equivRealProdCLM.symm.continuous.comp (contDiff_filledDoublingCentreCoordinates k base).continuous⟩
  have hφ : ContDiff ℝ 2 φ := Complex.equivRealProdCLM.symm.contDiff.comp
    (contDiff_filledDoublingCentreCoordinates k base)
  have hL : 0<L := mul_pos (mul_pos (by norm_num) Real.pi_pos) (filledDoublingScale_pos hd0 hd t0.property)
  obtain ⟨hc,hs,hJ⟩ := holeCartesianFixedCutoff_periodized_native hd0 hd hL hR f φ hφ p hout
  have hterm (n : ℤ) : filledDoublingNativeGlobalConjugatedJacobi hd0 hd
      (fun x ↦ holeCartesianFixedCutoffComplexValue R f (φ x+(((n : ℝ)*L : ℝ) : ℂ)*Complex.I)) p=
      holeGlobalResidualPointValue hd0 hd t0 θ0 R f (φ p+(((n : ℝ)*L : ℝ) : ℂ)*Complex.I) := by
    let c := (n : ℝ)*(2*Real.pi)
    have hz : φ p+(((n : ℝ)*L : ℝ) : ℂ)*Complex.I=
        (⟨k*(p.1-t0.val),k*(p.2+c-θ0)⟩ : ℂ) := by
      apply Complex.ext <;> change _ = _ <;> simp [φ,filledDoublingCentreCoordinates,L,c,base] <;> ring
    have he : (fun x ↦ holeCartesianFixedCutoffComplexValue R f (φ x+(((n : ℝ)*L : ℝ) : ℂ)*Complex.I))=
        (fun x ↦ holeCartesianFixedCutoffValue R f.val.1 (filledDoublingCentreCoordinates k base (x.1,x.2+c))) := by
      funext x
      apply congrArg (holeCartesianFixedCutoffValue R f.val.1)
      apply Prod.ext <;> change _ = _ <;> simp [φ,filledDoublingCentreCoordinates,L,c,base] <;> ring
    rw [he,hz]
    exact holeGlobalResidualPointValue_shifted_seed hd0 hd t0 θ0 hR f p c (by rw [← hz]; exact hout n)
  obtain ⟨_,hF⟩ := filledPhysicalPeriodizedForcing_native_sum hd0 hd t0 t θ0 θ f q hqzero hq hout
  exact ⟨hc,hJ.trans ((tsum_congr hterm).trans hF.symm)⟩


def filledPhysicalQuotientSeed {d : ℝ} (t0 : Ici (filledDoublingA d)) (θ0 R : ℝ)
    {α : ℝ≥0} (f : CircleC2Jet α) (p : FilledCylinder (filledDoublingA d)) : ℝ :=
  physicalCentreQuotientPeriodization (filledDoublingScale d t0.val) (t0.val,θ0)
    (holeCartesianFixedCutoffComplexValue R f) (p.1.val,p.2)

@[simp] theorem filledPhysicalQuotientSeed_real {d : ℝ}
    (t0 t : Ici (filledDoublingA d)) (θ0 R θ : ℝ) {α : ℝ≥0} (f : CircleC2Jet α) :
    filledPhysicalQuotientSeed t0 θ0 R f (t,(θ : AddCircle (2*Real.pi)))=
      filledPhysicalPeriodizedSeed t0 θ0 R f (t.val,θ) := rfl

end Steklov.Realization.Analytic
