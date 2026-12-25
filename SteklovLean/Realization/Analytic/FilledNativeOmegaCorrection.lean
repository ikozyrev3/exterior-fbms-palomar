module

public import SteklovLean.Realization.Analytic.FilledDoublingGlobalJacobi
public import SteklovLean.Realization.Analytic.FilledPeriodizedCylinderCorrection
public import SteklovLean.Realization.Analytic.FilledWeightedNativeJacobi

@[expose] public section

/-! Undoing the actual Omega conjugation of the cylindrical correction. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set

theorem filledDoublingNativeGlobalConjugatedJacobi_omega_mul {d : ℝ}
    (hd0 : FilledRange d) (hd : d≤1/2) (w : (ℝ×ℝ)→ℝ) (p : ℝ×ℝ) :
    filledDoublingNativeGlobalConjugatedJacobi hd0 hd
      (fun q ↦ filledDoublingArticleOmega d q*w q) p=
      filledDoublingArticleOmega d p*filledDoublingNativeScalarJacobi hd0 hd w p := by
  unfold filledDoublingNativeGlobalConjugatedJacobi
  have he : (fun q ↦ filledDoublingArticleOmega d q*w q/filledDoublingArticleOmega d q)=w := by
    funext q
    exact mul_div_cancel_left₀ _ (filledDoublingArticleOmega_pos hd0 hd q).ne'
  rw [he]

def filledNativeOmegaCorrection {d δ : ℝ} {α : ℝ≥0}
    (hd : d≤1/2) (hα1 : (α : ℝ)≤1) (hδ : 0≤δ) (hδ1 : δ≤1)
    (C : ℝ) (U : FilledC2HolderJet (filledDoublingA d) α) (p : ℝ×ℝ) : ℝ :=
  filledDoublingArticleOmega d p*
    filledUnitCoordinateLift (filledCylinderEndC2Jet hα1 (filledDoublingA_nonneg hd) hδ hδ1 C U) 0 0 p

theorem contDiffAt_filledNativeOmegaCorrection {d δ : ℝ} {α : ℝ≥0}
    (hd0 : FilledRange d) (hd : d≤1/2) (hα1 : (α : ℝ)≤1) (hδ : 0≤δ) (hδ1 : δ≤1)
    (C : ℝ) (U : FilledC2HolderJet (filledDoublingA d) α) (p : ℝ×ℝ)
    (hp : filledDoublingA d<p.1) :
    ContDiffAt ℝ 2 (filledNativeOmegaCorrection hd hα1 hδ hδ1 C U) p :=
  (((contDiff_filledDoublingArticleOmega hd0 hd).of_le (by simp)).contDiffAt).mul
    (contDiffAt_filledUnitHeight _ 0 hp)

theorem filledNativeOmegaCorrection_native {d δ : ℝ} {α : ℝ≥0}
    (hd0 : FilledRange d) (hd : d≤1/2) (hα1 : (α : ℝ)≤1) (hδ : 0≤δ) (hδ1 : δ≤1)
    (C : ℝ) (U : FilledC2HolderJet (filledDoublingA d) α)
    (F : FilledCylinder (filledDoublingA d) → ℝ)
    (hP : ∀ s, filledWeightedEndJacobi δ C U s=filledNativeToCylinderFactor d s.1.val*F s)
    (p : ℝ×ℝ) (hp : filledDoublingA d<p.1) :
    filledDoublingNativeGlobalConjugatedJacobi hd0 hd
      (filledNativeOmegaCorrection hd hα1 hδ hδ1 C U) p=
      F (halfLineRetraction (filledDoublingA d) p.1,(p.2 : AddCircle (2*Real.pi))) := by
  let E := filledCylinderEndC2Jet hα1 (filledDoublingA_nonneg hd) hδ hδ1 C U
  have hj := filledWeightedEnd_nativeJacobi_eq hd0 hd hα1 hδ hδ1 C U 0 hp
  simp only [zero_add] at hj
  rw [hP,halfLineRetraction_eq hp.le] at hj
  change (filledDoublingScale d p.1)^2*
    filledDoublingNativeScalarJacobi hd0 hd (filledUnitCoordinateLift E 0 0) p=_ at hj
  unfold filledNativeOmegaCorrection
  rw [filledDoublingNativeGlobalConjugatedJacobi_omega_mul]
  apply mul_left_cancel₀ (sq_pos_of_pos (filledDoublingScale_pos_all hd0 hd p.1)).ne'
  calc
    _ = filledDoublingArticleOmega d p*((filledDoublingScale d p.1)^2*
        filledDoublingNativeScalarJacobi hd0 hd (filledUnitCoordinateLift E 0 0) p) := by ring
    _ = _ := by
      rw [hj,filledNativeToCylinderFactor_eq hd0 hd p.1 p.2]
      field_simp [(filledDoublingArticleOmega_pos hd0 hd p).ne']

theorem exists_filledPeriodizedNativeCorrection {d δ : ℝ} {α : ℝ≥0}
    (hd0 : FilledPole d) (hd : d≤1/2) (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1)
    (hδ : 0<δ) (hδ1 : δ<1) (t0 : Ici (filledDoublingA d)) (θ0 : ℝ)
    (q : Source ℂ α) (hq : ∀ z, 4≤‖z‖ → values q z=0) :
    ∃ (G : Source (FilledCylinder (filledDoublingA d)) α) (C : ℝ)
      (U : FilledC2HolderJet (filledDoublingA d) α),
      (∀ p, values G p=Real.exp (δ*p.1.val)*filledNativeToCylinderFactor d p.1.val*
        filledPhysicalPeriodizedForcing t0 θ0 q p) ∧
      HasCompactSupport (fun p ↦ values G p) ∧
      (∀ θ, filledWeightedEndRobin (filledDoublingC d) δ C U θ=0) ∧
      (∀ p, filledDoublingA d<p.1 →
        ContDiffAt ℝ 2 (filledNativeOmegaCorrection hd hα1.le hδ.le hδ1.le C U) p ∧
        filledDoublingNativeGlobalConjugatedJacobi hd0.le hd
          (filledNativeOmegaCorrection hd hα1.le hδ.le hδ1.le C U) p=
          filledPhysicalPeriodizedForcing t0 θ0 q
            (halfLineRetraction (filledDoublingA d) p.1,(p.2 : AddCircle (2*Real.pi)))) ∧
      (∀ p, |Real.exp (δ*p.1.val)*(filledWeightedEndValue δ C U p-C)|≤‖U.val 0‖) ∧
      |C|+‖U‖≤filledCylinderCompleteC2Constant α δ*(1+|d|⁻¹)*
        (‖values G‖+(nnHolderNorm α (values G) : ℝ)) := by
  obtain ⟨G,C,U,hG,hcompact,hP,hR,hdecay,hn⟩ :=
    exists_filledPeriodizedCylinderCorrection hd0 hd hα hα1 hδ hδ1 t0 θ0 q hq
  refine ⟨G,C,U,hG,hcompact,hR,?_,hdecay,hn⟩
  intro p hp
  exact ⟨contDiffAt_filledNativeOmegaCorrection hd0.le hd hα1.le hδ.le hδ1.le C U p hp,
    filledNativeOmegaCorrection_native hd0.le hd hα1.le hδ.le hδ1.le C U _ hP p hp⟩

end Steklov.Realization.Analytic
