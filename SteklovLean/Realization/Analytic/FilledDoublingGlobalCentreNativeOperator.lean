module

public import SteklovLean.Realization.Analytic.AffineSecondDerivativeScaling
public import SteklovLean.Realization.Analytic.FilledDoublingCentreNativeOperator
public import SteklovLean.Realization.Analytic.FilledDoublingGlobalJacobiFormula

@[expose] public section

/-! Exact global article operator under physical affine centre scaling. -/
noncomputable section
namespace Steklov.Realization.Analytic
open Neck

def filledDoublingCentreGlobalFlatOperator (d k : ℝ) (base : ℝ × ℝ)
    (u : (ℝ × ℝ) → ℝ) (p : ℝ × ℝ) : ℝ :=
  let z := filledDoublingCentreCoordinates k base p
  deriv (fun s => deriv (fun r => u (r,z.2)) s) z.1+
    deriv (fun φ => deriv (fun θ => u (z.1,θ)) φ) z.2+
    (filledDoublingGlobalDrift d p.1/k)*deriv (fun r => u (r,z.2)) z.1+
    (filledDoublingGlobalPotential d p.1/k^2)*u z

theorem filledDoublingCentreGlobalNativeOperator_formula {d k : ℝ} (hd0 : FilledRange d) (hd : d≤1/2)
    (hk : 0<k) (base p : ℝ × ℝ) {u : (ℝ × ℝ) → ℝ}
    (hu : ContDiffAt ℝ 2 u (filledDoublingCentreCoordinates k base p)) :
    (filledDoublingScale d p.1/k)^2*
      filledDoublingNativeGlobalConjugatedJacobi hd0 hd
        (fun q => u (filledDoublingCentreCoordinates k base q)) p=
      filledDoublingCentreGlobalFlatOperator d k base u p := by
  let z := filledDoublingCentreCoordinates k base p
  have hv : ContDiffAt ℝ 2 (fun q => u (filledDoublingCentreCoordinates k base q)) p :=
    hu.comp p (contDiff_filledDoublingCentreCoordinates k base).contDiffAt
  have hux : ContDiffAt ℝ 2 (fun x => u (x,z.2)) z.1 :=
    hu.comp z.1 (contDiffAt_id.prodMk contDiffAt_const)
  have huy : ContDiffAt ℝ 2 (fun y => u (z.1,y)) z.2 :=
    hu.comp z.2 (contDiffAt_const.prodMk contDiffAt_id)
  have hr := second_deriv_affine_scale (k := k) (a := base.1) (x := p.1) hux
  have ha := second_deriv_affine_scale (k := k) (a := base.2) (x := p.2) huy
  have hfirst := deriv_affine_scale (k := k) (a := base.1) (x := p.1)
    (hux.differentiableAt (by norm_num))
  have hn := filledDoublingNativeGlobalConjugatedJacobi_formula hd0 hd p hv
  change (filledDoublingScale d p.1)^2*filledDoublingNativeGlobalConjugatedJacobi hd0 hd
      (fun q => u (filledDoublingCentreCoordinates k base q)) p=
    deriv (fun s => deriv (fun r => u (k*(r-base.1),z.2)) s) p.1+
    deriv (fun φ => deriv (fun θ => u (z.1,k*(θ-base.2))) φ) p.2+
    filledDoublingGlobalDrift d p.1*deriv (fun r => u (k*(r-base.1),z.2)) p.1+
    filledDoublingGlobalPotential d p.1*u z at hn
  rw [hr,ha,hfirst] at hn
  unfold filledDoublingCentreGlobalFlatOperator
  change _=deriv (fun s => deriv (fun r => u (r,z.2)) s) z.1+
    deriv (fun φ => deriv (fun θ => u (z.1,θ)) φ) z.2+
    (filledDoublingGlobalDrift d p.1/k)*deriv (fun r => u (r,z.2)) z.1+
    (filledDoublingGlobalPotential d p.1/k^2)*u z
  dsimp only [z,filledDoublingCentreCoordinates] at hn ⊢
  field_simp [hk.ne']
  linear_combination hn

end Steklov.Realization.Analytic
