module

public import SteklovLean.Realization.Analytic.FilledDoublingGlobalJacobi
public import SteklovLean.Realization.Analytic.FilledDoublingGlobalLogWeight
public import SteklovLean.Realization.Analytic.LocalSecondConjugation

@[expose] public section

/-! Exact native conjugation coefficients at every radius, including the
interpolation region of the genuine global article weight. -/
noncomputable section
open scoped ContDiff
namespace Steklov.Realization.Analytic
open Neck

theorem filledDoublingNative_exponential_conjugation {d : ℝ} (hd0 : FilledRange d) (hd : d≤1/2)
    {u : (ℝ × ℝ) → ℝ} {ψ : ℝ → ℝ} (p : ℝ × ℝ)
    (hu : ContDiffAt ℝ 2 u p) (hψ : ContDiffAt ℝ 2 ψ p.1) :
    (filledDoublingScale d p.1)^2*(Real.exp (-ψ p.1)*filledDoublingNativeScalarJacobi hd0 hd
      (fun q => Real.exp (ψ q.1)*u q) p)=
      deriv (fun s => deriv (fun t => u (t,p.2)) s) p.1+
      deriv (fun φ => deriv (fun θ => u (p.1,θ)) φ) p.2+
      2*deriv ψ p.1*deriv (fun t => u (t,p.2)) p.1+
      (deriv (deriv ψ) p.1+(deriv ψ p.1)^2+2*neckPotential p.1)*u p := by
  have hv : ContDiffAt ℝ 2 (fun q : ℝ × ℝ => Real.exp (ψ q.1)*u q) p :=
    ((hψ.comp p contDiffAt_fst).exp).mul hu
  have hn := filledDoublingNativeScalarJacobi_eq_cylinder hd0 hd p hv
  have hur : ContDiffAt ℝ 2 (fun t => u (t,p.2)) p.1 :=
    hu.comp p.1 (contDiffAt_id.prodMk contDiffAt_const)
  have hua : ContDiffAt ℝ 2 (fun θ => u (p.1,θ)) p.2 :=
    hu.comp p.2 (contDiffAt_const.prodMk contDiffAt_id)
  have hr := exponential_second_conjugation_contDiffAt hψ hur
  have ha := exponential_second_conjugation_contDiffAt (contDiffAt_const (c := ψ p.1)) hua
  have hconst : deriv (fun _ : ℝ => ψ p.1)=(fun _ : ℝ => 0) := funext (fun t => deriv_const t _)
  simp only [hconst,deriv_const,zero_mul,zero_add,zero_pow (by norm_num : (2 : ℕ)≠0)] at ha
  have hc : Real.exp (-ψ p.1)*Real.exp (ψ p.1)=1 := by rw [← Real.exp_add]; simp
  unfold rotationalCylinderJacobi at hn
  linear_combination Real.exp (-ψ p.1)*hn+hr+ha+(2*neckPotential p.1*u p)*hc

def filledDoublingGlobalDrift (d t : ℝ) : ℝ := 2*deriv (filledDoublingGlobalLogWeight d) t

def filledDoublingGlobalPotential (d t : ℝ) : ℝ :=
  deriv (deriv (filledDoublingGlobalLogWeight d)) t+
    (deriv (filledDoublingGlobalLogWeight d) t)^2+2*neckPotential t

theorem filledDoublingNativeGlobalConjugatedJacobi_formula {d : ℝ} (hd0 : FilledRange d) (hd : d≤1/2)
    {u : (ℝ × ℝ) → ℝ} (p : ℝ × ℝ) (hu : ContDiffAt ℝ 2 u p) :
    (filledDoublingScale d p.1)^2*filledDoublingNativeGlobalConjugatedJacobi hd0 hd u p=
      deriv (fun s => deriv (fun t => u (t,p.2)) s) p.1+
      deriv (fun φ => deriv (fun θ => u (p.1,θ)) φ) p.2+
      filledDoublingGlobalDrift d p.1*deriv (fun t => u (t,p.2)) p.1+
      filledDoublingGlobalPotential d p.1*u p := by
  have he : (fun q => u q/filledDoublingArticleOmega d q)=
      (fun q => Real.exp (filledDoublingGlobalLogWeight d q.1)*u q) := by
    funext q
    rw [filledDoublingArticleOmega_eq_exp_globalLogWeight hd0 hd]
    simp [Real.exp_neg,div_eq_mul_inv,mul_comm]
  unfold filledDoublingNativeGlobalConjugatedJacobi
  rw [he,filledDoublingArticleOmega_eq_exp_globalLogWeight hd0 hd]
  exact filledDoublingNative_exponential_conjugation hd0 hd p hu
    (((contDiff_filledDoublingGlobalLogWeight hd0 hd).of_le (by simp)).contDiffAt)

theorem contDiff_filledDoublingGlobalDrift {d : ℝ} (hd0 : FilledRange d) (hd : d≤1/2) :
    ContDiff ℝ ∞ (filledDoublingGlobalDrift d) := by
  exact contDiff_const.mul (contDiff_infty_iff_deriv.mp
    (contDiff_filledDoublingGlobalLogWeight hd0 hd)).2

theorem contDiff_filledDoublingGlobalPotential {d : ℝ} (hd0 : FilledRange d) (hd : d≤1/2) :
    ContDiff ℝ ∞ (filledDoublingGlobalPotential d) := by
  have h1 := (contDiff_infty_iff_deriv.mp (contDiff_filledDoublingGlobalLogWeight hd0 hd)).2
  have h2 := (contDiff_infty_iff_deriv.mp h1).2
  have hq : ContDiff ℝ ∞ neckPotential := by
    unfold neckPotential zeroField
    simp only [Real.tanh_eq_sinh_div_cosh]
    exact contDiff_const.sub ((Real.contDiff_sinh.div Real.contDiff_cosh
      (fun t => (Real.cosh_pos t).ne')).pow 2)
  exact (h2.add (h1.pow 2)).add (contDiff_const.mul hq)

end Steklov.Realization.Analytic
