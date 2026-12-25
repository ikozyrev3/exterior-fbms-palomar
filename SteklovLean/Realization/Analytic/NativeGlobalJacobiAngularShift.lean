module

public import SteklovLean.Realization.Analytic.FilledDoublingGlobalJacobiFormula

@[expose] public section

/-! Exact angular translation invariance of the genuine global operator. -/
noncomputable section
namespace Steklov.Realization.Analytic
open Neck

theorem filledDoublingNativeGlobalConjugatedJacobi_angular_shift {d : ℝ}
    (hd0 : FilledRange d) (hd : d≤1/2) (u : (ℝ×ℝ)→ℝ) (p : ℝ×ℝ) (c : ℝ)
    (hu : ContDiffAt ℝ 2 u (p.1,p.2+c)) :
    filledDoublingNativeGlobalConjugatedJacobi hd0 hd (fun q ↦ u (q.1,q.2+c)) p=
      filledDoublingNativeGlobalConjugatedJacobi hd0 hd u (p.1,p.2+c) := by
  have hs : ContDiffAt ℝ 2 (fun q : ℝ×ℝ ↦ u (q.1,q.2+c)) p :=
    hu.comp p (contDiffAt_fst.prodMk (contDiffAt_snd.add contDiffAt_const))
  have h1 := filledDoublingNativeGlobalConjugatedJacobi_formula hd0 hd p hs
  have h2 := filledDoublingNativeGlobalConjugatedJacobi_formula hd0 hd (p.1,p.2+c) hu
  dsimp only at h1 h2
  have ha (x : ℝ) : deriv (fun θ ↦ u (p.1,θ+c)) x=
      deriv (fun θ ↦ u (p.1,θ)) (x+c) :=
    deriv_comp_add_const (fun θ ↦ u (p.1,θ)) c x
  have hsecond : deriv (fun φ ↦ deriv (fun θ ↦ u (p.1,θ+c)) φ) p.2=
      deriv (deriv (fun θ ↦ u (p.1,θ))) (p.2+c) := by
    simp_rw [ha]
    exact deriv_comp_add_const (deriv (fun θ ↦ u (p.1,θ))) c p.2
  rw [hsecond] at h1
  exact mul_left_cancel₀ (sq_pos_of_pos (filledDoublingScale_pos_all hd0 hd p.1)).ne'
    (h1.trans h2.symm)

end Steklov.Realization.Analytic
