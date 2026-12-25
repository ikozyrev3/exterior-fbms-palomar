module

public import SteklovLean.Realization.Analytic.NeckFlatBoundaryCorrection
public import SteklovLean.Realization.Analytic.NeckFlatDirichletMaximum
public import SteklovLean.Realization.Analytic.NeckWholeLineFlatGreen

@[expose] public section

/-! Actual zero-boundary flat inverse obtained by correcting the whole-line Green integral. -/
noncomputable section
open scoped BoundedContinuousFunction
namespace Steklov.Realization.Analytic.Neck
open Set

def finiteFlatGreen (k S : ℝ) (q : ℝ →ᵇ ℝ) (s : ℝ) : ℝ :=
  wholeLineFlatGreen k q s-flatBoundaryCorrection k S
    (wholeLineFlatGreen k q (-S)) (wholeLineFlatGreen k q S) s

def finiteFlatGreenFirst (k S : ℝ) (q : ℝ →ᵇ ℝ) (s : ℝ) : ℝ :=
  wholeLineFlatGreenFirst k q s-flatBoundaryCorrectionFirst k S
    (wholeLineFlatGreen k q (-S)) (wholeLineFlatGreen k q S) s

theorem hasDerivAt_finiteFlatGreen {k : ℝ} (hk : 0 < k) (S : ℝ) (q : ℝ →ᵇ ℝ) (s : ℝ) :
    HasDerivAt (finiteFlatGreen k S q) (finiteFlatGreenFirst k S q s) s :=
  (hasDerivAt_wholeLineFlatGreen hk q s).sub (hasDerivAt_flatBoundaryCorrection _ _ _ _ _)

theorem hasDerivAt_finiteFlatGreenFirst {k : ℝ} (hk : 0 < k) (S : ℝ) (q : ℝ →ᵇ ℝ) (s : ℝ) :
    HasDerivAt (finiteFlatGreenFirst k S q) (q s+k^2*finiteFlatGreen k S q s) s := by
  apply ((hasDerivAt_wholeLineFlatGreenFirst hk q s).sub
    (hasDerivAt_flatBoundaryCorrectionFirst _ _ _ _ _)).congr_deriv
  dsimp [finiteFlatGreen]
  ring

theorem finiteFlatGreen_equation {k : ℝ} (hk : 0 < k) (S : ℝ) (q : ℝ →ᵇ ℝ) (s : ℝ) :
    deriv (deriv (finiteFlatGreen k S q)) s-k^2*finiteFlatGreen k S q s = q s := by
  have he : deriv (finiteFlatGreen k S q) = finiteFlatGreenFirst k S q :=
    funext fun t => (hasDerivAt_finiteFlatGreen hk S q t).deriv
  rw [he,(hasDerivAt_finiteFlatGreenFirst hk S q s).deriv]
  ring

theorem contDiff_two_finiteFlatGreen {k : ℝ} (hk : 0 < k) (S : ℝ) (q : ℝ →ᵇ ℝ) :
    ContDiff ℝ 2 (finiteFlatGreen k S q) :=
  (contDiff_two_wholeLineFlatGreen hk q).sub (contDiff_flatBoundaryCorrection _ _ _ _)

theorem finiteFlatGreen_left {k S : ℝ} (hk : 0 < k) (hS : 0 < S) (q : ℝ →ᵇ ℝ) :
    finiteFlatGreen k S q (-S) = 0 := by
  unfold finiteFlatGreen
  rw [flatBoundaryCorrection_left hk hS,sub_self]

theorem finiteFlatGreen_right {k S : ℝ} (hk : 0 < k) (hS : 0 < S) (q : ℝ →ᵇ ℝ) :
    finiteFlatGreen k S q S = 0 := by
  unfold finiteFlatGreen
  rw [flatBoundaryCorrection_right hk hS,sub_self]


theorem finiteFlatGreen_unique {k S : ℝ} (hk : 0 < k) (hS : 0 < S) (q : ℝ →ᵇ ℝ)
    {u : ℝ → ℝ} (hu : ContDiff ℝ 2 u)
    (heq : ∀ t ∈ Ioo (-S) S, deriv (deriv u) t-k^2*u t = q t)
    (hleft : u (-S) = 0) (hright : u S = 0) (s : ℝ) (hs : s ∈ Icc (-S) S) :
    u s = finiteFlatGreen k S q s := by
  have hv := contDiff_two_finiteFlatGreen hk S q
  have hd : deriv (u-finiteFlatGreen k S q) = deriv u-deriv (finiteFlatGreen k S q) :=
    funext fun t => deriv_sub (hu.differentiable (by norm_num) t) (hv.differentiable (by norm_num) t)
  have hdd (t : ℝ) : deriv (deriv (u-finiteFlatGreen k S q)) t =
      deriv (deriv u) t-deriv (deriv (finiteFlatGreen k S q)) t := by
    rw [hd]
    exact deriv_sub (hu.differentiable_deriv_two t) (hv.differentiable_deriv_two t)
  have hz := flat_zero_dirichlet_eq_zero hk hS (hu.continuous.sub hv.continuous).continuousOn
    (u := u-finiteFlatGreen k S q)
    (fun t ht => by
      rw [hdd]
      change deriv (deriv u) t-deriv (deriv (finiteFlatGreen k S q)) t-
        k^2*(u t-finiteFlatGreen k S q t) = 0
      linarith [heq t ht,finiteFlatGreen_equation hk S q t])
    (by change u (-S)-finiteFlatGreen k S q (-S) = 0; rw [hleft,finiteFlatGreen_left hk hS q,sub_self])
    (by change u S-finiteFlatGreen k S q S = 0; rw [hright,finiteFlatGreen_right hk hS q,sub_self]) s hs
  exact sub_eq_zero.mp hz

end Steklov.Realization.Analytic.Neck
