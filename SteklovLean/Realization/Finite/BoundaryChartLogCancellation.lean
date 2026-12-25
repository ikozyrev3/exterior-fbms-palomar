module

public import Mathlib.Analysis.Calculus.FDeriv.WithLp
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.LinearAlgebra.Complex.Determinant
public import Mathlib.Order.KonigLemma
public import Mathlib.RingTheory.Complex
public import SteklovLean.Realization.Finite.ArticleAnnulusChord
public import SteklovLean.Realization.Finite.NativeFiniteBoundaryQuadratic

@[expose] public section

noncomputable section
set_option maxHeartbeats 3500000
open Set Filter Asymptotics
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite


/-- Exact chord decomposition at a native parameter point, with horizontal
radius and height taken from the literal marked spherical graph chart. -/
theorem nativeBoundary_log_chord_decomposition {c : ℝ}
    (hc : 0 < c) (hc1 : c < 1) (θ : ℝ) (w : ℝ × ℝ)
    (hnear : ‖(articleAnnulusHalfCenterFrame c θ 0).symm
      (annulusPosition c (Real.artanh c+w.1) (θ+w.2)) - sphereChartXAxis‖ < 1/4)
    (hne : articleHorizontalProjection (articleAnnulusVerticalParam c θ)
      (Real.artanh c+w.1,θ+w.2) ≠ 0) :
    let q := (Real.artanh c+w.1,θ+w.2)
    let x := articleHorizontalProjection (articleAnnulusVerticalParam c θ) q
    let z := (articleActualAnnulusChart c θ 0 q.1 q.2).ofLp 2
    Real.log ‖annulusPosition c q.1 q.2 -
      articleAnnulusBoundaryCenter c (θ : Real.Angle)‖ =
      Real.log (Real.sqrt (x.1^2+x.2^2)) +
      (1/2 : ℝ)*Real.log (1+(z/Real.sqrt (x.1^2+x.2^2))^2) -
      (1/2 : ℝ)*Real.log (nativeBoundaryVerticalDenom c θ w) := by
  let q : ℝ × ℝ := (Real.artanh c+w.1,θ+w.2)
  let x := articleHorizontalProjection (articleAnnulusVerticalParam c θ) q
  let g : (ℝ × ℝ) × (ℝ × ℝ) → ℝ × ℝ := fun _ => q
  have hp : articleJointHorizontalProjection ((c,θ),g ((c,θ),x)) = x := by
    rfl
  have ht := articleHorizontalInverse_log_chord_decomposition hc hc1 g x hne hp hnear
  simpa [g,x,q,nativeBoundaryVerticalDenom,articleHorizontalChartFactor] using ht

end SteklovLean.Realization.Finite


