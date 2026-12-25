module

public import SteklovLean.Realization.Finite.GraphHeightSecondGeometry

@[expose] public section

/-! Lipschitz dependence of the Euclidean graph trace on bounded two-jets. -/
noncomputable section
set_option autoImplicit false
open Set Metric
open scoped ContDiff NNReal
namespace SteklovLean.Realization.Finite

/-- Cartesian slope and symmetric Hessian entries of a height graph. -/
abbrev GraphCurvatureJet := ℝ × ℝ × ℝ × ℝ × ℝ

def graphCurvatureJetTrace (v : GraphCurvatureJet) : ℝ :=
  ((1+v.2.1^2)*v.2.2.1 - 2*v.1*v.2.1*v.2.2.2.1 +
    (1+v.1^2)*v.2.2.2.2) / (Real.sqrt (1+v.1^2+v.2.1^2))^3

def heightGraphCurvatureJet (f : ℂ → ℝ) (z : ℂ) : GraphCurvatureJet :=
  (fderiv ℝ f z 1, fderiv ℝ f z Complex.I,
    fderiv ℝ (fderiv ℝ f) z 1 1, fderiv ℝ (fderiv ℝ f) z 1 Complex.I,
    fderiv ℝ (fderiv ℝ f) z Complex.I Complex.I)


theorem heightGraphMeanCurvatureTrace_eq_jet
    {f : ℂ → ℝ} {s : Set ℂ} (hs : IsOpen s) (hf : ContDiffOn ℝ ∞ f s)
    {z : ℂ} (hz : z ∈ s) :
    heightGraphMeanCurvatureTrace f z = graphCurvatureJetTrace (heightGraphCurvatureJet f z) := by
  rw [heightGraphMeanCurvatureTrace_formula hs hf hz]
  have hn : ‖heightGraphNormal (fderiv ℝ f z)‖ =
      Real.sqrt (1+(fderiv ℝ f z 1)^2+(fderiv ℝ f z Complex.I)^2) := by
    rw [← heightGraphNormal_norm_sq, Real.sqrt_sq (norm_nonneg _)]
  rw [hn]
  rfl


/-- Rescale the Hessian entries of a jet without changing its slope. -/
def graphCurvatureJetHessianScale (r : ℝ) (v : GraphCurvatureJet) : GraphCurvatureJet :=
  (v.1, v.2.1, r*v.2.2.1, r*v.2.2.2.1, r*v.2.2.2.2)

theorem graphCurvatureJetTrace_hessianScale (r : ℝ) (v : GraphCurvatureJet) :
    graphCurvatureJetTrace (graphCurvatureJetHessianScale r v) =
      r * graphCurvatureJetTrace v := by
  unfold graphCurvatureJetTrace graphCurvatureJetHessianScale
  dsimp
  ring


end SteklovLean.Realization.Finite


