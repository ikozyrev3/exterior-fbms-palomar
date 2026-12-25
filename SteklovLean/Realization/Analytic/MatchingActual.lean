module

public import Mathlib
public import Mathlib.Analysis.Calculus.DifferentialForm.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.ConvergenceOnBall
public import Mathlib.Data.Prod.Lex
public import Mathlib.Data.Sym.Card
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import Mathlib.Geometry.Manifold.SmoothApprox
public import Mathlib.Topology.Subpath
public import SteklovLean.Realization.Finite.ArticleFullGapLower

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace SteklovLean.Realization.Finite.AnnulusGraph
end SteklovLean.Realization.Finite.AnnulusGraph
namespace SteklovLean.Realization.Finite.BridgeCurvature
end SteklovLean.Realization.Finite.BridgeCurvature
namespace SteklovLean.Realization.Finite.BridgeTail
end SteklovLean.Realization.Finite.BridgeTail
namespace SteklovLean.Realization.Finite.ForceBallField
end SteklovLean.Realization.Finite.ForceBallField
namespace SteklovLean.Realization.Finite.InitialError
end SteklovLean.Realization.Finite.InitialError

@[expose] public section

/-! **prop:operator, the matching ring of the actual constructions.** On the part `√τ < r ≤ 3 √τ` of the matching ring, where the bridge tail is blended with the
plateau, the graphs used in the doubling and in the stacking satisfy the comparison with the reference neck, with the error `C 𝔯`. -/
noncomputable section
open Set Filter Metric Function
open scoped Topology ContDiff
namespace Steklov.Realization.Analytic.Jets
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.ScaledHolder SteklovLean.Realization.Finite.BridgeCurvature
open SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.BridgeTail SteklovLean.Realization.Finite.InitialError
open SteklovLean.Realization.Finite.AnnulusGraph SteklovLean.Realization.Finite.ForceBallField
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false


theorem fullGapEstimate_mono {K K' t a b c α : ℝ} {v : ℝ × ℝ → ℝ} (h : K ≤ K') (hp : 0 < a) (m : fullGapEstimate K t a b c α v) :
    fullGapEstimate K' t a b c α v := fun r hr => ⟨(m r hr).1, (m r hr).2.trans (by gcongr)⟩


end Steklov.Realization.Analytic.Jets
