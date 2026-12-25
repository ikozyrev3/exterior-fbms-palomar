module

public import SteklovLean.Realization.Analytic.HalfBoundaryLiftLinearMap

@[expose] public section

/-! The canonical linear lift for original half data has the actual closed
Neumann differential at both nearcut straight sides, including corners. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set
local instance localInstance_09ad9ceb_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩
section
variable {d δ R : ℝ} {α : ℝ≥0} (hd0 : FilledPole d) (hd : d≤1/2)
    (t : Ici (filledDoublingA d)) (θ0 : ℝ) (hcentre : t.val=filledDoublingA d)
    (hR : 0<R) (hR1 : R≤1) (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1)
    (hδ : 0<δ) (hδ1 : δ<1)


def halfDataLiftValue (f : HalfMeanZeroC2Jet α) : (ℝ×ℝ)→ℝ :=
  halfBoundaryLiftValue hd0 hd t θ0 hcentre hR hR1 hα hα1 hδ hδ1 (halfMeanZeroC2ExtensionCLM α f)

theorem halfDataLiftLinearMap_real (f : HalfMeanZeroC2Jet α)
    (s : Ici (filledDoublingA d)) (θ : ℝ) :
    halfDataLiftLinearMap hd0 hd t θ0 hcentre hR hR1 hα hα1 hδ hδ1 f
      (s,(θ : AddCircle (2*Real.pi)))=
      halfDataLiftValue hd0 hd t θ0 hcentre hR hR1 hα hα1 hδ hδ1 f (s.val,θ) :=
  halfBoundaryLiftLinearMap_real hd0 hd t θ0 hcentre hR hR1 hα hα1 hδ hδ1 _ s θ

theorem halfDataLiftValue_homogeneous (f : HalfMeanZeroC2Jet α)
    (s : Ici (filledDoublingA d)) (θ : ℝ) (hs : filledDoublingA d<s.val)
    (hout : ∀ n : ℤ, R<‖(⟨filledDoublingScale d t.val*(s.val-t.val),
      filledDoublingScale d t.val*(θ-θ0)⟩ : ℂ)+
      (((n : ℝ)*(2*Real.pi*filledDoublingScale d t.val) : ℝ) : ℂ)*Complex.I‖) :
    ContDiffAt ℝ 2 (halfDataLiftValue hd0 hd t θ0 hcentre hR hR1 hα hα1 hδ hδ1 f) (s.val,θ) ∧
    filledDoublingNativeGlobalConjugatedJacobi hd0.le hd
      (halfDataLiftValue hd0 hd t θ0 hcentre hR hR1 hα hα1 hδ hδ1 f) (s.val,θ)=0 :=
  halfBoundaryLiftValue_homogeneous hd0 hd t θ0 hcentre hR hR1 hα hα1 hδ hδ1 _ s θ hs hout


end
end Steklov.Realization.Analytic
