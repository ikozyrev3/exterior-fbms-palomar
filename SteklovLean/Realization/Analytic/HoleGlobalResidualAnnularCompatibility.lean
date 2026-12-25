module

public import SteklovLean.Realization.Analytic.HoleGlobalUnnormalizedResidualSource

@[expose] public section

/-! Exact overlap compatibility of actual residual Sources, including the
inner cut circle where the local Cartesian C2 reading is not invoked. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck MeasureTheory Set
local instance localInstance_4c58fac5_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩

theorem holeGlobalUnnormalizedResidualSource_compatible {d R s1 s2 : ℝ} (hd0 : FilledRange d) (hd : d≤1/2)
    (t : Ici (filledDoublingA d)) (θ0 : ℝ) (hR : 0<R) (hs1 : R≤s1) (hs2 : R≤s2)
    (h1 : s1≤1) (h2 : s2≤1) {α : ℝ≥0} (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1)
    (f : CircleC2Jet α) (hf : (∫ θ, f.val.1 θ ∂AddCircle.haarAddCircle)=0)
    (z1 : HolePhysicalAnnulus s1) (z2 : HolePhysicalAnnulus s2) (hz : z1.val=z2.val)
    (hend : filledDoublingA d≤(filledDoublingCentreCover (filledDoublingScale d t.val) (t.val,θ0)
      (Complex.equivRealProdCLM z1.val)).1) :
    values (holeGlobalUnnormalizedResidualSource hd0 hd t hR hs1 h1 hα hα1 f hf) z1=
      values (holeGlobalUnnormalizedResidualSource hd0 hd t hR hs2 h2 hα hα1 f hf) z2 := by
  by_cases hr : R<‖z1.val‖
  · have hr2 : R<‖z2.val‖ := by rw [← hz]; exact hr
    have hend2 : filledDoublingA d≤(filledDoublingCentreCover (filledDoublingScale d t.val) (t.val,θ0)
        (Complex.equivRealProdCLM z2.val)).1 := by rw [← hz]; exact hend
    rw [holeGlobalUnnormalizedResidualSource_point hd0 hd t θ0 hR hs1 h1 hα hα1 f hf z1 hr hend,
      holeGlobalUnnormalizedResidualSource_point hd0 hd t θ0 hR hs2 h2 hα hα1 f hf z2 hr2 hend2,hz]
  · have hn1 : s1≤‖z1.val‖ := by
      have h := z1.property
      change z1.val∈Set.range (holePolarMap s1) at h
      rw [holePhysicalAnnulus_eq (hR.trans_le hs1)] at h
      exact h.1
    have hn2 : s2≤‖z1.val‖ := by
      have h := z2.property
      change z2.val∈Set.range (holePolarMap s2) at h
      rw [holePhysicalAnnulus_eq (hR.trans_le hs2)] at h
      rw [← hz] at h
      exact h.1
    have he1 : s1=R := by linarith
    have he2 : s2=R := by linarith
    subst s1
    subst s2
    have he : z1=z2 := Subtype.ext hz
    subst z2
    rfl


end Steklov.Realization.Analytic
