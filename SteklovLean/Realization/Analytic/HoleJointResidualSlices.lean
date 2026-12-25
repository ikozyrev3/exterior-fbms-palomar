module

public import SteklovLean.Realization.Analytic.HoleJointLowerOrderResidual
public import SteklovLean.Realization.Analytic.HolePoissonLowerOrderResidual

@[expose] public section

/-! Exact angular restrictions of genuine joint coefficient and residual Sources. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck MeasureTheory Set
local instance localInstance_9ee8f7fb_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩

def holeDyadicSliceMap (x : Icc (1 : ℝ) 2) : C(AddCircle (2*Real.pi),HoleDyadicCylinder) :=
  ⟨fun θ => (x,θ),continuous_const.prodMk continuous_id⟩

theorem holeDyadicSliceMap_lipschitz (x : Icc (1 : ℝ) 2) : LipschitzWith 1 (holeDyadicSliceMap x) := by
  apply LipschitzWith.of_dist_le_mul
  intro θ φ
  simp [holeDyadicSliceMap,Prod.dist_eq]

def holeDyadicSourceSlice {α : ℝ≥0} (q : Source HoleDyadicCylinder α) (x : Icc (1 : ℝ) 2) :
    Source (AddCircle (2*Real.pi)) α :=
  nonexpandingSourcePullback (holeDyadicSliceMap x) (holeDyadicSliceMap_lipschitz x) q


theorem holeJointLowerOrderSource_values {R s : ℝ} (hR : 0<R) (hs : R≤s)
    {α : ℝ≥0} (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) (f : CircleC2Jet α)
    (hf : (∫ θ, f.val.1 θ ∂AddCircle.haarAddCircle)=0)
    (br bθ V : Source HoleDyadicCylinder α) (p : HoleDyadicCylinder) :
    values (holeJointLowerOrderSource hR hs hα hα1 f hf br bθ V) p=
      values (holePoissonLowerOrderSource hR
        (hs.trans (le_mul_of_one_le_right (hR.trans_le hs).le p.1.property.1)) hα hα1 f
        (holeDyadicSourceSlice br p.1) (holeDyadicSourceSlice bθ p.1) (holeDyadicSourceSlice V p.1)) p.2 := by
  change values br p*(-values (holeDyadicPoissonGradientSource _ _ _ _ _) p)+
    values bθ p*values (holeDyadicPoissonGradientSource _ _ _ _ _) p+
    values V p*values (holeDyadicPoissonSource _ _ _ _ _) p=_
  rw [holeDyadicPoissonGradientSource_values hR hs,holeDyadicPoissonGradientSource_values hR hs,
    holeDyadicPoissonSource_values hR hs,holeExteriorPoissonContinuous_source_values]
  change values br p*(-((1/(s*p.1.val))*values (holeExteriorPoissonSource hR _ _) p.2))+
    values bθ p*((1/(s*p.1.val))*values (holeExteriorPoissonSource hR _ _) p.2)+
    values V p*values (holeExteriorPoissonSource hR _ _) p.2=
    values br p*((-1/(s*p.1.val))*values (holeExteriorPoissonSource hR _ _) p.2)+
    (1/(s*p.1.val))*(values bθ p*values (holeExteriorPoissonSource hR _ _) p.2)+
    values V p*values (holeExteriorPoissonSource hR _ _) p.2
  ring

end Steklov.Realization.Analytic
