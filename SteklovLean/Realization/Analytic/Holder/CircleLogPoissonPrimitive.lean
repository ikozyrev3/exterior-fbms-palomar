module

public import SteklovLean.Realization.Analytic.Holder.CirclePoissonRadial

@[expose] public section

/-! Exact primitive and endpoint-uniform cancellation bound for the genuine radial kernel. -/
noncomputable section
namespace Steklov.Realization.Analytic.Holder
open Set MeasureTheory
local instance localInstance_95727550_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

theorem continuousOn_exp_circlePoissonRadialValue (F : C(AddCircle (2*Real.pi),ℝ))
    (θ : AddCircle (2*Real.pi)) :
    ContinuousOn (fun d => Real.exp (-d)*circlePoissonRadialValue (Real.exp (-d)) F θ) (Ioi (0 : ℝ)) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have hc := ((continuous_logarithmicPoissonRadial F).comp
    (show Continuous (fun d : Ioi (0 : ℝ) => (d,θ)) from continuous_id.prodMk continuous_const)).neg
  have he : (fun d : Ioi (0 : ℝ) => -logarithmicPoissonRadial F d.val θ) =
      fun d => Real.exp (-d.val)*circlePoissonRadialValue (Real.exp (-d.val)) F θ := by
    funext d
    unfold logarithmicPoissonRadial
    ring
  change Continuous (fun d : Ioi (0 : ℝ) => -logarithmicPoissonRadial F d.val θ) at hc
  rw [he] at hc
  exact hc

theorem intervalIntegrable_exp_circlePoissonRadialValue {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (F : C(AddCircle (2*Real.pi),ℝ)) (θ : AddCircle (2*Real.pi)) :
    IntervalIntegrable (fun d => Real.exp (-d)*circlePoissonRadialValue (Real.exp (-d)) F θ) volume a b :=
  ((continuousOn_exp_circlePoissonRadialValue F θ).mono
    (fun _ hd => ha.trans_le hd.1)).intervalIntegrable_of_Icc hab

theorem integral_exp_circlePoissonRadialValue {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (F : C(AddCircle (2*Real.pi),ℝ)) (θ : AddCircle (2*Real.pi)) :
    (∫ d in a..b, Real.exp (-d)*circlePoissonRadialValue (Real.exp (-d)) F θ) =
      logarithmicPoissonValue F a θ-logarithmicPoissonValue F b θ := by
  have hd (d : ℝ) (ht : d ∈ uIcc a b) :
      HasDerivAt (fun t => -logarithmicPoissonValue F t θ)
        (Real.exp (-d)*circlePoissonRadialValue (Real.exp (-d)) F θ) d := by
    rw [uIcc_of_le hab] at ht
    have h := (hasDerivAt_logarithmicPoissonValue F (ha.trans_le ht.1) θ).neg
    simpa only [logarithmicPoissonRadial,neg_mul,neg_neg] using! h
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (intervalIntegrable_exp_circlePoissonRadialValue ha hab F θ)
  exact hi.trans (by ring)

theorem abs_integral_exp_circlePoissonRadialValue_le {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (F : C(AddCircle (2*Real.pi),ℝ)) (θ : AddCircle (2*Real.pi)) :
    |∫ d in a..b, Real.exp (-d)*circlePoissonRadialValue (Real.exp (-d)) F θ| ≤ 2*‖F‖ := by
  rw [integral_exp_circlePoissonRadialValue ha hab F θ]
  have hf (d : ℝ) : |logarithmicPoissonValue F d θ| ≤ ‖F‖ :=
    (ContinuousMap.norm_coe_le_norm _ θ).trans (norm_circlePoissonFamily_apply_le _ F)
  exact (abs_sub _ _).trans ((add_le_add (hf a) (hf b)).trans_eq (by ring))

end Steklov.Realization.Analytic.Holder
