module

public import SteklovLean.Realization.Analytic.Holder.CircleMomentExt
public import SteklovLean.Realization.Analytic.NeckContinuousMoments

@[expose] public section

/-! A genuine Banach-valued derivative follows from all actual real Fourier moment derivatives. -/
noncomputable section
open scoped Topology
namespace Steklov.Realization.Analytic.Neck
open Holder Set
local instance localInstance_45d2edfb_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

theorem circleMap_eq_of_moments (u v : C(AddCircle (2*Real.pi),ℝ))
    (h : ∀ (sine : Bool) (n : ℕ), continuousAngularMomentCLM sine (n : ℤ) u =
      continuousAngularMomentCLM sine (n : ℤ) v) : u = v := by
  have hz : u-v = 0 := by
    apply circleReal_eq_zero_of_angularMoments (2*Real.pi)
    intro sine n
    change continuousAngularMomentCLM sine (n : ℤ) (u-v) = 0
    rw [map_sub,h sine n,sub_self]
  exact sub_eq_zero.mp hz

theorem circleMap_eq_primitive_of_momentDerivatives {a b c : ℝ} (hc : c ∈ Ioo a b)
    (u R : ℝ → C(AddCircle (2*Real.pi),ℝ)) (hR : Continuous R)
    (h : ∀ t ∈ Ioo a b, ∀ (sine : Bool) (n : ℕ),
      HasDerivAt (fun x => continuousAngularMomentCLM sine (n : ℤ) (u x))
        (continuousAngularMomentCLM sine (n : ℤ) (R t)) t)
    (t : ℝ) (ht : t ∈ Ioo a b) : u t = u c+∫ x in c..t, R x := by
  apply circleMap_eq_of_moments
  intro sine n
  let L := continuousAngularMomentCLM sine (n : ℤ)
  have hi := hR.intervalIntegrable (μ := MeasureTheory.volume) c t
  have hm : ∫ x in c..t, L (R x) = L (u t)-L (u c) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ ((L.continuous.comp hR).intervalIntegrable c t)
    intro x hx
    have hx' : x ∈ Ioo a b := by
      rcases mem_uIcc.mp hx with hx|hx <;> constructor <;> linarith [hc.1,hc.2,ht.1,ht.2,hx.1,hx.2]
    exact h x hx' sine n
  change L (u t) = L (u c+∫ x in c..t, R x)
  rw [map_add,← L.intervalIntegral_comp_comm hi,hm]
  ring

theorem hasDerivAt_circleMap_of_momentDerivatives {a b s : ℝ} (hs : s ∈ Ioo a b)
    (u R : ℝ → C(AddCircle (2*Real.pi),ℝ)) (hR : Continuous R)
    (h : ∀ t ∈ Ioo a b, ∀ (sine : Bool) (n : ℕ),
      HasDerivAt (fun x => continuousAngularMomentCLM sine (n : ℤ) (u x))
        (continuousAngularMomentCLM sine (n : ℤ) (R t)) t) :
    HasDerivAt u (R s) s := by
  have hp := intervalIntegral.integral_hasDerivAt_right (hR.intervalIntegrable s s)
    hR.stronglyMeasurable.stronglyMeasurableAtFilter hR.continuousAt
  apply (hp.const_add (u s)).congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds hs.1 hs.2] with t ht
  exact circleMap_eq_primitive_of_momentDerivatives hs u R hR h t ht

end Steklov.Realization.Analytic.Neck
