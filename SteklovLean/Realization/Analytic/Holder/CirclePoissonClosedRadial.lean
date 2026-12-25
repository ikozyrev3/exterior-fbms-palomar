module

public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import SteklovLean.Realization.Analytic.Holder.CirclePoissonClosedSecondRadial

@[expose] public section

/-! # A proved closed first-radial extension by integration of the second field -/
noncomputable section
open scoped NNReal Topology
namespace Steklov.Realization.Analytic.Holder
open Set MeasureTheory
local instance localInstance_3f45b9bb_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- A continuous curve in the actual continuous-circle space, with a
constant extension below height zero solely for primitive construction. -/
def poissonJetSecondCurve {α : ℝ≥0} (f : CircleC2Jet α) :
    C(ℝ, C(AddCircle (2 * Real.pi), ℝ)) :=
  (halfCylinderPoissonJetSecondRadial f).curry.comp
    ⟨fun t => ⟨max t 0, le_max_right t 0⟩,
      (continuous_id.max continuous_const).subtype_mk _⟩

def poissonJetRadialAnchor {α : ℝ≥0} (f : CircleC2Jet α) : C(AddCircle (2 * Real.pi), ℝ) :=
  (⟨fun p : Ioi (0 : ℝ) × AddCircle (2 * Real.pi) => logarithmicPoissonRadial f.val.1 p.1.val p.2,
    continuous_logarithmicPoissonRadial f.val.1⟩ :
      C(Ioi (0 : ℝ) × AddCircle (2 * Real.pi), ℝ)).curry ⟨1, by norm_num⟩

def poissonJetRadialPrimitive {α : ℝ≥0} (f : CircleC2Jet α) :
    C(ℝ, C(AddCircle (2 * Real.pi), ℝ)) :=
  ⟨fun t => poissonJetRadialAnchor f + ∫ s in (1 : ℝ)..t, poissonJetSecondCurve f s,
    continuous_const.add (intervalIntegral.continuous_primitive
      (fun a b => (poissonJetSecondCurve f).continuous.intervalIntegrable a b) 1)⟩

def halfCylinderPoissonJetRadial {α : ℝ≥0} (f : CircleC2Jet α) :
    C(Ici (0 : ℝ) × AddCircle (2 * Real.pi), ℝ) :=
  ⟨fun p => poissonJetRadialPrimitive f p.1.val p.2,
    continuous_eval.comp (((poissonJetRadialPrimitive f).continuous.comp
      (continuous_subtype_val.comp continuous_fst)).prodMk continuous_snd)⟩

theorem halfCylinderPoissonJetRadial_apply {α : ℝ≥0} (f : CircleC2Jet α)
    (t : Ici (0 : ℝ)) (θ : AddCircle (2 * Real.pi)) :
    halfCylinderPoissonJetRadial f (t, θ) = logarithmicPoissonRadial f.val.1 1 θ +
      ∫ s in (1 : ℝ)..t.val, poissonJetSecondCurve f s θ := by
  have h := (ContinuousMap.evalCLM (R := ℝ) θ).intervalIntegral_comp_comm (μ := volume)
    ((poissonJetSecondCurve f).continuous.intervalIntegrable 1 t.val)
  change logarithmicPoissonRadial f.val.1 1 θ + (∫ s in (1 : ℝ)..t.val, poissonJetSecondCurve f s) θ = _
  exact congrArg (fun z => logarithmicPoissonRadial f.val.1 1 θ + z) h.symm

/-- The constructed continuous field equals the actual radial derivative
at every positive height; the equality follows from the genuine FTC. -/
theorem halfCylinderPoissonJetRadial_eq {α : ℝ≥0} (f : CircleC2Jet α)
    (t : Ici (0 : ℝ)) (ht : 0 < t.val) (θ : AddCircle (2 * Real.pi)) :
    halfCylinderPoissonJetRadial f (t, θ) = logarithmicPoissonRadial f.val.1 t.val θ := by
  have hc : Continuous (fun s : ℝ => poissonJetSecondCurve f s θ) :=
    (continuous_eval_const θ).comp (poissonJetSecondCurve f).continuous
  have hd (s : ℝ) (hs : s ∈ uIcc (1 : ℝ) t.val) :
      HasDerivAt (fun x : ℝ => logarithmicPoissonRadial f.val.1 x θ)
        (poissonJetSecondCurve f s θ) s := by
    have hspos : 0 < s := lt_of_lt_of_le (lt_min (by norm_num) ht) hs.1
    have h := hasDerivAt_logarithmicPoissonRadial_jet f ⟨s, hspos.le⟩ hspos θ
    change HasDerivAt _ (halfCylinderPoissonJetSecondRadial f (⟨max s 0, le_max_right s 0⟩, θ)) s
    simpa only [max_eq_left hspos.le] using! h
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable 1 t.val)
  rw [halfCylinderPoissonJetRadial_apply, hFTC]
  ring

theorem hasDerivAt_poissonJetRadialPrimitive {α : ℝ≥0} (f : CircleC2Jet α) (t : ℝ) :
    HasDerivAt (fun x : ℝ => poissonJetRadialPrimitive f x) (poissonJetSecondCurve f t) t := by
  have hc := (poissonJetSecondCurve f).continuous
  exact (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 1 t)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).const_add (poissonJetRadialAnchor f)

theorem continuous_logarithmicPoissonValue_right
    (F : C(AddCircle (2 * Real.pi), ℝ)) (θ : AddCircle (2 * Real.pi)) :
    ContinuousWithinAt (fun x : ℝ => logarithmicPoissonValue F x θ) (Ioi (0 : ℝ)) 0 := by
  have hp : Continuous (fun x : ℝ => ((⟨max x 0, le_max_right x 0⟩ : Ici (0 : ℝ)), θ)) :=
    ((continuous_id.max continuous_const).subtype_mk _).prodMk continuous_const
  have hc := (halfCylinderPoisson F).continuous.comp hp
  have hlim := (hc.tendsto (0 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  have hv : logarithmicPoissonValue F 0 θ = F θ := by simp [logarithmicPoissonValue, circlePoissonFamily]
  rw [ContinuousWithinAt, hv]
  have ht : Filter.Tendsto (fun x : ℝ => halfCylinderPoisson F (⟨max x 0, le_max_right x 0⟩, θ))
      (𝓝[>] (0 : ℝ)) (𝓝 (F θ)) := by
    simpa only [Function.comp_def, max_self, halfCylinderPoisson_boundary] using! hlim
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hxpos : 0 < x := hx
  simpa only [max_eq_left hxpos.le] using!
    (logarithmicPoissonValue_eq_halfCylinder F ⟨x, hxpos.le⟩ θ).symm

/-- Actual right boundary differentiation of the original Poisson value;
the derivative is the proved continuous radial field, not an assumption. -/
theorem hasDerivWithinAt_logarithmicPoissonValue_boundary {α : ℝ≥0} (f : CircleC2Jet α)
    (θ : AddCircle (2 * Real.pi)) :
    HasDerivWithinAt (fun x : ℝ => logarithmicPoissonValue f.val.1 x θ)
      (halfCylinderPoissonJetRadial f (⟨0, by simp⟩, θ)) (Ici (0 : ℝ)) 0 := by
  have hlim : Filter.Tendsto (fun x : ℝ => poissonJetRadialPrimitive f x θ) (𝓝[>] (0 : ℝ))
      (𝓝 (halfCylinderPoissonJetRadial f (⟨0, by simp⟩, θ))) :=
    (((continuous_eval_const θ).comp (poissonJetRadialPrimitive f).continuous).tendsto 0).mono_left nhdsWithin_le_nhds
  have hdlim : Filter.Tendsto (fun x : ℝ => deriv (fun y : ℝ => logarithmicPoissonValue f.val.1 y θ) x)
      (𝓝[>] (0 : ℝ)) (𝓝 (halfCylinderPoissonJetRadial f (⟨0, by simp⟩, θ))) := by
    apply hlim.congr'
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hxpos : 0 < x := hx
    rw [(hasDerivAt_logarithmicPoissonValue f.val.1 hxpos θ).deriv]
    exact halfCylinderPoissonJetRadial_eq f ⟨x, hxpos.le⟩ hxpos θ
  exact hasDerivWithinAt_Ici_of_tendsto_deriv
    (fun x hx => (hasDerivAt_logarithmicPoissonValue f.val.1 hx θ).differentiableAt.differentiableWithinAt)
    (continuous_logarithmicPoissonValue_right f.val.1 θ) self_mem_nhdsWithin hdlim

theorem norm_poissonJetSecondCurve_le {α : ℝ≥0} (f : CircleC2Jet α) (t : ℝ) :
    ‖poissonJetSecondCurve f t‖ ≤ ‖f‖ := by
  apply (ContinuousMap.norm_le _ (norm_nonneg f)).mpr
  intro θ
  exact abs_halfCylinderPoissonJetSecondRadial_le f (⟨max t 0, le_max_right t 0⟩, θ)

/-- Uniform Lipschitz control in height in the actual continuous-circle
norm, including the closed boundary. -/
theorem norm_poissonJetRadialPrimitive_sub_le {α : ℝ≥0} (f : CircleC2Jet α) (s t : ℝ) :
    ‖poissonJetRadialPrimitive f t - poissonJetRadialPrimitive f s‖ ≤ ‖f‖ * |t-s| := by
  have hc := (poissonJetSecondCurve f).continuous
  have h := intervalIntegral.integral_add_adjacent_intervals (μ := volume) (hc.intervalIntegrable 1 s)
    (hc.intervalIntegrable s t)
  change ‖(poissonJetRadialAnchor f + ∫ x in (1 : ℝ)..t, poissonJetSecondCurve f x) -
    (poissonJetRadialAnchor f + ∫ x in (1 : ℝ)..s, poissonJetSecondCurve f x)‖ ≤ _
  have he : (poissonJetRadialAnchor f + ∫ x in (1 : ℝ)..t, poissonJetSecondCurve f x) -
      (poissonJetRadialAnchor f + ∫ x in (1 : ℝ)..s, poissonJetSecondCurve f x) =
      ∫ x in s..t, poissonJetSecondCurve f x := by
    rw [← h]
    abel
  rw [he]
  exact intervalIntegral.norm_integral_le_of_norm_le_const (fun x _ => norm_poissonJetSecondCurve_le f x)

theorem halfCylinderPoissonJetRadial_height_bound {α : ℝ≥0} (f : CircleC2Jet α)
    (s t : Ici (0 : ℝ)) (θ : AddCircle (2 * Real.pi)) :
    |halfCylinderPoissonJetRadial f (t, θ) - halfCylinderPoissonJetRadial f (s, θ)| ≤
      ‖f‖ * |t.val-s.val| :=
  ((poissonJetRadialPrimitive f t.val - poissonJetRadialPrimitive f s.val).norm_coe_le_norm θ).trans
    (norm_poissonJetRadialPrimitive_sub_le f s.val t.val)


end Steklov.Realization.Analytic.Holder
