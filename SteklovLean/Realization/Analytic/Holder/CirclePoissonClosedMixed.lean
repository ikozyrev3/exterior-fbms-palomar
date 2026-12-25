module

public import SteklovLean.Realization.Analytic.Holder.CircleClosedDerivativeFamily
public import SteklovLean.Realization.Analytic.Holder.CircleConjugatePoissonBoundary
public import SteklovLean.Realization.Analytic.Holder.CirclePoissonClosedRadial

@[expose] public section

/-! # The genuine closed mixed field and right boundary differentiation -/
noncomputable section
open scoped NNReal Topology
namespace Steklov.Realization.Analytic.Holder
open Set Filter
local instance localInstance_c17684b7_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

def halfCylinderPoissonJetMixed {α : ℝ≥0} (hα : 0 < (α : ℝ)) (f : CircleC2Jet α) :
    C(Ici (0 : ℝ) × AddCircle (2 * Real.pi), ℝ) :=
  -(circleConjugatePoissonClosed hα f.val.2.2).comp
    ⟨fun p => (⟨Real.exp (-p.1.val), Real.exp_pos _⟩, p.2),
      ((Real.continuous_exp.comp (continuous_subtype_val.comp continuous_fst).neg).subtype_mk _).prodMk continuous_snd⟩

theorem halfCylinderPoissonJetMixed_eq {α : ℝ≥0} (hα : 0 < (α : ℝ)) (f : CircleC2Jet α)
    (t : Ici (0 : ℝ)) (ht : 0 < t.val) (θ : AddCircle (2 * Real.pi)) :
    halfCylinderPoissonJetMixed hα f (t, θ) = logarithmicPoissonRadial f.val.2.1 t.val θ := by
  change -circleConjugatePoissonClosed hα f.val.2.2 (⟨Real.exp (-t.val), Real.exp_pos _⟩, θ) = _
  rw [circleConjugatePoissonClosed_eq_integral hα f.val.2.2 _
    (Real.exp_lt_one_iff.mpr (neg_neg_of_pos ht))]
  exact (logarithmicPoissonRadial_eq_conjugate f.val.2.1 (sourceToContinuousCLM α f.val.2.2)
    (circleC2Jet_second_hasDerivAt f) ht θ).symm


@[simp] theorem halfCylinderPoissonJetMixed_boundary {α : ℝ≥0} (hα : 0 < (α : ℝ))
    (f : CircleC2Jet α) (θ : AddCircle (2 * Real.pi)) :
    halfCylinderPoissonJetMixed hα f (⟨0, by simp⟩, θ) =
      -circleConjugatePoissonBoundary hα f.val.2.2 θ := by
  change -circleConjugatePoissonClosed hα f.val.2.2
    (⟨Real.exp (-(0 : ℝ)), Real.exp_pos _⟩, θ) = _
  simp only [neg_zero, Real.exp_zero]
  rfl

/-- The original first angular derivative really differentiates radially
on the right at the boundary, with the constructed mixed field as value. -/
theorem hasDerivWithinAt_logarithmicPoissonFirst_boundary {α : ℝ≥0} (hα : 0 < (α : ℝ))
    (f : CircleC2Jet α) (θ : AddCircle (2 * Real.pi)) :
    HasDerivWithinAt (fun x : ℝ => logarithmicPoissonValue f.val.2.1 x θ)
      (halfCylinderPoissonJetMixed hα f (⟨0, by simp⟩, θ)) (Ici (0 : ℝ)) 0 := by
  have hp : Continuous (fun x : ℝ => ((⟨max x 0, le_max_right x 0⟩ : Ici (0 : ℝ)), θ)) :=
    ((continuous_id.max continuous_const).subtype_mk _).prodMk continuous_const
  have hc := (halfCylinderPoissonJetMixed hα f).continuous.comp hp
  have hlim : Tendsto (fun x : ℝ => halfCylinderPoissonJetMixed hα f (⟨max x 0, le_max_right x 0⟩, θ))
      (𝓝[>] (0 : ℝ)) (𝓝 (halfCylinderPoissonJetMixed hα f (⟨0, by simp⟩, θ))) := by
    simpa only [Function.comp_def, max_self] using! (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hdlim : Tendsto (fun x : ℝ => deriv (fun y : ℝ => logarithmicPoissonValue f.val.2.1 y θ) x)
      (𝓝[>] (0 : ℝ)) (𝓝 (halfCylinderPoissonJetMixed hα f (⟨0, by simp⟩, θ))) := by
    apply hlim.congr'
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hxpos : 0 < x := hx
    rw [(hasDerivAt_logarithmicPoissonValue f.val.2.1 hxpos θ).deriv]
    simpa only [max_eq_left hxpos.le] using!
      halfCylinderPoissonJetMixed_eq hα f ⟨x, hxpos.le⟩ hxpos θ
  exact hasDerivWithinAt_Ici_of_tendsto_deriv
    (fun x hx => (hasDerivAt_logarithmicPoissonValue f.val.2.1 hx θ).differentiableAt.differentiableWithinAt)
    (continuous_logarithmicPoissonValue_right f.val.2.1 θ) self_mem_nhdsWithin hdlim


theorem hasDerivAt_halfCylinderPoissonJetRadial_boundary {α : ℝ≥0} (hα : 0 < (α : ℝ))
    (f : CircleC2Jet α) (θ : ℝ) :
    HasDerivAt (fun x : ℝ => halfCylinderPoissonJetRadial f (⟨0, by simp⟩, (x : AddCircle (2 * Real.pi))))
      (halfCylinderPoissonJetMixed hα f (⟨0, by simp⟩, (θ : AddCircle (2 * Real.pi)))) θ := by
  apply hasDerivAt_circle_closed_family_boundary (halfCylinderPoissonJetRadial f).curry
    (halfCylinderPoissonJetMixed hα f).curry
  intro t ht φ
  change HasDerivAt (fun x : ℝ => halfCylinderPoissonJetRadial f (t, (x : AddCircle (2 * Real.pi))))
    (halfCylinderPoissonJetMixed hα f (t, (φ : AddCircle (2 * Real.pi)))) φ
  have he : (fun x : ℝ => halfCylinderPoissonJetRadial f (t, (x : AddCircle (2 * Real.pi)))) =
      (fun x : ℝ => logarithmicPoissonRadial f.val.1 t.val (x : AddCircle (2 * Real.pi))) := by
    funext x
    exact halfCylinderPoissonJetRadial_eq f t ht _
  rw [he, halfCylinderPoissonJetMixed_eq hα f t ht]
  exact hasDerivAt_logarithmicPoissonRadial_angle f.val.1 f.val.2.1
    (circleC2Jet_first_hasDerivAt f) ht φ


end Steklov.Realization.Analytic.Holder
