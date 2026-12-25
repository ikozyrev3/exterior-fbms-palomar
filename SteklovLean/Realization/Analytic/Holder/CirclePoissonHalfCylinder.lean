module

public import SteklovLean.Realization.Analytic.Holder.CirclePoissonRadius
public import SteklovLean.Realization.Analytic.Holder.CirclePoissonSource

@[expose] public section

/-! # Closed half-cylinder Poisson reference with genuine angular derivatives
The radial coordinate is t≥0, with disk radius exp(-t). Joint continuity of
all angular components holds up to t=0. Radial Schauder estimates are not
claimed here.
-/
noncomputable section
open scoped Topology NNReal
namespace Steklov.Realization.Analytic.Holder
open Set
local instance localInstance_8fb508a7_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

def halfCylinderPoissonRadius (t : Ici (0 : ℝ)) : Icc (0 : ℝ) 1 :=
  ⟨Real.exp (-t.val), (Real.exp_pos _).le,
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr t.property)⟩

theorem continuous_halfCylinderPoissonRadius : Continuous halfCylinderPoissonRadius := by
  exact (Real.continuous_exp.comp (continuous_subtype_val.neg)).subtype_mk _

/-- Actual Poisson extension in logarithmic half-cylinder coordinates. -/
def halfCylinderPoisson (F : C(AddCircle (2 * Real.pi), ℝ)) :
    C(Ici (0 : ℝ) × AddCircle (2 * Real.pi), ℝ) :=
  ⟨fun p => circlePoissonClosedRadius F (halfCylinderPoissonRadius p.1) p.2,
    continuous_eval.comp
      (((circlePoissonClosedRadius F).continuous.comp
        (continuous_halfCylinderPoissonRadius.comp continuous_fst)).prodMk continuous_snd)⟩

@[simp] theorem halfCylinderPoisson_boundary (F : C(AddCircle (2 * Real.pi), ℝ))
    (θ : AddCircle (2 * Real.pi)) :
    halfCylinderPoisson F (⟨0, by simp⟩, θ) = F θ := by
  change circlePoissonFamily (Real.exp (-(0 : ℝ))) F θ = F θ
  simp [circlePoissonFamily]


theorem abs_halfCylinderPoisson_le (F : C(AddCircle (2 * Real.pi), ℝ))
    (p : Ici (0 : ℝ) × AddCircle (2 * Real.pi)) :
    |halfCylinderPoisson F p| ≤ ‖F‖ := by
  change |circlePoissonFamily (Real.exp (-p.1.val)) F p.2| ≤ ‖F‖
  exact ((circlePoissonFamily (Real.exp (-p.1.val)) F).norm_coe_le_norm p.2).trans
    (norm_circlePoissonFamily_apply_le _ F)

/-- Actual lifted angular differentiation at every closed half-cylinder
height, including t=0. -/
theorem hasDerivAt_halfCylinderPoisson (F G : C(AddCircle (2 * Real.pi), ℝ))
    (hd : ∀ θ : ℝ, HasDerivAt (fun x : ℝ => F (x : AddCircle (2 * Real.pi)))
      (G (θ : AddCircle (2 * Real.pi))) θ) (t : Ici (0 : ℝ)) (θ : ℝ) :
    HasDerivAt (fun x : ℝ => halfCylinderPoisson F (t, (x : AddCircle (2 * Real.pi))))
      (halfCylinderPoisson G (t, (θ : AddCircle (2 * Real.pi)))) θ :=
  hasDerivAt_circlePoissonFamily F G hd (Real.exp (-t.val)) θ

theorem halfCylinderPoisson_jet_first {α : ℝ≥0} (f : CircleC2Jet α)
    (t : Ici (0 : ℝ)) (θ : ℝ) :
    HasDerivAt (fun x : ℝ => halfCylinderPoisson f.val.1 (t, (x : AddCircle (2 * Real.pi))))
      (halfCylinderPoisson f.val.2.1 (t, (θ : AddCircle (2 * Real.pi)))) θ :=
  hasDerivAt_halfCylinderPoisson _ _ (circleC2Jet_first_hasDerivAt f) t θ

theorem halfCylinderPoisson_jet_second {α : ℝ≥0} (f : CircleC2Jet α)
    (t : Ici (0 : ℝ)) (θ : ℝ) :
    HasDerivAt (fun x : ℝ => halfCylinderPoisson f.val.2.1 (t, (x : AddCircle (2 * Real.pi))))
      (halfCylinderPoisson (sourceToContinuousCLM α f.val.2.2) (t, (θ : AddCircle (2 * Real.pi)))) θ :=
  hasDerivAt_halfCylinderPoisson _ _ (circleC2Jet_second_hasDerivAt f) t θ

/-- The top angular Hölder estimate is uniform on the entire closed
half-cylinder, although convergence in the top Hölder norm is not asserted. -/
theorem halfCylinderPoisson_source_holder {α : ℝ≥0}
    (q : Source (AddCircle (2 * Real.pi)) α) (t : Ici (0 : ℝ))
    (θ φ : AddCircle (2 * Real.pi)) :
    |halfCylinderPoisson (sourceToContinuousCLM α q) (t, θ) -
      halfCylinderPoisson (sourceToContinuousCLM α q) (t, φ)| ≤
      ‖q‖ * dist θ φ ^ (α : ℝ) := by
  change |circlePoissonFamily (Real.exp (-t.val)) (sourceToContinuousCLM α q) θ -
    circlePoissonFamily (Real.exp (-t.val)) (sourceToContinuousCLM α q) φ| ≤ _
  unfold circlePoissonFamily
  split_ifs with h
  · exact circlePoissonSource_holder h.1 h.2 α q θ φ
  · exact values_holder_bound q θ φ

end Steklov.Realization.Analytic.Holder
