module

public import SteklovLean.Realization.Analytic.Holder.CircleConjugatePoissonBoundary
public import SteklovLean.Realization.Analytic.Holder.CircleFirstHolderProjection
public import SteklovLean.Realization.Analytic.Holder.CirclePoissonClosedRadial

@[expose] public section

/-! # Identification of the actual closed radial field with the conjugate transform -/
noncomputable section
open scoped NNReal Topology
namespace Steklov.Realization.Analytic.Holder
open Set Filter
local instance localInstance_342c382c_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

theorem continuous_halfLine_boundary_eq {E : Type*} [TopologicalSpace E] [T2Space E]
    (F G : C(Ici (0 : ℝ), E))
    (he : ∀ t : Ici (0 : ℝ), 0 < t.val → F t = G t) :
    F ⟨0, by simp⟩ = G ⟨0, by simp⟩ := by
  let R : ℝ → Ici (0 : ℝ) := fun t => ⟨max t 0, le_max_right t 0⟩
  have hR : Continuous R := (continuous_id.max continuous_const).subtype_mk _
  have hF := ((F.continuous.comp hR).tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  have hG := ((G.continuous.comp hR).tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  have hevent : (fun t : ℝ => F (R t)) =ᶠ[𝓝[>] (0 : ℝ)] (fun t : ℝ => G (R t)) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    apply he
    exact lt_of_lt_of_le ht (le_max_left _ _)
  have h := tendsto_nhds_unique (hF.congr' hevent) hG
  simpa only [Function.comp_def, R, max_self] using! h

def halfCylinderConjugate {α : ℝ≥0} (hα0 : 0 < (α : ℝ))
    (q : Source (AddCircle (2 * Real.pi)) α) :
    C(Ici (0 : ℝ) × AddCircle (2 * Real.pi), ℝ) :=
  (circleConjugatePoissonClosed hα0 q).comp
    ⟨fun p => (⟨Real.exp (-p.1.val), Real.exp_pos _⟩, p.2),
      ((Real.continuous_exp.comp (continuous_subtype_val.comp continuous_fst).neg).subtype_mk _).prodMk continuous_snd⟩

theorem halfCylinderPoissonJetRadial_eq_conjugate {α : ℝ≥0}
    (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) ≤ 1) (f : CircleC2Jet α)
    (t : Ici (0 : ℝ)) (ht : 0 < t.val) (θ : AddCircle (2 * Real.pi)) :
    halfCylinderPoissonJetRadial f (t, θ) =
      -halfCylinderConjugate hα0 (circleC2FirstHolderSource hα1 f) (t, θ) := by
  rw [halfCylinderPoissonJetRadial_eq f t ht θ]
  change _ = -circleConjugatePoissonClosed hα0 _ (⟨Real.exp (-t.val), Real.exp_pos _⟩, θ)
  rw [circleConjugatePoissonClosed_eq_integral hα0 _ _
    (Real.exp_lt_one_iff.mpr (neg_neg_of_pos ht))]
  have he : sourceToContinuousCLM α (circleC2FirstHolderSource hα1 f) = f.val.2.1 := by
    ext θ
    rfl
  rw [he]
  exact logarithmicPoissonRadial_eq_conjugate f.val.1 f.val.2.1
    (circleC2Jet_first_hasDerivAt f) ht θ

theorem halfCylinderPoissonJetRadial_boundary_conjugate {α : ℝ≥0}
    (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) ≤ 1) (f : CircleC2Jet α)
    (θ : AddCircle (2 * Real.pi)) :
    halfCylinderPoissonJetRadial f (⟨0, by simp⟩, θ) =
      -circleConjugatePoissonBoundary hα0 (circleC2FirstHolderSource hα1 f) θ := by
  have he := continuous_halfLine_boundary_eq
    (halfCylinderPoissonJetRadial f).curry
    (-halfCylinderConjugate hα0 (circleC2FirstHolderSource hα1 f)).curry
    (fun t ht => by ext φ; exact halfCylinderPoissonJetRadial_eq_conjugate hα0 hα1 f t ht φ)
  have hev := congrArg (fun F : C(AddCircle (2 * Real.pi), ℝ) => F θ) he
  change _ = -circleConjugatePoissonClosed hα0 _ (⟨Real.exp (-(0 : ℝ)), Real.exp_pos _⟩, θ) at hev
  simpa only [neg_zero, Real.exp_zero] using! hev

end Steklov.Realization.Analytic.Holder
