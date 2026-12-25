module

public import SteklovLean.Realization.Analytic.PhysicalSourceMass

@[expose] public section

/-! Subadditivity of the actual Euclidean L1 mass under finite covers;
overlapping annular boundaries require no disjointness assumption. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Set MeasureTheory

theorem physical_source_union_mass_le {α : ℝ≥0} (q : Source ℂ α)
    {D E : Set ℂ} (hD : IntegrableOn (fun z : ℂ => |values q z|) D volume)
    (hE : IntegrableOn (fun z : ℂ => |values q z|) E volume) :
    (∫ z in D∪E, |values q z| ∂volume)≤
      (∫ z in D, |values q z| ∂volume)+(∫ z in E, |values q z| ∂volume) := by
  have h := integral_mono_measure (Measure.restrict_union_le (μ := volume) D E)
    (Filter.Eventually.of_forall (fun z : ℂ => abs_nonneg (values q z))) (Integrable.add_measure hD hE)
  rw [integral_add_measure hD hE] at h
  exact h

theorem physical_source_finite_cover_mass_le {ι : Type*} {α : ℝ≥0} (q : Source ℂ α)
    (t : Finset ι) (D : ι → Set ℂ) {a : ℝ}
    (hD : ∀ i∈t, D i⊆Metric.closedBall (0:ℂ) a) :
    (∫ z in ⋃ i∈t, D i, |values q z| ∂volume)≤∑ i∈t, ∫ z in D i, |values q z| ∂volume := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih =>
    have hDi := hD i (Finset.mem_insert_self _ _)
    have hDt : ∀ j∈t, D j⊆Metric.closedBall (0:ℂ) a := fun j hj => hD j (Finset.mem_insert_of_mem hj)
    have ht : (⋃ j∈t, D j)⊆Metric.closedBall (0:ℂ) a := by
      intro z hz
      rcases Set.mem_iUnion.mp hz with ⟨j,hj⟩
      rcases Set.mem_iUnion.mp hj with ⟨hjt,hzj⟩
      exact hDt j hjt hzj
    rw [Finset.set_biUnion_insert,Finset.sum_insert hi]
    exact (physical_source_union_mass_le q (physical_source_abs_integrableOn q hDi)
      (physical_source_abs_integrableOn q ht)).trans (add_le_add le_rfl (ih hDt))

end Steklov.Realization.Analytic
