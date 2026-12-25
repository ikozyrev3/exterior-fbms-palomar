module

public import SteklovLean.Realization.Finite.StackingRegularization

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology BigOperators
namespace SteklovLean.Realization.Finite
open FraserSargentProperEmbedding (HalfCylinder)
set_option backward.isDefEq.respectTransparency false

/-- Own pole is cancelled exactly, leaving only the other centres and the
proved own regular extension. No global separation hypothesis is used. -/
theorem stackingHalfGapRegularPart_expansion (ell : ℕ) (n : ℕ → ℕ)
    (angle : (i : ℕ) → Fin (n i) → Real.Angle)
    (waist : (i : ℕ) → Fin (n i) → ℝ) (alpha : ℕ → ℝ)
    (i : ℕ) (j : Fin (n i)) (hi : 0 < i ∧ i < ell)
    (q : HalfCylinder (Real.artanh (4/5 : ℝ))) :
    stackingHalfGapRegularPart ell n angle waist alpha i j q =
      stackingHalfGapHeight alpha i * upsilon (4/5) q.1 +
      (∑ k ∈ Finset.univ.erase j, waist i k *
        boundaryCylinderPoleFieldExtension (4/5) (angle i k) q) +
      waist i j * boundaryCylinderPoleRegularPart (4/5) (angle i j) q -
      (stackingInterfaceField ell n angle waist (i-1) q +
        stackingInterfaceField ell n angle waist (i+1) q)/2 := by
  classical
  have he := Finset.sum_erase_add (s := Finset.univ)
    (f := fun k => waist i k * boundaryCylinderPoleFieldExtension (4/5) (angle i k) q)
    (Finset.mem_univ j)
  unfold stackingHalfGapRegularPart
  rw [stackingHalfGap_eq]
  rw [show stackingInterfaceField ell n angle waist i q =
    ∑ k : Fin (n i), waist i k * boundaryCylinderPoleFieldExtension (4/5) (angle i k) q by
      simp only [stackingInterfaceField,ite_eq_left hi]]
  rw [← he]
  ring


end SteklovLean.Realization.Finite


