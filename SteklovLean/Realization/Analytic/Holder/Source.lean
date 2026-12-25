module

public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Topology.MetricSpace.HolderNorm

@[expose] public section

/-!
# A complete bounded Hölder source carrier

A function is represented together with its continuous bounded difference
quotient off the diagonal. The compatibility equations form a closed linear
subspace of a product of Banach spaces. This supplies genuine completeness,
not a completeness hypothesis. Equivalence to the article's cylindrical and
scaled norms is still a separate obligation.
-/

open scoped BoundedContinuousFunction NNReal

noncomputable section
namespace Steklov.Realization.Analytic.Holder

variable (X : Type*) [MetricSpace X]

abbrev OffDiagonal := {p : X × X // p.1 ≠ p.2}

abbrev SourceAmbient := (X →ᵇ ℝ) × (OffDiagonal X →ᵇ ℝ)

/-- Value and weighted difference quotient with exact pointwise agreement. -/
def sourceSubmodule (α : ℝ≥0) : Submodule ℝ (SourceAmbient X) where
  carrier := {f | ∀ p : OffDiagonal X,
    f.2 p * dist p.1.1 p.1.2 ^ (α : ℝ) = f.1 p.1.1 - f.1 p.1.2}
  zero_mem' := by intro p; simp
  add_mem' := by
    intro f g hf hg p
    change (f.2 p + g.2 p) * _ = (f.1 p.1.1 + g.1 p.1.1) - (f.1 p.1.2 + g.1 p.1.2)
    rw [add_mul, hf p, hg p]
    ring
  smul_mem' := by
    intro c f hf p
    change (c * f.2 p) * _ = c * f.1 p.1.1 - c * f.1 p.1.2
    rw [mul_assoc, hf p]
    ring

theorem isClosed_sourceSubmodule (α : ℝ≥0) : IsClosed (sourceSubmodule X α : Set (SourceAmbient X)) := by
  change IsClosed {f : SourceAmbient X | ∀ p : OffDiagonal X,
    f.2 p * dist p.1.1 p.1.2 ^ (α : ℝ) = f.1 p.1.1 - f.1 p.1.2}
  simp only [Set.ofPred_forall]
  apply isClosed_iInter
  intro p
  apply isClosed_eq
  · exact ((BoundedContinuousFunction.evalCLM ℝ p).continuous.comp continuous_snd).mul continuous_const
  · exact ((BoundedContinuousFunction.evalCLM ℝ p.1.1).continuous.comp continuous_fst).sub
      ((BoundedContinuousFunction.evalCLM ℝ p.1.2).continuous.comp continuous_fst)

/-- The norm is inherited from the product (maximum of the two sup norms). -/
abbrev Source (α : ℝ≥0) := sourceSubmodule X α


/-- Canonical inherited structures, with the dependent ambient space explicit. -/
instance sourceNormedAddCommGroup (α : ℝ≥0) : NormedAddCommGroup (Source X α) :=
  Submodule.normedAddCommGroup (𝕜 := ℝ) (E := SourceAmbient X) (sourceSubmodule X α)

instance sourceNormedSpace (α : ℝ≥0) : NormedSpace ℝ (Source X α) :=
  Submodule.normedSpace (𝕜 := ℝ) (E := SourceAmbient X) (sourceSubmodule X α)

instance sourceCompleteSpace (α : ℝ≥0) : CompleteSpace (Source X α) :=
  (isClosed_sourceSubmodule X α).completeSpace_coe

variable {X}

/-- The represented bounded continuous function. -/
def values {α : ℝ≥0} (f : Source X α) : X →ᵇ ℝ := f.val.1

/-- Its bounded continuous difference quotient off the diagonal. -/
def quotient {α : ℝ≥0} (f : Source X α) : OffDiagonal X →ᵇ ℝ := f.val.2

theorem quotient_eq {α : ℝ≥0} (f : Source X α) (p : OffDiagonal X) :
    quotient f p = (values f p.1.1 - values f p.1.2) / dist p.1.1 p.1.2 ^ (α : ℝ) := by
  have hd : 0 < dist p.1.1 p.1.2 := dist_pos.mpr p.property
  exact (eq_div_iff (Real.rpow_pos_of_pos hd _).ne').2 (f.property p)

theorem source_ext {α : ℝ≥0} {f g : Source X α}
    (h : ∀ x, values f x = values g x) : f = g := by
  apply Subtype.ext
  apply Prod.ext
  · exact DFunLike.ext _ _ h
  · apply DFunLike.ext
    intro p
    change quotient f p = quotient g p
    rw [quotient_eq, quotient_eq, h p.1.1, h p.1.2]

theorem norm_source_eq {α : ℝ≥0} (f : Source X α) :
    ‖f‖ = max ‖values f‖ ‖quotient f‖ := rfl

theorem abs_values_le_norm {α : ℝ≥0} (f : Source X α) (x : X) : |values f x| ≤ ‖f‖ := by
  calc
    |values f x| ≤ ‖values f‖ := (values f).norm_coe_le_norm x
    _ ≤ ‖f‖ := norm_fst_le f.val

theorem abs_quotient_le_norm {α : ℝ≥0} (f : Source X α) (p : OffDiagonal X) :
    |quotient f p| ≤ ‖f‖ := by
  calc
    |quotient f p| ≤ ‖quotient f‖ := (quotient f).norm_coe_le_norm p
    _ ≤ ‖f‖ := norm_snd_le f.val

theorem values_holder_bound {α : ℝ≥0} (f : Source X α) (x y : X) :
    |values f x - values f y| ≤ ‖f‖ * dist x y ^ (α : ℝ) := by
  by_cases hxy : x = y
  · subst y
    simp only [sub_self, abs_zero]
    positivity
  · let p : OffDiagonal X := ⟨(x, y), hxy⟩
    have hd : 0 < dist x y ^ (α : ℝ) := Real.rpow_pos_of_pos (dist_pos.mpr hxy) _
    have heq := f.property p
    change quotient f p * dist x y ^ (α : ℝ) = values f x - values f y at heq
    rw [← heq, abs_mul, abs_of_pos hd]
    exact mul_le_mul_of_nonneg_right (abs_quotient_le_norm f p) hd.le

/-- Construct a source from an actual bounded continuous function and a proved
finite Hölder constant. The difference quotient is built, not supplied. -/
def ofBounded {α : ℝ≥0} (f : X →ᵇ ℝ) (C : ℝ)
    (hC : ∀ x y, |f x - f y| ≤ C * dist x y ^ (α : ℝ)) : Source X α := by
  let q : OffDiagonal X → ℝ := fun p => (f p.1.1 - f p.1.2) / dist p.1.1 p.1.2 ^ (α : ℝ)
  have hpos : ∀ p : OffDiagonal X, 0 < dist p.1.1 p.1.2 ^ (α : ℝ) :=
    fun p => Real.rpow_pos_of_pos (dist_pos.mpr p.property) _
  have hdist : Continuous (fun p : OffDiagonal X => dist p.1.1 p.1.2) :=
    (continuous_fst.comp continuous_subtype_val).dist (continuous_snd.comp continuous_subtype_val)
  have hcont : Continuous q :=
    ((f.continuous.comp (continuous_fst.comp continuous_subtype_val)).sub
      (f.continuous.comp (continuous_snd.comp continuous_subtype_val))).div
      (hdist.rpow_const (fun _ => Or.inr α.coe_nonneg)) (fun p => (hpos p).ne')
  have hb : ∀ p, ‖q p‖ ≤ C := by
    intro p
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (hpos p)]
    exact (div_le_iff₀ (hpos p)).2 (hC _ _)
  let g := BoundedContinuousFunction.ofNormedAddCommGroup q hcont C hb
  refine ⟨(f, g), ?_⟩
  intro p
  change ((f p.1.1 - f p.1.2) / dist p.1.1 p.1.2 ^ (α : ℝ)) *
    dist p.1.1 p.1.2 ^ (α : ℝ) = f p.1.1 - f p.1.2
  exact div_mul_cancel₀ _ (hpos p).ne'

@[simp] theorem values_ofBounded {α : ℝ≥0} (f : X →ᵇ ℝ) (C : ℝ)
    (hC : ∀ x y, |f x - f y| ≤ C * dist x y ^ (α : ℝ)) : values (ofBounded f C hC) = f := rfl


/-- The graph norm agrees, up to the usual max/sum convention, with the
sup norm plus a Hölder constant. -/
theorem norm_ofBounded_le {α : ℝ≥0} (f : X →ᵇ ℝ) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ x y, |f x - f y| ≤ C * dist x y ^ (α : ℝ)) :
    ‖ofBounded f C hC‖ ≤ max ‖f‖ C := by
  change max ‖f‖ ‖(_ : OffDiagonal X →ᵇ ℝ)‖ ≤ max ‖f‖ C
  apply max_le_max le_rfl
  apply BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ hC0
  intro p
  have hd : 0 < dist p.1.1 p.1.2 ^ (α : ℝ) := Real.rpow_pos_of_pos (dist_pos.mpr p.property) _
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hd]
  exact (div_le_iff₀ hd).2 (hC _ _)


end Steklov.Realization.Analytic.Holder
