module

public import SteklovLean.Realization.Finite.StackingFields

@[expose] public section

noncomputable section
namespace SteklovLean.Realization.Finite
open FraserSargentProperEmbedding (HalfCylinder)
set_option backward.isDefEq.respectTransparency false

variable (ell : ℕ) (n : ℕ → ℕ)
  (angle : (i : ℕ) → Fin (n i) → Real.Angle)
  (waist : (i : ℕ) → Fin (n i) → ℝ)
  (alpha : ℕ → ℝ) (i : ℕ) (j : Fin (n i))

/-- All sources of a half gap other than its marked pole. The two
neighbouring interfaces need not be separated from each other. -/
abbrev StackingOtherSources :=
  {k : Fin (n i) // k ≠ j} ⊕
    {_k : Fin (n (i-1)) // 0 < i-1 ∧ i-1 < ell} ⊕
    {_k : Fin (n (i+1)) // 0 < i+1 ∧ i+1 < ell}

def stackingOtherAngle : StackingOtherSources ell n i j → Real.Angle
  | .inl k => angle i k.1
  | .inr (.inl k) => angle (i-1) k.1
  | .inr (.inr k) => angle (i+1) k.1

def stackingOtherWeight : StackingOtherSources ell n i j → ℝ
  | .inl k => waist i k.1
  | .inr (.inl k) => -(waist (i-1) k.1)/2
  | .inr (.inr k) => -(waist (i+1) k.1)/2

theorem active_sum (p : Prop) [Decidable p] {m : ℕ} (f : Fin m → ℝ) :
    (∑ k : {_k : Fin m // p}, f k.1) = if p then ∑ k, f k else 0 := by
  rw [← Finset.sum_subtype (s := Finset.univ.filter (fun _ : Fin m => p))
    (p := fun _ => p) (by intro k; simp only [Finset.mem_filter,Finset.mem_univ,true_and]) f]
  split <;> simp_all

theorem stackingOtherSources_sum (K : Real.Angle → ℝ) :
    (∑ k, stackingOtherWeight ell n waist i j k * K (stackingOtherAngle ell n angle i j k)) =
      (∑ k ∈ Finset.univ.erase j, waist i k * K (angle i k)) -
      ((if 0 < i-1 ∧ i-1 < ell then ∑ k, waist (i-1) k * K (angle (i-1) k) else 0) +
       (if 0 < i+1 ∧ i+1 < ell then ∑ k, waist (i+1) k * K (angle (i+1) k) else 0))/2 := by
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
  simp only [stackingOtherWeight,stackingOtherAngle]
  rw [Finset.sum_subtype (s := Finset.univ.erase j) (p := fun k => k ≠ j)
    (by intro k; simp) (fun k => waist i k * K (angle i k))]
  rw [active_sum _ (fun k => -(waist (i-1) k)/2*K (angle (i-1) k)),
    active_sum _ (fun k => -(waist (i+1) k)/2*K (angle (i+1) k))]
  simp only [div_mul_eq_mul_div,neg_mul,← Finset.sum_div,Finset.sum_neg_distrib]
  split <;> split <;> ring

theorem stackingOtherAngle_ne
    (hself : ∀ k, k ≠ j → angle i j ≠ angle i k)
    (hprev : 0 < i-1 ∧ i-1 < ell → ∀ k, angle i j ≠ angle (i-1) k)
    (hnext : 0 < i+1 ∧ i+1 < ell → ∀ k, angle i j ≠ angle (i+1) k)
    (k : StackingOtherSources ell n i j) :
    angle i j ≠ stackingOtherAngle ell n angle i j k := by
  rcases k with k | k | k
  · exact hself k.1 k.2
  · exact hprev k.2 k.1
  · exact hnext k.2 k.1

/-- Exact signed pole decomposition of the actual adjacent sheet difference. -/
theorem stackingHalfGap_signed_sources (hi : 0 < i ∧ i < ell)
    (q : HalfCylinder (Real.artanh (4/5 : ℝ))) :
    stackingHalfGap ell n angle waist alpha i q =
      stackingHalfGapHeight alpha i * upsilon (4/5) q.1 +
      waist i j * boundaryCylinderPoleFieldExtension (4/5) (angle i j) q +
      ∑ k, stackingOtherWeight ell n waist i j k *
        boundaryCylinderPoleFieldExtension (4/5) (stackingOtherAngle ell n angle i j k) q := by
  rw [stackingHalfGap_eq,stackingOtherSources_sum ell n angle waist i j
    (fun θ => boundaryCylinderPoleFieldExtension (4/5) θ q)]
  simp only [stackingInterfaceField,ite_eq_left hi]
  have h := Finset.sum_erase_add (s := Finset.univ)
    (f := fun k => waist i k * boundaryCylinderPoleFieldExtension (4/5) (angle i k) q)
    (Finset.mem_univ j)
  linear_combination -h

end SteklovLean.Realization.Finite
