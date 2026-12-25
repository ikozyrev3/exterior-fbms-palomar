module

public import SteklovLean.Realization.Finite.CriticalDoublingCoordinates
public import SteklovLean.Realization.Finite.InteriorOffDiagonalHeightRate

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology BigOperators
namespace SteklovLean.Realization.Finite
set_option backward.isDefEq.respectTransparency false
variable {I J : Type*} [Fintype I] [Fintype J]

/-- Literal four coordinates of two original interior sources. -/
def doublingFullPairCoordinates (y : FiniteDoublingCoordinates I J) (i k : I) :
    (ℝ × ℝ) × (ℝ × ℝ) :=
  ((doublingOffset y i,doublingOffset y k),(doublingAngle y i,doublingAngle y k))

/-- All distinct pairs over a compact separated original configuration set
lie in ONE compact four-coordinate off-diagonal, including empty pair sets. -/
theorem doublingFullPairCoordinates_compact_offDiagonal
    {K : Set (FiniteDoublingCoordinates I J)} (hK : IsCompact K)
    (hsep : ∀ y ∈ K, Function.Injective (doublingComplexPoint y)) :
    ∃ Q : Set ((ℝ × ℝ) × (ℝ × ℝ)), IsCompact Q ∧
      (∀ z ∈ Q, Complex.exp ((z.1.1 : ℂ)+(z.2.1 : ℂ)*Complex.I) ≠
        Complex.exp ((z.1.2 : ℂ)+(z.2.2 : ℂ)*Complex.I)) ∧
      ∀ y ∈ K, ∀ i k : I, i ≠ k → doublingFullPairCoordinates y i k ∈ Q := by
  let P := {p : I × I // p.1 ≠ p.2}
  let Q := ⋃ p : P, (fun y => doublingFullPairCoordinates y p.1.1 p.1.2) '' K
  refine ⟨Q,isCompact_iUnion (fun p => hK.image ?_),?_,?_⟩
  · unfold doublingFullPairCoordinates doublingOffset doublingAngle
    fun_prop
  · intro z hz
    obtain ⟨p,hp⟩ := mem_iUnion.mp hz
    obtain ⟨y,hy,rfl⟩ := hp
    change doublingComplexPoint y p.1.1 ≠ doublingComplexPoint y p.1.2
    exact fun he => p.2 (hsep y hy he)
  · intro y hy i k hne
    exact mem_iUnion.mpr ⟨⟨(i,k),hne⟩,mem_image_of_mem _ hy⟩

/-- A SINGLE bound controls all original interior off-diagonal fields
for all compact separated configurations and every pair of distinct indices. -/
theorem criticalInteriorInteractions_uniform_linear_rate
    {K : Set (FiniteDoublingCoordinates I J)} (hK : IsCompact K)
    (hsep : ∀ y ∈ K, Function.Injective (doublingComplexPoint y)) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ y ∈ K,
      ∀ hdom : ∀ i, Real.artanh (realizationCriticalParameter d) <
        realizationCriticalHeight d+doublingOffset y i,
      ∀ i k : I, i ≠ k →
      |d*interiorCylinderPoleFieldExtension (realizationCriticalParameter d)
        ((criticalFiniteDoublingData d y hdom).fullPole k)
        ((criticalFiniteDoublingData d y hdom).fullPole i).1| ≤ B*d := by
  obtain ⟨Q,hQ,hQsep,hmem⟩ := doublingFullPairCoordinates_compact_offDiagonal hK hsep
  obtain ⟨B,hB,hbound⟩ := criticalInteriorOffDiagonal_native_height_linear_rate hQ hQsep
  refine ⟨B,hB,?_⟩
  filter_upwards [hbound] with d hd
  intro y hy hdom i k hne
  have hh := hd (doublingFullPairCoordinates y i k) (hmem y hy i k hne)
    0 (hdom i).le (hdom k)
  simpa only [doublingFullPairCoordinates,twoPointNativePole,twoPointNativeEvaluation,
    criticalFiniteDoublingData,zero_add] using hh

/-- The ENTIRE erased sum of other interior sources has O(d), uniformly
on a compact original separated configuration set with bounded original weights. -/
theorem criticalInteriorInteractions_finite_sum_linear_rate [DecidableEq I]
    {K : Set (FiniteDoublingCoordinates I J)} (hK : IsCompact K)
    (hsep : ∀ y ∈ K, Function.Injective (doublingComplexPoint y))
    {W : ℝ} (hW : 0 ≤ W) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ y ∈ K,
      ∀ hdom : ∀ i, Real.artanh (realizationCriticalParameter d) <
        realizationCriticalHeight d+doublingOffset y i,
      (∀ k, |doublingFullWeight y k| ≤ W) → ∀ i : I,
      |∑ k ∈ Finset.univ.erase i, doublingFullWeight y k*
        (d*interiorCylinderPoleFieldExtension (realizationCriticalParameter d)
          ((criticalFiniteDoublingData d y hdom).fullPole k)
          ((criticalFiniteDoublingData d y hdom).fullPole i).1)| ≤ B*d := by
  obtain ⟨B,hB,hbound⟩ := criticalInteriorInteractions_uniform_linear_rate hK hsep
  refine ⟨((Fintype.card I : ℝ)*W+1)*B,by positivity,?_⟩
  filter_upwards [hbound,self_mem_nhdsWithin] with d hb hdpos
  intro y hy hdom hw i
  have hd : 0 < d := hdpos
  calc
    _ ≤ ∑ k ∈ Finset.univ.erase i, |doublingFullWeight y k*
        (d*interiorCylinderPoleFieldExtension (realizationCriticalParameter d)
          ((criticalFiniteDoublingData d y hdom).fullPole k)
          ((criticalFiniteDoublingData d y hdom).fullPole i).1)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Finset.univ.erase i, W*(B*d) := by
      apply Finset.sum_le_sum
      intro k hk
      rw [abs_mul]
      exact mul_le_mul (hw k) (hb y hy hdom i k (Finset.mem_erase.mp hk).1.symm)
        (abs_nonneg _) hW
    _ ≤ ∑ k : I, W*(B*d) := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.erase_subset _ _) (fun _ _ _ => by positivity)
    _ = (Fintype.card I : ℝ)*(W*(B*d)) := by simp
    _ ≤ ((Fintype.card I : ℝ)*W+1)*B*d := by nlinarith [mul_pos hB hd]

end SteklovLean.Realization.Finite


