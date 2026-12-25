module

public import SteklovLean.Realization.Finite.CoerciveInverseJets
public import SteklovLean.Realization.Finite.ScaledInverseJets

@[expose] public section

/-! Physical-scale inverse bounds on convex target patches. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
open Set
open scoped ContDiff
namespace SteklovLean.Realization.Finite

/-- Normalization of a map by the physical radius in both carriers. -/
def normalizeMap {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (r : ℝ) (f : E → F) (x : E) : F :=
  r⁻¹ • f (r • x)

/-- The first derivative is unchanged by simultaneous positive scaling of
source and target. -/
theorem fderiv_normalizeMap
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {r : ℝ} (hr : 0 < r) (f : E → F) (x : E)
    (hf : DifferentiableAt ℝ f (r • x)) :
    fderiv ℝ (normalizeMap r f) x = fderiv ℝ f (r • x) := by
  have hl : HasFDerivAt (fun y : E => r • y)
      (r • ContinuousLinearMap.id ℝ E) x :=
    (hasFDerivAt_id x).const_smul r
  have hh := ((hf.hasFDerivAt.comp x hl).const_smul r⁻¹).fderiv
  change fderiv ℝ (normalizeMap r f) x = _ at hh
  rw [hh]
  ext v
  simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    map_smul, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]


/-- Uniform physical inverse estimate across all charts with fixed bounds
on normalized forward jets and inverse coercivity. -/
theorem uniform_scaled_displacement_inverse
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (k : ℕ) {a A B D : ℝ} (ha : 0 < a) (ha1 : a < 1)
    (hA : 1 ≤ A) (hB : 1 ≤ B) (hD : 1 ≤ D) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {U : Set E}, IsOpen U → Convex ℝ U →
      ∀ (f g : E → E) {r : ℝ}, 0 < r →
      (∀ x ∈ U, ∀ y ∈ U, dist x y ≤ 2*r) →
      (∀ q ∈ U, ContDiffAt ℝ (k+1) f (g q)) →
      (∀ q ∈ U, ContDiffAt ℝ (k+1) g q) →
      (∀ q ∈ U, f (g q) = q) →
      (∀ q ∈ U, ‖r⁻¹ • g q‖ ≤ D) →
      (∀ i ≤ k+1, ∀ q ∈ U,
        ‖iteratedFDeriv ℝ i (normalizeMap r f) (r⁻¹ • g q)‖ ≤ A) →
      (∀ q ∈ U, ∀ v, ‖v‖ ≤ B * ‖fderiv ℝ (normalizeMap r f) (r⁻¹ • g q) v‖) →
      ScaledHolder.MemScaledHolder U k a r g ∧
      ScaledHolder.scaledHolderNorm U k a r g ≤ (((k:ℝ)+1) + (2:ℝ)^(1-a)) * (r*C) := by
  obtain ⟨C,hC,hbound⟩ := uniform_coercive_inverse_jets
    (E := E) (F := E) rfl k hA hB hD
  refine ⟨C,hC,?_⟩
  intro U ho hc f g r hr hd hf hg he hz hj hb
  have hfn (x : E) (hx : x ∈ (fun y : E => r • y) ⁻¹' U) :
      ContDiffAt ℝ (k+1) (normalizeMap r f) (normalizeMap r g x) := by
    have hh : r • normalizeMap r g x = g (r • x) := by
      simp only [normalizeMap, smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
    have hfg := hf _ hx
    rw [← hh] at hfg
    exact ((hfg.comp _ ((contDiff_const.smul contDiff_id).contDiffAt)).const_smul r⁻¹)
  have hgn (x : E) (hx : x ∈ (fun y : E => r • y) ⁻¹' U) :
      ContDiffAt ℝ (k+1) (normalizeMap r g) x :=
    (((hg _ hx).comp _ ((contDiff_const.smul contDiff_id).contDiffAt))).const_smul r⁻¹
  have hright (x : E) (hx : x ∈ (fun y : E => r • y) ⁻¹' U) :
      normalizeMap r f (normalizeMap r g x) = x := by
    simp only [normalizeMap, smul_smul, mul_inv_cancel₀ hr.ne', one_smul, he _ hx,
      inv_mul_cancel₀ hr.ne']
  have hh := hbound ((fun y : E => r • y) ⁻¹' U) (ho.preimage (continuous_const_smul r))
    (normalizeMap r f) (normalizeMap r g)
    (fun x hx => ⟨hgn x hx, hfn x hx⟩) hright
    (fun x hx => by simpa only [normalizeMap, smul_smul, inv_mul_cancel₀ hr.ne', one_smul] using hz _ hx)
    (fun i hi x hx => by simpa only [normalizeMap, smul_smul, inv_mul_cancel₀ hr.ne', one_smul] using hj i hi _ hx)
    (fun x hx => by simpa only [normalizeMap, smul_smul, inv_mul_cancel₀ hr.ne', one_smul] using hb _ hx)
  apply ScaledHolder.scaled_norm_of_normalized_jets ho hc ha ha1 hr
    (zero_le_one.trans hC) hd hg
  intro j hj' x hx
  change ‖iteratedFDeriv ℝ j (normalizeMap r g) (r⁻¹ • x)‖ ≤ C
  apply hh j hj'
  change r • (r⁻¹ • x) ∈ U
  simpa only [smul_smul, mul_inv_cancel₀ hr.ne', one_smul] using hx

end SteklovLean.Realization.Finite


