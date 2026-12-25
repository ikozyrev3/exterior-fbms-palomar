module

public import SteklovLean.Realization.Embedding.SurfaceTube

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! Gluing of the tube condition from the pieces of a surface: sheets which are apart from each other, and bridges
which are apart from each other and reach the sheets only through their seams. -/
noncomputable section
open Set Metric
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SteklovLean.Realization.Embedding
open SteklovLean.Realization.Finite

private abbrev E := ExteriorAmbient

/-- **Gluing.** Two points of one sheet or of one bridge at distance at most `cτ` satisfy the tube condition with the
constant `K₀/τ`, different sheets and different bridges have distance more than `cτ`, and between a point of a bridge
and a close point of a sheet there is a point of a seam at a comparable distance. Then the union satisfies the tube
condition with a constant `K/τ`. -/
theorem tube_of_pieces {c K₀ Λ : ℝ} (hc : 0 < c) (hK₀ : 0 < K₀) (hΛ : 0 ≤ Λ) : ∃ K : ℝ, 0 < K ∧
    ∀ {I J : Type} {τ : ℝ} {S : I → Set E} {P : J → Set E} {ν : E → E}, 0 < τ →
    (∀ i, ∀ X ∈ S i, ∀ Y ∈ S i, ‖X-Y‖ ≤ c*τ → tubePair (K₀/τ) X Y (ν X) (ν Y)) →
    (∀ i j, i ≠ j → ∀ X ∈ S i, ∀ Y ∈ S j, c*τ < ‖X-Y‖) →
    (∀ e, ∀ X ∈ P e, ∀ Y ∈ P e, ‖X-Y‖ ≤ c*τ → tubePair (K₀/τ) X Y (ν X) (ν Y)) →
    (∀ e f, e ≠ f → ∀ X ∈ P e, ∀ Y ∈ P f, c*τ < ‖X-Y‖) →
    (∀ e, ∀ X ∈ P e, ∀ i, ∀ Y ∈ S i, ‖X-Y‖ ≤ c*τ → ∃ j, ∃ Z ∈ S j, Z ∈ P e ∧ ‖X-Z‖ ≤ Λ*‖X-Y‖) →
    surfaceTube (K/τ) ((⋃ i, S i) ∪ ⋃ e, P e) ν := by
  let M := Λ+1
  have hM : 1 ≤ M := by unfold M; linarith
  let e₀ := c/M
  have he₀ : 0 < e₀ := by unfold e₀; positivity
  have Me : M*e₀ = c := by unfold e₀; field_simp
  have ec : e₀ ≤ c := by rw [← Me]; exact le_mul_of_one_le_left he₀.le hM
  let K := 1/e₀+2*(K₀*(3*M^2+2*M))+K₀
  have hK : 0 < K := by positivity
  refine ⟨K,hK,?_⟩
  intro I J τ S P ν ht same diff own apart detour
  have mixed (e : J) (i : I) : ∀ X ∈ P e, ∀ Y ∈ S i, ‖X-Y‖ ≤ e₀*τ →
      tubePair (K₀/τ*(3*M^2+2*M)) X Y (ν X) (ν Y) := by
    intro X hX Y hY near
    obtain ⟨j,Z,hZ,hZ',dz⟩ := detour e X hX i Y hY (near.trans (mul_le_mul_of_nonneg_right ec ht.le))
    have d0 := norm_nonneg (X-Y)
    have d₁ : ‖X-Z‖ ≤ M*‖X-Y‖ := dz.trans (mul_le_mul_of_nonneg_right (by unfold M; linarith) d0)
    have d₂ : ‖Z-Y‖ ≤ M*‖X-Y‖ := by
      have h := norm_sub_le_norm_sub_add_norm_sub Z X Y
      rw [norm_sub_rev Z X] at h
      unfold M; linarith
    have big : M*‖X-Y‖ ≤ c*τ := by
      rw [← Me,mul_assoc]; exact mul_le_mul_of_nonneg_left near (by linarith)
    have hij : j = i := by
      by_contra hne
      exact (diff j i hne Z hZ Y hY).not_ge (d₂.trans big)
    subst hij
    exact (own e X hX Z hZ' (d₁.trans big)).trans (by positivity) (same j Z hZ Y hY (d₂.trans big)) d₁ d₂
  have q₀ : 0 ≤ K₀*(3*M^2+2*M) := by positivity
  have i₀ := one_div_pos.mpr he₀
  have k₁ : K₀/τ ≤ K/τ := div_le_div_of_nonneg_right (by unfold K; linarith) ht.le
  have k₂ : 2*(K₀/τ*(3*M^2+2*M)) ≤ K/τ := by
    calc _ = 2*(K₀*(3*M^2+2*M))/τ := by ring
      _ ≤ _ := div_le_div_of_nonneg_right (by unfold K; linarith) ht.le
  have k₃ : K₀/τ*(3*M^2+2*M) ≤ K/τ := by
    have : 0 ≤ K₀/τ*(3*M^2+2*M) := by positivity
    linarith
  intro X hX Y hY near
  have near : ‖X-Y‖ ≤ e₀*τ := by
    refine near.trans ?_
    rw [one_div_div,div_le_iff₀ hK]
    have h : e₀*(1/e₀) = 1 := by field_simp
    have h' : 0 ≤ e₀*(2*(K₀*(3*M^2+2*M))+K₀) := by positivity
    have : 1 ≤ e₀*K := by unfold K; linarith
    calc τ = τ*1 := (mul_one _).symm
      _ ≤ τ*(e₀*K) := mul_le_mul_of_nonneg_left this ht.le
      _ = _ := by ring
  have near' : ‖Y-X‖ ≤ e₀*τ := by rwa [norm_sub_rev]
  have nc := near.trans (mul_le_mul_of_nonneg_right ec ht.le)
  rcases hX with hX | hX <;> rcases hY with hY | hY
  · obtain ⟨i,hX⟩ := mem_iUnion.mp hX
    obtain ⟨j,hY⟩ := mem_iUnion.mp hY
    by_cases h : i = j
    · subst h; exact (same i X hX Y hY nc).mono k₁
    · exact absurd nc (diff i j h X hX Y hY).not_ge
  · obtain ⟨i,hX⟩ := mem_iUnion.mp hX
    obtain ⟨e,hY⟩ := mem_iUnion.mp hY
    exact (mixed e i Y hY X hX near').symm.mono k₂
  · obtain ⟨e,hX⟩ := mem_iUnion.mp hX
    obtain ⟨i,hY⟩ := mem_iUnion.mp hY
    exact (mixed e i X hX Y hY near).mono k₃
  · obtain ⟨e,hX⟩ := mem_iUnion.mp hX
    obtain ⟨f,hY⟩ := mem_iUnion.mp hY
    by_cases h : e = f
    · subst h; exact (own e X hX Y hY nc).mono k₁
    · exact absurd nc (apart e f h X hX Y hY).not_ge

end SteklovLean.Realization.Embedding
