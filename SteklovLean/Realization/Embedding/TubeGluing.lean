module

public import SteklovLean.Realization.Embedding.ChartTube

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace SteklovLean.Realization.Finite.AnnulusGraph
end SteklovLean.Realization.Finite.AnnulusGraph

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! The tube condition up to the sign of the normals, and its composition through an intermediate point.
The pregluing consists of several pieces with a common tangent plane along their edges; the
composition compares points of different pieces. -/
noncomputable section
open Set Metric
open scoped RealInnerProductSpace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SteklovLean.Realization.Embedding
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.BridgeScale
open SteklovLean.Realization.Finite.AnnulusGraph

private abbrev E := ExteriorAmbient

/-- The tube condition for one of the two choices of the second normal. -/
def tubePair (κ : ℝ) (P Q N M : E) : Prop := tubeCondition κ P Q N M ∨ tubeCondition κ P Q N (-M)

theorem tubeCondition.pair {κ : ℝ} {P Q N M : E} (h : tubeCondition κ P Q N M) : tubePair κ P Q N M := .inl h

theorem tubePair.mono {κ κ' : ℝ} {P Q N M : E} (h : tubePair κ P Q N M) (hk : κ ≤ κ') : tubePair κ' P Q N M :=
  h.imp (·.mono hk) (·.mono hk)

theorem tubePair.neg_right {κ : ℝ} {P Q N M : E} (h : tubePair κ P Q N M) : tubePair κ P Q N (-M) := by
  rcases h with h | h
  · exact .inr (by rwa [neg_neg])
  · exact .inl h

theorem tubePair.neg_left {κ : ℝ} {P Q N M : E} (h : tubePair κ P Q N M) : tubePair κ P Q (-N) M := by
  rcases h with h | h
  · exact .inr h.neg
  · exact .inl (by simpa using h.neg)

/-- The normals may be replaced by normals of the same planes. -/
theorem tubePair.congr {κ : ℝ} {P Q N M N' M' : E} (h : tubePair κ P Q N M) (hN : N' = N ∨ N' = -N)
    (hM : M' = M ∨ M' = -M) : tubePair κ P Q N' M' := by
  rcases hN with rfl | rfl <;> rcases hM with rfl | rfl
  · exact h
  · exact h.neg_right
  · exact h.neg_left
  · exact h.neg_left.neg_right

/-- The condition with the two points exchanged. -/
theorem tubeCondition.symm {κ : ℝ} {P Q N M : E} (h : tubeCondition κ P Q N M) :
    tubeCondition (2*κ) Q P M N := by
  obtain ⟨h₁,h₂⟩ := h
  have e : ⟪P-Q,M⟫ = -⟪Q-P,N⟫-⟪P-Q,N-M⟫ := by
    rw [inner_sub_right,← neg_sub P Q,inner_neg_left]; ring
  have h₃ := (abs_real_inner_le_norm (P-Q) (N-M)).trans (mul_le_mul_of_nonneg_left h₂ (norm_nonneg _))
  refine ⟨?_,?_⟩
  · rw [e,norm_sub_rev Q P]
    have := abs_sub (-⟪Q-P,N⟫) ⟪P-Q,N-M⟫
    rw [abs_neg] at this
    linarith
  · rw [norm_sub_rev M N,norm_sub_rev Q P]
    have := (norm_nonneg _).trans h₂
    linarith

theorem tubePair.symm {κ : ℝ} {P Q N M : E} (h : tubePair κ P Q N M) : tubePair (2*κ) Q P M N := by
  rcases h with h | h
  · exact .inl h.symm
  · exact (tubePair.neg_left (.inl h.symm)).congr (.inl (neg_neg M).symm) (.inl rfl)

/-- **Composition.** The intermediate point `Z` is not much farther from the two points than they are from
each other. -/
theorem tubeCondition.trans {κ m : ℝ} (hκ : 0 ≤ κ) {P Z Q N L M : E} (h : tubeCondition κ P Z N L)
    (h' : tubeCondition κ Z Q L M) (d₁ : ‖P-Z‖ ≤ m*‖P-Q‖) (d₂ : ‖Z-Q‖ ≤ m*‖P-Q‖) :
    tubeCondition (κ*(3*m^2+2*m)) P Q N M := by
  let D := ‖P-Q‖
  have hD : 0 ≤ D := norm_nonneg _
  have m0 : 0 ≤ m*D := (norm_nonneg _).trans d₁
  obtain ⟨a₁,a₂⟩ := h
  obtain ⟨b₁,b₂⟩ := h'
  have s₁ : ‖P-Z‖^2 ≤ (m*D)^2 := pow_le_pow_left₀ (norm_nonneg _) d₁ 2
  have s₂ : ‖Z-Q‖^2 ≤ (m*D)^2 := pow_le_pow_left₀ (norm_nonneg _) d₂ 2
  have c₁ := a₁.trans (mul_le_mul_of_nonneg_left s₁ hκ)
  have c₂ := b₁.trans (mul_le_mul_of_nonneg_left s₂ hκ)
  have c₃ := a₂.trans (mul_le_mul_of_nonneg_left d₁ hκ)
  have c₄ := b₂.trans (mul_le_mul_of_nonneg_left d₂ hκ)
  have c₅ : |⟪Q-Z,N-L⟫| ≤ (m*D)*(κ*(m*D)) := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [norm_sub_rev Q Z]
    exact mul_le_mul d₂ c₃ (norm_nonneg _) m0
  have e : ⟪Q-P,N⟫ = ⟪Z-P,N⟫+(⟪Q-Z,L⟫+⟪Q-Z,N-L⟫) := by
    rw [← inner_add_right,add_sub_cancel,← inner_add_left,sub_add_sub_cancel']
  have hz : 0 ≤ κ*(m*D) := mul_nonneg hκ m0
  refine ⟨?_,?_⟩
  · rw [e]
    have t₁ := abs_add_le ⟪Z-P,N⟫ (⟪Q-Z,L⟫+⟪Q-Z,N-L⟫)
    have t₂ := abs_add_le ⟪Q-Z,L⟫ ⟪Q-Z,N-L⟫
    have t₃ : 0 ≤ κ*(m*D)*D := mul_nonneg hz hD
    change _ ≤ κ*(3*m^2+2*m)*D^2
    linarith
  · have t := norm_sub_le_norm_sub_add_norm_sub N L M
    have t₃ : 0 ≤ κ*m^2*D := by positivity
    change _ ≤ κ*(3*m^2+2*m)*D
    linarith

theorem tubePair.trans {κ m : ℝ} (hκ : 0 ≤ κ) {P Z Q N L M : E} (h : tubePair κ P Z N L)
    (h' : tubePair κ Z Q L M) (d₁ : ‖P-Z‖ ≤ m*‖P-Q‖) (d₂ : ‖Z-Q‖ ≤ m*‖P-Q‖) :
    tubePair (κ*(3*m^2+2*m)) P Q N M := by
  rcases h with h | h
  · exact h'.imp (h.trans hκ · d₁ d₂) (h.trans hκ · d₁ d₂)
  · exact h'.neg_left.imp (h.trans hκ · d₁ d₂) (h.trans hκ · d₁ d₂)

/-- A common isometry. -/
theorem tubePair.isometry {κ : ℝ} {P Q N M : E} (h : tubePair κ P Q N M) (T : E ≃ₗᵢ[ℝ] E) (p : E) :
    tubePair κ (p+T P) (p+T Q) (T N) (T M) := by
  rcases h with h | h
  · exact .inl (h.isometry T p)
  · exact .inr (by rw [← map_neg]; exact h.isometry T p)

end SteklovLean.Realization.Embedding
