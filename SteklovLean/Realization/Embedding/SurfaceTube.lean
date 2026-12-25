module

public import SteklovLean.Realization.Embedding.NormalTube
public import SteklovLean.Realization.Embedding.TubeGluing

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! The tube around a set with unit normals. The hypothesis concerns pairs of close points and does not
depend on the sign of the normals; no orientation is used. -/
noncomputable section
open Set Metric
open scoped RealInnerProductSpace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SteklovLean.Realization.Embedding
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.BridgeScale
open SteklovLean.Realization.Finite.AnnulusGraph

private abbrev E := ExteriorAmbient

/-- The opposite normal with the opposite height gives the same point. -/
theorem endpoint_neg (p v : E) (h : ℝ) : endpoint ((p,-v),-h) = endpoint ((p,v),h) := by
  have he : ExpEndpoint p (-v) (-h) = ExpEndpoint p v h := by
    funext y
    unfold ExpEndpoint
    rw [velocity_eq,velocity_eq,neg_smul_neg]
  let chooseEnd := fun (P : E → Prop) => @dite E (∃ y, P y) (Classical.propDecidable _)
    (fun h => h.choose) (fun _ => p)
  exact congrArg chooseEnd he

theorem tubeCondition_self {κ : ℝ} (P N : E) : tubeCondition κ P P N N := by
  unfold tubeCondition; simp

/-- All pairs of close points of `M` satisfy the tube condition with the normals `ν`. -/
def surfaceTube (κ : ℝ) (M : Set E) (ν : E → E) : Prop :=
  ∀ P ∈ M, ∀ Q ∈ M, ‖P-Q‖ ≤ 1/κ → tubePair κ P Q (ν P) (ν Q)

theorem surfaceTube.mono {κ κ' : ℝ} {M : Set E} {ν : E → E} (h : surfaceTube κ M ν) (hκ : 0 < κ) (hk : κ ≤ κ') :
    surfaceTube κ' M ν :=
  fun P hP Q hQ d => (h P hP Q hQ (d.trans (one_div_le_one_div_of_le hκ hk))).mono hk

/-- **The normal exponential map of a surface with the tube condition is injective** for Euclidean speeds up to
`c/κ`. The constant `c` is universal. -/
theorem surface_tube_injective : ∃ c : ℝ, 0 < c ∧ ∀ (κ : ℝ), 1 ≤ κ → ∀ {M : Set E} {ν : E → E},
    (∀ P ∈ M, 1 ≤ ‖P‖ ∧ ‖ν P‖ = 1) → surfaceTube κ M ν →
    InjOn (fun z : E × ℝ => endpoint ((z.1,ν z.1),z.2)) {z | z.1 ∈ M ∧ |z.2| ≤ c/κ} := by
  obtain ⟨c,hc,key⟩ := normal_map_injective
  refine ⟨c,hc,?_⟩
  rintro κ hκ M ν hM tube ⟨P,s⟩ ⟨hP,hs⟩ ⟨Q,t⟩ ⟨hQ,ht⟩ e
  change P ∈ M at hP
  change Q ∈ M at hQ
  change |s| ≤ c/κ at hs
  change |t| ≤ c/κ at ht
  change endpoint ((P,ν P),s) = endpoint ((Q,ν Q),t) at e
  obtain ⟨p₁,p₂⟩ := hM P hP
  obtain ⟨q₁,q₂⟩ := hM Q hQ
  have same (h : tubeCondition κ P Q (ν P) (ν Q) ∨ ¬ ‖P-Q‖ ≤ 1/κ) : P = Q ∧ s = t :=
    key κ hκ P Q _ _ s t p₁ q₁ p₂ q₂ (fun d => h.resolve_right (not_not.mpr d)) hs ht e
  suffices h : P = Q ∧ s = t from Prod.ext h.1 h.2
  by_cases d : ‖P-Q‖ ≤ 1/κ
  · rcases tube P hP Q hQ d with h | h
    · exact same (.inl h)
    · obtain ⟨rfl,_⟩ := key κ hκ P Q (ν P) (-ν Q) s (-t) p₁ q₁ p₂ (by rwa [norm_neg]) (fun _ => h) hs
        (by rwa [abs_neg]) (e.trans (endpoint_neg Q (ν Q) t).symm)
      exact same (.inl (tubeCondition_self _ _))
  · exact same (.inr d)

end SteklovLean.Realization.Embedding
