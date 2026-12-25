module

public import Mathlib

@[expose] public section

/-! **Pieces which cover a connected set once.** Pieces `P` with an identification `r` are mapped to `M` by `f`; near every class the map is open and injective up to `r`, and it is proper. If one point of the connected set `M` has exactly one
class over it, then every point has. This replaces a direct proof that the charts of a surface do not overlap. -/
noncomputable section
open scoped Topology
open Set Filter
namespace Steklov.Realization.Nonlinear
set_option autoImplicit false

/-- A property which holds at one point of a connected set and is locally constant holds everywhere. -/
theorem preconnected_all {X : Type*} [TopologicalSpace X] {M : Set X} (hM : IsPreconnected M) {S : X → Prop} (a : ∀ x ∈ M, S x → ∀ᶠ y in 𝓝[M] x, S y) (b : ∀ x ∈ M, ¬S x → ∀ᶠ y in 𝓝[M] x, ¬S y) {x₀ : X} (h0 : x₀ ∈ M) (h1 : S x₀) :
    ∀ x ∈ M, S x := by
  have : PreconnectedSpace ↥M := isPreconnected_iff_preconnectedSpace.mp hM
  have o1 : IsOpen {x : ↥M | S x} := isOpen_iff_mem_nhds.mpr fun x hx => by
    have := a x x.2 hx
    rw [nhdsWithin_eq_map_subtype_coe x.2] at this
    exact this
  have o2 : IsOpen {x : ↥M | S x}ᶜ := isOpen_iff_mem_nhds.mpr fun x hx => by
    have := b x x.2 hx
    rw [nhdsWithin_eq_map_subtype_coe x.2] at this
    exact this
  have e := IsClopen.eq_univ ⟨isOpen_compl_iff.mp o2, o1⟩ ⟨⟨x₀, h0⟩, h1⟩
  intro x hx
  have : (⟨x, hx⟩ : ↥M) ∈ {x : ↥M | S x} := by rw [e]; trivial
  exact this

/-- The local properties of the map `f` of the pieces to `M`, with the identification `r`. -/
structure IsPieceCover {X P : Type*} [TopologicalSpace X] [TopologicalSpace P] (M : Set X) (f : P → X) (r : P → P → Prop) : Prop where
  equiv : Equivalence r
  resp : ∀ a b, r a b → f a = f b
  into : ∀ p, f p ∈ M
  cont : Continuous f
  /-- Near a class the map covers a neighbourhood in `M`. -/
  isOpen : ∀ p, ∀ O : Set P, IsOpen O → (∀ a, r p a → a ∈ O) → f '' O ∈ 𝓝[M] (f p)
  /-- Near a class the map is injective up to `r`. -/
  inj : ∀ p, ∃ O : Set P, IsOpen O ∧ (∀ a, r p a → a ∈ O) ∧ ∀ a ∈ O, ∀ b ∈ O, f a = f b → r a b
  /-- Different classes are separated. -/
  sep : ∀ p q, ¬r p q → ∃ O O' : Set P, IsOpen O ∧ IsOpen O' ∧ (∀ a, r p a → a ∈ O) ∧ (∀ a, r q a → a ∈ O') ∧ ∀ a ∈ O, ∀ b ∈ O', ¬r a b
  proper : ∀ x ∈ M, ∃ C : Set P, IsCompact C ∧ ∀ᶠ y in 𝓝[M] x, ∀ p, f p = y → ∃ p' ∈ C, r p p'

/-- **One simple point is enough.** -/
theorem IsPieceCover.single {X P : Type*} [TopologicalSpace X] [T2Space X] [TopologicalSpace P] {M : Set X} {f : P → X} {r : P → P → Prop} (h : IsPieceCover M f r) (hM : IsPreconnected M) {p₀ : P} (one : ∀ p, f p = f p₀ → r p₀ p) :
    (∀ x ∈ M, ∃ p, f p = x) ∧ ∀ a b, f a = f b → r a b := by
  have cover : ∀ x ∈ M, ∃ p, f p = x := by
    refine preconnected_all hM (S := fun x => ∃ p, f p = x) ?_ ?_ (h.into p₀) ⟨p₀, rfl⟩
    · rintro _ - ⟨p, rfl⟩
      filter_upwards [h.isOpen p univ isOpen_univ fun _ _ => trivial] with y ⟨q, _, hq⟩ using ⟨q, hq⟩
    · intro x hx no
      obtain ⟨C, hC, ev⟩ := h.proper x hx
      have cl : IsClosed (f '' C) := (hC.image h.cont).isClosed
      have nx : (f '' C)ᶜ ∈ 𝓝 x := cl.isOpen_compl.mem_nhds fun ⟨p, _, e⟩ => no ⟨p, e⟩
      filter_upwards [ev, mem_nhdsWithin_of_mem_nhds nx] with y h1 h2 ⟨p, hp⟩
      obtain ⟨p', c, e⟩ := h1 p hp
      exact h2 ⟨p', c, (h.resp _ _ e).symm.trans hp⟩
  refine ⟨cover, fun a b hab => ?_⟩
  refine preconnected_all hM (S := fun x => ∀ a b, f a = x → f b = x → r a b) ?_ ?_ (h.into p₀) (fun a b ha hb => h.equiv.trans (h.equiv.symm (one a ha)) (one b hb)) (f a) (h.into a) a b rfl hab.symm
  · intro x hx un
    obtain ⟨p, rfl⟩ := cover x hx
    obtain ⟨C, hC, ev⟩ := h.proper _ hx
    obtain ⟨O, oO, cO, iO⟩ := h.inj p
    have cl : IsClosed (f '' (C \ O)) := ((hC.diff oO).image h.cont).isClosed
    have nx : (f '' (C \ O))ᶜ ∈ 𝓝 (f p) := cl.isOpen_compl.mem_nhds fun ⟨c, hc, e⟩ => hc.2 (cO c (un p c rfl e))
    filter_upwards [ev, mem_nhdsWithin_of_mem_nhds nx] with y h1 h2 a b ha hb
    have key (c : P) (hc : f c = y) : ∃ c' ∈ O, r c c' ∧ f c' = y := by
      obtain ⟨c', k, e⟩ := h1 c hc
      have fe := (h.resp _ _ e).symm.trans hc
      exact ⟨c', by_contra fun no => h2 ⟨c', ⟨k, no⟩, fe⟩, e, fe⟩
    obtain ⟨a', a1, a2, a3⟩ := key a ha
    obtain ⟨b', b1, b2, b3⟩ := key b hb
    exact h.equiv.trans a2 (h.equiv.trans (iO a' a1 b' b1 (a3.trans b3.symm)) (h.equiv.symm b2))
  · intro x hx no
    push Not at no
    obtain ⟨a, b, ha, hb, nr⟩ := no
    obtain ⟨O, O', o1, o2, c1, c2, s⟩ := h.sep a b nr
    have k1 := h.isOpen a O o1 c1
    have k2 := h.isOpen b O' o2 c2
    rw [ha] at k1
    rw [hb] at k2
    filter_upwards [k1, k2] with y ⟨a', m1, e1⟩ ⟨b', m2, e2⟩ all
    exact s a' m1 b' m2 (all a' b' e1 e2)


end Steklov.Realization.Nonlinear
