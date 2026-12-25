module

public import Mathlib.Topology.Connected.Clopen

@[expose] public section

/-! **Pieces glued along an equivalence relation parametrize a connected space.** `f : P → M` is continuous and proper, `r` is a closed equivalence relation on `P` with compact classes (the identification of the pieces along their edges). Near every class `f` covers a neighbourhood and is
injective modulo `r`. If `M` is connected and one point of `M` has only one class over it, then `f` is onto and injective modulo `r`: the points covered, and the points covered twice, form open and closed sets. -/
open Set Filter Topology
set_option autoImplicit false
namespace Steklov.Realization.Nonlinear

/-- An ultrafilter below a filter on the target lifts to the source, if it contains the range. -/
theorem exists_ultrafilter_lift {A B : Type*} (g : A → B) (u : Ultrafilter B) (h : range g ∈ u) : ∃ v : Ultrafilter A, Tendsto g v u := by
  haveI : NeBot (comap g (u : Filter B)) := comap_neBot_iff.mpr fun t ht => by
    obtain ⟨b, hb, a, rfl⟩ := u.neBot.nonempty_of_mem (inter_mem ht h)
    exact ⟨a, hb⟩
  exact ⟨Ultrafilter.of (comap g u), tendsto_comap.mono_left (Ultrafilter.of_le _)⟩

/-- `f` maps the glued pieces to `M`, properly and as a local homeomorphism. -/
structure GluedParametrization {P E : Type*} [TopologicalSpace P] [TopologicalSpace E] (M : Set E) (f : P → E) (r : Setoid P) : Prop where
  continuous : Continuous f
  into : ∀ p, f p ∈ M
  closed : IsClosed {q : P × P | r q.1 q.2}
  compact : ∀ p, IsCompact {q | r p q}
  covers : ∀ p, ∀ U : Set P, IsOpen U → {q | r p q} ⊆ U → f '' U ∈ 𝓝[M] (f p)
  injective : ∀ p, ∃ U : Set P, IsOpen U ∧ {q | r p q} ⊆ U ∧ ∀ a ∈ U, ∀ b ∈ U, f a = f b → r a b
  proper : ∀ u : Ultrafilter P, ∀ X ∈ M, Tendsto f u (𝓝 X) → ∃ p, (u : Filter P) ≤ 𝓝 p

variable {P E : Type*} [TopologicalSpace P] [TopologicalSpace E] [T2Space E] {M : Set E} {f : P → E} {r : Setoid P}

/-- **The pieces cover the surface.** -/
theorem GluedParametrization.surjOn (h : GluedParametrization M f r) (hM : IsPreconnected M) [Nonempty P] {X : E} (hX : X ∈ M) : ∃ p, f p = X := by
  haveI : PreconnectedSpace M := isPreconnected_iff_preconnectedSpace.mp hM
  let F : P → M := fun p => ⟨f p, h.into p⟩
  have cF : Continuous F := h.continuous.subtype_mk _
  have op : IsOpen (range F) := isOpen_iff_mem_nhds.mpr (by
    rintro _ ⟨p, rfl⟩
    refine mem_nhds_subtype_iff_nhdsWithin.mpr (mem_of_superset (h.covers p univ isOpen_univ (subset_univ _)) ?_)
    rintro _ ⟨a, -, rfl⟩
    exact ⟨F a, ⟨a, rfl⟩, rfl⟩)
  have cl : IsClosed (range F) := isClosed_iff_ultrafilter.mpr fun x u hu hr => by
    obtain ⟨v, hv⟩ := exists_ultrafilter_lift F u hr
    have t : Tendsto F v (𝓝 x) := hv.mono_right hu
    obtain ⟨p, hp⟩ := h.proper v x x.2 ((continuous_subtype_val.tendsto x).comp t)
    exact ⟨p, tendsto_nhds_unique ((cF.tendsto p).mono_left hp) t⟩
  have all : range F = univ := IsClopen.eq_univ ⟨cl, op⟩ (range_nonempty F)
  obtain ⟨p, hp⟩ : (⟨X, hX⟩ : M) ∈ range F := all ▸ mem_univ _
  exact ⟨p, congrArg Subtype.val hp⟩

/-- **The pieces overlap only where they are identified**, if this holds over one point. -/
theorem GluedParametrization.injective_mod (h : GluedParametrization M f r) (hM : IsPreconnected M) {p₀ : P} (one : ∀ q, f q = f p₀ → r q p₀) {p q : P} (e : f p = f q) : r p q := by
  haveI : PreconnectedSpace M := isPreconnected_iff_preconnectedSpace.mp hM
  let F : P → M := fun p => ⟨f p, h.into p⟩
  have cF : Continuous F := h.continuous.subtype_mk _
  let Q := {s : P × P // ¬ r s.1 s.2 ∧ F s.1 = F s.2}
  let Φ : Q → M := fun s => F s.1.1
  have op : IsOpen (range Φ) := isOpen_iff_mem_nhds.mpr (by
    rintro _ ⟨⟨⟨a, b⟩, nab, eab⟩, rfl⟩
    have sub : {x | r a x} ×ˢ {x | r b x} ⊆ {s : P × P | r s.1 s.2}ᶜ := fun s hs c => nab (r.trans hs.1 (r.trans c (r.symm hs.2)))
    obtain ⟨U, V, oU, oV, aU, bV, UV⟩ := generalized_tube_lemma (h.compact a) (h.compact b) h.closed.isOpen_compl sub
    have k1 := h.covers a U oU aU
    have k2 := h.covers b V oV bV
    rw [show f b = f a from (congrArg Subtype.val eab).symm] at k2
    refine mem_nhds_subtype_iff_nhdsWithin.mpr (mem_of_superset (inter_mem k1 k2) ?_)
    rintro X ⟨⟨a', ha', ea⟩, b', hb', eb⟩
    exact ⟨F a', ⟨⟨(a', b'), fun c => UV (mk_mem_prod ha' hb') c, Subtype.ext (ea.trans eb.symm)⟩, rfl⟩, ea⟩)
  have cl : IsClosed (range Φ) := isClosed_iff_ultrafilter.mpr fun x u hu hr => by
    obtain ⟨v, hv⟩ := exists_ultrafilter_lift Φ u hr
    have t1 : Tendsto (fun s : Q => F s.1.1) v (𝓝 x) := hv.mono_right hu
    have t2 : Tendsto (fun s : Q => F s.1.2) v (𝓝 x) := t1.congr fun s => s.2.2
    obtain ⟨a, ha⟩ := h.proper (v.map fun s : Q => s.1.1) x x.2 ((continuous_subtype_val.tendsto x).comp t1)
    obtain ⟨b, hb⟩ := h.proper (v.map fun s : Q => s.1.2) x x.2 ((continuous_subtype_val.tendsto x).comp t2)
    have ta : Tendsto (fun s : Q => s.1.1) v (𝓝 a) := ha
    have tb : Tendsto (fun s : Q => s.1.2) v (𝓝 b) := hb
    have ea : F a = x := tendsto_nhds_unique ((cF.tendsto a).comp ta) t1
    have eb : F b = x := tendsto_nhds_unique ((cF.tendsto b).comp tb) t2
    refine ⟨⟨(a, b), fun rab => ?_, ea.trans eb.symm⟩, ea⟩
    obtain ⟨U, oU, aU, inj⟩ := h.injective a
    obtain ⟨s, h1, h2⟩ := ((ta.eventually (oU.mem_nhds (aU (r.refl a)))).and (tb.eventually (oU.mem_nhds (aU rab)))).exists
    exact s.2.1 (inj _ h1 _ h2 (congrArg Subtype.val s.2.2))
  by_contra n
  have all : range Φ = univ := IsClopen.eq_univ ⟨cl, op⟩ ⟨_, ⟨⟨(p, q), n, Subtype.ext e⟩, rfl⟩⟩
  obtain ⟨⟨⟨a, b⟩, nab, eab⟩, hs⟩ : F p₀ ∈ range Φ := all ▸ mem_univ _
  have ha : f a = f p₀ := congrArg Subtype.val hs
  have hb : f b = f p₀ := (congrArg Subtype.val eab).symm.trans ha
  exact nab (r.trans (one a ha) (r.symm (one b hb)))


end Steklov.Realization.Nonlinear
