module

public import SteklovLean.Realization.Assembly.GluedParametrization

@[expose] public section

/-! **Gluing along the ends.** `E ⊆ P` is the closed set of the end points of the necks, `ι` sends an end point to the corresponding cut point of a sheet. The relation identifies `e` with `ι e`. Then the hypotheses of `GluedParametrization` are local: one condition at the points which are neither end points nor
cut points, and one at every pair `e`, `ι e`. -/
open Set Filter Topology
set_option autoImplicit false
namespace Steklov.Realization.Nonlinear
variable {P X : Type*} [TopologicalSpace P] [TopologicalSpace X]

open Classical in
/-- The representative of a point: the cut point for an end point. -/
noncomputable def endRep (E : Set P) (ι : P → P) (p : P) : P := if p ∈ E then ι p else p

/-- The identification of the end points with the cut points. -/
noncomputable def endSetoid (E : Set P) (ι : P → P) : Setoid P := Setoid.ker (endRep E ι)

theorem endRep_end {E : Set P} {ι : P → P} {p : P} (h : p ∈ E) : endRep E ι p = ι p := if_pos h
theorem endRep_free {E : Set P} {ι : P → P} {p : P} (h : p ∉ E) : endRep E ι p = p := if_neg h
theorem endSetoid_iff {E : Set P} {ι : P → P} {p q : P} : endSetoid E ι p q ↔ endRep E ι p = endRep E ι q := Iff.rfl

theorem endSetoid_closed [T2Space P] {E : Set P} {ι : P → P} (hE : IsClosed E) (hι : ContinuousOn ι E) (out : ∀ e ∈ E, ι e ∉ E) : IsClosed {q : P × P | endSetoid E ι q.1 q.2} := by
  have c1 : ContinuousOn (fun q : P × P => ι q.1) (Prod.fst ⁻¹' E) := hι.comp continuousOn_fst fun _ h => h
  have c2 : ContinuousOn (fun q : P × P => ι q.2) (Prod.snd ⁻¹' E) := hι.comp continuousOn_snd fun _ h => h
  have k1 : IsClosed (Prod.fst ⁻¹' E : Set (P × P)) := hE.preimage continuous_fst
  have k2 : IsClosed (Prod.snd ⁻¹' E : Set (P × P)) := hE.preimage continuous_snd
  have e : {q : P × P | endSetoid E ι q.1 q.2} = {q | q.1 = q.2} ∪ (Prod.fst ⁻¹' E ∩ {q | ι q.1 = q.2}) ∪ (Prod.snd ⁻¹' E ∩ {q | q.1 = ι q.2}) ∪ (Prod.fst ⁻¹' E ∩ Prod.snd ⁻¹' E ∩ {q | ι q.1 = ι q.2}) := by
    ext ⟨a, b⟩
    simp only [mem_setOf_eq, endSetoid_iff, mem_union, mem_inter_iff, mem_preimage]
    by_cases ha : a ∈ E <;> by_cases hb : b ∈ E
    · rw [endRep_end ha, endRep_end hb]
      refine ⟨fun h => .inr ⟨⟨ha, hb⟩, h⟩, ?_⟩
      rintro (((h | ⟨-, h⟩) | ⟨-, h⟩) | ⟨-, h⟩)
      · rw [h]
      · exact absurd (h ▸ hb) (out a ha)
      · exact absurd (h ▸ ha) (out b hb)
      · exact h
    · rw [endRep_end ha, endRep_free hb]
      refine ⟨fun h => .inl (.inl (.inr ⟨ha, h⟩)), ?_⟩
      rintro (((h | ⟨-, h⟩) | ⟨h, -⟩) | ⟨⟨-, h⟩, -⟩)
      · exact absurd (h ▸ ha) hb
      · exact h
      · exact absurd h hb
      · exact absurd h hb
    · rw [endRep_free ha, endRep_end hb]
      refine ⟨fun h => .inl (.inr ⟨hb, h⟩), ?_⟩
      rintro (((h | ⟨h, -⟩) | ⟨-, h⟩) | ⟨⟨h, -⟩, -⟩)
      · exact absurd (h ▸ hb) ha
      · exact absurd h ha
      · exact h
      · exact absurd h ha
    · rw [endRep_free ha, endRep_free hb]
      refine ⟨fun h => .inl (.inl (.inl h)), ?_⟩
      rintro (((h | ⟨h, -⟩) | ⟨h, -⟩) | ⟨⟨h, -⟩, -⟩)
      · exact h
      · exact absurd h ha
      · exact absurd h hb
      · exact absurd h ha
  rw [e]
  have eqc (f g : P × P → P) {s : Set (P × P)} (hs : IsClosed s) (hf : ContinuousOn f s) (hg : ContinuousOn g s) : IsClosed (s ∩ {q | f q = g q}) := by
    have := (hf.prodMk hg).preimage_isClosed_of_isClosed hs isClosed_diagonal
    exact this
  exact (((isClosed_eq continuous_fst continuous_snd).union (eqc _ _ k1 c1 continuousOn_snd)).union (eqc _ _ k2 continuousOn_fst c2)).union
    (eqc _ _ (k1.inter k2) (c1.mono inter_subset_left) (c2.mono inter_subset_right))

/-- The class of an end point. -/
theorem endSetoid_class {E : Set P} {ι : P → P} (out : ∀ e ∈ E, ι e ∉ E) (inj : InjOn ι E) {e : P} (he : e ∈ E) (q : P) : endRep E ι q = ι e ↔ q = e ∨ q = ι e := by
  by_cases hq : q ∈ E
  · rw [endRep_end hq]
    exact ⟨fun h => .inl (inj hq he h), fun h => h.elim (fun h => by rw [h]) fun h => absurd (h ▸ hq) (out e he)⟩
  · rw [endRep_free hq]
    exact ⟨.inr, fun h => h.elim (fun h => absurd (h ▸ he) hq) id⟩

/-- **The local form of the parametrization.** -/
theorem gluedParametrization_of_ends [T2Space P] {M : Set X} {f : P → X} {E : Set P} {ι : P → P} (cf : Continuous f) (into : ∀ p, f p ∈ M) (hE : IsClosed E) (hι : ContinuousOn ι E) (out : ∀ e ∈ E, ι e ∉ E) (inj : InjOn ι E)
    (coverFree : ∀ p, p ∉ E → p ∉ ι '' E → ∀ U ∈ 𝓝 p, f '' U ∈ 𝓝[M] (f p)) (injFree : ∀ p, p ∉ E → p ∉ ι '' E → ∃ U ∈ 𝓝 p, InjOn f U)
    (same : ∀ e ∈ E, f (ι e) = f e) (coverEnd : ∀ e ∈ E, ∀ U ∈ 𝓝 e, ∀ V ∈ 𝓝 (ι e), f '' (U ∪ V) ∈ 𝓝[M] (f e))
    (injEnd : ∀ e ∈ E, ∃ U ∈ 𝓝 e, ∃ V ∈ 𝓝 (ι e), ∀ a ∈ U ∪ V, ∀ b ∈ U ∪ V, f a = f b → endRep E ι a = endRep E ι b)
    (proper : ∀ u : Ultrafilter P, ∀ x ∈ M, Tendsto f u (𝓝 x) → ∃ p, (u : Filter P) ≤ 𝓝 p) : GluedParametrization M f (endSetoid E ι) := by
  -- every class is that of a free point or of an end point
  have cases (p : P) : (p ∉ E ∧ p ∉ ι '' E ∧ {q | endSetoid E ι p q} = {p}) ∨ ∃ e ∈ E, f p = f e ∧ {q | endSetoid E ι p q} = {e, ι e} := by
    by_cases hp : p ∈ E
    · refine .inr ⟨p, hp, rfl, ?_⟩
      ext q
      change endRep E ι p = endRep E ι q ↔ _
      rw [endRep_end hp, eq_comm, endSetoid_class out inj hp]; rfl
    · by_cases hq : p ∈ ι '' E
      · obtain ⟨e, he, rfl⟩ := hq
        refine .inr ⟨e, he, same e he, ?_⟩
        ext q
        change endRep E ι (ι e) = endRep E ι q ↔ _
        rw [endRep_free hp, eq_comm, endSetoid_class out inj he]; rfl
      · refine .inl ⟨hp, hq, ?_⟩
        ext q
        change endRep E ι p = endRep E ι q ↔ q = p
        rw [endRep_free hp]
        by_cases h : q ∈ E
        · rw [endRep_end h]
          exact ⟨fun k => absurd ⟨q, h, k.symm⟩ hq, fun k => absurd (k ▸ h) hp⟩
        · rw [endRep_free h]; exact eq_comm
  refine ⟨cf, into, endSetoid_closed hE hι out, fun p => ?_, fun p U oU cU => ?_, fun p => ?_, proper⟩
  · rcases cases p with ⟨-, -, h⟩ | ⟨e, -, -, h⟩ <;> rw [h]
    · exact isCompact_singleton
    · exact (toFinite _).isCompact
  · rcases cases p with ⟨h1, h2, h⟩ | ⟨e, he, h1, h⟩ <;> rw [h] at cU
    · exact coverFree p h1 h2 U (oU.mem_nhds (cU rfl))
    · have := coverEnd e he U (oU.mem_nhds (cU (.inl rfl))) U (oU.mem_nhds (cU (.inr rfl)))
      rwa [union_self, ← h1] at this
  · rcases cases p with ⟨h1, h2, h⟩ | ⟨e, he, -, h⟩ <;> rw [h]
    · obtain ⟨U, hU, k⟩ := injFree p h1 h2
      refine ⟨interior U, isOpen_interior, singleton_subset_iff.mpr (mem_interior_iff_mem_nhds.mpr hU), fun a ha b hb e => ?_⟩
      rw [k (interior_subset ha) (interior_subset hb) e]
    · obtain ⟨U, hU, V, hV, k⟩ := injEnd e he
      refine ⟨interior U ∪ interior V, isOpen_interior.union isOpen_interior, ?_, fun a ha b hb e => ?_⟩
      · rintro q (rfl | rfl)
        · exact .inl (mem_interior_iff_mem_nhds.mpr hU)
        · exact .inr (mem_interior_iff_mem_nhds.mpr hV)
      · exact k a (union_subset_union interior_subset interior_subset ha) b (union_subset_union interior_subset interior_subset hb) e


end Steklov.Realization.Nonlinear
