module

public import SteklovLean.Realization.Assembly.EndGluing
public import SteklovLean.Realization.Assembly.PieceSpace

@[expose] public section

/-! **Pieces glued in the plane.** `PieceGluing`: the hypotheses of `GluedParametrization` for pieces with planar domains, stated in the plane. `End k` is the set of the end points of the piece `k`; the end point `q` is identified with the point `μ k q` of the piece `τ k q`. `PieceGluing.cover` and `PieceGluing.agree`:
the pieces cover the connected set `M`, and two points of the pieces with the same image are equal up to the period, or identified. `PieceGluing.exists_function`: functions on the pieces which agree at the ends give one function on `M`. -/
noncomputable section
open Set Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Steklov.Realization.Nonlinear
local notation "Pl" => ℝ × ℝ
variable {κ X : Type*}

/-- Equality up to the period of the angle. -/
def SamePoint (q q' : Pl) : Prop := q.1 = q'.1 ∧ ∃ n : ℤ, q'.2 = q.2 + n * (2 * Real.pi)

theorem SamePoint.refl (q : Pl) : SamePoint q q := ⟨rfl, 0, by simp⟩

/-- The pieces `Y k` on `D k`, glued along `End k` by `τ`, `μ`. -/
structure PieceGluing [TopologicalSpace X] (M : Set X) (D : κ → Set Pl) (Y : κ → Pl → X) (End : κ → Set Pl) (τ : κ → Pl → κ) (μ : κ → Pl → Pl) : Prop where
  periodic : PeriodicDomains D
  closed : ∀ k, IsClosed (D k)
  periodicMap : ∀ k, ∀ q ∈ D k, ∀ n : ℤ, Y k (q.1, q.2 + n * (2 * Real.pi)) = Y k q
  continuous : ∀ k, ContinuousOn (Y k) (D k)
  into : ∀ k, ∀ q ∈ D k, Y k q ∈ M
  endSub : ∀ k, End k ⊆ D k
  endClosed : ∀ k, IsClosed (End k)
  endPeriodic : PeriodicDomains End
  target : ∀ k, ∀ q ∈ End k, μ k q ∈ D (τ k q)
  targetOut : ∀ k, ∀ q ∈ End k, μ k q ∉ End (τ k q)
  targetPeriodic : ∀ k, ∀ q ∈ End k, ∀ q', SamePoint q q' → τ k q' = τ k q ∧ SamePoint (μ k q) (μ k q')
  targetPiece : ∀ k, ∀ q ∈ End k, ∀ᶠ q' in 𝓝[End k] q, τ k q' = τ k q
  targetContinuous : ∀ k, ContinuousOn (μ k) (End k)
  targetInjective : ∀ k, ∀ q ∈ End k, ∀ k', ∀ q' ∈ End k', τ k q = τ k' q' → SamePoint (μ k q) (μ k' q') → k = k' ∧ SamePoint q q'
  /-- The points which are neither end points nor identified with end points. -/
  freeCovers : ∀ k, ∀ q ∈ D k, q ∉ End k → (∀ k', ∀ q' ∈ End k', τ k' q' = k → ¬SamePoint (μ k' q') q) → 𝓝[M] (Y k q) ≤ map (Y k) (𝓝[D k] q)
  freeInjective : ∀ k, ∀ q ∈ D k, q ∉ End k → (∀ k', ∀ q' ∈ End k', τ k' q' = k → ¬SamePoint (μ k' q') q) → ∃ A ∈ 𝓝 q, InjOn (Y k) (A ∩ D k)
  same : ∀ k, ∀ q ∈ End k, Y (τ k q) (μ k q) = Y k q
  endCovers : ∀ k, ∀ q ∈ End k, ∀ A ∈ 𝓝 q, ∀ B ∈ 𝓝 (μ k q), Y k '' (A ∩ D k) ∪ Y (τ k q) '' (B ∩ D (τ k q)) ∈ 𝓝[M] (Y k q)
  endInjective : ∀ k, ∀ q ∈ End k, ∃ A ∈ 𝓝 q, ∃ B ∈ 𝓝 (μ k q), InjOn (Y k) (A ∩ D k) ∧ InjOn (Y (τ k q)) (B ∩ D (τ k q)) ∧
    ∀ a ∈ A ∩ D k, ∀ b ∈ B ∩ D (τ k q), Y k a = Y (τ k q) b → a ∈ End k ∧ τ k a = τ k q ∧ b = μ k a
  proper : ∀ x ∈ M, ∃ U ∈ 𝓝 x, ∃ B : ℝ, ∀ k, ∀ q ∈ D k, Y k q ∈ U → |q.1| ≤ B
  one : ∃ k₀, ∃ q₀ ∈ D k₀, q₀ ∉ End k₀ ∧ ∀ k, ∀ q ∈ D k, Y k q = Y k₀ q₀ → k = k₀ ∧ SamePoint q q₀

namespace PieceGluing
variable [TopologicalSpace X] {M : Set X} {D : κ → Set Pl} {Y : κ → Pl → X} {End : κ → Set Pl} {τ : κ → Pl → κ} {μ : κ → Pl → Pl}

/-- The end points in the space of the pieces. -/
def ends (D End : κ → Set Pl) : Set (PieceSpace D) := {x | ∃ k q, ∃ h : q ∈ D k, q ∈ End k ∧ pieceMk h = x}

open Classical in
/-- The identification in the space of the pieces. -/
def glue (h : PieceGluing M D Y End τ μ) (x : PieceSpace D) : PieceSpace D :=
  if hx : x ∈ ends D End then pieceMk (h.target hx.choose hx.choose_spec.choose hx.choose_spec.choose_spec.choose_spec.1) else x

theorem mem_ends (h : PieceGluing M D Y End τ μ) {k : κ} {q : Pl} (hq : q ∈ D k) : pieceMk hq ∈ ends D End ↔ q ∈ End k := by
  refine ⟨?_, fun e => ⟨k, q, hq, e, rfl⟩⟩
  rintro ⟨k', q', h', e, s⟩
  obtain ⟨rfl, e1, n, e2⟩ := pieceMk_eq.mp s
  have := h.endPeriodic k' q' e n
  rwa [e1, ← e2] at this

theorem glue_mk (h : PieceGluing M D Y End τ μ) {k : κ} {q : Pl} (hq : q ∈ End k) : h.glue (pieceMk (h.endSub k hq)) = pieceMk (h.target k q hq) := by
  have hx : pieceMk (h.endSub k hq) ∈ ends D End := (h.mem_ends _).mpr hq
  unfold glue
  rw [dite_eq_left hx]
  have key {k' : κ} {q' : Pl} (e0 : q' ∈ D k') (e1 : q' ∈ End k') (e2 : pieceMk e0 = pieceMk (h.endSub k hq)) : pieceMk (h.target k' q' e1) = pieceMk (h.target k q hq) := by
    obtain ⟨rfl, s⟩ := pieceMk_eq.mp e2
    obtain ⟨a, b⟩ := h.targetPeriodic k' q' e1 q s
    exact pieceMk_eq.mpr ⟨a.symm, b⟩
  exact key hx.choose_spec.choose_spec.choose hx.choose_spec.choose_spec.choose_spec.1 hx.choose_spec.choose_spec.choose_spec.2

variable [TopologicalSpace κ] [DiscreteTopology κ]

/-- **The local hypotheses in the plane give a parametrization by the space of the pieces.** -/
theorem parametrization [Finite κ] (h : PieceGluing M D Y End τ μ) : GluedParametrization M (pieceSpaceMap D Y) (endSetoid (ends D End) h.glue) := by
  have mk {k : κ} {q : Pl} (hq : q ∈ D k) : pieceSpaceMap D Y (pieceMk hq) = Y k q := pieceMap_mk h.periodicMap hq
  have free {k : κ} {q : Pl} (hq : q ∈ D k) (n : pieceMk hq ∉ h.glue '' ends D End) : ∀ k', ∀ q' ∈ End k', τ k' q' = k → ¬SamePoint (μ k' q') q := fun k' q' hq' e s =>
    n ⟨_, (h.mem_ends (h.endSub k' hq')).mpr hq', by rw [h.glue_mk hq']; exact pieceMk_eq.mpr ⟨e, s⟩⟩
  refine gluedParametrization_of_ends (pieceMap_continuous h.periodic h.periodicMap h.continuous) (fun x => ?_) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ fun u x hx hu => ?_
  · obtain ⟨k, q, hq, rfl⟩ := exists_pieceMk x
    rw [mk]; exact h.into k q hq
  · refine isOpen_compl_iff.mp (isOpen_iff_mem_nhds.mpr fun x hx => ?_)
    obtain ⟨k, q, hq, rfl⟩ := exists_pieceMk x
    refine mem_of_superset (pieceMk_image h.periodic hq ((h.endClosed k).isOpen_compl.mem_nhds fun e => hx ((h.mem_ends hq).mpr e))) ?_
    rintro _ ⟨q', a, h', rfl⟩ e
    exact a ((h.mem_ends h').mp e)
  · rintro x hx V hV
    obtain ⟨k, q, hq, e, rfl⟩ := hx
    rw [h.glue_mk e] at hV
    obtain ⟨B, hB, sub⟩ := pieceMk_eventually (h.target k q e) hV
    have near := mem_nhdsWithin_iff_eventually.mp (inter_mem (h.targetContinuous k q e hB) (h.targetPiece k q e))
    refine mem_map.mpr (mem_nhdsWithin_iff_eventually.mpr (mem_of_superset (pieceMk_image h.periodic hq near) ?_))
    rintro _ ⟨q', a, h', rfl⟩ e'
    have e'' := (h.mem_ends h').mp e'
    obtain ⟨a1, a2⟩ := a e''
    have a2 : τ k q' = τ k q := a2
    change h.glue (pieceMk (h.endSub k e'')) ∈ V
    rw [h.glue_mk e'']
    have t := sub _ a1 (a2 ▸ h.target k q' e'')
    rwa [show pieceMk (h.target k q' e'') = pieceMk (D := D) (k := τ k q) (a2 ▸ h.target k q' e'') from pieceMk_eq.mpr ⟨a2, SamePoint.refl _⟩]
  · rintro x ⟨k, q, hq, e, rfl⟩ n
    rw [h.glue_mk e] at n
    exact h.targetOut k q e ((h.mem_ends _).mp n)
  · rintro x ⟨k, q, hq, e, rfl⟩ y ⟨k', q', hq', e', rfl⟩ s
    rw [h.glue_mk e, h.glue_mk e'] at s
    obtain ⟨s1, s2⟩ := pieceMk_eq.mp s
    exact pieceMk_eq.mpr (h.targetInjective k q e k' q' e' s1 s2)
  · intro x n1 n2 U hU
    obtain ⟨k, q, hq, rfl⟩ := exists_pieceMk x
    obtain ⟨A, hA, sub⟩ := pieceMk_eventually hq hU
    rw [mk]
    refine h.freeCovers k q hq (fun e => n1 ((h.mem_ends hq).mpr e)) (free hq n2) (mem_map.mpr ?_)
    filter_upwards [mem_nhdsWithin_of_mem_nhds hA, self_mem_nhdsWithin] with a a1 a2 using ⟨pieceMk a2, sub a a1 a2, mk a2⟩
  · intro x n1 n2
    obtain ⟨k, q, hq, rfl⟩ := exists_pieceMk x
    obtain ⟨A, hA, inj⟩ := h.freeInjective k q hq (fun e => n1 ((h.mem_ends hq).mpr e)) (free hq n2)
    refine ⟨_, pieceMk_image h.periodic hq hA, ?_⟩
    rintro _ ⟨a, a1, a2, rfl⟩ _ ⟨b, b1, b2, rfl⟩ e
    rw [mk, mk] at e
    obtain rfl := inj ⟨a1, a2⟩ ⟨b1, b2⟩ e
    rfl
  · rintro x ⟨k, q, hq, e, rfl⟩
    rw [h.glue_mk e, mk, mk]; exact h.same k q e
  · rintro x ⟨k, q, hq, e, rfl⟩ U hU V hV
    rw [h.glue_mk e] at hV
    obtain ⟨A, hA, s1⟩ := pieceMk_eventually hq hU
    obtain ⟨B, hB, s2⟩ := pieceMk_eventually (h.target k q e) hV
    rw [mk]
    refine mem_of_superset (h.endCovers k q e A hA B hB) ?_
    rintro _ (⟨a, ⟨a1, a2⟩, rfl⟩ | ⟨a, ⟨a1, a2⟩, rfl⟩)
    · exact ⟨pieceMk a2, .inl (s1 a a1 a2), mk a2⟩
    · exact ⟨pieceMk a2, .inr (s2 a a1 a2), mk a2⟩
  · rintro x ⟨k, q, hq, e, rfl⟩
    obtain ⟨A, hA, B, hB, i1, i2, i3⟩ := h.endInjective k q e
    refine ⟨_, pieceMk_image h.periodic hq hA, _, by rw [h.glue_mk e]; exact pieceMk_image h.periodic (h.target k q e) hB, ?_⟩
    have mixed {a b : Pl} (a1 : a ∈ A) (a2 : a ∈ D k) (b1 : b ∈ B) (b2 : b ∈ D (τ k q)) (s : Y k a = Y (τ k q) b) : endRep (ends D End) h.glue (pieceMk a2) = endRep (ends D End) h.glue (pieceMk b2) := by
      obtain ⟨c1, c2, rfl⟩ := i3 a ⟨a1, a2⟩ b ⟨b1, b2⟩ s
      have o := h.targetOut k a c1
      rw [c2] at o
      rw [endRep_end ((h.mem_ends a2).mpr c1), endRep_free fun n => o ((h.mem_ends b2).mp n)]
      exact (h.glue_mk c1).trans (pieceMk_eq.mpr ⟨c2, SamePoint.refl _⟩)
    rintro _ (⟨a, a1, a2, rfl⟩ | ⟨a, a1, a2, rfl⟩) _ (⟨b, b1, b2, rfl⟩ | ⟨b, b1, b2, rfl⟩) s <;> rw [mk, mk] at s
    · obtain rfl := i1 ⟨a1, a2⟩ ⟨b1, b2⟩ s; rfl
    · exact mixed a1 a2 b1 b2 s
    · exact (mixed b1 b2 a1 a2 s.symm).symm
    · obtain rfl := i2 ⟨a1, a2⟩ ⟨b1, b2⟩ s; rfl
  · obtain ⟨U, hU, B, b⟩ := h.proper x hx
    refine pieceSpace_limit h.periodic h.closed u (B := B) ?_
    filter_upwards [hu hU] with y hy
    obtain ⟨k, q, hq, rfl⟩ := exists_pieceMk y
    rw [mem_preimage, mk] at hy
    exact b k q hq hy

variable [T2Space X]

/-- **The pieces cover the surface.** -/
theorem cover [Finite κ] (h : PieceGluing M D Y End τ μ) (hM : IsPreconnected M) {x : X} (hx : x ∈ M) : ∃ k, ∃ q ∈ D k, Y k q = x := by
  obtain ⟨k₀, q₀, h₀, -⟩ := h.one
  have : Nonempty (PieceSpace D) := ⟨pieceMk h₀⟩
  obtain ⟨p, hp⟩ := h.parametrization.surjOn hM hx
  obtain ⟨k, q, hq, rfl⟩ := exists_pieceMk p
  exact ⟨k, q, hq, (pieceMap_mk h.periodicMap hq).symm.trans hp⟩

/-- **The pieces overlap only at the ends.** -/
theorem agree [Finite κ] (h : PieceGluing M D Y End τ μ) (hM : IsPreconnected M) {k k' : κ} {q q' : Pl} (hq : q ∈ D k) (hq' : q' ∈ D k') (e : Y k q = Y k' q') :
    (k = k' ∧ SamePoint q q') ∨ (q ∈ End k ∧ τ k q = k' ∧ SamePoint (μ k q) q') ∨ (q' ∈ End k' ∧ τ k' q' = k ∧ SamePoint (μ k' q') q) := by
  have mk {k : κ} {q : Pl} (hq : q ∈ D k) : pieceSpaceMap D Y (pieceMk hq) = Y k q := pieceMap_mk h.periodicMap hq
  obtain ⟨k₀, q₀, h₀, n₀, one⟩ := h.one
  have r := h.parametrization.injective_mod hM (p₀ := pieceMk h₀) (fun p hp => by
    obtain ⟨k, q, hq, rfl⟩ := exists_pieceMk p
    rw [mk, mk] at hp
    have k1 : pieceMk hq = pieceMk h₀ := pieceMk_eq.mpr (one k q hq hp)
    rw [k1]) (p := pieceMk hq) (q := pieceMk hq') (by rw [mk, mk]; exact e)
  have r : endRep (ends D End) h.glue (pieceMk hq) = endRep (ends D End) h.glue (pieceMk hq') := r
  by_cases a : q ∈ End k <;> by_cases b : q' ∈ End k'
  · rw [endRep_end ((h.mem_ends hq).mpr a), endRep_end ((h.mem_ends hq').mpr b), h.glue_mk a, h.glue_mk b] at r
    obtain ⟨r1, r2⟩ := pieceMk_eq.mp r
    exact .inl (h.targetInjective k q a k' q' b r1 r2)
  · rw [endRep_end ((h.mem_ends hq).mpr a), endRep_free fun n => b ((h.mem_ends hq').mp n), h.glue_mk a] at r
    obtain ⟨r1, r2⟩ := pieceMk_eq.mp r
    exact .inr (.inl ⟨a, r1, r2⟩)
  · rw [endRep_free fun n => a ((h.mem_ends hq).mp n), endRep_end ((h.mem_ends hq').mpr b), h.glue_mk b] at r
    obtain ⟨r1, r2⟩ := pieceMk_eq.mp r.symm
    exact .inr (.inr ⟨b, r1, r2⟩)
  · rw [endRep_free fun n => a ((h.mem_ends hq).mp n), endRep_free fun n => b ((h.mem_ends hq').mp n)] at r
    exact .inl (pieceMk_eq.mp r)

/-- **One function on the surface** from periodic functions on the pieces which agree at the ends. -/
theorem exists_function [Finite κ] (h : PieceGluing M D Y End τ μ) (hM : IsPreconnected M) {Z : Type*} [Nonempty Z] {u : κ → Pl → Z} (per : ∀ k, ∀ q ∈ D k, ∀ q', SamePoint q q' → u k q' = u k q)
    (ends : ∀ k, ∀ q ∈ End k, u (τ k q) (μ k q) = u k q) : ∃ w : X → Z, ∀ k, ∀ q ∈ D k, w (Y k q) = u k q := by
  classical
  have ag {k k' : κ} {q q' : Pl} (hq : q ∈ D k) (hq' : q' ∈ D k') (e : Y k q = Y k' q') : u k q = u k' q' := by
    rcases h.agree hM hq hq' e with ⟨rfl, s⟩ | ⟨a, rfl, s⟩ | ⟨a, rfl, s⟩
    · exact (per k q hq q' s).symm
    · rw [← ends k q a]; exact (per _ _ (h.target k q a) q' s).symm
    · rw [← ends k' q' a]; exact per _ _ (h.target k' q' a) q s
  refine ⟨fun x => if hx : ∃ k, ∃ q ∈ D k, Y k q = x then u hx.choose hx.choose_spec.choose else Classical.arbitrary Z, fun k q hq => ?_⟩
  have hx : ∃ k', ∃ q' ∈ D k', Y k' q' = Y k q := ⟨k, q, hq, rfl⟩
  simp only [dite_eq_left hx]
  exact ag hx.choose_spec.choose_spec.1 hq hx.choose_spec.choose_spec.2
end PieceGluing


end Steklov.Realization.Nonlinear
