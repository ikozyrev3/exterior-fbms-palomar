module

public import SteklovLean.Realization.Finite.StackingBoundaryCycleCount
public import SteklovLean.Realization.Finite.StackingGapPersistence
public import SteklovLean.Realization.Finite.StackingSameGapRibbonMap

@[expose] public section

/-! Ribbon permutations for the first three sheets with distinct occupied gaps.
The upper sheet may have any cyclic ordering of the second family of bands. -/
noncomputable section
set_option autoImplicit false
namespace SteklovLean.Realization.Finite.DistinctRibbon

open SameGapBandDart
variable {n m : ℕ} (g : Fin m ↪ Fin n) (e : Equiv.Perm (Fin m))

open Classical in
def gapExit (i : Fin n) : SameGapBandDart n m :=
  if h : i ∈ Set.range g then secondUpper h.choose else firstUpper i

@[simp] theorem occupied (j : Fin m) : gapExit g (g j) = secondUpper j := by
  have h : g j ∈ Set.range g := ⟨j, rfl⟩
  rw [gapExit, dite_eq_left h, g.injective h.choose_spec]

def topNext (j : Fin m) := e (cycleNext (e.symm j))

def face : SameGapBandDart n m → SameGapBandDart n m
  | lower i => gapExit g (cyclePrev i)
  | firstUpper i => lower (cycleNext i)
  | secondUpper j => upper (topNext e j)
  | upper j => firstUpper (g j)

def rotation (d : SameGapBandDart n m) := face g e (sameGapBandMate d)


variable (hn : 0 < n) (hm : 0 < m)
include hn hm in
theorem face_bijective : Function.Bijective (face g e) := by
  suffices h : Function.Surjective (face g e) from
    ⟨Finite.injective_iff_surjective.mpr h, h⟩
  intro d
  cases d with
  | lower i => exact ⟨firstUpper (cyclePrev i), by simp [face, cycleNext_cyclePrev hn]⟩
  | firstUpper i =>
    by_cases h : i ∈ Set.range g
    · obtain ⟨j, rfl⟩ := h
      exact ⟨upper j, rfl⟩
    · exact ⟨lower (cycleNext i), by simp [face, cyclePrev_cycleNext hn, gapExit, h]⟩
  | secondUpper j =>
    exact ⟨lower (cycleNext (g j)), by simp [face, cyclePrev_cycleNext hn]⟩
  | upper j =>
    exact ⟨secondUpper (e (cyclePrev (e.symm j))), by
      simp [face, topNext, cycleNext_cyclePrev hm]⟩


theorem constant {X : Type*} (F : Fin m → X)
    (h : ∀ j, F j = F (cycleNext j)) (i j : Fin m) : F i = F j := by
  have h0 : ∀ k (hk : k < m), F ⟨0, by omega⟩ = F ⟨k, hk⟩ := by
    intro k
    induction k with
    | zero => intro hk; rfl
    | succ k ih =>
      intro hk
      exact (ih (by omega)).trans (by simpa [cycleNext, hk] using h ⟨k, by omega⟩)
  exact (h0 i i.isLt).symm.trans (h0 j j.isLt)

theorem top_constant {X : Type*} (F : Fin m → X)
    (h : ∀ j, F j = F (topNext e j)) (i j : Fin m) : F i = F j := by
  have H := constant (fun k => F (e k)) (fun k => by simpa [topNext] using h (e k))
    (e.symm i) (e.symm j)
  simpa using H

def orbits {D : Type} (s : D → D) : Setoid D :=
  Relation.EqvGen.setoid (fun a b => s a = b)

def orbitEquiv {D X : Type} (s : D → D) (tag : D → X) (rep : X → D)
    (hs : ∀ d, tag (s d) = tag d) (hr : ∀ x, tag (rep x) = x)
    (hc : ∀ (F : D → Quotient (orbits s)), (∀ d, F d = F (s d)) →
      ∀ d, F d = F (rep (tag d))) : Quotient (orbits s) ≃ X where
  toFun := Quotient.lift tag (by
    intro a b h
    change Relation.EqvGen (fun a b => s a = b) a b at h
    induction h with
    | rel a b hab => subst b; exact (hs a).symm
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ i j => exact i.trans j)
  invFun x := Quotient.mk _ (rep x)
  left_inv q := by
    obtain ⟨d, rfl⟩ := Quotient.exists_rep q
    exact (hc (Quotient.mk _) (fun a => Quotient.sound
      (Relation.EqvGen.rel a (s a) rfl)) d).symm
  right_inv := hr

def tag : SameGapBandDart n m → Option {i // i ∉ Set.range g}
  | lower i => stackingBoundaryCycleTag.{0} g (.inl (cyclePrev i))
  | firstUpper i => stackingBoundaryCycleTag.{0} g (.inl i)
  | _ => none

def rep : Option {i // i ∉ Set.range g} → SameGapBandDart n m
  | none => upper ⟨0, hm⟩
  | some i => firstUpper i.val

def boundaryEquiv (hn : 0 < n) (hm : 0 < m) :
    Quotient (orbits (face g e)) ≃ Quotient (stackingBoundaryMergeSetoid.{0} g) := by
  refine (orbitEquiv (face g e) (tag g) (rep g hm) ?_ ?_ ?_).trans
    (stackingBoundaryMergeEquiv g).symm
  · intro d
    cases d with
    | lower i =>
      by_cases h : cyclePrev i ∈ Set.range g <;>
        simp [face, gapExit, h, tag, stackingBoundaryCycleTag]
    | firstUpper i => simp [face, tag, cyclePrev_cycleNext hn]
    | secondUpper j => rfl
    | upper j => simp [face, tag, stackingBoundaryCycleTag]
  · rintro (_ | i)
    · rfl
    · simp [tag, rep, stackingBoundaryCycleTag, i.property]
  · intro F h
    have hexit (i : Fin n) : F (firstUpper i) = F (gapExit g i) := by
      refine (h (firstUpper i)).trans ?_
      simpa [face, cyclePrev_cycleNext hn] using h (lower (cycleNext i))
    have hp (j : Fin m) : F (upper j) = F (secondUpper j) := by
      refine (h (upper j)).trans ?_
      simpa [face] using hexit (g j)
    have hu := top_constant e (fun j => F (upper j))
      (fun j => (hp j).trans (h (secondUpper j)))
    have hf (i : Fin n) :
        F (firstUpper i) = F (rep g hm (tag g (firstUpper i))) := by
      by_cases hi : i ∈ Set.range g
      · obtain ⟨j, rfl⟩ := hi
        simpa [tag, stackingBoundaryCycleTag, rep, face] using
          ((h (upper j)).symm.trans (hu j ⟨0, hm⟩))
      · simp [tag, stackingBoundaryCycleTag, hi, rep]
    intro d
    cases d with
    | lower i => exact (h (lower i)).trans ((hexit _).symm.trans (hf _))
    | firstUpper i => exact hf i
    | secondUpper j => exact (hp j).symm.trans (hu j ⟨0, hm⟩)
    | upper j => exact hu j ⟨0, hm⟩

include hn hm in
theorem boundary_count :
    Nat.card (Quotient (orbits (face g e))) = n + 1 - m :=
  (Nat.card_congr (boundaryEquiv g e hn hm)).trans (stackingBoundaryMerge_cycle_count g)

def sheetRep : SameGapRibbonVertex → SameGapBandDart n m
  | .lowerSheet => lower ⟨0, hn⟩
  | .middleSheet => firstUpper ⟨0, hn⟩
  | .upperSheet => upper ⟨0, hm⟩

def sheetEquiv (hn : 0 < n) (hm : 0 < m) :
    Quotient (orbits (rotation g e)) ≃ SameGapRibbonVertex := by
  refine orbitEquiv _ sameGapDartVertex (sheetRep hn hm) ?_ ?_ ?_
  · intro d
    cases d with
    | firstUpper i =>
      change sameGapDartVertex (gapExit g (cyclePrev i)) = .middleSheet
      unfold gapExit
      split <;> rfl
    | _ => rfl
  · intro v
    cases v <;> rfl
  · intro F h
    have hx (i : Fin n) : F (gapExit g i) = F (firstUpper i) := by
      by_cases hi : i ∈ Set.range g
      · obtain ⟨j, rfl⟩ := hi
        rw [occupied]
        exact h (secondUpper j)
      · simp [gapExit, hi]
    have hf := constant (fun i => F (firstUpper i)) (fun i => by
      have H := (h (firstUpper (cycleNext i))).trans (hx (cyclePrev (cycleNext i)))
      rw [cyclePrev_cycleNext hn] at H
      exact H.symm)
    intro d
    cases d with
    | lower i => exact constant (fun k => F (lower k)) (fun k => h (lower k)) i ⟨0, hn⟩
    | firstUpper i => exact hf i ⟨0, hn⟩
    | secondUpper j => exact (h (secondUpper j)).trans (hf (g j) ⟨0, hn⟩)
    | upper j => exact top_constant e (fun k => F (upper k)) (fun k => h (upper k)) j ⟨0, hm⟩

/-- Euler characteristic after capping the face cycles. -/
def cappedEuler : ℤ :=
  (Nat.card (Quotient (orbits (rotation g e))) : ℤ) -
    Nat.card (Quotient (sameGapBandMateOrbitSetoid (n₁ := n) (n₂ := m))) +
    Nat.card (Quotient (orbits (face g e)))

include hn hm in
theorem cappedEuler_eq : cappedEuler g e = 2 - 2 * ((m : ℤ) - 1) := by
  have hmn : m ≤ n := by simpa using Fintype.card_le_of_injective g g.injective
  unfold cappedEuler
  rw [Nat.card_congr (sheetEquiv g e hn hm), sameGapRibbon_vertex_count,
    sameGapRibbon_edge_orbit_count, boundary_count g e hn hm]
  omega

include hn hm in
/-- Compare the two ribbon orders on the very same labelled bands. -/
theorem compare_orders {γ b : ℕ} (h₁ : n = γ + b) (h₂ : m = γ + 1) :
    Nat.card (Quotient (orbits (face g e))) = b ∧
    (2 - cappedEuler g e) / 2 = (γ : ℤ) ∧
    Nat.card (Quotient (sameGapBandBoundaryOrbitSetoid hn hm)) = n + m - 1 ∧
    sameGapRibbonEulerGenus hn hm = 0 := by
  rw [boundary_count g e hn hm, cappedEuler_eq g e hn hm]
  exact ⟨by omega, by omega, sameGapRibbon_boundary_cycle_count hn hm,
    sameGapRibbon_combinatorial_genus_zero hn hm⟩

/-- The actual cyclic order on the upper sheet is obtained by sorting the
occupied gaps, even when the last occupied gap wraps through a period. -/
theorem lifted_counts {N γ b : ℕ} {v : Fin (N+1) → Real.Angle} {w : Fin m → Real.Angle}
    (h₁ : N + 1 = γ + b) (h₂ : m = γ + 1)
    (hp : stackingLiftedDistinctGapPlacement v w) :
    ∃ (p : Equiv.Perm (Fin (N+1))) (a : Fin m ↪ Fin (N+1))
      (u : Fin (N+1) → ℝ) (z : Fin m → ℝ),
      StrictMono u ∧ (∀ k, u k < u 0 + 2 * Real.pi) ∧
      (∀ k, (u k : Real.Angle) = v (p k)) ∧
      (∀ j, (z j : Real.Angle) = w j ∧
        z j ∈ Set.Ioo (u (a j)) (stackingCyclicGapRight u (a j))) ∧
      StrictMono (z ∘ Tuple.sort a) ∧
      Nat.card (Quotient (orbits (face a (Tuple.sort a)))) = b ∧
      (2 - cappedEuler a (Tuple.sort a)) / 2 = (γ : ℤ) := by
  obtain ⟨p, a, u, z, hu, ht, hv, hz⟩ := hp
  have H := compare_orders a (Tuple.sort a) (by omega) (by omega) h₁ h₂
  refine ⟨p, a, u, z, hu, ht, hv, hz, ?_, H.1, H.2.1⟩
  intro i j hij
  have ha : a (Tuple.sort a i) < a (Tuple.sort a j) :=
    lt_of_le_of_ne (Tuple.monotone_sort a hij.le)
      (fun he => hij.ne ((Tuple.sort a).injective (a.injective he)))
  have hle : z (Tuple.sort a i) ≤ u (a (Tuple.sort a j)) := by
    by_contra! h
    exact stackingCyclicGap_no_centres u hu _ _ ⟨hu ha, h.trans (hz _).2.2⟩
  exact hle.trans_lt (hz _).2.1

end SteklovLean.Realization.Finite.DistinctRibbon
