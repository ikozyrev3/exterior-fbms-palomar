module

public import SteklovLean.Realization.Finite.StackingNativeGapSelection

@[expose] public section

noncomputable section
open Set
open scoped BigOperators
namespace SteklovLean.Realization.Finite
set_option backward.isDefEq.respectTransparency false

/-- Geometric placement in DISTINCT actual cyclic gaps, retaining the
original label permutation and native circle identification. No force or
existence conclusion is a field of this geometric predicate. -/
def stackingDistinctGapPlacement {N M : ℕ}
    (v : Fin (N+1) → Real.Angle) (w : Fin M → Real.Angle) : Prop :=
  ∃ (e : Fin (N+1) ≃ Fin (N+1)) (g : Fin M ↪ Fin (N+1)) (z : Fin M → ℝ),
    StrictMono (fun k => stackingCircleRepresentative (v (e k))) ∧
    ∀ j, (z j : Real.Angle) = w j ∧ z j ∈
      Ioo (stackingCircleRepresentative (v (e (g j))))
        (stackingCyclicGapRight (fun k => stackingCircleRepresentative (v (e k))) (g j))

theorem stackingCyclicGap_points_ordered {N : ℕ}
    (v : Fin (N+1) → ℝ) (hv : StrictMono v)
    {k l : Fin (N+1)} (hkl : k.val < l.val)
    {x y : ℝ} (hx : x ∈ Ioo (v k) (stackingCyclicGapRight v k))
    (hy : y ∈ Ioo (v l) (stackingCyclicGapRight v l)) : x < y := by
  have hklt : k.val+1 < N+1 := by
    have hl := l.isLt
    omega
  have hnextle : (⟨k.val+1,hklt⟩ : Fin (N+1)) ≤ l := by
    change k.val+1 ≤ l.val
    omega
  have hxright : x < v ⟨k.val+1,hklt⟩ := by
    have h := hx.2
    simpa only [stackingCyclicGapRight,dite_eq_left hklt] using h
  exact (hxright.trans_le (hv.monotone hnextle)).trans hy.1

/-- Strict interiors of two distinct actual cyclic gaps in one increasing
periodic lift are disjoint. The wrap gap is included: its index is last, so
the smaller of two distinct indices always has an ordinary right endpoint. -/
theorem stackingCyclicGap_interiors_disjoint {N : ℕ}
    (v : Fin (N+1) → ℝ) (hv : StrictMono v)
    {k l : Fin (N+1)} (hkl : k ≠ l)
    {x y : ℝ} (hx : x ∈ Ioo (v k) (stackingCyclicGapRight v k))
    (hy : y ∈ Ioo (v l) (stackingCyclicGapRight v l)) : x ≠ y := by
  by_cases hlt : k.val < l.val
  · exact ne_of_lt (stackingCyclicGap_points_ordered v hv hlt hx hy)
  · have hgt : l.val < k.val := by
      have hne : k.val ≠ l.val := fun h => hkl (Fin.ext h)
      omega
    have horder := stackingCyclicGap_points_ordered v hv hgt hy hx
    intro hxy
    subst y
    exact (lt_irrefl x) horder

theorem stackingCyclicGap_avoids_centres {N : ℕ}
    (v : Fin (N+1) → ℝ) (hv : StrictMono v) (k r : Fin (N+1)) :
    v r ∉ Ioo (v k) (stackingCyclicGapRight v k) := by
  intro hr
  by_cases hk : k.val+1 < N+1
  · have hconsecutive := stackingPhase_consecutive_gap v hv k.val hk r
    rcases hconsecutive with hleft | hright
    · exact not_lt_of_ge hleft hr.1
    · have hbefore : v r < v ⟨k.val+1,hk⟩ := by
        simpa only [stackingCyclicGapRight,dite_eq_left hk] using hr.2
      exact not_lt_of_ge hright hbefore
  · have hrk : r ≤ k := by
      change r.val ≤ k.val
      have hrange := r.isLt
      have hklt := k.isLt
      omega
    exact not_lt_of_ge (hv.monotone hrk) hr.1

/-- The actual centre phases in a placement into distinct cyclic gaps are
injective on the native circle. This is derived from the real gap geometry
and the common-period representatives; no force equation is assumed. -/
theorem stackingDistinctGapPlacement_phase_injective
    {N M : ℕ} (v : Fin (N+1) → Real.Angle) (w : Fin M → Real.Angle)
    (h : stackingDistinctGapPlacement v w) : Function.Injective w := by
  obtain ⟨e,g,z,horder,hplace⟩ := h
  let u : Fin (N+1) → ℝ := fun k => stackingCircleRepresentative (v (e k))
  have hu : StrictMono u := by simpa [u] using horder
  have huspan (k : Fin (N+1)) : u k < u 0 + 2*Real.pi := by
    dsimp [u]
    have hk := stackingCircleRepresentative_mem (v (e k))
    have h0 := stackingCircleRepresentative_mem (v (e 0))
    linarith [hk.2,h0.1,Real.pi_pos]
  have hperiod (j : Fin M) : z j ∈ Ioo (u 0) (u 0 + 2*Real.pi) := by
    refine ⟨(hu.monotone (Fin.zero_le (g j))).trans_lt (hplace j).2.1,?_⟩
    have hright := (hplace j).2.2
    unfold stackingCyclicGapRight at hright
    split_ifs at hright with hnext
    · exact hright.trans (huspan ⟨(g j).val+1,hnext⟩)
    · exact hright
  intro j k hjk
  by_contra hne
  have hgapne : g j ≠ g k := by
    intro hgap
    exact hne (g.injective hgap)
  have hangle : (z j : Real.Angle) = (z k : Real.Angle) :=
    (hplace j).1.trans (hjk.trans (hplace k).1.symm)
  have hreal : z j = z k :=
    (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := 2*Real.pi)
      (Ioo_subset_Ico_self (hperiod j))
      (Ioo_subset_Ico_self (hperiod k))).mp hangle
  exact (stackingCyclicGap_interiors_disjoint u hu hgapne
    (hplace j).2 (hplace k).2) hreal

/-- A phase placed strictly inside an actual cyclic gap cannot coincide on
the native circle with any centre of the preceding interface. This derives
the separation from the geometric gap placement itself, without using the
force equation. -/
theorem stackingDistinctGapPlacement_phases_avoid_previous
    {N M : ℕ} (v : Fin (N+1) → Real.Angle) (w : Fin M → Real.Angle)
    (h : stackingDistinctGapPlacement v w) :
    ∀ j k, w j ≠ v k := by
  obtain ⟨e,g,z,horder,hplace⟩ := h
  let u : Fin (N+1) → ℝ := fun i => stackingCircleRepresentative (v (e i))
  have hu : StrictMono u := by simpa [u] using horder
  have huspan (i : Fin (N+1)) : u i < u 0 + 2*Real.pi := by
    dsimp [u]
    have hi := stackingCircleRepresentative_mem (v (e i))
    have h0 := stackingCircleRepresentative_mem (v (e 0))
    linarith [hi.2,h0.1,Real.pi_pos]
  have hperiod (j : Fin M) : z j ∈ Ioo (u 0) (u 0+2*Real.pi) := by
    refine ⟨(hu.monotone (Fin.zero_le (g j))).trans_lt (hplace j).2.1,?_⟩
    have hright := (hplace j).2.2
    unfold stackingCyclicGapRight at hright
    split_ifs at hright with hnext
    · exact hright.trans (huspan ⟨(g j).val+1,hnext⟩)
    · exact hright
  intro j k heq
  let r : Fin (N+1) := e.symm k
  have her : e r = k := Equiv.apply_symm_apply e k
  have hrange : u r ∈ Ico (u 0) (u 0+2*Real.pi) := by
    exact ⟨hu.monotone (Fin.zero_le r),huspan r⟩
  have hangle : (z j : Real.Angle) = (u r : Real.Angle) := by
    calc
      (z j : Real.Angle) = w j := (hplace j).1
      _ = v k := heq
      _ = (u r : Real.Angle) := by
        rw [← her]
        simp [u,stackingCircleRepresentative_coe]
  have hreal : z j = u r :=
    (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := 2*Real.pi)
      (Ioo_subset_Ico_self (hperiod j)) hrange).mp hangle
  have hgap : z j ∈ Ioo (u (g j)) (stackingCyclicGapRight u (g j)) := by
    simpa [u] using (hplace j).2
  have havoid := stackingCyclicGap_avoids_centres u hu (g j) r
  apply havoid
  rw [← hreal]
  exact hgap

/-- The ACTUAL next-interface construction retains its distinct-gap
witnesses as well as original-circle separation and zero force. -/
theorem stacking_exists_next_interface_with_gaps {N M : ℕ} (hcount : M ≤ N+1)
    (v : Fin (N+1) → Real.Angle) (hinj : Function.Injective v) :
    ∃ w : Fin M → Real.Angle, Function.Injective w ∧ (∀ j k, w j ≠ v k) ∧
      (∀ j, (∑ k : Fin (N+1), deriv (boundaryArticleKernel (4/5))
        (Real.Angle.toReal (w j)-Real.Angle.toReal (v k))) = 0) ∧
      stackingDistinctGapPlacement v w := by
  obtain ⟨e,g,z,he,_hzinj,_hsep,hz⟩ := stackingNativeGaps_select_distinct hcount v hinj
  let w : Fin M → Real.Angle := fun j => (z j : Real.Angle)
  have hplace : stackingDistinctGapPlacement v w := by
    refine ⟨e,g,z,he,?_⟩
    intro j
    exact ⟨rfl,(hz j).1⟩
  refine ⟨w,stackingDistinctGapPlacement_phase_injective v w hplace,
    stackingDistinctGapPlacement_phases_avoid_previous v w hplace,?_,hplace⟩
  · intro j
    calc
      _ = ∑ k : Fin (N+1), deriv (boundaryArticleKernel (4/5))
          (z j-Real.Angle.toReal (v k)) := by
        apply Finset.sum_congr rfl
        intro k hk
        apply boundaryArticleKernel_deriv_eq_of_coe_eq
        simp only [Real.Angle.coe_sub,Real.Angle.coe_toReal,w]
      _ = 0 := (hz j).2

/-- Full recursive native q=0 sequence WITH its geometric distinct-gap
placements. No nonadjacent-interface separation is imposed. -/
theorem stacking_exists_limiting_phase_sequence_with_gaps (n : ℕ → ℕ)
    (hcount : ∀ i, n (i+1) ≤ n i)
    (v : Fin (n 0+1) → Real.Angle) (hinj : Function.Injective v) :
    ∃ phase : (i : ℕ) → Fin (n i+1) → Real.Angle,
      phase 0 = v ∧ (∀ i, Function.Injective (phase i)) ∧
      ∀ i, (∀ j k, phase (i+1) j ≠ phase i k) ∧
        (∀ j, (∑ k : Fin (n i+1), deriv (boundaryArticleKernel (4/5))
          (Real.Angle.toReal (phase (i+1) j)-Real.Angle.toReal (phase i k))) = 0) ∧
        stackingDistinctGapPlacement (phase i) (phase (i+1)) := by
  let A : ℕ → Type := fun i => {w : Fin (n i+1) → Real.Angle // Function.Injective w}
  have hstep (i : ℕ) (w : A i) : ∃ u : A (i+1),
      (∀ j k, u.val j ≠ w.val k) ∧
      (∀ j, (∑ k : Fin (n i+1), deriv (boundaryArticleKernel (4/5))
        (Real.Angle.toReal (u.val j)-Real.Angle.toReal (w.val k))) = 0) ∧
      stackingDistinctGapPlacement w.val u.val := by
    obtain ⟨u,hu,hsep,hforce,hgap⟩ := stacking_exists_next_interface_with_gaps
      (show n (i+1)+1 ≤ n i+1 by have h := hcount i; omega) w.val w.property
    have hu' := stackingDistinctGapPlacement_phase_injective w.val u hgap
    have hsep' := stackingDistinctGapPlacement_phases_avoid_previous w.val u hgap
    exact ⟨⟨u,hu'⟩,hsep',hforce,hgap⟩
  choose next hnext using hstep
  let seq : (i : ℕ) → A i := fun i => Nat.rec (motive := A) ⟨v,hinj⟩ (fun i w => next i w) i
  refine ⟨fun i => (seq i).val,rfl,fun i => (seq i).property,?_⟩
  intro i
  exact hnext i (seq i)


end SteklovLean.Realization.Finite


