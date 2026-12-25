module

public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Data.Prod.Lex
public import Mathlib.Data.Sym.Card
public import Mathlib.Geometry.Manifold.SmoothApprox
public import SteklovLean.Realization.Finite.ArticleStackingSheetArcs

@[expose] public section

/-! Dart intervals avoid the removed windows, and small windows around
separated lifted centres have the cyclic order of `StackingWindows`. -/
noncomputable section
open Set
set_option autoImplicit false
namespace SteklovLean.Realization.Finite

namespace OrderedWindows
variable {N : ℕ} {α β : Fin (N + 1) → ℝ} (h : OrderedWindows α β)
include h

theorem gap_bounds (k : Fin (N + 1)) :
    Icc (β k) (stackingCyclicGapRight α k) ⊆ Icc (β 0) (α 0 + 2 * Real.pi) := by
  intro t ht
  exact ⟨(h.gap_subset_period k ht).1, ht.2.trans (h.gapRight_le_period k)⟩

/-- Two points of the gap range differing by a full turn coincide. -/
theorem turn_eq_zero {t : ℝ} {n : ℤ} (ht : t ∈ Icc (β 0) (α 0 + 2 * Real.pi))
    (hs : t - n * (2 * Real.pi) ∈ Ioo (α 0) (α 0 + 2 * Real.pi)) : n = 0 := by
  have h0 := h.window 0
  have hp := Real.two_pi_pos
  have h1 : (n : ℝ) < 1 := by
    by_contra! hn
    have := mul_le_mul_of_nonneg_right hn hp.le
    linarith [ht.2, hs.1]
  have h2 : (-1 : ℝ) < n := by
    by_contra! hn
    have := mul_le_mul_of_nonneg_right hn hp.le
    linarith [ht.1, hs.2]
  have h1' : n < 1 := by exact_mod_cast h1
  have h2' : -1 < n := by exact_mod_cast h2
  omega

theorem window_bounds (i : Fin (N + 1)) :
    Ioo (α i) (β i) ⊆ Ioo (α 0) (α 0 + 2 * Real.pi) := by
  intro t ht
  have h1 := h.strictMono.monotone (Fin.zero_le i)
  have h2 := h.gap i
  have h3 := h.gapRight_le_period i
  exact ⟨by linarith [ht.1], by linarith [ht.2]⟩

/-- A retained gap meets no translate of a removed window. -/
theorem gap_avoids {k : Fin (N + 1)} {t : ℝ}
    (ht : t ∈ Icc (β k) (stackingCyclicGapRight α k)) (i : Fin (N + 1)) (n : ℤ) :
    t - n * (2 * Real.pi) ∉ Ioo (α i) (β i) := by
  intro hs
  obtain rfl := h.turn_eq_zero (h.gap_bounds k ht) (h.window_bounds i hs)
  simp only [Int.cast_zero, zero_mul, sub_zero] at hs
  rcases lt_trichotomy i k with hik | rfl | hik
  · linarith [h.gapRight_le_of_lt hik, h.gap i, h.window k, hs.2, ht.1]
  · linarith [hs.2, ht.1]
  · linarith [h.gapRight_le_of_lt hik, hs.1, ht.2]

omit h in
theorem exists_gap {α : Fin (N + 1) → ℝ} {t : ℝ} (ht : t ∈ Ioc (α 0) (α 0 + 2 * Real.pi)) :
    ∃ k, t ∈ Ioc (α k) (stackingCyclicGapRight α k) := by
  classical
  let S := Finset.univ.filter fun k => α k < t
  have hS : S.Nonempty := ⟨0, by simp [S, ht.1]⟩
  have hk := S.max'_mem hS
  refine ⟨S.max' hS, (Finset.mem_filter.mp hk).2, ?_⟩
  unfold stackingCyclicGapRight
  split_ifs with hlt
  · by_contra! hc
    have hle := S.le_max' ⟨(S.max' hS).val + 1, hlt⟩
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩)
    have := Fin.le_def.mp hle
    simp at this
  · exact ht.2

/-- A point outside the removed windows lies in a retained gap. -/
theorem exists_retained_gap {t : ℝ} (ht : t ∈ Ioc (α 0) (α 0 + 2 * Real.pi))
    (hw : ∀ i, t ∉ Ioo (α i) (β i)) :
    ∃ k, t ∈ Icc (β k) (stackingCyclicGapRight α k) := by
  obtain ⟨k, hk⟩ := exists_gap ht
  exact ⟨k, not_lt.mp fun hlt => hw k ⟨hk.1, hlt⟩, hk.2⟩

end OrderedWindows

theorem exists_lift_Ioc (c : ℝ) (φ : Real.Angle) :
    ∃ t ∈ Ioc c (c + 2 * Real.pi), (t : Real.Angle) = φ := by
  have h : φ ∈ (fun t : ℝ => (t : AddCircle (2 * Real.pi))) '' Ioc c (c + 2 * Real.pi) := by
    rw [AddCircle.coe_image_Ioc_eq]
    exact mem_univ _
  exact h

namespace DistinctRibbon
open SameGapBandDart (cyclePrev cycleNext)

variable {N K : ℕ} {a : Fin (K + 1) ↪ Fin (N + 1)} {e : Equiv.Perm (Fin (K + 1))}
  {uL uR : Bool → Fin (N + 1) → ℝ} {zL zR : Bool → Fin (K + 1) → ℝ}

namespace StackingWindows
variable (H : StackingWindows a e uL uR zL zR)
include H

/-- On the middle sheet a dart interval lies in a gap of the first interface
and off the second window in that gap. -/
theorem middle_gap (d : SameGapBandDart (N + 1) (K + 1)) (hd : dartSheet d = 1) :
    ∃ k, dartInterval a e uL uR zL zR d ⊆
        Icc (uR true k) (stackingCyclicGapRight (uL true) k) ∧
      ∀ j, a j = k → Disjoint (dartInterval a e uL uR zL zR d)
        (Ioo (zL false j) (zR false j)) := by
  cases d with
  | firstUpper i => simp [dartSheet] at hd
  | secondUpper j => simp [dartSheet] at hd
  | upper i =>
    refine ⟨a i, H.upper_subset_gap i, fun j hj => ?_⟩
    obtain rfl := a.injective hj
    rw [disjoint_left]
    intro t h1 h2
    have h1' : t ≤ zL false j := h1.2
    linarith [h2.1]
  | lower i =>
    refine ⟨cyclePrev i, H.lower_subset_gap i, fun j hj => ?_⟩
    rw [lowerStart_occupied hj, disjoint_left]
    intro t h1 h2
    linarith [h1.1, h2.2]

/-- No dart interval meets a translate of a window removed from its sheet. -/
theorem dart_avoids (d : SameGapBandDart (N + 1) (K + 1)) {t : ℝ}
    (ht : t ∈ dartInterval a e uL uR zL zR d) (n : ℤ) :
    (dartSheet d = 0 → ∀ i, t - n * (2 * Real.pi) ∉ Ioo (uL false i) (uR false i)) ∧
    (dartSheet d = 1 → (∀ i, t - n * (2 * Real.pi) ∉ Ioo (uL true i) (uR true i)) ∧
      ∀ j, t - n * (2 * Real.pi) ∉ Ioo (zL false j) (zR false j)) ∧
    (dartSheet d = 2 → ∀ j, t - n * (2 * Real.pi) ∉ Ioo (zL true j) (zR true j)) := by
  refine ⟨fun hd i => ?_, fun hd => ?_, fun hd j => ?_⟩
  · cases d with
    | firstUpper k => exact H.bottom.gap_avoids ht i n
    | lower k => simp [dartSheet] at hd
    | upper k => simp [dartSheet] at hd
    | secondUpper k => simp [dartSheet] at hd
  · obtain ⟨k, hk, hz⟩ := H.middle_gap d hd
    refine ⟨fun i => H.first.gap_avoids (hk ht) i n, fun j hs => ?_⟩
    have hw : t - n * (2 * Real.pi) ∈
        Icc (uR true (a j)) (stackingCyclicGapRight (uL true) (a j)) :=
      ⟨((H.left j).trans hs.1).le, (hs.2.trans (H.right j)).le⟩
    have hb := H.first.gap_bounds _ hw
    have h0 := H.first.window 0
    obtain rfl := H.first.turn_eq_zero (H.first.gap_bounds k (hk ht))
      ⟨by linarith [hb.1], by linarith [hs.2, H.right j, H.first.gapRight_le_period (a j)]⟩
    simp only [Int.cast_zero, zero_mul, sub_zero] at hs hw
    by_cases hj : a j = k
    · exact disjoint_left.mp (hz j hj) ht hs
    · exact disjoint_left.mp (H.first.gaps_disjoint hj) hw (hk ht)
  · cases d with
    | secondUpper k =>
      have ht' : t ∈ Icc ((zR true ∘ e) (e.symm k))
          (stackingCyclicGapRight (zL true ∘ e) (e.symm k)) := by
        simpa [dartInterval] using ht
      simpa using H.second.gap_avoids ht' (e.symm j) n
    | lower k => simp [dartSheet] at hd
    | upper k => simp [dartSheet] at hd
    | firstUpper k => simp [dartSheet] at hd

/-- Points off the windows removed from a sheet lie in dart intervals of that
sheet. -/
theorem dart_cover :
    (∀ t ∈ Ioc (uL false 0) (uL false 0 + 2 * Real.pi),
      (∀ i, t ∉ Ioo (uL false i) (uR false i)) →
      ∃ d, dartSheet d = 0 ∧ t ∈ dartInterval a e uL uR zL zR d) ∧
    (∀ t ∈ Ioc (uL true 0) (uL true 0 + 2 * Real.pi),
      (∀ i, t ∉ Ioo (uL true i) (uR true i)) → (∀ j, t ∉ Ioo (zL false j) (zR false j)) →
      ∃ d, dartSheet d = 1 ∧ t ∈ dartInterval a e uL uR zL zR d) ∧
    (∀ t ∈ Ioc (zL true (e 0)) (zL true (e 0) + 2 * Real.pi),
      (∀ j, t ∉ Ioo (zL true j) (zR true j)) →
      ∃ d, dartSheet d = 2 ∧ t ∈ dartInterval a e uL uR zL zR d) := by
  refine ⟨fun t ht hw => ?_, fun t ht hw hz => ?_, fun t ht hw => ?_⟩
  · obtain ⟨k, hk⟩ := H.bottom.exists_retained_gap ht hw
    exact ⟨.firstUpper k, rfl, hk⟩
  · obtain ⟨k, hk⟩ := H.first.exists_retained_gap ht hw
    have hprev : cyclePrev (cycleNext k) = k :=
      SameGapBandDart.cyclePrev_cycleNext (Nat.succ_pos N) k
    by_cases ho : k ∈ range a
    · obtain ⟨j, rfl⟩ := ho
      rcases le_or_gt t (zL false j) with hle | hgt
      · exact ⟨.upper j, rfl, hk.1, hle⟩
      · refine ⟨.lower (cycleNext (a j)), rfl, ?_⟩
        rw [lowerStart_occupied hprev.symm]
        exact ⟨not_lt.mp fun h => hz j ⟨hgt, h⟩, hk.2⟩
    · refine ⟨.lower (cycleNext k), rfl, ?_⟩
      rw [lowerStart_free (by rwa [hprev]), hprev]
      exact hk
  · obtain ⟨k, hk⟩ := H.second.exists_retained_gap ht (fun i => hw (e i))
    refine ⟨.secondUpper (e k), rfl, ?_⟩
    simpa [dartInterval] using hk


end StackingWindows

theorem gapRight_shift {N : ℕ} (u s : Fin (N + 1) → ℝ) (k : Fin (N + 1)) :
    stackingCyclicGapRight (fun i => u i + s i) k =
      stackingCyclicGapRight u k + s (cycleNext k) := by
  unfold stackingCyclicGapRight cycleNext
  split_ifs
  · rfl
  · change u 0 + s 0 + _ = _ + s 0
    ring

theorem gapRight_comp {N : ℕ} (u : Fin (N + 1) → ℝ) (e : Equiv.Perm (Fin (N + 1)))
    (s : Fin (N + 1) → ℝ) (k : Fin (N + 1)) :
    stackingCyclicGapRight ((fun i => u i + s i) ∘ e) k =
      stackingCyclicGapRight (u ∘ e) k + s (e (cycleNext k)) :=
  gapRight_shift (u ∘ e) (s ∘ e) k

/-- Small windows around lifted centres whose gaps are longer than `2η`. -/
theorem stackingWindows_of_offsets {u : Fin (N + 1) → ℝ} {z : Fin (K + 1) → ℝ} {η : ℝ}
    {sL sR : Bool → Fin (N + 1) → ℝ} {tL tR : Bool → Fin (K + 1) → ℝ}
    (hs : ∀ f i, sL f i ∈ Ico (-η) 0 ∧ sR f i ∈ Ioc 0 η)
    (ht : ∀ f j, tL f j ∈ Ico (-η) 0 ∧ tR f j ∈ Ioc 0 η)
    (hu : ∀ k, u k + 2 * η < stackingCyclicGapRight u k)
    (hz : ∀ k, (z ∘ e) k + 2 * η < stackingCyclicGapRight (z ∘ e) k)
    (hl : ∀ j, u (a j) + 2 * η < z j)
    (hr : ∀ j, z j + 2 * η < stackingCyclicGapRight u (a j)) :
    StackingWindows a e (fun f i => u i + sL f i) (fun f i => u i + sR f i)
      (fun f j => z j + tL f j) (fun f j => z j + tR f j) := by
  have order (f : Bool) : OrderedWindows (fun i => u i + sL f i) (fun i => u i + sR f i) :=
    ⟨fun k => by linarith [(hs f k).1.2, (hs f k).2.1], fun k => by
      rw [gapRight_shift]
      linarith [hu k, (hs f k).2.2, (hs f (cycleNext k)).1.1]⟩
  refine ⟨order false, order true, fun j => by linarith [(ht false j).1.2, (ht false j).2.1],
    ⟨fun k => ?_, fun k => ?_⟩, fun j => ?_, fun j => ?_⟩
  · simp only [Function.comp_apply]
    linarith [(ht true (e k)).1.2, (ht true (e k)).2.1]
  · rw [gapRight_comp]
    have := hz k
    simp only [Function.comp_apply] at this ⊢
    linarith [(ht true (e k)).2.2, (ht true (e (cycleNext k))).1.1]
  · linarith [hl j, (hs true (a j)).2.2, (ht false j).1.1]
  · rw [gapRight_shift]
    linarith [hr j, (hs true (cycleNext (a j))).1.1, (ht false j).2.2]

theorem lift_gap_of_dist {x y d : ℝ} (hxy : x < y)
    (h : d < dist (x : Real.Angle) (y : Real.Angle)) : d < y - x := by
  have h1 : dist (x : Real.Angle) (y : Real.Angle) ≤ |x - y| := by
    rw [dist_eq_norm, ← Real.Angle.coe_sub]
    exact QuotientAddGroup.norm_mk_le_norm
  rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hxy)] at h1
  linarith

/-- Every cyclic gap of ordered lifts of `d`-separated angles is longer than
`d`, including the single-centre gap. -/
theorem lifted_gap_length {N : ℕ} {u : Fin (N + 1) → ℝ} {d : ℝ} (hd : d < 2 * Real.pi)
    (hu : StrictMono u) (hp : ∀ k, u k < u 0 + 2 * Real.pi)
    (sep : ∀ i k, i ≠ k → d < dist (u i : Real.Angle) (u k : Real.Angle)) (k : Fin (N + 1)) :
    u k + d < stackingCyclicGapRight u k := by
  have hlt : u k < stackingCyclicGapRight u k := by
    unfold stackingCyclicGapRight
    split_ifs with h
    · exact hu (Fin.lt_def.mpr (Nat.lt_succ_self _))
    · exact hp k
  by_cases hk : cycleNext k = k
  · have h0 : ¬ k.val + 1 < N + 1 := by
      intro h
      have := congrArg Fin.val hk
      unfold cycleNext at this
      rw [dite_eq_left h] at this
      simp at this
    have hk0 : k = 0 := by
      unfold cycleNext at hk
      rw [dite_eq_right h0] at hk
      exact hk.symm
    unfold stackingCyclicGapRight
    rw [dite_eq_right h0, hk0]
    linarith
  · have h := sep k (cycleNext k) (Ne.symm hk)
    rw [← gapRight_coe] at h
    linarith [lift_gap_of_dist hlt h]

end SteklovLean.Realization.Finite.DistinctRibbon
