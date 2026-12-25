module

public import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars
public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Analysis.Calculus.DifferentialForm.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.Analysis.Calculus.FDeriv.Partial
public import Mathlib.Analysis.Calculus.FDeriv.WithLp
public import Mathlib.Analysis.Calculus.IteratedDeriv.ConvergenceOnBall
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.Calculus.TaylorIntegral
public import Mathlib.Analysis.Complex.OperatorNorm
public import Mathlib.Analysis.FunctionalSpaces.SobolevInequality
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.CategoryTheory.Limits.Types.Pushouts
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import Mathlib.Geometry.Manifold.IntegralCurve.UniformTime
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.NumberTheory.Harmonic.Bounds
public import Mathlib.NumberTheory.ZetaValues
public import Mathlib.Order.KonigLemma
public import Mathlib.RingTheory.Complex
public import Mathlib.Topology.Category.TopCat.Limits.Pullbacks
public import Mathlib.Topology.ContinuousMap.Units
public import Mathlib.Topology.ShrinkingLemma
public import Mathlib.Topology.Subpath
public import Mathlib.Topology.TietzeExtension
public import SteklovLean.Realization.Finite.ArticleBridgeSideOrientation
public import SteklovLean.Realization.Finite.StackingDistinctRibbon

@[expose] public section

/-! Sheet boundary arcs of the first three stacking sheets.

Each sheet has a boundary curve parametrized by the angle. Around every centre
a window `(α, β)` is removed. Continuity and injectivity are needed only on
the retained closed arcs, since the actual sheet fields are singular at the
centres. The retained arcs, one for each dart, are compact, connected and
pairwise disjoint. On the
middle sheet a window of the second interface may split a gap of the first. -/

noncomputable section
set_option autoImplicit false
open Set Topology

namespace SteklovLean.Realization.Finite

variable {X : Type} [TopologicalSpace X]

/-- The part of a closed boundary curve over a real angular interval. -/
def sheetArc (g : Real.Angle → X) (I : Set ℝ) : Set X :=
  (fun t : ℝ => g (t : Real.Angle)) '' I


omit [TopologicalSpace X] in
/-- On one period the real parameter of a point of the curve is unique. -/
theorem sheetArc_param_unique {g : Real.Angle → X}
    (hg : Function.Injective g) {o x y : ℝ} (hx : x ∈ Ico o (o + 2 * Real.pi))
    (hy : y ∈ Ico o (o + 2 * Real.pi))
    (h : g (x : Real.Angle) = g (y : Real.Angle)) : x = y :=
  (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := 2 * Real.pi) hx hy).mp (hg h)

omit [TopologicalSpace X] in
theorem sheetArc_disjoint {g : Real.Angle → X} (hg : Function.Injective g)
    {o : ℝ} {I J : Set ℝ} (hI : I ⊆ Ico o (o + 2 * Real.pi))
    (hJ : J ⊆ Ico o (o + 2 * Real.pi)) (hIJ : Disjoint I J) :
    Disjoint (sheetArc g I) (sheetArc g J) := by
  rw [disjoint_left]
  rintro x ⟨s, hs, rfl⟩ ⟨t, ht, h⟩
  exact disjoint_left.mp hIJ hs (sheetArc_param_unique hg (hJ ht) (hI hs) h ▸ ht)

/-- Cyclically ordered closed windows `[α k, β k]` with nonempty gaps. -/
structure OrderedWindows {N : ℕ} (α β : Fin (N + 1) → ℝ) : Prop where
  window : ∀ k, α k < β k
  gap : ∀ k, β k < stackingCyclicGapRight α k

namespace OrderedWindows

variable {N : ℕ} {α β : Fin (N + 1) → ℝ} (h : OrderedWindows α β)
include h

theorem strictMono : StrictMono α := by
  rw [Fin.strictMono_iff_lt_succ]
  intro i
  have h1 := h.window i.castSucc
  have h2 := h.gap i.castSucc
  have h3 : stackingCyclicGapRight α i.castSucc = α i.succ := by
    unfold stackingCyclicGapRight
    rw [dite_eq_left (show i.castSucc.val + 1 < N + 1 by simp)]
    rfl
  linarith

theorem gapRight_le_of_lt {i k : Fin (N + 1)} (hik : i < k) :
    stackingCyclicGapRight α i ≤ α k := by
  have hi : i.val + 1 < N + 1 := by have := k.isLt; omega
  unfold stackingCyclicGapRight
  rw [dite_eq_left hi]
  exact h.strictMono.monotone (Fin.le_def.mpr (by simpa using hik))

theorem gapRight_le_period (k : Fin (N + 1)) :
    stackingCyclicGapRight α k ≤ α 0 + 2 * Real.pi := by
  have hlast : stackingCyclicGapRight α (Fin.last N) = α 0 + 2 * Real.pi := by
    unfold stackingCyclicGapRight
    rw [dite_eq_right (by simp)]
  rcases (Fin.le_last k).lt_or_eq with hk | hk
  · have := h.gapRight_le_of_lt hk
    have := h.window (Fin.last N)
    have := h.gap (Fin.last N)
    linarith
  · rw [hk, hlast]

theorem gap_subset_period (k : Fin (N + 1)) :
    Icc (β k) (stackingCyclicGapRight α k) ⊆ Ico (β 0) (β 0 + 2 * Real.pi) := by
  intro t ht
  refine ⟨?_, ?_⟩
  · rcases (Fin.zero_le k).lt_or_eq with hk | hk
    · have := h.gap 0
      have := h.gapRight_le_of_lt hk
      have := h.window k
      linarith [ht.1]
    · rw [hk]; exact ht.1
  · have := h.gapRight_le_period k
    have := h.window 0
    linarith [ht.2]

theorem gaps_disjoint {i k : Fin (N + 1)} (hik : i ≠ k) :
    Disjoint (Icc (β i) (stackingCyclicGapRight α i))
      (Icc (β k) (stackingCyclicGapRight α k)) := by
  rw [disjoint_left]
  intro t hi hk
  rcases lt_or_gt_of_ne hik with hlt | hlt
  · have := h.gapRight_le_of_lt hlt
    have := h.window k
    linarith [hi.2, hk.1]
  · have := h.gapRight_le_of_lt hlt
    have := h.window i
    linarith [hi.1, hk.2]

end OrderedWindows

namespace DistinctRibbon

open SameGapBandDart (cyclePrev cycleNext cycleNext_cyclePrev)

variable {N K : ℕ}

/-- Windows of both interfaces. A bridge joins two sheets, and its exit angles
on the two sheets may differ, so the windows carry a flag: `false` for the lower
and `true` for the upper sheet of the interface. Sheet 0 has the windows
`uL false`, sheet 1 the windows `uL true` and `zL false`, sheet 2 the windows
`zL true`. The windows are ordered on every sheet, after sorting by `e` on
sheet 2, and on sheet 1 each second window lies strictly inside the gap of the
first interface which it occupies. -/
structure StackingWindows (a : Fin (K + 1) ↪ Fin (N + 1)) (e : Equiv.Perm (Fin (K + 1)))
    (uL uR : Bool → Fin (N + 1) → ℝ) (zL zR : Bool → Fin (K + 1) → ℝ) : Prop where
  bottom : OrderedWindows (uL false) (uR false)
  first : OrderedWindows (uL true) (uR true)
  second_window : ∀ j, zL false j < zR false j
  second : OrderedWindows (zL true ∘ e) (zR true ∘ e)
  left : ∀ j, uR true (a j) < zL false j
  right : ∀ j, zR false j < stackingCyclicGapRight (uL true) (a j)

open Classical in
/-- Angular interval of the sheet arc of a dart. Darts `lower` and `upper` lie
on the middle sheet. -/
def dartInterval (a : Fin (K + 1) ↪ Fin (N + 1)) (e : Equiv.Perm (Fin (K + 1)))
    (uL uR : Bool → Fin (N + 1) → ℝ) (zL zR : Bool → Fin (K + 1) → ℝ) :
    SameGapBandDart (N + 1) (K + 1) → Set ℝ
  | .firstUpper i => Icc (uR false i) (stackingCyclicGapRight (uL false) i)
  | .secondUpper j => Icc (zR true j) (stackingCyclicGapRight (zL true ∘ e) (e.symm j))
  | .upper j => Icc (uR true (a j)) (zL false j)
  | .lower i => Icc
      (if h : cyclePrev i ∈ range a then zR false h.choose else uR true (cyclePrev i))
      (stackingCyclicGapRight (uL true) (cyclePrev i))

/-- The sheet carrying the arc of a dart. -/
def dartSheet : SameGapBandDart (N + 1) (K + 1) → Fin 3
  | .firstUpper _ => 0
  | .lower _ => 1
  | .upper _ => 1
  | .secondUpper _ => 2

/-- The sheet boundary arc of a dart. -/
def dartArc (g : Fin 3 → Real.Angle → X)
    (a : Fin (K + 1) ↪ Fin (N + 1)) (e : Equiv.Perm (Fin (K + 1)))
    (uL uR : Bool → Fin (N + 1) → ℝ) (zL zR : Bool → Fin (K + 1) → ℝ)
    (d : SameGapBandDart (N + 1) (K + 1)) : Set X :=
  sheetArc (g (dartSheet d)) (dartInterval a e uL uR zL zR d)

variable {a : Fin (K + 1) ↪ Fin (N + 1)} {e : Equiv.Perm (Fin (K + 1))}
  {uL uR : Bool → Fin (N + 1) → ℝ} {zL zR : Bool → Fin (K + 1) → ℝ}

theorem lowerStart_occupied {i : Fin (N + 1)} {j : Fin (K + 1)} (hj : a j = cyclePrev i) :
    dartInterval a e uL uR zL zR (.lower i) =
      Icc (zR false j) (stackingCyclicGapRight (uL true) (a j)) := by
  have h : cyclePrev i ∈ range a := ⟨j, hj⟩
  have hc : h.choose = j := a.injective (h.choose_spec.trans hj.symm)
  simp only [dartInterval]
  rw [dite_eq_left h, hc, hj]

theorem lowerStart_free {i : Fin (N + 1)} (hi : cyclePrev i ∉ range a) :
    dartInterval a e uL uR zL zR (.lower i) =
      Icc (uR true (cyclePrev i)) (stackingCyclicGapRight (uL true) (cyclePrev i)) := by
  simp only [dartInterval]
  rw [dite_eq_right hi]

namespace StackingWindows

variable (H : StackingWindows a e uL uR zL zR)
include H

theorem lower_subset_gap (i : Fin (N + 1)) :
    dartInterval a e uL uR zL zR (.lower i) ⊆
      Icc (uR true (cyclePrev i)) (stackingCyclicGapRight (uL true) (cyclePrev i)) := by
  by_cases hi : cyclePrev i ∈ range a
  · obtain ⟨j, hj⟩ := hi
    rw [lowerStart_occupied hj, ← hj]
    exact Icc_subset_Icc_left ((H.left j).trans (H.second_window j)).le
  · rw [lowerStart_free hi]

theorem upper_subset_gap (j : Fin (K + 1)) :
    dartInterval a e uL uR zL zR (.upper j) ⊆
      Icc (uR true (a j)) (stackingCyclicGapRight (uL true) (a j)) :=
  Icc_subset_Icc_right ((H.second_window j).trans (H.right j)).le


variable {g : Fin 3 → Real.Angle → X}


theorem lower_upper_disjoint (i : Fin (N + 1)) (j : Fin (K + 1)) :
    Disjoint (dartInterval a e uL uR zL zR (.lower i))
      (dartInterval a e uL uR zL zR (.upper j)) := by
  by_cases hij : cyclePrev i = a j
  · rw [lowerStart_occupied hij.symm, disjoint_left]
    intro t h1 h2
    have h2' : t ≤ zL false j := h2.2
    linarith [H.second_window j, h1.1]
  · exact (H.first.gaps_disjoint hij).mono (H.lower_subset_gap i) (H.upper_subset_gap j)

omit [TopologicalSpace X] in
/-- Disjointness when the curves are injective on the whole circle. -/
theorem dartArc_pairwise_disjoint_of_injective (hinj : ∀ k, Function.Injective (g k))
    (hsheets : ∀ k l, k ≠ l → Disjoint (range (g k)) (range (g l))) :
    Pairwise fun d f => Disjoint (dartArc g a e uL uR zL zR d)
      (dartArc g a e uL uR zL zR f) := by
  have hrange : ∀ d, dartArc g a e uL uR zL zR d ⊆ range (g (dartSheet d)) := by
    rintro d x ⟨t, -, rfl⟩
    exact mem_range_self _
  have hprev : Function.Injective (cyclePrev : Fin (N + 1) → Fin (N + 1)) :=
    Function.LeftInverse.injective (g := cycleNext)
      (fun i => cycleNext_cyclePrev (Nat.succ_pos N) i)
  intro d f hdf
  by_cases hs : dartSheet d = dartSheet f
  · have hlow (i) := (H.lower_subset_gap i).trans (H.first.gap_subset_period _)
    have hupp (j) := (H.upper_subset_gap j).trans (H.first.gap_subset_period _)
    cases d with
    | firstUpper i =>
      cases f with
      | firstUpper k =>
        exact sheetArc_disjoint (hinj 0) (H.bottom.gap_subset_period i)
          (H.bottom.gap_subset_period k)
          (H.bottom.gaps_disjoint fun h => hdf (by rw [h]))
      | lower k => simp [dartSheet] at hs
      | upper k => simp [dartSheet] at hs
      | secondUpper k => simp [dartSheet] at hs
    | secondUpper i =>
      cases f with
      | secondUpper k =>
        have hne : e.symm i ≠ e.symm k := fun h => hdf (by rw [e.symm.injective h])
        have h1 := H.second.gap_subset_period (e.symm i)
        have h2 := H.second.gap_subset_period (e.symm k)
        have h3 := H.second.gaps_disjoint hne
        simp only [Function.comp_apply, Equiv.apply_symm_apply] at h1 h2 h3
        exact sheetArc_disjoint (hinj 2) h1 h2 h3
      | lower k => simp [dartSheet] at hs
      | upper k => simp [dartSheet] at hs
      | firstUpper k => simp [dartSheet] at hs
    | lower i =>
      cases f with
      | lower k =>
        have hne : cyclePrev i ≠ cyclePrev k := fun h => hdf (by rw [hprev h])
        exact sheetArc_disjoint (hinj 1) (hlow i) (hlow k)
          ((H.first.gaps_disjoint hne).mono (H.lower_subset_gap i) (H.lower_subset_gap k))
      | upper k =>
        exact sheetArc_disjoint (hinj 1) (hlow i) (hupp k) (H.lower_upper_disjoint i k)
      | firstUpper k => simp [dartSheet] at hs
      | secondUpper k => simp [dartSheet] at hs
    | upper i =>
      cases f with
      | upper k =>
        have hne : a i ≠ a k := fun h => hdf (by rw [a.injective h])
        exact sheetArc_disjoint (hinj 1) (hupp i) (hupp k)
          ((H.first.gaps_disjoint hne).mono (H.upper_subset_gap i) (H.upper_subset_gap k))
      | lower k =>
        exact sheetArc_disjoint (hinj 1) (hupp i) (hlow k)
          (H.lower_upper_disjoint k i).symm
      | firstUpper k => simp [dartSheet] at hs
      | secondUpper k => simp [dartSheet] at hs
  · exact (hsheets _ _ hs).mono (hrange d) (hrange f)


end StackingWindows

/-- The right end of a cyclic gap is the left window end of the next centre. -/
theorem gapRight_coe {N : ℕ} (α : Fin (N + 1) → ℝ) (k : Fin (N + 1)) :
    ((stackingCyclicGapRight α k : ℝ) : Real.Angle) = (α (cycleNext k) : Real.Angle) := by
  unfold stackingCyclicGapRight cycleNext
  split_ifs with h
  · rfl
  · rw [Real.Angle.coe_add, Real.Angle.coe_two_pi, add_zero]
    rfl

/-- Traversal direction of the edge of a dart: `true` when its sheet arc
starts at the lower end of the edge. -/
def dartRev : SameGapBandDart (N + 1) (K + 1) → Bool
  | .firstUpper _ => true
  | .lower _ => false
  | .upper _ => true
  | .secondUpper _ => false

/-- The ends of the edge arcs are the window exits: a first-interface edge
joins sheet 0 (`false`, lower end) to sheet 1, a second-interface edge joins
sheet 1 to sheet 2. Side `true` is the right exit. Each end uses the exit angle
of its own sheet. -/
structure EdgeEnds (g : Fin 3 → Real.Angle → X)
    (uL uR : Bool → Fin (N + 1) → ℝ) (zL zR : Bool → Fin (K + 1) → ℝ)
    (cut : Fin (N + 1 + (K + 1)) × Bool → Bool → X) : Prop where
  first : ∀ i b, cut (finSumFinEquiv (.inl i), b) false =
      g 0 ((if b then uR false i else uL false i : ℝ) : Real.Angle) ∧
    cut (finSumFinEquiv (.inl i), b) true =
      g 1 ((if b then uR true i else uL true i : ℝ) : Real.Angle)
  second : ∀ j b, cut (finSumFinEquiv (.inr j), b) false =
      g 1 ((if b then zR false j else zL false j : ℝ) : Real.Angle) ∧
    cut (finSumFinEquiv (.inr j), b) true =
      g 2 ((if b then zR true j else zL true j : ℝ) : Real.Angle)

section Incidence

variable {g : Fin 3 → Real.Angle → X}
  {cut : Fin (N + 1 + (K + 1)) × Bool → Bool → X}

/-- Each sheet arc contains the end of its own edge and the end of the edge
of the successor dart. -/
theorem StackingWindows.ends_mem (H : StackingWindows a e uL uR zL zR)
    (hc : EdgeEnds g uL uR zL zR cut) (d : SameGapBandDart (N + 1) (K + 1)) :
    cut (physicalSideLabels d) (!dartRev d) ∈ dartArc g a e uL uR zL zR d ∧
      cut (physicalSideLabels (face a e d)) (dartRev (face a e d)) ∈
        dartArc g a e uL uR zL zR d := by
  cases d with
  | firstUpper i =>
    refine ⟨⟨uR false i, ⟨le_rfl, (H.bottom.gap i).le⟩, ((hc.first i true).1).symm⟩,
      ⟨stackingCyclicGapRight (uL false) i, ⟨(H.bottom.gap i).le, le_rfl⟩, ?_⟩⟩
    simp only [gapRight_coe]
    exact ((hc.first (cycleNext i) false).1).symm
  | secondUpper j =>
    have hgap := H.second.gap (e.symm j)
    simp only [Function.comp_apply, Equiv.apply_symm_apply] at hgap
    refine ⟨⟨zR true j, ⟨le_rfl, hgap.le⟩, ((hc.second j true).2).symm⟩,
      ⟨stackingCyclicGapRight (zL true ∘ e) (e.symm j), ⟨hgap.le, le_rfl⟩, ?_⟩⟩
    simp only [gapRight_coe]
    exact ((hc.second (topNext e j) false).2).symm
  | upper j =>
    exact ⟨⟨zL false j, ⟨(H.left j).le, le_rfl⟩, ((hc.second j false).1).symm⟩,
      ⟨uR true (a j), ⟨le_rfl, (H.left j).le⟩, ((hc.first (a j) true).2).symm⟩⟩
  | lower i =>
    have hend : g 1 ((stackingCyclicGapRight (uL true) (cyclePrev i) : ℝ) : Real.Angle) =
        cut (physicalSideLabels (.lower i : SameGapBandDart (N + 1) (K + 1))) true := by
      rw [gapRight_coe, cycleNext_cyclePrev (Nat.succ_pos N)]
      exact ((hc.first i false).2).symm
    by_cases hi : cyclePrev i ∈ range a
    · obtain ⟨j, hj⟩ := hi
      have hface : face a e (.lower i) = .secondUpper j := by
        rw [face, ← hj, occupied]
      rw [hface, dartArc, lowerStart_occupied hj]
      refine ⟨⟨_, ⟨(H.right j).le, le_rfl⟩, ?_⟩,
        ⟨zR false j, ⟨le_rfl, (H.right j).le⟩, ((hc.second j true).1).symm⟩⟩
      rw [hj]; exact hend
    · have hface : face a e (.lower i) = .firstUpper (cyclePrev i) := by
        rw [face, gapExit, dite_eq_right hi]
      rw [hface, dartArc, lowerStart_free hi]
      exact ⟨⟨_, ⟨(H.first.gap _).le, le_rfl⟩, hend⟩,
        ⟨uR true (cyclePrev i), ⟨le_rfl, (H.first.gap _).le⟩,
          ((hc.first (cyclePrev i) true).2).symm⟩⟩

omit [TopologicalSpace X] in
/-- The two prescribed edge ends of a dart are the two ends of its interval. -/
theorem StackingWindows.interval_ends (H : StackingWindows a e uL uR zL zR)
    (hc : EdgeEnds g uL uR zL zR cut) (d : SameGapBandDart (N + 1) (K + 1)) :
    ∃ lo hi : ℝ, dartInterval a e uL uR zL zR d = Icc lo hi ∧ lo < hi ∧
      hi - lo < 2 * Real.pi ∧
      ((cut (physicalSideLabels d) (!dartRev d) = g (dartSheet d) (lo : Real.Angle) ∧
        cut (physicalSideLabels (face a e d)) (dartRev (face a e d)) =
          g (dartSheet d) (hi : Real.Angle)) ∨
      (cut (physicalSideLabels d) (!dartRev d) = g (dartSheet d) (hi : Real.Angle) ∧
        cut (physicalSideLabels (face a e d)) (dartRev (face a e d)) =
          g (dartSheet d) (lo : Real.Angle))) := by
  have per {c lo hi : ℝ} (hl : lo < hi) (hs : Icc lo hi ⊆ Ico c (c + 2 * Real.pi)) :
      hi - lo < 2 * Real.pi := by
    have h1 := hs ⟨le_rfl, hl.le⟩
    have h2 := hs ⟨hl.le, le_rfl⟩
    linarith [h1.1, h2.2]
  cases d with
  | firstUpper i =>
    refine ⟨_, _, rfl, H.bottom.gap i, per (H.bottom.gap i) (H.bottom.gap_subset_period i),
      Or.inl ⟨(hc.first i true).1, ?_⟩⟩
    simp only [gapRight_coe]
    exact (hc.first (cycleNext i) false).1
  | secondUpper j =>
    have hgap := H.second.gap (e.symm j)
    have hsub := H.second.gap_subset_period (e.symm j)
    simp only [Function.comp_apply, Equiv.apply_symm_apply] at hgap hsub
    refine ⟨_, _, rfl, hgap, per hgap hsub, Or.inl ⟨(hc.second j true).2, ?_⟩⟩
    simp only [gapRight_coe]
    exact (hc.second (topNext e j) false).2
  | upper j =>
    exact ⟨_, _, rfl, H.left j,
      per (H.left j) ((H.upper_subset_gap j).trans (H.first.gap_subset_period _)),
      Or.inr ⟨(hc.second j false).1, (hc.first (a j) true).2⟩⟩
  | lower i =>
    have hend : cut (physicalSideLabels (.lower i : SameGapBandDart (N + 1) (K + 1))) true =
        g 1 ((stackingCyclicGapRight (uL true) (cyclePrev i) : ℝ) : Real.Angle) := by
      rw [gapRight_coe, cycleNext_cyclePrev (Nat.succ_pos N)]
      exact (hc.first i false).2
    have hsub := (H.lower_subset_gap i).trans (H.first.gap_subset_period _)
    by_cases hi : cyclePrev i ∈ range a
    · obtain ⟨j, hj⟩ := hi
      have hface : face a e (.lower i) = .secondUpper j := by
        rw [face, ← hj, occupied]
      have hr := H.right j
      rw [hj] at hr
      rw [lowerStart_occupied hj, hj] at hsub ⊢
      rw [hface]
      exact ⟨_, _, rfl, hr, per hr hsub, Or.inr ⟨hend, (hc.second j true).1⟩⟩
    · have hface : face a e (.lower i) = .firstUpper (cyclePrev i) := by
        rw [face, gapExit, dite_eq_right hi]
      rw [lowerStart_free hi] at hsub ⊢
      rw [hface]
      exact ⟨_, _, rfl, H.first.gap _, per (H.first.gap _) hsub,
        Or.inr ⟨hend, (hc.first (cyclePrev i) true).2⟩⟩

omit [TopologicalSpace X] in
/-- A disjoint family of sets `C`, one for each dart, which contain the two
prescribed edge ends and meet each edge only in its ends, has the incidence of
the darts. -/
theorem incidence_of_ends {C : SameGapBandDart (N + 1) (K + 1) → Set X}
    (hdisj : Pairwise fun d f => Disjoint (C d) (C f))
    (hmem : ∀ d, cut (physicalSideLabels d) (!dartRev d) ∈ C d ∧
      cut (physicalSideLabels (face a e d)) (dartRev (face a e d)) ∈ C d)
    (B : Fin (N + 1 + (K + 1)) × Bool → Set X)
    (hends : ∀ i t, cut i t ∈ B i)
    (honly : ∀ d i, C d ∩ B i ⊆ {cut i false, cut i true})
    (d : SameGapBandDart (N + 1) (K + 1)) :
    C d ∩ ⋃ i, B i =
      {cut (physicalSideLabels d) (!dartRev d),
        cut (physicalSideLabels (face a e d)) (dartRev (face a e d))} := by
  have huniq : ∀ {f x}, x ∈ C d → x ∈ C f → f = d := fun hx hy =>
    Classical.byContradiction fun h => disjoint_left.mp (hdisj h) hy hx
  ext x
  constructor
  · rintro ⟨hx, hB⟩
    obtain ⟨i, hi⟩ := mem_iUnion.mp hB
    have hcut : ∃ t, x = cut i t := by
      rcases honly d i ⟨hx, hi⟩ with h | h
      · exact ⟨false, h⟩
      · exact ⟨true, h⟩
    obtain ⟨t, rfl⟩ := hcut
    obtain ⟨f, rfl⟩ := physicalSideLabels.surjective i
    by_cases ht : t = !dartRev f
    · subst ht
      obtain rfl := huniq hx (hmem f).1
      exact Or.inl rfl
    · have ht' : t = dartRev f := by
        revert ht; cases t <;> cases dartRev f <;> simp
      subst ht'
      obtain ⟨f', rfl⟩ :=
        (face_bijective a e (Nat.succ_pos N) (Nat.succ_pos K)).surjective f
      obtain rfl := huniq hx (hmem f').2
      exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact ⟨(hmem d).1, mem_iUnion.mpr ⟨_, hends _ _⟩⟩
    · exact ⟨(hmem d).2, mem_iUnion.mpr ⟨_, hends _ _⟩⟩


end Incidence


end DistinctRibbon

end SteklovLean.Realization.Finite
