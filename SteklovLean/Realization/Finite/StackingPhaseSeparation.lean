module

public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import SteklovLean.Realization.Finite.StackingFiniteJacobian

@[expose] public section

noncomputable section
open scoped BigOperators Topology ContDiff
namespace SteklovLean.Realization.Finite
set_option backward.isDefEq.respectTransparency false

/-- A finite family of genuinely positive continuous quantities has a
common positive lower bound throughout one neighbourhood. Includes empty
index families by inserting the harmless bound one before taking minimum. -/
theorem finite_positive_continuous_uniform_lower {I E : Type*} [Fintype I]
    [TopologicalSpace E] (z : E) (f : I → E → ℝ)
    (hc : ∀ i, ContinuousAt (f i) z) (hp : ∀ i, 0 < f i z) :
    ∃ delta : ℝ, 0 < delta ∧ ∀ᶠ x in 𝓝 z, ∀ i, delta < f i x := by
  classical
  let s := insert (1:ℝ) (Finset.univ.image (fun i => f i z))
  have hs : s.Nonempty := ⟨1,Finset.mem_insert_self _ _⟩
  have hpos : 0 < s.min' hs := by
    have hm := s.min'_mem hs
    rcases Finset.mem_insert.mp hm with he | he
    · rw [he]
      exact zero_lt_one
    · obtain ⟨i,hi,he⟩ := Finset.mem_image.mp he
      rw [← he]
      exact hp i
  let delta := s.min' hs/2
  have hd : 0 < delta := half_pos hpos
  refine ⟨delta,hd,Filter.eventually_all.mpr ?_⟩
  intro i
  have hle : s.min' hs ≤ f i z := s.min'_le _
    (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i,Finset.mem_univ i,rfl⟩))
  have hlt : delta < f i z := lt_of_lt_of_le (half_lt_self hpos) hle
  exact (hc i).eventually (lt_mem_nhds hlt)

/-- Actual perturbed native circle centre, with source gauge-fixed real
phase displacements, never a chosen representative in place of the point. -/
def stackingShiftedPhase (n : ℕ → ℕ) (m : ℕ)
    (v : (i : ℕ) → Fin (n i+1) → Real.Angle)
    (x : StackingFinitePhases n m) (i : Fin (m+1)) (j : Fin (n i.val+1)) : Real.Angle :=
  v i.val j + (x.val i j : Real.Angle)

theorem stackingShiftedPhase_zero (n : ℕ → ℕ) (m : ℕ)
    (v : (i : ℕ) → Fin (n i+1) → Real.Angle)
    (i : Fin (m+1)) (j : Fin (n i.val+1)) :
    stackingShiftedPhase n m v 0 i j = v i.val j := by
  simp [stackingShiftedPhase]

theorem stackingShiftedPhase_continuous (n : ℕ → ℕ) (m : ℕ)
    (v : (i : ℕ) → Fin (n i+1) → Real.Angle)
    (i : Fin (m+1)) (j : Fin (n i.val+1)) :
    Continuous (fun x => stackingShiftedPhase n m v x i j) := by
  let L : StackingFinitePhases n m →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj j).comp
      ((ContinuousLinearMap.proj i).comp (StackingFinitePhases n m).subtypeL)
  exact continuous_const.add (Real.Angle.continuous_coe.comp L.continuous)

/-- A uniform native metric separation survives every sufficiently small
source phase displacement. Only same-interface and ADJACENT-interface
pairs occur. No nonadjacent separation hypothesis or conclusion is used. -/
theorem stackingShiftedPhase_uniform_separation (n : ℕ → ℕ) (m : ℕ)
    (v : (i : ℕ) → Fin (n i+1) → Real.Angle) (hinj : ∀ i, Function.Injective (v i))
    (hsep : ∀ i j k, v (i+1) j ≠ v i k) :
    ∃ delta eps : ℝ, 0 < delta ∧ 0 < eps ∧
      ∀ x : StackingFinitePhases n m, ‖x‖ < eps →
        (∀ (i : Fin (m+1)) (j k : Fin (n i.val+1)), j ≠ k →
          delta < dist (stackingShiftedPhase n m v x i j) (stackingShiftedPhase n m v x i k)) ∧
        (∀ (i : Fin m) (j : Fin (n (i.val+1)+1)) (k : Fin (n i.val+1)),
          delta < dist (stackingShiftedPhase n m v x ⟨i.val+1,by omega⟩ j)
            (stackingShiftedPhase n m v x ⟨i.val,by omega⟩ k)) := by
  classical
  let A := (i : Fin (m+1)) × (Fin (n i.val+1) × Fin (n i.val+1))
  let f (a : A) (x : StackingFinitePhases n m) : ℝ :=
    if a.2.1=a.2.2 then 1 else
      dist (stackingShiftedPhase n m v x a.1 a.2.1) (stackingShiftedPhase n m v x a.1 a.2.2)
  have hfc (a : A) : ContinuousAt (f a) 0 := by
    dsimp [f]
    split_ifs
    · exact continuousAt_const
    · exact ((stackingShiftedPhase_continuous n m v a.1 a.2.1).dist
        (stackingShiftedPhase_continuous n m v a.1 a.2.2)).continuousAt
  have hfp (a : A) : 0 < f a 0 := by
    dsimp [f]
    split_ifs with h
    · exact zero_lt_one
    · rw [stackingShiftedPhase_zero,stackingShiftedPhase_zero]
      exact dist_pos.mpr (fun he => h (hinj a.1.val he))
  obtain ⟨ds,hds,hs⟩ := finite_positive_continuous_uniform_lower 0 f hfc hfp
  let B := (i : Fin m) × (Fin (n (i.val+1)+1) × Fin (n i.val+1))
  let g (a : B) (x : StackingFinitePhases n m) : ℝ :=
    dist (stackingShiftedPhase n m v x ⟨a.1.val+1,by omega⟩ a.2.1)
      (stackingShiftedPhase n m v x ⟨a.1.val,by omega⟩ a.2.2)
  have hgc (a : B) : ContinuousAt (g a) 0 :=
    ((stackingShiftedPhase_continuous n m v ⟨a.1.val+1,by omega⟩ a.2.1).dist
      (stackingShiftedPhase_continuous n m v ⟨a.1.val,by omega⟩ a.2.2)).continuousAt
  have hgp (a : B) : 0 < g a 0 := by
    dsimp [g]
    rw [stackingShiftedPhase_zero,stackingShiftedPhase_zero]
    exact dist_pos.mpr (hsep a.1.val a.2.1 a.2.2)
  obtain ⟨da,hda,ha⟩ := finite_positive_continuous_uniform_lower 0 g hgc hgp
  obtain ⟨eps,heps,hball⟩ := Metric.mem_nhds_iff.mp (hs.and ha)
  refine ⟨min ds da,eps,lt_min hds hda,heps,?_⟩
  intro x hx
  have hh := hball (show x ∈ Metric.ball 0 eps by simpa only [Metric.mem_ball,dist_zero_right] using hx)
  constructor
  · intro i j k hjk
    have h := hh.1 (⟨i,(j,k)⟩ : A)
    change ds < (if j=k then 1 else _) at h
    rw [if_neg hjk] at h
    exact lt_of_le_of_lt (min_le_left _ _) h
  · intro i j k
    exact lt_of_le_of_lt (min_le_right _ _) (hh.2 (⟨i,(j,k)⟩ : B))

/-- Pure metric geometry of the original finite native centres. This
predicate contains only distances, no force or solvability conclusion. -/
def stackingPhaseMetricSeparated (n : ℕ → ℕ) (m : ℕ)
    (v : (i : ℕ) → Fin (n i+1) → Real.Angle)
    (x : StackingFinitePhases n m) (delta : ℝ) : Prop :=
  (∀ (i : Fin (m+1)) (j k : Fin (n i.val+1)), j ≠ k →
    delta < dist (stackingShiftedPhase n m v x i j) (stackingShiftedPhase n m v x i k)) ∧
  (∀ (i : Fin m) (j : Fin (n (i.val+1)+1)) (k : Fin (n i.val+1)),
    delta < dist (stackingShiftedPhase n m v x ⟨i.val+1,by omega⟩ j)
      (stackingShiftedPhase n m v x ⟨i.val,by omega⟩ k))

/-- Uniform native separation along any genuinely continuous perturbation
through zero. Only the perturbation continuity and original geometry enter. -/
theorem stackingShiftedPhase_eventually_separated {P : Type*} [TopologicalSpace P]
    (z : P) (n : ℕ → ℕ) (m : ℕ)
    (v : (i : ℕ) → Fin (n i+1) → Real.Angle) (hinj : ∀ i, Function.Injective (v i))
    (hsep : ∀ i j k, v (i+1) j ≠ v i k)
    (psi : P → StackingFinitePhases n m) (hc : ContinuousAt psi z) (hz : psi z = 0) :
    ∃ delta : ℝ, 0 < delta ∧ ∀ᶠ p in 𝓝 z, stackingPhaseMetricSeparated n m v (psi p) delta := by
  obtain ⟨delta,eps,hdelta,heps,huniform⟩ := stackingShiftedPhase_uniform_separation n m v hinj hsep
  have hnbase : ‖psi z‖ < eps := by simpa only [hz,norm_zero] using heps
  have hnear : ∀ᶠ p in 𝓝 z, ‖psi p‖ < eps :=
    (continuous_norm.continuousAt.comp hc).eventually (gt_mem_nhds hnbase)
  exact ⟨delta,hdelta,hnear.mono (fun p hp => huniform (psi p) hp)⟩


end SteklovLean.Realization.Finite


