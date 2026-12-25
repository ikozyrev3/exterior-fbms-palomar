module

public import SteklovLean.Realization.Finite.StackingPhaseNondegenerate
public import SteklovLean.Realization.Finite.StackingPhaseSeparation
public import SteklovLean.Realization.Finite.StackingPrescribedPhase
public import SteklovLean.Realization.Finite.StackingZeroRatioConfiguration

@[expose] public section

noncomputable section
open Set
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite
set_option backward.isDefEq.respectTransparency false

/-- Intrinsic distinct cyclic gaps expressed in ANY single-period real
lifts of the ORIGINAL native centres. Includes explicit native label
identification, increasing cyclic order, span less than one period and
strict interior placement in different gaps. Contains no force datum. -/
def stackingLiftedDistinctGapPlacement {N M : ℕ}
    (v : Fin (N+1) → Real.Angle) (w : Fin M → Real.Angle) : Prop :=
  ∃ (e : Fin (N+1) ≃ Fin (N+1)) (g : Fin M ↪ Fin (N+1))
      (u : Fin (N+1) → ℝ) (z : Fin M → ℝ),
    StrictMono u ∧ (∀ k, u k < u 0+2*Real.pi) ∧
    (∀ k, (u k : Real.Angle)=v (e k)) ∧
    ∀ j, (z j : Real.Angle)=w j ∧ z j ∈ Ioo (u (g j)) (stackingCyclicGapRight u (g j))

/-- Every cyclic gap of the ordered lifts is empty of ALL original lifted
centres, including the last wrap gap and the single-centre case. -/
theorem stackingCyclicGap_no_centres {N : ℕ} (u : Fin (N+1) → ℝ)
    (hu : StrictMono u) (k r : Fin (N+1)) :
    u r ∉ Ioo (u k) (stackingCyclicGapRight u k) := by
  intro hr
  by_cases hk : k.val+1<N+1
  · have hh := stackingPhase_consecutive_gap u hu k.val hk r
    rcases hh with hlo | hhi
    · have hlo' : u r ≤ u k := hlo
      exact not_lt_of_ge hlo' hr.1
    · have hz : u r < u ⟨k.val+1,hk⟩ := by
        simpa only [stackingCyclicGapRight,dite_eq_left hk] using hr.2
      exact not_lt_of_ge hhi hz
  · have hrk : r ≤ k := by
      change r.val ≤ k.val
      have hh := r.isLt
      have hh' := k.isLt
      omega
    exact not_lt_of_ge (hu.monotone hrk) hr.1


/-- The original canonical-gap construction gives literal native cyclic
gaps in the cut-independent single-period formulation. -/
theorem stackingDistinctGapPlacement_lifted {N M : ℕ}
    (v : Fin (N+1) → Real.Angle) (w : Fin M → Real.Angle)
    (h : stackingDistinctGapPlacement v w) : stackingLiftedDistinctGapPlacement v w := by
  obtain ⟨e,g,z,he,hz⟩ := h
  refine ⟨e,g,(fun k => stackingCircleRepresentative (v (e k))),z,he,?_,?_,hz⟩
  · intro k
    have hk := stackingCircleRepresentative_mem (v (e k))
    have h0 := stackingCircleRepresentative_mem (v (e 0))
    linarith [hk.2,h0.1]
  · intro k
    exact stackingCircleRepresentative_coe _

/-- All strict cyclic order, period-span and selected gap inequalities
persist simultaneously under continuous finite real lift perturbations. -/
theorem stackingLiftedGaps_eventually {P : Type*} [TopologicalSpace P] (p0 : P)
    {N M : ℕ} (g : Fin M ↪ Fin (N+1))
    (u : P → Fin (N+1) → ℝ) (z : P → Fin M → ℝ)
    (hu : ∀ k, ContinuousAt (fun p => u p k) p0)
    (hz : ∀ j, ContinuousAt (fun p => z p j) p0)
    (hmono : StrictMono (u p0)) (hspan : ∀ k, u p0 k < u p0 0+2*Real.pi)
    (hgap : ∀ j, z p0 j ∈ Ioo (u p0 (g j)) (stackingCyclicGapRight (u p0) (g j))) :
    ∀ᶠ p in 𝓝 p0, StrictMono (u p) ∧ (∀ k, u p k < u p 0+2*Real.pi) ∧
      ∀ j, z p j ∈ Ioo (u p (g j)) (stackingCyclicGapRight (u p) (g j)) := by
  have hm : ∀ᶠ p in 𝓝 p0, ∀ k l : Fin (N+1), k<l → u p k < u p l := by
    apply Filter.eventually_all.mpr
    intro k
    apply Filter.eventually_all.mpr
    intro l
    by_cases hkl : k<l
    · exact ((hu k).eventually_lt (hu l) (hmono hkl)).mono (fun p hp _ => hp)
    · exact Filter.Eventually.of_forall (fun p hp => (hkl hp).elim)
  have hs : ∀ᶠ p in 𝓝 p0, ∀ k, u p k < u p 0+2*Real.pi :=
    Filter.eventually_all.mpr (fun k => (hu k).eventually_lt ((hu 0).add_const _) (hspan k))
  have hl : ∀ᶠ p in 𝓝 p0, ∀ j, u p (g j) < z p j :=
    Filter.eventually_all.mpr (fun j => (hu (g j)).eventually_lt (hz j) (hgap j).1)
  have hr : ∀ᶠ p in 𝓝 p0, ∀ j, z p j < stackingCyclicGapRight (u p) (g j) := by
    apply Filter.eventually_all.mpr
    intro j
    have hc : ContinuousAt (fun p => stackingCyclicGapRight (u p) (g j)) p0 := by
      unfold stackingCyclicGapRight
      split_ifs
      · exact hu _
      · exact (hu 0).add_const _
    exact (hz j).eventually_lt hc (hgap j).2
  filter_upwards [hm,hs,hl,hr] with p hp hs hl hr
  exact ⟨hp,hs,fun j => ⟨hl j,hr j⟩⟩

/-- The SAME original label permutation and gap embedding survive small
real phase shifts of BOTH adjacent native interfaces. No continuity of a
canonical representative across its cut is assumed. -/
theorem stackingLiftedDistinctGapPlacement_eventually {N M : ℕ}
    (v : Fin (N+1) → Real.Angle) (w : Fin M → Real.Angle)
    (h : stackingLiftedDistinctGapPlacement v w) :
    ∀ᶠ p in 𝓝 (0 : (Fin (N+1) → ℝ) × (Fin M → ℝ)),
      stackingLiftedDistinctGapPlacement
        (fun k => v k+(p.1 k : Real.Angle)) (fun j => w j+(p.2 j : Real.Angle)) := by
  obtain ⟨e,g,u,z,hmono,hspan,hcoe,hgap⟩ := h
  let U (p : (Fin (N+1) → ℝ) × (Fin M → ℝ)) (k : Fin (N+1)) := u k+p.1 (e k)
  let Z (p : (Fin (N+1) → ℝ) × (Fin M → ℝ)) (j : Fin M) := z j+p.2 j
  have hU : ∀ k, ContinuousAt (fun p => U p k) 0 := fun k =>
    (continuous_const.add ((continuous_apply (e k)).comp continuous_fst)).continuousAt
  have hZ : ∀ j, ContinuousAt (fun p => Z p j) 0 := fun j =>
    (continuous_const.add ((continuous_apply j).comp continuous_snd)).continuousAt
  have hU0 : U 0=u := by funext k; simp [U]
  have hZ0 : Z 0=z := by funext j; simp [Z]
  have hbase : ∀ j, Z 0 j ∈ Ioo (U 0 (g j)) (stackingCyclicGapRight (U 0) (g j)) := by
    rw [hU0,hZ0]
    exact fun j => (hgap j).2
  have hh := stackingLiftedGaps_eventually 0 g U Z hU hZ
    (by rw [hU0]; exact hmono) (by rw [hU0]; exact hspan) hbase
  filter_upwards [hh] with p hp
  refine ⟨e,g,U p,Z p,hp.1,hp.2.1,?_,?_⟩
  · intro k
    simp only [U,Real.Angle.coe_add,hcoe k]
  · intro j
    refine ⟨?_,hp.2.2 j⟩
    simp only [Z,Real.Angle.coe_add,(hgap j).1]

/-- All original adjacent-interface distinct gap placements survive ONE
sufficiently small finite gauge-fixed phase perturbation simultaneously. -/
theorem stackingShiftedPhase_eventually_gapPlacement (n : ℕ → ℕ) (m : ℕ)
    (v : (i : ℕ) → Fin (n i+1) → Real.Angle)
    (hgap : ∀ i, stackingDistinctGapPlacement (v i) (v (i+1))) :
    ∀ᶠ x in 𝓝 (0 : StackingFinitePhases n m), ∀ i : Fin m,
      stackingLiftedDistinctGapPlacement
        (fun k => stackingShiftedPhase n m v x ⟨i.val,by omega⟩ k)
        (fun j => stackingShiftedPhase n m v x ⟨i.val+1,by omega⟩ j) := by
  apply Filter.eventually_all.mpr
  intro i
  let P (r : Fin (m+1)) : StackingFinitePhases n m →L[ℝ] (Fin (n r.val+1) → ℝ) :=
    (ContinuousLinearMap.proj r).comp (StackingFinitePhases n m).subtypeL
  let T := (P ⟨i.val,by omega⟩).prod (P ⟨i.val+1,by omega⟩)
  have hh := stackingLiftedDistinctGapPlacement_eventually (v i.val) (v (i.val+1))
    (stackingDistinctGapPlacement_lifted _ _ (hgap i.val))
  have hn : ∀ᶠ p in 𝓝 (T 0), stackingLiftedDistinctGapPlacement
      (fun k => v i.val k+(p.1 k : Real.Angle))
      (fun j => v (i.val+1) j+(p.2 j : Real.Angle)) := by
    simpa only [map_zero] using hh
  exact T.continuous.continuousAt.eventually hn

/-- Actual original-force phase family retains distinct cyclic gaps,
uniform native separation, C1 regularity and genuine derivative inverses
at EVERY sufficiently small joint parameter. All source data are constructed. -/
theorem stacking_exists_source_gap_preserving_implicit_phases (gamma B m : ℕ) :
    let n := stackingPhaseCountExcess gamma B
    ∃ v : (i : ℕ) → Fin (n i+1) → Real.Angle,
      v 0 = stackingFirstPolygon (n 0+1) ∧
      ∃ psi : (ℝ × StackingFinitePhases n m) → StackingFinitePhases n m,
        psi 0 = 0 ∧ ContDiffAt ℝ ∞ psi 0 ∧
        ∃ delta : ℝ, 0 < delta ∧
          ∀ᶠ p in 𝓝 (0 : ℝ × StackingFinitePhases n m),
            stackingFiniteRatioForce n m v (p.1,psi p) = stackingFiniteScaledForcing n m p ∧
            stackingPhaseMetricSeparated n m v (psi p) delta ∧
            (∀ i : Fin m, stackingLiftedDistinctGapPlacement
              (fun k => stackingShiftedPhase n m v (psi p) ⟨i.val,by omega⟩ k)
              (fun j => stackingShiftedPhase n m v (psi p) ⟨i.val+1,by omega⟩ j)) ∧
            ContDiffAt ℝ 1 psi p ∧
            ∃ e : StackingFinitePhases n m ≃L[ℝ] StackingFinitePhases n m,
              HasFDerivAt (fun x => stackingFiniteRatioForce n m v (p.1,x))
                e.toContinuousLinearMap (psi p) := by
  dsimp only
  obtain ⟨v,hfirst,hgauge,hforce,hinj,hstep⟩ :=
    stacking_exists_source_zero_ratio_configuration gamma B
  have hsep : ∀ i j k, v (i+1) j ≠ v i k := fun i => (hstep i).1
  obtain ⟨psi,hpsi,hsmooth,heq⟩ := stackingFiniteRatioForce_exists_original_prescribed_phases
    _ m v hinj hsep (fun i => (hstep i).2.1)
  obtain ⟨delta,hdelta,hgeom⟩ := stackingShiftedPhase_eventually_separated 0 _ m v hinj hsep
    psi hsmooth.continuousAt hpsi
  have hnd := stackingFiniteRatioForce_family_nondegenerate 0 _ m v hinj hsep
    Prod.fst psi continuousAt_fst hsmooth.continuousAt rfl hpsi
  have hc1 : ContDiffAt ℝ 1 psi 0 := hsmooth.of_le (by simp)
  have hbase := stackingShiftedPhase_eventually_gapPlacement _ m v (fun i => (hstep i).2.2)
  have hnear : ∀ᶠ x in 𝓝 (psi 0), ∀ i : Fin m, stackingLiftedDistinctGapPlacement
      (fun k => stackingShiftedPhase _ m v x ⟨i.val,by omega⟩ k)
      (fun j => stackingShiftedPhase _ m v x ⟨i.val+1,by omega⟩ j) := by
    rw [hpsi]
    exact hbase
  have hgap := hsmooth.continuousAt.eventually hnear
  exact ⟨v,hfirst,psi,hpsi,hsmooth,delta,hdelta,
    heq.and (hgeom.and (hgap.and ((hc1.eventually (by simp)).and hnd)))⟩


end SteklovLean.Realization.Finite


