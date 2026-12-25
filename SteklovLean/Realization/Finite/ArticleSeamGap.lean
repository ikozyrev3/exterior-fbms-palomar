module

public import SteklovLean.Realization.Finite.ArticleConnectedRims
public import SteklovLean.Realization.Finite.ArticleWindowHeight
public import SteklovLean.Realization.Finite.BridgeForceBallSeparation
public import SteklovLean.Realization.Finite.BridgeMovingDisk

@[expose] public section

/-! Separation of nonselected poles on the same matched branch. -/
noncomputable section
open Set Filter Topology
set_option autoImplicit false
namespace SteklovLean.Realization.Finite.BridgeScale
open FraserSargentProperEmbedding (HalfCylinder)
open ForceBallField

theorem chord_difference_bound (x y : Real.Angle) :
    angleChord (x-y) ≤ 3 * (angleChord x + angleChord y) := by
  have h := angleChord_coe_le_abs (x.toReal - y.toReal)
  rw [Real.Angle.coe_sub,Real.Angle.coe_toReal,Real.Angle.coe_toReal] at h
  linarith [abs_sub x.toReal y.toReal,angleChord_lower_bound_toReal x,
    angleChord_lower_bound_toReal y]

theorem cylinder_chord_triangle {T : ℝ} (p q x : HalfCylinder T) :
    cylinderPoleChordSeparation p q ≤ 3 * (cylinderPoleChordSeparation p x +
      cylinderPoleChordSeparation q x) := by
  have htri (a b z : Real.Angle) : angleChord (b-a) ≤ 3*(angleChord (z-a)+angleChord (z-b)) := by
    have h := chord_difference_bound (z-a) (z-b)
    rwa [show (z-a)-(z-b) = b-a by abel] at h
  have h := htri p.2 q.2 x.2
  have ht := abs_sub ((x.1 : ℝ)-p.1) ((x.1 : ℝ)-q.1)
  rw [show ((x.1 : ℝ)-p.1)-((x.1 : ℝ)-q.1) = (q.1 : ℝ)-p.1 by ring] at ht
  unfold cylinderPoleChordSeparation
  linarith! [abs_nonneg ((x.1 : ℝ)-p.1),abs_nonneg ((x.1 : ℝ)-q.1)]

theorem polygon_chord_stability (n : ℕ) [NeZero n] :
    ∃ ε : ℝ, 0 < ε ∧ ∀ a : ZMod n → ℝ,
      (∀ i, |a i - regularPolygonPhase n i| ≤ ε) →
      ∀ i j, i ≠ j → ε ≤ angleChord ((a j : Real.Angle) - (a i : Real.Angle)) := by
  obtain ⟨δ,hd,H⟩ := regularPolygon_uniform_chord_gap n
  refine ⟨δ/10,by positivity,?_⟩
  intro a ha i j hij
  let u := a j - a i
  let v := regularPolygonPhase n j - regularPolygonPhase n i
  have he : |u-v| ≤ δ/10 + δ/10 := by
    rw [show u-v = (a j - regularPolygonPhase n j) - (a i - regularPolygonPhase n i) by
      unfold u v; ring]
    exact (abs_sub _ _).trans (add_le_add (ha j) (ha i))
  have h := chord_difference_bound (u : Real.Angle) ((u-v : ℝ) : Real.Angle)
  rw [← Real.Angle.coe_sub,sub_sub_cancel] at h
  rw [← Real.Angle.coe_sub]
  change δ/10 ≤ angleChord (u : Real.Angle)
  have hv : 4*δ ≤ angleChord (v : Real.Angle) := H i j hij
  linarith [angleChord_coe_le_abs (u-v)]

variable {U V : Type} {c : ℝ}

def seamGap {d : ℝ} (A : FiniteDoublingData (realizationCriticalParameter d) U V) (ε : ℝ) : Prop :=
  (∀ j, ((seamPole A j).1 : ℝ) ≤ realizationCriticalHeight d + 1) ∧
  ∀ j k, j ≠ k → 6*ε ≤ cylinderPoleChordSeparation (seamPole A j) (seamPole A k)

theorem seamGap_of_angles {d ε : ℝ} (hε : ε ≤ 1)
    (A : FiniteDoublingData (realizationCriticalParameter d) U V)
    (hT : Real.artanh (realizationCriticalParameter d) ≤ realizationCriticalHeight d)
    (hh : ∀ i, Real.artanh (realizationCriticalParameter d)+1 ≤ ((A.fullPole i).val.1 : ℝ) ∧
      ((A.fullPole i).val.1 : ℝ) ≤ realizationCriticalHeight d + 1)
    (hf : ∀ i j, i ≠ j → ε ≤ angleChord ((A.fullPole j).val.2 - (A.fullPole i).val.2))
    (hb : ∀ i j, i ≠ j → ε ≤ angleChord (A.boundaryAngle j - A.boundaryAngle i)) :
    seamGap A (ε/6) := by
  constructor
  · rintro (i|j)
    · exact (hh i).2
    · change Real.artanh (realizationCriticalParameter d) ≤ _
      linarith
  intro j k h
  rw [show 6*(ε/6) = ε by ring]
  have aux (p q : HalfCylinder (Real.artanh (realizationCriticalParameter d)))
      (hp : (p.1 : ℝ) + 1 ≤ q.1 ∨ (q.1 : ℝ) + 1 ≤ p.1) :
      ε ≤ cylinderPoleChordSeparation p q := by
    apply le_add_of_le_of_nonneg _ (show 0 ≤ angleChord (q.2-p.2) from norm_nonneg _)
    rcases hp with h|h
    · exact le_trans (by linarith : ε ≤ (q.1 : ℝ)-p.1) (le_abs_self _)
    · exact le_trans (by linarith : ε ≤ -((q.1 : ℝ)-p.1)) (neg_le_abs _)
  rcases j with i|i <;> rcases k with j|j
  · exact le_add_of_nonneg_of_le (abs_nonneg _) (hf i j (fun e => h (congrArg _ e)))
  · exact aux _ _ (Or.inr (hh i).1)
  · exact aux _ _ (Or.inl (hh j).1)
  · exact le_add_of_nonneg_of_le (abs_nonneg _) (hb i j (fun e => h (congrArg _ e)))

theorem matched_seam_gap (γ b : ℕ) [NeZero γ] [NeZero b] :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ∀ᶠ d : ℝ in 𝓝[>] 0,
    ∀ F : IndependentDoublingForces γ b, ‖F‖ ≤ d^2 →
    ∀ z : AdmissibleCriticalDoublingCoordinates γ b d,
    z.val = input γ b (branchRadius γ b) d F →
    seamGap (ForceBallField.referenceData γ b d z) ε ∧
    ForceBallField.referenceWaist γ b d ≤ ε := by
  obtain ⟨a,ha,H⟩ := polygon_chord_stability γ
  obtain ⟨b',hb,B⟩ := polygon_chord_stability b
  let η := min 1 (min a b')
  have hp : 0 < η := by unfold η; positivity
  have h1 : η ≤ 1 := min_le_left _ _
  have heps : 0 < η/6 := by positivity
  obtain ⟨L,_,_,e,he,hdata⟩ := Classical.choose_spec (estimates γ b)
  obtain ⟨_,_,win⟩ := referenceData_window γ b
  have gp := half_pos (doublingSourceGamma_pos γ b)
  refine ⟨η/6,heps,by linarith,?_⟩
  filter_upwards [hdata,he.eventually_lt_const hp,win,
    high_centres one_pos,waist_eventually_small gp heps,self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0:ℝ) < 1)).filter_mono nhdsWithin_le_nhds]
    with d h hη win hhigh hs hd hd1 F hF z hz
  change 0 < d at hd
  have hdev : ‖z.val - regularPolygonDoublingCoordinates γ b‖ ≤ e d := by
    rw [hz]
    exact (h F hF).2.1
  have A := doublingCoordinateDifference_abs_le z.val (regularPolygonDoublingCoordinates γ b)
  have ht := hs _ win.1
  refine ⟨seamGap_of_angles h1 _ ?_ ?_ ?_ ?_,?_⟩
  · unfold realizationCriticalHeight
    linarith [Real.log_nonneg ((one_le_div hd).mpr hd1.le)]
  · intro i
    have hq := ((A.2.2.2.2.1 i).trans hdev).trans (hη.le.trans h1)
    change |doublingOffset z.val i - 0| ≤ 1 at hq
    refine ⟨(hhigh _ ?_).1.le,?_⟩
    · change |realizationCriticalHeight d + doublingOffset z.val i - realizationCriticalHeight d| ≤ 1
      simpa using hq
    · change realizationCriticalHeight d + doublingOffset z.val i ≤ _
      linarith [(abs_le.mp hq).2]
  · have he' : η ≤ a := (min_le_right _ _).trans (min_le_left _ _)
    exact fun i j hij => he'.trans (H (doublingAngle z.val)
      (fun k => ((A.2.2.2.2.2.1 k).trans hdev).trans (hη.le.trans he')) i j hij)
  · have he' : η ≤ b' := (min_le_right _ _).trans (min_le_right _ _)
    exact fun i j hij => he'.trans (B (doublingBoundaryAngle z.val)
      (fun k => ((A.2.2.2.2.2.2 k).trans hdev).trans (hη.le.trans he')) i j hij)
  · have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) ht 2
    rw [Real.sq_sqrt (finiteDoublingWaistScale_pos _ _).le] at hsq
    exact hsq.trans (pow_le_of_le_one heps.le (by linarith) (by decide))

theorem genusZero_seam_gap (b : ℕ) [NeZero b] :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ∀ᶠ d : ℝ in 𝓝[>] 0,
      seamGap (genusZeroNativeData b d) ε ∧ genusZeroWaist b d ≤ ε := by
  obtain ⟨a,ha,H⟩ := polygon_chord_stability b
  let η := min 1 a
  have hp : 0 < η := by unfold η; positivity
  have h1 : η ≤ 1 := min_le_left _ _
  have heps : 0 < η/6 := by positivity
  refine ⟨η/6,heps,by linarith,?_⟩
  filter_upwards [waist_eventually_small (genusZeroGamma_pos b) heps,self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0:ℝ) < 1)).filter_mono nhdsWithin_le_nhds]
    with d hs hd hd1
  change 0 < d at hd
  refine ⟨seamGap_of_angles h1 _ ?_ (fun i => Fin.elim0 i) (fun i => Fin.elim0 i) ?_,?_⟩
  · unfold realizationCriticalHeight
    linarith [Real.log_nonneg ((one_le_div hd).mpr hd1.le)]
  · exact fun i j hij => (min_le_right 1 a).trans
      (H (regularPolygonPhase b) (fun k => by simpa using ha.le) i j hij)
  · have ht : Real.sqrt (genusZeroWaist b d) ≤ η/6 := hs _ le_rfl
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) ht 2
    rw [Real.sq_sqrt (genusZeroWaist_pos _ _).le] at hsq
    exact hsq.trans (pow_le_of_le_one heps.le (by linarith) (by decide))


open scoped unitInterval
open CompactComplementEnds


end SteklovLean.Realization.Finite.BridgeScale
