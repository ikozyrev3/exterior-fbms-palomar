module

public import SteklovLean.Realization.Finite.StackingPhysicalHeight

@[expose] public section

noncomputable section
namespace SteklovLean.Realization.Finite
set_option backward.isDefEq.respectTransparency false

/-- The native metric condition discharges every source-index geometric
hypothesis of the exact force adapter, including both finite endpoints. -/
theorem stackingWeightedForceRows_eq_iff_native_of_metricSeparated (n : ℕ → ℕ) (m : ℕ)
    (v : (i : ℕ) → Fin (n i+1) → Real.Angle) (q tau : ℝ) (hq : q ≠ 0) (ht : tau ≠ 0)
    (p : StackingNormalizedHeightInput n m) (alpha : ℕ → ℝ) (f : StackingFinitePhases n m)
    (delta : ℝ) (hdelta : 0 < delta) (hsep : stackingPhaseMetricSeparated n m v p.2.1 delta) :
    stackingWeightedForceRows n m v q p = stackingWeightedPrescribedForcing n m q f p ↔
      ∀ (i : Fin (m+1)) (j : Fin (n i.val+1)), ¬(i=0 ∧ j=0) →
        stackingForce (m+2) (stackingHeightSourceCount n) (stackingPhysicalAngle n m v p)
          (stackingPhysicalWaist n m v q tau p) alpha (i.val+1) j = f.val i j := by
  have hself : ∀ (i : Fin (m+1)) (j k : Fin (n i.val+1)), k ≠ j →
      stackingPhysicalAngle n m v p (i.val+1) j ≠ stackingPhysicalAngle n m v p (i.val+1) k := by
    intro i j k hkj
    rw [stackingPhysicalAngle_active,stackingPhysicalAngle_active]
    intro he
    have hh := hsep.1 i j k (Ne.symm hkj)
    rw [he,dist_self] at hh
    exact (not_lt_of_ge hdelta.le) hh
  have hadj : ∀ (r : Fin m) (j : Fin (n (r.val+1)+1)) (k : Fin (n r.val+1)),
      stackingShiftedPhase n m v p.2.1 ⟨r.val+1,by omega⟩ j ≠
        stackingShiftedPhase n m v p.2.1 ⟨r.val,by omega⟩ k := by
    intro r j k he
    have hh := hsep.2 r j k
    rw [he,dist_self] at hh
    exact (not_lt_of_ge hdelta.le) hh
  apply stackingWeightedForceRows_eq_iff_native n m v q tau hq ht p alpha f hself
  · intro i h j k
    have hi0 : 0 < i.val := by omega
    have hne : i ≠ 0 := by intro h0; simp [h0] at hi0
    obtain ⟨r,rfl⟩ := Fin.eq_succ_of_ne_zero hne
    rw [stackingPhysicalAngle_active n m v p r.succ j]
    change stackingShiftedPhase n m v p.2.1 r.succ j ≠
      stackingPhysicalAngle n m v p (r.val+1) k
    have he := stackingPhysicalAngle_active n m v p r.castSucc k
    change stackingPhysicalAngle n m v p (r.val+1) k =
      stackingShiftedPhase n m v p.2.1 r.castSucc k at he
    rw [he]
    exact hadj r j k
  · intro i h j k
    let r : Fin m := ⟨i.val,by omega⟩
    let ip : Fin (m+1) := ⟨i.val+1,by omega⟩
    have he := stackingPhysicalAngle_active n m v p ip k
    rw [stackingPhysicalAngle_active,he]
    have hh := hadj r k j
    convert! Ne.symm hh using 1

/-- A zero of the actual full coordinate map gives ORIGINAL geometric
height and prescribed-force equations on the same physical configuration. -/
theorem stackingFullMatchingMap_zero_native (n : ℕ → ℕ) (m : ℕ)
    (v : (i : ℕ) → Fin (n i+1) → Real.Angle) (q s : ℝ)
    (p : StackingNormalizedHeightInput n m) (f : StackingFinitePhases n m)
    (hq : q ≠ 0) (hs : s ≠ 0) (hd : p.1 = 1/s)
    (delta : ℝ) (hdelta : 0 < delta) (hsep : stackingPhaseMetricSeparated n m v p.2.1 delta)
    (hzero : stackingFullMatchingMap n m v q f p = 0) :
    let alpha := stackingPhysicalRadialGrowth (m+2) (fun r => q^(r-1))
      (stackingPhysicalHeightOffset n m v p) s
    (∀ (i : Fin (m+1)) (j : Fin (n i.val+1)),
      stackingHeightResidual (m+2) (stackingHeightSourceCount n) (stackingPhysicalAngle n m v p)
        (stackingPhysicalWaist n m v q (Real.exp (-s)) p) alpha (i.val+1) j = 0) ∧
    (∀ (i : Fin (m+1)) (j : Fin (n i.val+1)), ¬(i=0 ∧ j=0) →
      stackingForce (m+2) (stackingHeightSourceCount n) (stackingPhysicalAngle n m v p)
        (stackingPhysicalWaist n m v q (Real.exp (-s)) p) alpha (i.val+1) j = f.val i j) := by
  dsimp only
  have hf := congrArg Prod.fst hzero
  have hh := congrArg Prod.snd hzero
  change stackingWeightedForceRows n m v q p - stackingWeightedPrescribedForcing n m q f p = 0 at hf
  change stackingNormalizedHeightRows n m v (fun r => q^(r-1)) p = 0 at hh
  constructor
  · intro i j
    apply (stackingNormalizedHeightRows_zero_iff_native n m v q s p hs hd hq i j).mp
    exact congrArg (fun z => z i j) hh
  · exact (stackingWeightedForceRows_eq_iff_native_of_metricSeparated n m v q (Real.exp (-s))
      hq (Real.exp_ne_zero _) p _ f delta hdelta hsep).mp (sub_eq_zero.mp hf)


end SteklovLean.Realization.Finite
