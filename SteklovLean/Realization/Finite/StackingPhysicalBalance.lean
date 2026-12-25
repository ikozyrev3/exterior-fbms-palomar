module

public import SteklovLean.Realization.Finite.StackingForceNormalization
public import SteklovLean.Realization.Finite.StackingOmittedForce

@[expose] public section

noncomputable section
open scoped BigOperators
namespace SteklovLean.Realization.Finite
set_option backward.isDefEq.respectTransparency false

/-- Every active source interface has injective native centres. -/
theorem stackingPhysicalAngle_injective (n : ℕ → ℕ) (m : ℕ)
    (v : (i : ℕ) → Fin (n i+1) → Real.Angle) (p : StackingNormalizedHeightInput n m)
    (delta : ℝ) (hd : 0 < delta) (hsep : stackingPhaseMetricSeparated n m v p.2.1 delta)
    (r : ℕ) (hr : 0 < r ∧ r < m+2) :
    Function.Injective (stackingPhysicalAngle n m v p r) := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (ne_of_gt hr.1)
  let i : Fin (m+1) := ⟨r,by omega⟩
  intro j k he
  have hj := stackingPhysicalAngle_active n m v p i j
  have hk := stackingPhysicalAngle_active n m v p i k
  change stackingPhysicalAngle n m v p (r+1) j = _ at hj
  change stackingPhysicalAngle n m v p (r+1) k = _ at hk
  rw [hj,hk] at he
  by_contra hne
  have hh := hsep.1 i j k hne
  rw [he,dist_self] at hh
  exact (not_lt_of_ge hd.le) hh

/-- Previous active source neighbours are genuinely distinct. -/
theorem stackingPhysicalAngle_prev_ne (n : ℕ → ℕ) (m : ℕ)
    (v : (i : ℕ) → Fin (n i+1) → Real.Angle) (p : StackingNormalizedHeightInput n m)
    (delta : ℝ) (hd : 0 < delta) (hsep : stackingPhaseMetricSeparated n m v p.2.1 delta)
    (r : ℕ) (hr : 0 < r ∧ r < m+2) (hp : 0 < r-1 ∧ r-1 < m+2)
    (j : Fin (stackingHeightSourceCount n r)) (k : Fin (stackingHeightSourceCount n (r-1))) :
    stackingPhysicalAngle n m v p r j ≠ stackingPhysicalAngle n m v p (r-1) k := by
  have htwo : 2 ≤ r := by omega
  obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le htwo
  have ha' : r = a+2 := by omega
  clear ha
  subst r
  let i : Fin m := ⟨a,by omega⟩
  have hj := stackingPhysicalAngle_active n m v p i.succ j
  have hk := stackingPhysicalAngle_active n m v p i.castSucc k
  change stackingPhysicalAngle n m v p (a+2) j = _ at hj
  change stackingPhysicalAngle n m v p (a+1) k = _ at hk
  change stackingPhysicalAngle n m v p (a+2) j ≠ stackingPhysicalAngle n m v p (a+1) k
  rw [hj,hk]
  intro he
  have hh := hsep.2 i j k
  change delta < dist (stackingShiftedPhase n m v p.2.1 i.succ j)
    (stackingShiftedPhase n m v p.2.1 i.castSucc k) at hh
  rw [he,dist_self] at hh
  exact (not_lt_of_ge hd.le) hh

/-- Next active source neighbours are genuinely distinct. -/
theorem stackingPhysicalAngle_next_ne (n : ℕ → ℕ) (m : ℕ)
    (v : (i : ℕ) → Fin (n i+1) → Real.Angle) (p : StackingNormalizedHeightInput n m)
    (delta : ℝ) (hd : 0 < delta) (hsep : stackingPhaseMetricSeparated n m v p.2.1 delta)
    (r : ℕ) (hr : 0 < r ∧ r < m+2) (hn : 0 < r+1 ∧ r+1 < m+2)
    (j : Fin (stackingHeightSourceCount n r)) (k : Fin (stackingHeightSourceCount n (r+1))) :
    stackingPhysicalAngle n m v p r j ≠ stackingPhysicalAngle n m v p (r+1) k := by
  have hh := stackingPhysicalAngle_prev_ne n m v p delta hd hsep (r+1) hn
    (by constructor <;> omega) k j
  exact Ne.symm hh

/-- Exact original waist-squared balance holds for the actual physical configuration. -/
theorem stackingPhysicalForce_balance (n : ℕ → ℕ) (m : ℕ)
    (v : (i : ℕ) → Fin (n i+1) → Real.Angle) (q tau : ℝ) (hq : q ≠ 0) (ht : tau ≠ 0)
    (p : StackingNormalizedHeightInput n m) (alpha : ℕ → ℝ)
    (delta : ℝ) (hd : 0 < delta) (hsep : stackingPhaseMetricSeparated n m v p.2.1 delta) :
    (∑ e : StackingNativeBridge (m+2) (stackingHeightSourceCount n),
      (stackingPhysicalWaist n m v q tau p e.1.val e.2)^2 *
        stackingForce (m+2) (stackingHeightSourceCount n) (stackingPhysicalAngle n m v p)
          (stackingPhysicalWaist n m v q tau p) alpha e.1.val e.2) = 0 := by
  apply stacking_native_bridge_force_balance
  · exact stackingPhysicalAngle_injective n m v p delta hd hsep
  · exact stackingPhysicalAngle_prev_ne n m v p delta hd hsep
  · exact stackingPhysicalAngle_next_ne n m v p delta hd hsep
  · intro r hr j
    exact stackingPhysicalWaist_ne_zero n m v q tau hq ht p r j

/-- Omitted-force balance on the SAME actual physical angles and waists,
with all original geometric hypotheses discharged by metric separation. -/
theorem stackingPhysicalForce_omitted (n : ℕ → ℕ) (m : ℕ)
    (v : (i : ℕ) → Fin (n i+1) → Real.Angle) (q tau : ℝ) (hq : q ≠ 0) (ht : tau ≠ 0)
    (p : StackingNormalizedHeightInput n m) (alpha : ℕ → ℝ)
    (delta : ℝ) (hd : 0 < delta) (hsep : stackingPhaseMetricSeparated n m v p.2.1 delta)
    (e0 : StackingNativeBridge (m+2) (stackingHeightSourceCount n))
    (f : StackingNativeBridge (m+2) (stackingHeightSourceCount n) → ℝ)
    (hf : ∀ e, e ≠ e0 →
      stackingForce (m+2) (stackingHeightSourceCount n) (stackingPhysicalAngle n m v p)
        (stackingPhysicalWaist n m v q tau p) alpha e.1.val e.2 = f e) :
    stackingForce (m+2) (stackingHeightSourceCount n) (stackingPhysicalAngle n m v p)
      (stackingPhysicalWaist n m v q tau p) alpha e0.1.val e0.2 =
      -((stackingPhysicalWaist n m v q tau p e0.1.val e0.2)^2)⁻¹ *
        ∑ e ∈ Finset.univ.erase e0, (stackingPhysicalWaist n m v q tau p e.1.val e.2)^2 * f e := by
  classical
  have hh := omitted_weighted_force_of_balance
    (I := StackingNativeBridge (m+2) (stackingHeightSourceCount n))
    (fun e => stackingPhysicalWaist n m v q tau p e.1.val e.2)
    (fun e => stackingForce (m+2) (stackingHeightSourceCount n) (stackingPhysicalAngle n m v p)
      (stackingPhysicalWaist n m v q tau p) alpha e.1.val e.2) f e0
    (stackingPhysicalWaist_ne_zero n m v q tau hq ht p _ _)
    (stackingPhysicalForce_balance n m v q tau hq ht p alpha delta hd hsep) hf
  exact hh


end SteklovLean.Realization.Finite
