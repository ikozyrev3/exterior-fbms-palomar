module

public import SteklovLean.Realization.Finite.StackingForceNormalization
public import SteklovLean.Realization.Finite.StackingLocalSources

@[expose] public section

noncomputable section
open Set
namespace SteklovLean.Realization.Finite
set_option backward.isDefEq.respectTransparency false

theorem angle_lift_of_dist_gt {x y : Real.Angle} {δ : ℝ} (h : δ < dist x y) :
    ∃ ψ : ℝ, y + (ψ : Real.Angle) = x ∧ ψ ∈ Icc δ (2*Real.pi-δ) := by
  let t := (x-y).toReal
  have ht : (t : Real.Angle) = x-y := Real.Angle.coe_toReal _
  have hb : |t| ≤ Real.pi := Real.Angle.abs_toReal_le_pi _
  have hn : ‖(t : AddCircle (2*Real.pi))‖ = |t| :=
    (AddCircle.norm_coe_eq_abs_iff (p := 2*Real.pi) Real.two_pi_pos.ne').2
      (by rw [abs_of_pos Real.two_pi_pos]; linarith)
  have he : dist x y = |t| := by
    rw [dist_eq_norm,← ht]
    exact hn
  rw [he] at h
  by_cases hp : 0 ≤ t
  · rw [abs_of_nonneg hp] at h hb
    exact ⟨t,by rw [ht]; abel,by constructor <;> linarith⟩
  · rw [abs_of_neg (lt_of_not_ge hp)] at h hb
    refine ⟨t+2*Real.pi,?_,by constructor <;> linarith⟩
    rw [Real.Angle.coe_add,Real.Angle.coe_two_pi,ht]
    abel

variable (n : ℕ → ℕ) (m : ℕ) (v : (i : ℕ) → Fin (n i+1) → Real.Angle)
    (p : StackingNormalizedHeightInput n m) {δ : ℝ}

theorem stackingPhysicalAngle_prev_dist (hsep : stackingPhaseMetricSeparated n m v p.2.1 δ)
    (r : ℕ) (hr : 0 < r ∧ r < m+2) (hp : 0 < r-1 ∧ r-1 < m+2)
    (j : Fin (stackingHeightSourceCount n r)) (k : Fin (stackingHeightSourceCount n (r-1))) :
    δ < dist (stackingPhysicalAngle n m v p r j) (stackingPhysicalAngle n m v p (r-1) k) := by
  obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le (show 2 ≤ r by omega)
  have ha' : r = a+2 := by omega
  clear ha
  subst r
  let i : Fin m := ⟨a,by omega⟩
  have hj := stackingPhysicalAngle_active n m v p i.succ j
  have hk := stackingPhysicalAngle_active n m v p i.castSucc k
  change stackingPhysicalAngle n m v p (a+2) j = _ at hj
  change stackingPhysicalAngle n m v p (a+1) k = _ at hk
  change δ < dist (stackingPhysicalAngle n m v p (a+2) j) (stackingPhysicalAngle n m v p (a+1) k)
  rw [hj,hk]
  exact hsep.2 i j k

/-- Metric separation of the actual phases gives one interval of angular
lifts simultaneously for all the nonselected poles in the gap. -/
theorem stackingPhysicalAngle_other_lifts (hsep : stackingPhaseMetricSeparated n m v p.2.1 δ)
    (i : Fin (m+1)) (j : Fin (n i.val+1)) :
    let A := stackingPhysicalAngle n m v p
    ∃ ψ : StackingOtherSources (m+2) (stackingHeightSourceCount n) (i.val+1) j → ℝ,
      (∀ k, stackingOtherAngle (m+2) (stackingHeightSourceCount n) A (i.val+1) j k +
        (ψ k : Real.Angle) = A (i.val+1) j) ∧
      ∀ k, ψ k ∈ Icc δ (2*Real.pi-δ) := by
  intro A
  have hi : 0 < i.val+1 ∧ i.val+1 < m+2 := by omega
  have hd (k : StackingOtherSources (m+2) (stackingHeightSourceCount n) (i.val+1) j) :
      δ < dist (A (i.val+1) j)
        (stackingOtherAngle (m+2) (stackingHeightSourceCount n) A (i.val+1) j k) := by
    rcases k with k | k | k
    · change δ < dist (stackingPhysicalAngle n m v p (i.val+1) j)
        (stackingPhysicalAngle n m v p (i.val+1) k.1)
      rw [stackingPhysicalAngle_active,stackingPhysicalAngle_active]
      exact hsep.1 i j k.1 k.2.symm
    · exact stackingPhysicalAngle_prev_dist n m v p hsep _ hi k.2 j k.1
    · rw [dist_comm]
      exact stackingPhysicalAngle_prev_dist n m v p hsep (i.val+1+1) k.2 hi k.1 j
  choose ψ he hm using fun k => angle_lift_of_dist_gt (hd k)
  exact ⟨ψ,he,hm⟩

end SteklovLean.Realization.Finite
