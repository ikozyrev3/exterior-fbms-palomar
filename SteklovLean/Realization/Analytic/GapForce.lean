module

public import SteklovLean.Realization.Analytic.ForceShifts
public import SteklovLean.Realization.Analytic.GapLift

@[expose] public section

/-! **lem:continuity: the full bridges of the doubling and the force.** The finite data at the force `F` have a lift that is continuous in `F` on the force ball, and the
middle graphs and gap functions are smooth functions of this lift and the point. -/
noncomputable section
open scoped Topology ContDiff NNReal Manifold
open Set Filter Metric Function Manifold
namespace Steklov.Realization.Analytic
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.ForceBallField
open SteklovLean.Realization.Finite.InitialError SteklovLean.MazetMendesHalfCylinder
open SteklovLean.FraserSargentProperEmbedding (HalfCylinder)
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- The lift of the finite data at the force `F`, normalized by the scale at zero force. -/
def referenceLift (γ b : ℕ) [NeZero γ] [NeZero b] (d : ℝ) (F : IndependentDoublingForces γ b) : LiftedData (ZMod γ) (ZMod b) :=
  let y := input γ b (branchRadius γ b) d F
  let l := finiteDoublingWaistScale (doublingVarsigma y) d / referenceWaist γ b d
  (fun i => (realizationCriticalHeight d + doublingOffset y i, doublingAngle y i), doublingBoundaryAngle y, fun i => l * doublingFullWeight y i,
    fun j => l * doublingBoundaryWeight y j, l * doublingBackground y)

theorem referenceLift_isLift (γ b : ℕ) [NeZero γ] [NeZero b] {d : ℝ} {F : IndependentDoublingForces γ b} {z : AdmissibleCriticalDoublingCoordinates γ b d}
    (hz : z.val = input γ b (branchRadius γ b) d F) : IsLift (ForceBallField.referenceData γ b d z) (referenceLift γ b d F) := by
  unfold referenceLift
  rw [← hz]
  exact ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, rfl, rfl, rfl⟩

/-- **The lift is continuous in the force** on the force ball. -/
theorem referenceLift_continuousOn (γ b : ℕ) [NeZero γ] [NeZero b] : ∀ᶠ d : ℝ in 𝓝[>] 0, ContinuousOn (referenceLift γ b d) (closedBall 0 (d ^ 2)) := by
  obtain ⟨B, hB, H⟩ := input_norm_lipschitz γ b
  filter_upwards [H] with d h
  have ci : ContinuousOn (input γ b (branchRadius γ b) d) (closedBall 0 (d ^ 2)) := by
    refine (LipschitzOnWith.of_dist_le_mul (K := ⟨B, hB.le⟩) fun F hF G hG => ?_).continuousOn
    rw [dist_eq_norm, dist_eq_norm]
    exact h F G (mem_closedBall_zero_iff.mp hF) (mem_closedBall_zero_iff.mp hG)
  have c : Continuous fun y : FiniteDoublingCoordinates (ZMod γ) (ZMod b) =>
      let l := finiteDoublingWaistScale (doublingVarsigma y) d / referenceWaist γ b d
      ((fun i => (realizationCriticalHeight d + doublingOffset y i, doublingAngle y i), doublingBoundaryAngle y, fun i => l * doublingFullWeight y i,
        fun j => l * doublingBoundaryWeight y j, l * doublingBackground y) : LiftedData (ZMod γ) (ZMod b)) := by
    unfold finiteDoublingWaistScale doublingVarsigma doublingOffset doublingAngle doublingBoundaryAngle doublingFullWeight doublingBoundaryWeight doublingBackground
    fun_prop
  exact c.comp_continuousOn ci

/-- Poles at chord distance at least `6 ε` do not lie in each other's discs of radius `δ ≤ ε`. -/
theorem offPole_of_chord {T ε δ : ℝ} (p q : HalfCylinder T) {P Q w : ℝ × ℝ} (hε : 0 < ε) (hδ : δ ≤ ε) (hp : (p.1 : ℝ) = P.1) (hp' : p.2 = (P.2 : AddCircle (2 * Real.pi)))
    (hq : (q.1 : ℝ) = Q.1) (hq' : q.2 = (Q.2 : AddCircle (2 * Real.pi))) (sep : 6 * ε ≤ cylinderPoleChordSeparation p q) (hw : ‖w‖ < δ) : OffPole (P + w) Q := by
  intro e
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp e
  have re := congrArg Complex.re hn
  have im := congrArg Complex.im hn
  simp at re im
  have a : (q.2 : Real.Angle) - (p.2 : Real.Angle) = (w.2 : Real.Angle) := by
    rw [hq', hp']
    change ((Q.2 : ℝ) : Real.Angle) - ((P.2 : ℝ) : Real.Angle) = _
    rw [← Real.Angle.coe_sub, Real.Angle.angle_eq_iff_two_pi_dvd_sub]
    exact ⟨-n, by push_cast; linarith⟩
  unfold cylinderPoleChordSeparation at sep
  rw [a, hp, hq, ← re, add_sub_cancel_left] at sep
  linarith [angleChord_coe_le_abs w.2, (norm_fst_le w).trans_lt hw, (norm_snd_le w).trans_lt hw, show ‖w.1‖ = |w.1| from rfl, show ‖w.2‖ = |w.2| from rfl]

/-- **The full bridges of the doubling depend on the force through `referenceLift` only, and smoothly on that.** For small `d` and every force of the ball, the middle graph and the gap function of
every full bridge are `fullMiddle` and `fullGapLift` at the lift, and these are smooth at the lift jointly with the point. -/
theorem doubling_full_bridges_and_force (γ b : ℕ) [NeZero γ] [NeZero b] : ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ d : ℝ in 𝓝[>] 0,
    let τ := referenceWaist γ b d
    let u := realizationCriticalParameter d
    ContinuousOn (referenceLift γ b d) (closedBall 0 (d ^ 2)) ∧
    ∀ F : IndependentDoublingForces γ b, ‖F‖ ≤ d ^ 2 → ∀ i : ZMod γ, let P := referenceLift γ b d F
      (∀ x : ℝ × ℝ, ‖x‖ ≤ 2 * articleInitialErrorMatchingRadius τ → ContDiffAt ℝ ∞ (fullMiddle u δ) ((P.1 i).1, x) ∧ (x ≠ 0 → ContDiffAt ℝ ∞ (fullGapLift u τ d δ i) (P, x))) ∧
      ∀ z : AdmissibleCriticalDoublingCoordinates γ b d, z.val = input γ b (branchRadius γ b) d F →
        ∀ (α K : ℝ) (B gap : ℝ × ℝ → ℝ), fullMatchedData (ForceBallField.referenceData γ b d z) τ d α K i B gap →
          (∀ x : ℝ × ℝ, ‖x‖ ≤ 2 * articleInitialErrorMatchingRadius τ → B x = fullMiddle u δ ((P.1 i).1, x)) ∧
          ∀ x : ℝ × ℝ, Real.sqrt τ ≤ physicalRadiusFlatDisplacement x → physicalRadiusFlatDisplacement x ≤ 4 * Real.sqrt τ → gap x = fullGapLift u τ d δ i (P, x) := by
  obtain ⟨δ₁, h₁, smooth⟩ := exists_fullMiddle_contDiffAt
  obtain ⟨δ₂, h₂, data⟩ := exists_fullMatched_gap
  obtain ⟨δ₃, h₃, lift⟩ := exists_fullGapLift_contDiffAt (U := ZMod γ) (V := ZMod b)
  obtain ⟨ε, hε, _, gap⟩ := matched_seam_gap γ b
  let δ := min (1 / 2) (min ε (min δ₁ (min δ₂ δ₃)))
  have hδ : 0 < δ := by positivity
  have m0 : δ ≤ 1 / 2 := min_le_left _ _
  have mε : δ ≤ ε := (min_le_right _ _).trans (min_le_left _ _)
  have m' : δ ≤ min δ₁ (min δ₂ δ₃) := (min_le_right _ _).trans (min_le_right _ _)
  have m1 : δ ≤ δ₁ := m'.trans (min_le_left _ _)
  have m2 : δ ≤ δ₂ := m'.trans ((min_le_right _ _).trans (min_le_left _ _))
  have m3 : δ ≤ δ₃ := m'.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨_, _, _, e, he, hdata⟩ := Classical.choose_spec (estimates γ b)
  have half : ∀ᶠ d : ℝ in 𝓝[>] 0, d < 1 / 2 := nhdsWithin_le_nhds (gt_mem_nhds (by norm_num))
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [referenceLift_continuousOn γ b, doubling_size_condition γ b hδ, half, self_mem_nhdsWithin, gap, hdata, he.eventually_lt_const (show (0 : ℝ) < 1 / 2 by norm_num), high_centres one_pos]
    with d cont size h1 h0 hgap hest hη high
  have d0 : (0 : ℝ) < d := h0
  intro τ u
  have hu : 1 / 2 ≤ u := realizationCriticalParameter_ge_half h1.le
  have u0 : 0 < u := by linarith
  have hu1 : u < 1 := (realizationCriticalParameter_mem_Ioo (show d ∈ Ioo (0 : ℝ) 1 from ⟨d0, by linarith⟩)).2
  have hcrit : criticality u ≠ 0 := by rw [realizationCriticalParameter_criticality (by linarith : d ≤ 1)]; exact d0.ne'
  have hτ : 0 < τ := referenceWaist_pos (γ := γ) (b := b) d
  have hR : 0 < articleInitialErrorMatchingRadius τ := mul_pos (by norm_num) (Real.sqrt_pos.mpr hτ)
  refine ⟨cont, fun F hF i => ?_⟩
  intro P
  have dev := (hest F hF).2.1
  have hP (j) : Real.artanh u + 1 + δ < (P.1 j).1 := by
    have o := ((doublingCoordinateDifference_abs_le (input γ b (branchRadius γ b) d F) (regularPolygonDoublingCoordinates γ b)).2.2.2.2.1 j).trans (dev.trans hη.le)
    change |doublingOffset (input γ b (branchRadius γ b) d F) j - 0| ≤ 1 / 2 at o
    rw [sub_zero] at o
    have := (high (realizationCriticalHeight d + doublingOffset (input γ b (branchRadius γ b) d F) j - δ) (abs_le.mpr ⟨by linarith [(abs_le.mp o).1], by linarith [(abs_le.mp o).2]⟩)).1
    change _ < realizationCriticalHeight d + doublingOffset (input γ b (branchRadius γ b) d F) j
    linarith
  have small (x : ℝ × ℝ) (hx : ‖x‖ ≤ 2 * articleInitialErrorMatchingRadius τ) : ‖x‖ < δ / 4 * annulusRadius u (P.1 i).1 := by linarith [size (P.1 i).1]
  have ring (x : ℝ × ℝ) (h : Real.sqrt τ ≤ physicalRadiusFlatDisplacement x) (h4 : physicalRadiusFlatDisplacement x ≤ 4 * Real.sqrt τ) : x ≠ 0 ∧ ‖x‖ ≤ 2 * articleInitialErrorMatchingRadius τ := by
    have s := Real.sqrt_pos.mpr hτ
    refine ⟨fun e => ?_, (norm_le_flat x).trans (h4.trans ?_)⟩
    · rw [e] at h
      simp [physicalRadiusFlatDisplacement] at h
      linarith
    · change _ ≤ 2 * (5 / 2 * Real.sqrt τ)
      linarith
  obtain ⟨z₀, hz₀⟩ : ∃ z : AdmissibleCriticalDoublingCoordinates γ b d, z.val = input γ b (branchRadius γ b) d F := (hest F hF).2.2.imp fun _ h => h.1
  have sep (j) (hj : j ≠ i) (w : ℝ × ℝ) (hw : ‖w‖ < δ) : OffPole (P.1 i + w) (P.1 j) := by
    have L := referenceLift_isLift γ b hz₀
    have s := (hgap F hF z₀ hz₀).1.2 (.inl i) (.inl j) (fun e => hj (Sum.inl_injective e).symm)
    exact offPole_of_chord _ _ hε mε (L.height i) (L.angle i) (L.height j) (L.angle j) s hw
  refine ⟨fun x hx => ⟨(smooth u0 hu1 hδ m1).2 _ (small x hx), fun x0 => (lift τ d hu hu1 hcrit hδ m3 P i x hP sep x0 (small x hx)).1⟩, fun z hz α K B g hB => ?_⟩
  have L := referenceLift_isLift γ b hz
  obtain ⟨e1, e2⟩ := data (ForceBallField.referenceData γ b d z) i u0 hu1 hτ m2 (size _) hB
  refine ⟨fun x hx => ?_, fun x hx hx4 => ?_⟩
  · rw [e1 x hx, L.height i]
  · obtain ⟨x0, xs⟩ := ring x hx hx4
    rw [e2 x hx hx4]
    exact (lift τ d hu hu1 hcrit hδ m3 P i x hP sep x0 (small x xs)).2 _ L


end Steklov.Realization.Analytic
