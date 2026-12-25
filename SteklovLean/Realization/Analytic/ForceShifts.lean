module

public import SteklovLean.Realization.Analytic.MatchedGlued
public import SteklovLean.Realization.Analytic.MoveMap
public import SteklovLean.Realization.Analytic.NeckStretch

@[expose] public section

/-! **prop:operator, lem:continuity: the displacements of the doubling are small on the force ball.** For `|F| ≤ d²` the centres at the force `F` differ from the centres at the force `0` by
`O(d²)`, the ratios of the hole radii differ from `1` by `O(d²)` and the neck lengths differ by `O(d)`. So the identifications `moveMap` and `neckStretch` apply, with one radius `ρ` for all small `d`. -/
noncomputable section
open scoped NNReal Topology ContDiff
open Filter
namespace Steklov.Realization.Analytic
open Holder Neck Collar Jets Set Interface Function Metric
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.ForceBallField SteklovLean.Realization.Finite.AnnulusGraph
open SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.InitialError
open SteklovLean.Realization.Finite.StackOuter hiding planeC
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option autoImplicit false
local instance localInstance_1f5cab84_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- **The whole configuration is Lipschitz in the force.** -/
theorem input_norm_lipschitz (γ b : ℕ) [NeZero γ] [NeZero b] :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ F G : IndependentDoublingForces γ b, ‖F‖ ≤ d ^ 2 → ‖G‖ ≤ d ^ 2 →
      ‖input γ b (branchRadius γ b) d F - input γ b (branchRadius γ b) d G‖ ≤ B * ‖F - G‖ := by
  obtain ⟨r, δ, B, hr, _, hB, H⟩ := polygonDoublingNativeResidualChart_uniform_inverse_balls γ b
  obtain ⟨_, _, _, e, he, E⟩ := Classical.choose_spec (estimates γ b)
  refine ⟨B, hB, ?_⟩
  filter_upwards [H, E, he.eventually_lt_const hr] with d h est small F G hF hG
  let u := fun F => polygonDoublingForceVariation γ b (branchRadius γ b) d F
  have e0 (F : IndependentDoublingForces γ b) : input γ b (branchRadius γ b) d F = regularPolygonDoublingCoordinates γ b + doublingInputEmbedding γ b (u F) := by
    unfold input
    rw [polygonDoublingInputChart_eq_add]
  have nrm (v : DoublingInputVariations γ b) : ‖doublingInputEmbedding γ b v‖ = ‖v‖ := rfl
  have sol (F : IndependentDoublingForces γ b) (hF : ‖F‖ ≤ d ^ 2) : u F ∈ closedBall 0 r ∧
      polygonDoublingNativeResidualChart γ b d (u F) = polygonDoublingForceTarget γ b F := by
    obtain ⟨_, dev, z, hz, res, _⟩ := est F hF
    have nm : ‖u F‖ ≤ e d := by
      change ‖input γ b (branchRadius γ b) d F - _‖ ≤ _ at dev
      rwa [e0, add_sub_cancel_left, nrm] at dev
    have mem : u F ∈ closedBall 0 r := mem_closedBall_zero_iff.mpr (nm.trans small.le)
    obtain ⟨⟨z', hz', e'⟩, _⟩ := h.1 _ mem
    have ez : z' = z := Subtype.ext (hz'.trans hz.symm)
    exact ⟨mem, e'.trans (ez ▸ res)⟩
  have lip := h.2.2.2 _ (sol F hF).1 _ (sol G hG).1
  rw [(sol F hF).2, (sol G hG).2, polygonDoublingForceTarget_norm_sub] at lip
  rwa [e0, e0, add_sub_add_left_eq_sub, ← map_sub, nrm]

section
variable {γ b : ℕ} [NeZero γ] [NeZero b]

/-- The displacement of the centres from the force `0` to the force `F`. -/
def forceShift (γ b : ℕ) [NeZero γ] [NeZero b] (d : ℝ) (F : IndependentDoublingForces γ b) : Fin γ ⊕ Fin b → ℝ × ℝ :=
  let y := input γ b (branchRadius γ b) d F
  let y₀ := input γ b (branchRadius γ b) d 0
  Sum.elim (fun i => (doublingOffset y (residue γ i) - doublingOffset y₀ (residue γ i), doublingAngle y (residue γ i) - doublingAngle y₀ (residue γ i)))
    fun j => (0, doublingBoundaryAngle y (residue b j) - doublingBoundaryAngle y₀ (residue b j))

/-- The dilation of the disks around the centres `τ`: the holes have the radius `R / λ(τ)`. -/
def heightDilation {ι : Type*} (τ : ι → ℝ) (Δ : ι → ℝ × ℝ) (e : ι) : ℝ := Real.cosh (τ e) / Real.cosh (τ e + (Δ e).1) - 1

theorem heightDilation_hole {ι : Type*} (τ : ι → ℝ) (Δ : ι → ℝ × ℝ) (e : ι) (d R : ℝ) :
    (1 + heightDilation τ Δ e) * (R / filledDoublingScale d (τ e)) = R / filledDoublingScale d (τ e + (Δ e).1) := by
  have h1 := (Real.cosh_pos (τ e)).ne'
  have h2 := (Real.cosh_pos (τ e + (Δ e).1)).ne'
  unfold heightDilation filledDoublingScale
  rw [add_sub_cancel]
  generalize filledDoublingC d * √(1 - filledDoublingC d ^ 2) = k
  by_cases hk : k = 0
  · simp [hk]
  · field_simp

theorem cosh_le_exp_mul (x y : ℝ) : Real.cosh x ≤ Real.exp |x - y| * Real.cosh y := by
  have h1 : Real.exp x ≤ Real.exp |x - y| * Real.exp y := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith [le_abs_self (x - y)])
  have h2 : Real.exp (-x) ≤ Real.exp |x - y| * Real.exp (-y) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith [neg_abs_le (x - y)])
  rw [Real.cosh_eq, Real.cosh_eq]
  linarith

theorem abs_cosh_ratio {x y : ℝ} (h : |x - y| ≤ 1) : |Real.cosh x / Real.cosh y - 1| ≤ 2 * |x - y| := by
  have py := Real.cosh_pos y
  have px := Real.cosh_pos x
  have h1 := cosh_le_exp_mul x y
  have h2 := cosh_le_exp_mul y x
  rw [abs_sub_comm y x] at h2
  have h3 := Real.abs_exp_sub_one_le (x := |x - y|) (by rwa [abs_abs])
  rw [abs_abs] at h3
  have h4 := (abs_le.mp h3).2
  rw [abs_le, le_sub_iff_add_le, sub_le_iff_le_add, le_div_iff₀ py, div_le_iff₀ py]
  constructor
  · have h5 := Real.add_one_le_exp (-|x - y|)
    have h6 : Real.exp (-|x - y|) * Real.cosh y ≤ Real.cosh x := by
      rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)]; exact h2
    nlinarith [abs_nonneg (x - y)]
  · nlinarith

/-- The angles and heights at the force `F` are the displaced ones. -/
theorem forceShift_marks {d : ℝ} {F : IndependentDoublingForces γ b} {z₀ z : AdmissibleCriticalDoublingCoordinates γ b d} (hz₀ : z₀.val = input γ b (branchRadius γ b) d 0)
    (hz : z.val = input γ b (branchRadius γ b) d F) {τ c : Fin γ ⊕ Fin b → ℝ} (m : DoublingMarks (referenceData γ b d z₀) (centreEquiv γ b) τ c) :
    DoublingMarks (referenceData γ b d z) (centreEquiv γ b) (fun e => τ e + (forceShift γ b d F e).1) fun e => c e + (forceShift γ b d F e).2 := by
  refine ⟨?_, ?_⟩
  · rintro (i | j)
    · rw [m.height]
      change realizationCriticalHeight d + doublingOffset z₀.val (residue γ i) + (doublingOffset _ _ - doublingOffset _ _) = realizationCriticalHeight d + doublingOffset z.val (residue γ i)
      rw [hz₀, hz]; ring
    · rw [m.height]
      exact add_zero _
  · rintro (i | j)
    · rw [Real.Angle.coe_add, m.angle]
      change ((doublingAngle z₀.val (residue γ i) : ℝ) : Real.Angle) + ((doublingAngle _ _ - doublingAngle _ _ : ℝ) : Real.Angle) = ((doublingAngle z.val (residue γ i) : ℝ) : Real.Angle)
      rw [hz₀, hz, ← Real.Angle.coe_add, add_sub_cancel]
    · rw [Real.Angle.coe_add, m.angle]
      change ((doublingBoundaryAngle z₀.val (residue b j) : ℝ) : Real.Angle) + ((doublingBoundaryAngle _ _ - doublingBoundaryAngle _ _ : ℝ) : Real.Angle) = ((doublingBoundaryAngle z.val (residue b j) : ℝ) : Real.Angle)
      rw [hz₀, hz, ← Real.Angle.coe_add, add_sub_cancel]
end

/-- Marks with a gap are apart in the sense of `moveMap`. -/
theorem DoublingMarks.movesApart {U W J : Type} [Fintype U] [Fintype W] {d ε ρ : ℝ} {A : FiniteDoublingData (realizationCriticalParameter d) U W} {e : J ≃ U ⊕ W} {t θ : J → ℝ}
    (h : DoublingMarks A e t θ) (gap : seamGap A ε) (hρ : ρ ≤ ε / 2) (hε : 0 < ε) : MovesApart ρ t θ := by
  intro j k ne q hj
  by_contra hk
  have g := gap.2 (e j) (e k) fun h => ne (e.injective h)
  have s : cylinderPoleChordSeparation (seamPole A (e j)) (seamPole A (e k)) = |t k - t j| + angleChord ((wrap (q.2 - θ j) - wrap (q.2 - θ k) : ℝ) : Real.Angle) := by
    rw [Real.Angle.coe_sub, coe_wrap, coe_wrap, Real.Angle.coe_sub, Real.Angle.coe_sub, h.angle, h.angle, h.height, h.height]
    unfold cylinderPoleChordSeparation
    refine congrArg₂ (· + ·) rfl (congrArg angleChord ?_)
    exact (sub_sub_sub_cancel_left _ _ _).symm
  have a1 := abs_sub_le_holeDist (t j) (θ j) q
  have a2 := abs_sub_le_holeDist (t k) (θ k) q
  have b1 := abs_wrap_le_holeDist (t j) (θ j) q
  have b2 := abs_wrap_le_holeDist (t k) (θ k) q
  have c1 := angleChord_coe_le_abs (wrap (q.2 - θ j) - wrap (q.2 - θ k))
  have c2 := abs_sub (wrap (q.2 - θ j)) (wrap (q.2 - θ k))
  have c3 : |t k - t j| ≤ |q.1 - t j| + |q.1 - t k| := by
    rw [show t k - t j = (q.1 - t j) - (q.1 - t k) by ring]; exact abs_sub _ _
  rw [s] at g
  linarith

/-- **The identification of the sheets applies on the whole force ball**, with one radius `ρ`. -/
theorem force_shifts_small (γ b : ℕ) [NeZero γ] [NeZero b] :
    ∃ ρ C : ℝ, 0 < ρ ∧ ρ ≤ 1 / 4 ∧ 0 < C ∧ ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ F : IndependentDoublingForces γ b, ‖F‖ ≤ d ^ 2 →
      ∀ z₀ : AdmissibleCriticalDoublingCoordinates γ b d, z₀.val = input γ b (branchRadius γ b) d 0 →
      ∀ τ c : Fin γ ⊕ Fin b → ℝ, DoublingMarks (referenceData γ b d z₀) (centreEquiv γ b) τ c →
        MovesApart ρ τ c ∧ EdgeMoves (filledDoublingA d) ρ τ (forceShift γ b d F) ∧ SmallMove ρ τ c (forceShift γ b d F) (heightDilation τ (forceShift γ b d F)) ∧
        ∀ e, ‖forceShift γ b d F e‖ ≤ C * ‖F‖ ∧ |heightDilation τ (forceShift γ b d F) e| ≤ C * ‖F‖ ∧
          0 < 1 + heightDilation τ (forceShift γ b d F) e ∧ |1 + heightDilation τ (forceShift γ b d F) e| * ρ < Real.pi := by
  obtain ⟨ε, hε, hε1, gap⟩ := matched_seam_gap γ b
  obtain ⟨B, hB, lip⟩ := input_norm_lipschitz γ b
  obtain ⟨κ, hκ, sm⟩ := exists_smallMove
  let ρ := ε / 4
  have hρ : 0 < ρ := by positivity
  have hρ1 : ρ ≤ 1 / 4 := by change ε / 4 ≤ _; linarith
  have hπ := Real.pi_gt_three
  let N : ℝ := Fintype.card (Fin γ ⊕ Fin b)
  have hN : 0 ≤ N := Nat.cast_nonneg _
  have lim : Tendsto (fun d : ℝ => B * d ^ 2) (𝓝[>] 0) (𝓝 0) := by
    simpa using (((tendsto_id (α := ℝ) (x := 𝓝 0)).pow 2).const_mul B).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have lim2 : Tendsto (fun d : ℝ => N * (B * d ^ 2 / ρ + 2 * (B * d ^ 2))) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((lim.div_const ρ).add (lim.const_mul 2)).const_mul N
  refine ⟨ρ, 2 * B, hρ, by linarith, by positivity, ?_⟩
  filter_upwards [gap, lip, lim.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 4), lim2.eventually_lt_const hκ, eventually_matched_centres γ b, eventually_normalized_geometry γ b le_rfl 0]
    with d gap lip s1 s2 cen ⟨hd, geo⟩ F hF z₀ hz₀ τ c m
  have h0 : ‖(0 : IndependentDoublingForces γ b)‖ ≤ d ^ 2 := by rw [norm_zero]; positivity
  have hl := lip F 0 hF h0
  rw [sub_zero] at hl
  have hFs : B * ‖F‖ ≤ B * d ^ 2 := mul_le_mul_of_nonneg_left hF hB.le
  have D := doublingCoordinateDifference_abs_le (input γ b (branchRadius γ b) d F) (input γ b (branchRadius γ b) d 0)
  have hΔ (e) : ‖forceShift γ b d F e‖ ≤ B * ‖F‖ := by
    rcases e with i | j
    · exact max_le ((D.2.2.2.2.1 _).trans hl) ((D.2.2.2.2.2.1 _).trans hl)
    · exact max_le ((norm_zero (E := ℝ)).le.trans (by positivity)) ((D.2.2.2.2.2.2 _).trans hl)
  have hΔ1 (e) : |τ e - (τ e + (forceShift γ b d F e).1)| ≤ B * ‖F‖ := by
    rw [sub_add_cancel_left, abs_neg]
    exact (norm_fst_le _).trans (hΔ e)
  have hμ (e) : |heightDilation τ (forceShift γ b d F) e| ≤ 2 * (B * ‖F‖) :=
    (abs_cosh_ratio ((hΔ1 e).trans (by linarith))).trans (mul_le_mul_of_nonneg_left (hΔ1 e) (by norm_num))
  refine ⟨m.movesApart (gap 0 h0 z₀ hz₀).1 (by change ε / 4 ≤ _; linarith) hε, ?_, ?_, fun e => ⟨(hΔ e).trans (by nlinarith [norm_nonneg F]), (hμ e).trans_eq (by ring), ?_, ?_⟩⟩
  · rintro (i | j)
    · refine .inr ?_
      have h1 := (geo 0 h0).1 i
      have h2 : τ (.inl i) = (normalizedData (branchRadius γ b) hd 0 (referenceWaist γ b d)).height i :=
        (m.height (.inl i)).trans ((cen hd 0 h0 z₀ hz₀).1 i)
      rw [h2]
      linarith
    · exact .inl ⟨m.height (.inr j), rfl⟩
  · refine sm hρ (by linarith) τ c _ _ (le_trans ?_ s2.le)
    refine (Finset.sum_le_card_nsmul _ _ (B * d ^ 2 / ρ + 2 * (B * d ^ 2)) fun e _ => ?_).trans_eq (by rw [nsmul_eq_mul]; rfl)
    exact add_le_add (div_le_div_of_nonneg_right ((hΔ e).trans hFs) hρ.le) ((hμ e).trans (by linarith))
  · linarith [(abs_le.mp (hμ e)).1]
  · have h1 := abs_le.mp (hμ e)
    rw [abs_of_nonneg (by linarith)]
    nlinarith

/-- If `cosh S ≤ k cosh S₀`, then `S - S₀ ≤ 2 (k - 1)`. -/
theorem sub_le_of_cosh_le {S S₀ k : ℝ} (h0 : 1 ≤ S₀) (hk : 1 ≤ k) (h : Real.cosh S ≤ k * Real.cosh S₀) : S - S₀ ≤ 2 * (k - 1) := by
  rcases le_total S S₀ with hs | hs
  · linarith
  have h1 : Real.cosh S₀ * Real.cosh (S - S₀) + Real.sinh S₀ * Real.sinh (S - S₀) = Real.cosh S := by
    rw [← Real.cosh_add, add_sub_cancel]
  have h2 := Real.self_le_sinh_iff.mpr (sub_nonneg.mpr hs)
  have h3 := Real.one_le_cosh (S - S₀)
  have h4 := Real.one_le_cosh S₀
  have h5 : Real.cosh S₀ / 2 ≤ Real.sinh S₀ := by
    have a1 := Real.cosh_sub_sinh S₀
    have a2 : Real.exp (-S₀) ≤ 1 / 2 := by
      rw [Real.exp_neg]
      refine inv_le_of_inv_le₀ (by norm_num) ?_
      linarith [Real.add_one_le_exp S₀]
    linarith
  have h6 : Real.cosh S₀ / 2 * (S - S₀) ≤ Real.sinh S₀ * Real.sinh (S - S₀) := mul_le_mul h5 h2 (by linarith) (by linarith)
  have h7 : Real.cosh S₀ * ((S - S₀) / 2) ≤ Real.cosh S₀ * (k - 1) := by nlinarith
  linarith [le_of_mul_le_mul_left h7 (by linarith)]

/-- **The neck lengths on the force ball**: they are large and differ from the lengths at the force `0` by `O(d)`, so the identification `neckStretch` of the necks applies. -/
theorem force_lengths_close (γ b : ℕ) [NeZero γ] [NeZero b] :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ (hd : 0 < d) (F : IndependentDoublingForces γ b), ‖F‖ ≤ d ^ 2 → ∀ e : Fin γ ⊕ Fin b,
      let S₀ := (normalizedData (branchRadius γ b) hd 0 (referenceWaist γ b d)).len e
      let S := (normalizedData (branchRadius γ b) hd F (referenceWaist γ b d)).len e
      4 ≤ S₀ ∧ 4 ≤ S ∧ |S - S₀| ≤ C * d ∧ ∀ x y : ℝ, |neckStretch S₀ S x - neckStretch S₀ S y - (x - y)| ≤ 1 / 2 * |x - y| := by
  obtain ⟨B, hB, lip⟩ := input_norm_lipschitz γ b
  obtain ⟨C, hC, rat⟩ := referenceWaist_ratio γ b
  obtain ⟨κ, hκ, str⟩ := exists_neckStretch_close
  obtain ⟨_, _, _, _, _, est⟩ := Classical.choose_spec (estimates γ b)
  obtain ⟨_, _, win⟩ := referenceData_window γ b
  have gp := half_pos (doublingSourceGamma_pos γ b)
  let K := 2 * (4 * (2 * B + 4 * C))
  have hK : 0 < K := by positivity
  have lim (a : ℝ) : Tendsto (fun d : ℝ => a * d) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((tendsto_id (α := ℝ) (x := 𝓝 0)).const_mul a).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  refine ⟨K, hK, ?_⟩
  filter_upwards [lip, rat, est, win, reference_weights γ b, waist_eventually_small gp (show 0 < 5 / 4 / Real.cosh 4 by positivity), (lim K).eventually_lt_const hκ,
    (lim C).eventually_lt_const one_pos, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (one_pos : (0 : ℝ) < 1))]
    with d lip rat est win wei small s1 s2 (hd1 : d < 1) hd F hF e S₀ S
  have h0 : ‖(0 : IndependentDoublingForces γ b)‖ ≤ d ^ 2 := by rw [norm_zero]; positivity
  have pτ := referenceWaist_pos (γ := γ) (b := b) d
  have hq := small _ win.1
  change √(referenceWaist γ b d) ≤ _ at hq
  have pq := Real.sqrt_pos.mpr pτ
  let w : IndependentDoublingForces γ b → ℝ := fun F => scaleWeight (input γ b (branchRadius γ b) d F) d (referenceWaist γ b d) e
  have hw (G) (hG : ‖G‖ ≤ d ^ 2) : 1 / 4 ≤ w G ∧ w G ≤ 2 := by
    obtain ⟨-, -, z, hz, -⟩ := est G hG
    have h := wei G hG z hz
    change z.val = input γ b (branchRadius γ b) d G at hz
    change 1 / 4 ≤ scaleWeight (input γ b (branchRadius γ b) d G) d _ e ∧ scaleWeight (input γ b (branchRadius γ b) d G) d _ e ≤ 2
    rw [← hz]
    rcases e with i | j
    · exact ⟨(by norm_num : (1 : ℝ) / 4 ≤ 1 / 2).trans (h.1 (residue γ i)).1, (h.1 (residue γ i)).2⟩
    · exact h.2 (residue b j)
  have c4 := Real.one_le_cosh 4
  have hcosh (G) (hG : ‖G‖ ≤ d ^ 2) : referenceWaist γ b d * w G * Real.cosh (stackingCutLength (-Real.log (referenceWaist γ b d)) (w G)) = 5 / 2 * √(referenceWaist γ b d) := by
    refine cosh_stackingCutLength pτ (by linarith [(hw G hG).1]) ?_
    have : 5 / 4 / Real.cosh 4 ≤ 5 / 4 := div_le_self (by norm_num) c4
    nlinarith [(hw G hG).2]
  have hbig (G) (hG : ‖G‖ ≤ d ^ 2) : 4 ≤ stackingCutLength (-Real.log (referenceWaist γ b d)) (w G) := by
    have h1 := hcosh G hG
    have h2 : 0 ≤ stackingCutLength (-Real.log (referenceWaist γ b d)) (w G) := Real.arcosh_nonneg (by
      have sq := Real.mul_self_sqrt pτ.le
      rw [neg_neg, Real.exp_log pτ, show Real.log (referenceWaist γ b d) / 2 = Real.log (√(referenceWaist γ b d)) by rw [Real.log_sqrt pτ.le], Real.exp_log pq]
      refine (one_le_div (mul_pos (by linarith [(hw G hG).1]) pτ)).mpr ?_
      have : 5 / 4 / Real.cosh 4 ≤ 5 / 4 := div_le_self (by norm_num) c4
      have h3 : w G * √(referenceWaist γ b d) ≤ 5 / 2 := by nlinarith [(hw G hG).2]
      nlinarith)
    rw [← abs_of_nonneg h2, ← abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
    refine Real.cosh_le_cosh.mp ?_
    have sq := Real.mul_self_sqrt pτ.le
    have h4 : √(referenceWaist γ b d) * Real.cosh 4 ≤ 5 / 4 := by rwa [le_div_iff₀ (by linarith)] at hq
    set q := √(referenceWaist γ b d)
    set X := Real.cosh (stackingCutLength (-Real.log (referenceWaist γ b d)) (w G))
    have h5 : q * (q * w G * X) = q * (5 / 2) := by rw [← sq] at h1; linarith
    have h6 := mul_left_cancel₀ pq.ne' h5
    have h7 : 1 ≤ X := Real.one_le_cosh _
    have h8 : q * w G * X ≤ q * 2 * X := by gcongr; exact (hw G hG).2
    refine le_of_mul_le_mul_left ?_ pq
    linarith
  have hdiff : |w F - w 0| ≤ (2 * B + 4 * C) * d := by
    obtain ⟨r1, r2, r3⟩ := rat F hF
    set x := waist γ b (branchRadius γ b) d F / referenceWaist γ b d
    have px : 0 < x := by linarith
    have hx1 : |x - 1| ≤ 2 * (C * d) := by
      have h := Real.abs_exp_sub_one_le (r1.trans s2.le)
      rw [Real.exp_log px] at h
      linarith
    have hl := lip F 0 hF h0
    rw [sub_zero] at hl
    have D := doublingCoordinateDifference_abs_le (input γ b (branchRadius γ b) d F) (input γ b (branchRadius γ b) d 0)
    let v : IndependentDoublingForces γ b → ℝ := fun G =>
      Sum.elim (fun i => doublingFullWeight (input γ b (branchRadius γ b) d G) (residue γ i)) (fun j => doublingBoundaryWeight (input γ b (branchRadius γ b) d G) (residue b j)) e
    have hv : |v F - v 0| ≤ B * ‖F‖ := by
      rcases e with i | j
      · exact (D.2.2.1 _).trans hl
      · exact (D.2.2.2.1 _).trans hl
    have e1 : w F = x * v F := rfl
    have e0 : w 0 = v 0 := by
      change referenceWaist γ b d / referenceWaist γ b d * v 0 = v 0
      rw [div_self pτ.ne', one_mul]
    have b0 := hw 0 h0
    rw [e0] at b0
    rw [e1, e0, show x * v F - v 0 = x * (v F - v 0) + (x - 1) * v 0 by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos px, abs_of_nonneg (by linarith : 0 ≤ v 0)]
    have t1 : x * |v F - v 0| ≤ 2 * (B * d) := mul_le_mul r3 (hv.trans (mul_le_mul_of_nonneg_left (hF.trans (by nlinarith)) hB.le)) (abs_nonneg _) (by norm_num)
    have t2 : |x - 1| * v 0 ≤ 2 * (C * d) * 2 := mul_le_mul hx1 b0.2 (by linarith) (by positivity)
    linarith
  have key (G G') (hG : ‖G‖ ≤ d ^ 2) (hG' : ‖G'‖ ≤ d ^ 2) (hd' : |w G' - w G| ≤ (2 * B + 4 * C) * d) :
      stackingCutLength (-Real.log (referenceWaist γ b d)) (w G) - stackingCutLength (-Real.log (referenceWaist γ b d)) (w G') ≤ K * d := by
    have a1 := (hw G hG).1
    have a2 := (hw G' hG').1
    have h1 := hcosh G hG
    have h2 := hcosh G' hG'
    have h3 := sub_le_of_cosh_le (S := stackingCutLength (-Real.log (referenceWaist γ b d)) (w G)) (k := 1 + 4 * ((2 * B + 4 * C) * d))
      (by linarith [hbig G' hG'] : 1 ≤ stackingCutLength (-Real.log (referenceWaist γ b d)) (w G')) (by linarith [show 0 ≤ 4 * ((2 * B + 4 * C) * d) by positivity]) (by
        set X := Real.cosh (stackingCutLength (-Real.log (referenceWaist γ b d)) (w G))
        set Y := Real.cosh (stackingCutLength (-Real.log (referenceWaist γ b d)) (w G'))
        have h4 : w G * X = w G' * Y := by
          refine mul_left_cancel₀ pτ.ne' ?_
          linarith
        have pY : 0 < Y := Real.cosh_pos _
        have t : 0 ≤ (2 * B + 4 * C) * d := by positivity
        have h5 : w G' ≤ w G * (1 + 4 * ((2 * B + 4 * C) * d)) := by nlinarith [(abs_le.mp hd').2]
        refine le_of_mul_le_mul_left ?_ (by linarith : 0 < w G)
        rw [h4, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right h5 pY.le)
    exact h3.trans_eq (by change _ = 2 * (4 * (2 * B + 4 * C)) * d; ring)
  have hS : |S - S₀| ≤ K * d := abs_sub_le_iff.mpr ⟨key F 0 hF h0 (by rwa [abs_sub_comm]), key 0 F h0 hF hdiff⟩
  have g0 : 4 ≤ S₀ := hbig 0 h0
  exact ⟨g0, hbig F hF, hS, str (by linarith) (hS.trans (by nlinarith))⟩


end Steklov.Realization.Analytic
