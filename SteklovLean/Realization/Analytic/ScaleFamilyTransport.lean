module

public import SteklovLean.Realization.Analytic.ScaleTransport

@[expose] public section

/-! **lem:continuity: the scale functions of the doubling for all forces.** The scale functions of the force `0`, transported to the sheets of the force `F` by `moveInv`, are a family with polynomial constants
(`IsReferenceScaleFamily`), uniformly on the force ball. So the theorems about the operator for a fixed force apply to this choice (`doubling_scale_transport`). -/
noncomputable section
open scoped NNReal Topology ContDiff
namespace Steklov.Realization.Analytic
open Holder Neck Set Filter Jets Metric Interface SteklovLean.Realization.Finite
open SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.ForceBallField SteklovLean.Realization.Finite.InitialError
set_option autoImplicit false
set_option maxHeartbeats 1000000
local instance localInstance_fd7fe770_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- `1/d` is at most a multiple of `1 + |log R|`, uniformly on the force ball. -/
theorem eventually_inv_le_log (γ b : ℕ) [NeZero γ] [NeZero b] : ∃ D : ℝ, 1 ≤ D ∧ ∀ᶠ d : ℝ in 𝓝[>] 0, d⁻¹ ≤ D * (1 + |Real.log (5 / 2 * Real.sqrt (referenceWaist γ b d))|) := by
  obtain ⟨k, hk⟩ := normalized_of_paths (γ := γ) (b := b) (P := fun k d q => 1 / d ≤ k * (1 + |Real.log q.R|)) (fun k l d x _ hkl h => h.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hkl) (by positivity))) fun D y w h hw => by
      obtain ⟨_, C, _, _, h1⟩ := half_to_half_small_d (scaleOffsets h hw) (pathHalfAngles h)
      exact ⟨⌈C⌉₊, h1.mono fun d h1 => h1.2.2.1.trans (mul_le_mul_of_nonneg_right (Nat.le_ceil C) (by positivity))⟩
  refine ⟨max k 1, le_max_right _ _, hk.mono fun d ⟨hd, h⟩ => ?_⟩
  have h1 := h 0 (by rw [norm_zero]; positivity)
  rw [one_div] at h1
  exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))

/-- The constants of a transported scale function are polynomial. -/
theorem transported_constants {K1 K r1 ρ C E X : ℝ} {N : ℕ} (hK1 : 1 ≤ K1) (hK : K ≤ K1 * X ^ N) (hr : 0 < r1) (hr1 : r1⁻¹ ≤ K1 * X ^ N) (hρ : 0 < ρ) (hC : 1 ≤ C) (hE : 0 ≤ E) (hX : 1 ≤ X) :
    let s := min (r1 / 2) (ρ / 2)
    let M := K1 + 4 * C * (2 * K1 + 2 / ρ) + C * E
    s⁻¹ ≤ M * X ^ (N + 10) ∧ max K (max (4 * C / s) (C * (E * X ^ 10))) ≤ M * X ^ (N + 10) := by
  intro s M
  have hs : 0 < s := lt_min (by positivity) (by positivity)
  have x1 : 1 ≤ X ^ N := one_le_pow₀ hX
  have x2 : X ^ N ≤ X ^ (N + 10) := pow_le_pow_right₀ hX (by omega)
  have x3 : X ^ 10 ≤ X ^ (N + 10) := pow_le_pow_right₀ hX (by omega)
  have hρ' : 0 < 2 / ρ := by positivity
  have s1 : s⁻¹ ≤ (2 * K1 + 2 / ρ) * X ^ N := by
    have h1 : s⁻¹ ≤ 2 * r1⁻¹ + 2 / ρ := by
      rcases min_choice (r1 / 2) (ρ / 2) with h | h
      · change (min _ _)⁻¹ ≤ _
        rw [h, inv_div, div_eq_mul_inv]; linarith
      · change (min _ _)⁻¹ ≤ _
        rw [h, inv_div]; linarith [inv_pos.mpr hr]
    nlinarith
  have s2 : s⁻¹ ≤ (2 * K1 + 2 / ρ) * X ^ (N + 10) := s1.trans (mul_le_mul_of_nonneg_left x2 (by positivity))
  have P : 0 < X ^ (N + 10) := by positivity
  have a0 : 0 ≤ (2 * K1 + 2 / ρ) * X ^ (N + 10) := by positivity
  have a1 : 0 ≤ K1 * X ^ (N + 10) := by positivity
  have a2 : 0 ≤ C * E * X ^ (N + 10) := by positivity
  have eM : M * X ^ (N + 10) = K1 * X ^ (N + 10) + 4 * C * ((2 * K1 + 2 / ρ) * X ^ (N + 10)) + C * E * X ^ (N + 10) := by change (K1 + 4 * C * (2 * K1 + 2 / ρ) + C * E) * _ = _; ring
  rw [eM]
  refine ⟨by nlinarith, max_le ?_ (max_le ?_ ?_)⟩
  · have := hK.trans (mul_le_mul_of_nonneg_left x2 (by linarith))
    have : 0 ≤ 4 * C * ((2 * K1 + 2 / ρ) * X ^ (N + 10)) := by positivity
    linarith
  · rw [div_eq_mul_inv]
    have := mul_le_mul_of_nonneg_left s2 (by positivity : 0 ≤ 4 * C)
    linarith
  · have := mul_le_mul_of_nonneg_left x3 (by positivity : 0 ≤ C * E)
    have : 0 ≤ 4 * C * ((2 * K1 + 2 / ρ) * X ^ (N + 10)) := by positivity
    linarith

/-- **The scale functions of the force `0`, transported to the sheets of the force `F`**, are scale functions with polynomial constants. -/
theorem doubling_scale_transport (γ b : ℕ) [NeZero γ] [NeZero b] {C Λ0 K1 : ℝ} (hC : 1 ≤ C) (hΛ : 0 ≤ Λ0) (hK1 : 1 ≤ K1) (N0 : ℕ) :
    ∃ K1' : ℝ, 1 ≤ K1' ∧ ∀ᶠ d : ℝ in 𝓝[>] 0, ∃ (hd : 0 < d) (hd1 : d ≤ 1 / 2), ∀ F : IndependentDoublingForces γ b, ‖F‖ ≤ d ^ 2 →
      ∀ z₀ z : AdmissibleCriticalDoublingCoordinates γ b d, z₀.val = input γ b (branchRadius γ b) d 0 → z.val = input γ b (branchRadius γ b) d F → ∀ (α : ℝ≥0) (δ : ℝ),
      let B := doublingSheetBase γ b hd hd1 α δ
      ∀ (κ₀ κ : Bool → Fin γ ⊕ Fin b → ℝ) (G₀ G : Bool → (Fin γ ⊕ Fin b → ℝ) ≃L[ℝ] (Fin γ ⊕ Fin b → ℝ)),
        let m₀ : ∀ _ : Bool, SheetMarks γ b d := fun r => doublingSheetMarks z₀ (κ₀ r) (G₀ r)
        let m : ∀ _ : Bool, SheetMarks γ b d := fun r => doublingSheetMarks z (κ r) (G r)
        ∀ (K r1 : Bool → ℝ) (𝔯₀ : ∀ _ : Bool, FilledCylinder (filledDoublingA d) → ℝ), IsReferenceScaleFamily (fun r => (B.sheet (m₀ r)).T) B.R C Λ0 K1 d⁻¹ N0 K r1 𝔯₀ →
          let 𝔯 : ∀ _ : Bool, FilledCylinder (filledDoublingA d) → ℝ := fun r p => 𝔯₀ r (cylinderMap (filledDoublingA d)
            (moveInv (moveRadius γ b) (sheetTau (m₀ r).tF) (mixAngle (m₀ r).θF (m₀ r).θH) (forceShift γ b d F) (heightDilation (sheetTau (m₀ r).tF) (forceShift γ b d F))) p)
          (∀ r, ∀ p ∈ sheetClosedDomain (sheetTau (m r).tF) (mixAngle (m r).θF (m r).θH) (sheetHole B.R (m r).tF), 0 ≤ 𝔯 r p) ∧
            ∃ K' r1' : Bool → ℝ, IsReferenceScaleFamily (fun r => (B.sheet (m r)).T) B.R (4 * C) (4 * Λ0) K1' d⁻¹ (N0 + 10) K' r1' 𝔯 := by
  let ρ := moveRadius γ b
  have hρ : 0 < ρ := moveRadius_pos γ b
  have hρ1 : ρ ≤ 1 / 4 := moveRadius_le γ b
  obtain ⟨D, -, -, hD, shifts⟩ := (force_shifts_small γ b).choose_spec
  change ∀ᶠ d : ℝ in 𝓝[>] 0, _ at shifts
  obtain ⟨C₀, s₀, -, hs₀, inv⟩ := exists_inverse_sheetMap (α := 0) (by simp) hρ (by linarith) (by linarith [Real.pi_gt_three])
  obtain ⟨Dl, hDl, logs⟩ := eventually_inv_le_log γ b
  let E := 3 * Real.exp 12
  have hE : 0 < E := by positivity
  let M := K1 + 4 * C * (2 * K1 + 2 / ρ) + C * E
  have hM : 1 ≤ M := by
    have : 0 ≤ 4 * C * (2 * K1 + 2 / ρ) + C * E := by positivity
    change 1 ≤ K1 + 4 * C * (2 * K1 + 2 / ρ) + C * E
    linarith
  let n := N0 + 10
  have hDn : 1 ≤ Dl ^ n := one_le_pow₀ hDl
  let N : ℝ := Fintype.card (Fin γ ⊕ Fin b)
  have lim : Tendsto (fun d : ℝ => N * (2 * (D * d ^ 2))) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun d : ℝ => N * (2 * (D * d ^ 2))) (𝓝 0) (𝓝 (N * (2 * (D * 0 ^ 2)))) := Continuous.tendsto (by fun_prop) 0
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine ⟨M * Dl ^ n, one_le_mul_of_one_le_of_one_le hM hDn, ?_⟩
  filter_upwards [shifts, logs, eventually_marks γ b, eventually_matched_centres γ b, eventually_normalized_geometry γ b (show 0 ≤ M * Dl ^ n by positivity) n, lim.eventually_lt_const (lt_min hs₀ (by norm_num : (0 : ℝ) < 1 / 4)),
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with d shifts logs marks cen ⟨hd, geo⟩ small (hd1 : d < 1 / 2)
  refine ⟨hd, hd1.le, ?_⟩
  intro F hF z₀ z hz₀ hz α δ B κ₀ κ G₀ G m₀ m K r1 𝔯₀ fam 𝔯
  have h0 : ‖(0 : IndependentDoublingForces γ b)‖ ≤ d ^ 2 := by rw [norm_zero]; positivity
  have hX : 1 ≤ d⁻¹ := (one_le_inv₀ hd).mpr (by linarith)
  have pole : FilledPole d := FilledPole.of_pos hd
  have edgeTop : filledDoublingA d + 12 ≤ filledDoublingT d + 12 := by have := pole.log_nonneg hd1.le; unfold filledDoublingT; linarith
  obtain ⟨g1, g2, g3⟩ := geo 0 h0
  -- one sheet
  have one (r : Bool) : let s := min (r1 r / 2) (ρ / 2)
      IsPregluingSheetScale d (sheetTau (m r).tF) (mixAngle (m r).θF (m r).θH) (sheetHole B.R (m r).tF) (filledDoublingT d + 12) (4 * C) (max (K r) (max (4 * C / s) (C * (E * d⁻¹ ^ 10)))) s (4 * Λ0) (𝔯 r) := by
    intro s
    let τ : Fin γ ⊕ Fin b → ℝ := sheetTau (m₀ r).tF
    let c := mixAngle (m₀ r).θF (m₀ r).θH
    let Δ := forceShift γ b d F
    let μ := heightDilation τ Δ
    have hr := fam.r1_pos r
    have hs : 0 < s := lt_min (by positivity) (by positivity)
    have M₀ := marks hd 0 h0 z₀ hz₀ _ _ _ (cen hd 0 h0 z₀ hz₀)
    have M' := forceShift_marks hz₀ hz M₀
    have MF := marks hd F hF z hz _ _ _ (cen hd F hF z hz)
    obtain ⟨ap, ed, sm, bd⟩ := shifts F hF z₀ hz₀ τ c M₀
    have c₀ := (cen hd 0 h0 z₀ hz₀).1
    have sum : ∑ j, (‖Δ j‖ + |μ j|) ≤ min s₀ (1 / 4) := by
      refine ((Finset.sum_le_card_nsmul _ _ (2 * (D * d ^ 2)) fun j _ => ?_).trans_eq (by rw [nsmul_eq_mul]; rfl)).trans small.le
      have h1 := mul_le_mul_of_nonneg_left hF hD.le
      linarith [(bd j).1, (bd j).2.1]
    have each (j) : ‖Δ j‖ + |μ j| ≤ 1 / 4 := (Finset.single_le_sum (f := fun j => ‖Δ j‖ + |μ j|) (fun j _ => by positivity) (Finset.mem_univ j)).trans (sum.trans (min_le_right _ _))
    have top (j : Fin γ ⊕ Fin b) : τ j + 1 ≤ filledDoublingT d + 12 := by
      match j with
      | .inl j => exact ((congrArg (· + 1) (c₀ j)).trans_lt (g2 j)).le
      | .inr j => change filledDoublingA d + 1 ≤ _; linarith
    have mov : MovedSheet (filledDoublingA d) (filledDoublingT d + 12) ρ τ c Δ μ := ⟨sm, ap, ed, (sum.trans (min_le_right _ _)).trans (by norm_num), fun j => by linarith [top j]⟩
    have eτ (j : Fin γ ⊕ Fin b) : sheetTau (m r).tF j = τ j + (Δ j).1 := (MF.height j).trans (M'.height j).symm
    have ec (j : Fin γ ⊕ Fin b) : ((mixAngle (m r).θF (m r).θH j : ℝ) : Real.Angle) = ((c j + (Δ j).2 : ℝ) : Real.Angle) := (MF.angle j).trans (M'.angle j).symm
    have H := inv mov (sum.trans (min_le_left _ _))
    have side (m : SheetMarks γ b d) (j : Fin γ ⊕ Fin b) : filledDoublingA d ≤ sheetTau m.tF j := by
      match j with
      | .inl j => exact (m.tF j).2
      | .inr j => exact le_rfl
    have hole (j : Fin γ ⊕ Fin b) : (1 + μ j) * sheetHole B.R (m₀ r).tF j = sheetHole B.R (m r).tF j := by
      have h1 := heightDilation_hole τ Δ j d B.R
      rw [← eτ j] at h1
      exact h1
    have R0 := B.pos
    -- the radius of the holes against `s`
    have sR : 4 * B.R ≤ s := by
      have h1 := (transported_constants (E := E) hK1 (fam.K_le r) hr (fam.r1_inv_le r) hρ hC hE.le hX).1
      have h2 : d⁻¹ ^ n ≤ Dl ^ n * (1 + |Real.log B.R|) ^ n := (pow_le_pow_left₀ (by positivity) logs n).trans_eq (mul_pow _ _ _)
      have h3 : s⁻¹ ≤ M * Dl ^ n * (1 + |Real.log B.R|) ^ n := h1.trans ((mul_le_mul_of_nonneg_left h2 (by linarith)).trans_eq (by ring))
      have h4 : 4 * B.R * s⁻¹ ≤ 1 := (mul_le_mul_of_nonneg_left h3 (by positivity)).trans g3
      rwa [← div_eq_mul_inv, div_le_one hs] at h4
    have hs1 : s ≤ r1 r / 2 := min_le_left _ _
    have hs2 : s ≤ ρ / 2 := min_le_right _ _
    have p0 (j) : 0 < 1 + μ j := by linarith [(mov.factor j).1]
    have ce (j : Fin γ ⊕ Fin b) : (fun p => centreDist (a := filledDoublingA d) (sheetTau (m r).tF j) (mixAngle (m r).θF (m r).θH j) p) = fun p => centreDist (τ j + (Δ j).1) (c j + (Δ j).2) p := by
      funext p
      unfold centreDist
      rw [eτ j]
      exact congrArg (fun x : AddCircle (2 * Real.pi) => √((p.1.val - (τ j + (Δ j).1)) ^ 2 + ‖p.2 - x‖ ^ 2)) (ec j)
    have res := H.pull_scale_moveInv (Sh := sheetHole B.R (m₀ r).tF) (Sh' := sheetHole B.R (m r).tF) (𝔯 := 𝔯₀ r) (s := s) (Lm := E * d⁻¹ ^ 10) (fun j => by rw [← hole j, inv_mul_cancel_left₀ (p0 j).ne'])
      (fun j => ((m r).hole_le B j).trans (by linarith)) (fam.scale r) pole.le hd1.le sm ap hρ hρ1 (fun j => by linarith [each j, abs_nonneg (μ j)]) (fun j => by linarith [each j, norm_nonneg (Δ j)])
      (fun j => rfl) (fun j => rfl) (fun j => (side (m r) j).trans_eq (eτ j)) (side (m₀ r)) (fun j => by linarith [top j]) hC (fam.one_le_K r) hΛ hs hs2 (by linarith) (by linarith) (fam.r1_le r)
      (fun j => by linarith [(m₀ r).hole_le B j]) fun t h1 h2 => (filledDoublingScale_truncated_bound pole hd1.le h1 h2).2.trans_eq (by rw [abs_of_pos hd, one_div])
    refine ⟨fun j p hp hj => ?_, res.ends, fun p hp hj => res.between p hp fun j => (hj j).trans_eq (congrFun (ce j) p), fun p q hp hq => res.lipschitz p q (fun j => (hp j).trans_eq (congrFun (ce j) p)) fun j => (hq j).trans_eq (congrFun (ce j) q)⟩
    have h1 := res.near j p (fun i => (hp i).trans_eq (congrFun (ce i) p)) ((congrFun (ce j) p).symm.trans_le hj)
    rw [← congrFun (ce j) p] at h1
    rw [← eτ j] at h1
    exact h1
  have bds (r : Bool) := transported_constants (E := E) hK1 (fam.K_le r) (fam.r1_pos r) (fam.r1_inv_le r) hρ hC hE.le hX
  have up (r : Bool) : M * d⁻¹ ^ n ≤ M * Dl ^ n * d⁻¹ ^ n := mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by linarith) hDn) (by positivity)
  have K0 (r : Bool) : 1 ≤ max (K r) (max (4 * C / min (r1 r / 2) (ρ / 2)) (C * (E * d⁻¹ ^ 10))) := (fam.one_le_K r).trans (le_max_left _ _)
  refine ⟨fun r p hp => ((one r).pos pole.le hd1.le (by linarith) (by linarith [K0 r]) ((B.sheet (m r)).hole_pos) hp).le, fun r => max (K r) (max (4 * C / min (r1 r / 2) (ρ / 2)) (C * (E * d⁻¹ ^ 10))), fun r => min (r1 r / 2) (ρ / 2),
    ⟨K0, fun r => lt_min (by linarith [fam.r1_pos r]) (by positivity), fun r => (min_le_right _ _).trans (by linarith), fun r => ?_, fun r => ?_, fun r => (bds r).2.trans (up r), fun r => (bds r).1.trans (up r), one⟩⟩
  · refine (bds r).2.trans ?_
    have h2 : d⁻¹ ^ n ≤ Dl ^ n * (1 + |Real.log B.R|) ^ n := (pow_le_pow_left₀ (by positivity) logs n).trans_eq (mul_pow _ _ _)
    exact (mul_le_mul_of_nonneg_left h2 (by linarith)).trans_eq (by ring)
  · exact fam.d_le r


end Steklov.Realization.Analytic
