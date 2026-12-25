module

public import SteklovLean.Realization.Analytic.CutContinuity
public import SteklovLean.Realization.Analytic.MovedCharts

@[expose] public section

/-! **lem:continuity: the conormals at the full cuts of the doubling are continuous in the force.** Near a cut the identification of the sheets is a translation with a dilation, which carries the coordinate `z` of the collar for the force
`0` to that for the force `F`; so the collar charts are the charts of the sheet composed with one map. -/
noncomputable section
open scoped NNReal Topology ContDiff
namespace Steklov.Realization.Analytic
open Holder Neck Set Filter Jets Metric Collar Interface
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.ForceBallField SteklovLean.Realization.Finite.InitialError SteklovLean.Realization.Finite.AnnulusGraph
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
local instance localInstance_d4221cff_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- **Local charts composed with a fixed map** with nonzero Jacobian. -/
theorem IsLocalChart.comp_map {P V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {l : Filter P} {L : P → V} {p₀ : P} {S S' : Set (ℝ × ℝ)} {Y W : P → ℝ × ℝ → ExteriorAmbient} {q₀ : ℝ × ℝ}
    {𝒳 : V × ℝ × ℝ → ExteriorAmbient} {ψ : ℝ × ℝ → ℝ × ℝ} (h : IsLocalChart l L p₀ S Y (ψ q₀) 𝒳) (hψ : ContDiffAt ℝ 3 ψ q₀) (hj : planeJac ψ q₀ ≠ 0) (hS : Tendsto ψ (𝓝[S'] q₀) (𝓝[S] (ψ q₀)))
    (e : ∀ᶠ y : P × ℝ × ℝ in l ×ˢ 𝓝[S'] q₀, W y.1 y.2 = Y y.1 (ψ y.2)) : IsLocalChart l L p₀ S' W q₀ fun x => 𝒳 (x.1, ψ x.2) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨?_, ?_, h3, ?_⟩
  · refine ContDiffAt.comp (L p₀, q₀) (g := 𝒳) (f := fun x : V × ℝ × ℝ => (x.1, ψ x.2)) h1 (contDiffAt_fst.prodMk ?_)
    exact ContDiffAt.comp (L p₀, q₀) (g := ψ) (f := fun x : V × ℝ × ℝ => x.2) hψ contDiffAt_snd
  · have d1 : DifferentiableAt ℝ (fun q => 𝒳 (L p₀, q)) (ψ q₀) :=
      (ContDiffAt.comp (ψ q₀) (g := 𝒳) (f := fun q => (L p₀, q)) h1 (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by norm_num)
    refine lt_of_lt_of_eq ?_ (gdet_comp (Y := fun q => 𝒳 (L p₀, q)) (ψ := ψ) 0 0 d1 (hψ.differentiableAt (by norm_num))).symm
    positivity
  · filter_upwards [e, (tendsto_id.prodMap hS).eventually h4] with y h5 h6 using h5.trans h6

/-- The coordinates of the sheet as a function of the logarithmic polar coordinates at a centre. -/
def polarMark (t θ l R : ℝ) (x : ℝ × ℝ) : ℝ × ℝ := centreMark t θ l ((R : ℂ) * Complex.exp (Jets.planeC x))

theorem polarMark_eq (t θ l R : ℝ) (x : ℝ × ℝ) : polarMark t θ l R x = (t + R * (Real.exp x.1 * Real.cos x.2) / l, θ + R * (Real.exp x.1 * Real.sin x.2) / l) := by
  simp [polarMark, centreMark, Jets.planeC_apply, Complex.exp_re, Complex.exp_im]

theorem polarMark_contDiff (t θ l R : ℝ) : ContDiff ℝ ∞ (polarMark t θ l R) := by
  rw [show polarMark t θ l R = fun x => (t + R * (Real.exp x.1 * Real.cos x.2) / l, θ + R * (Real.exp x.1 * Real.sin x.2) / l) from funext (polarMark_eq t θ l R)]
  fun_prop

theorem polarMark_jac {t θ l R : ℝ} (hl : l ≠ 0) (hR : R ≠ 0) (x : ℝ × ℝ) : planeJac (polarMark t θ l R) x ≠ 0 := by
  have hd := ((polarMark_contDiff t θ l R).differentiable (by simp)) x
  have d1 : HasDerivAt (fun s => polarMark t θ l R (s, x.2)) (R * (Real.exp x.1 * Real.cos x.2) / l, R * (Real.exp x.1 * Real.sin x.2) / l) x.1 := by
    simp only [polarMark_eq]
    exact ((((Real.hasDerivAt_exp x.1).mul_const _).const_mul R).div_const l |>.const_add t).prodMk ((((Real.hasDerivAt_exp x.1).mul_const _).const_mul R).div_const l |>.const_add θ)
  have d2 : HasDerivAt (fun s => polarMark t θ l R (x.1, s)) (R * (Real.exp x.1 * -Real.sin x.2) / l, R * (Real.exp x.1 * Real.cos x.2) / l) x.2 := by
    simp only [polarMark_eq]
    exact ((((Real.hasDerivAt_cos x.2).const_mul _).const_mul R).div_const l |>.const_add t).prodMk ((((Real.hasDerivAt_sin x.2).const_mul _).const_mul R).div_const l |>.const_add θ)
  have e1 : fderiv ℝ (polarMark t θ l R) x (1, 0) = _ := (HasFDerivAt.comp_hasDerivAt (f := fun s => (s, x.2)) x.1 hd.hasFDerivAt ((hasDerivAt_id x.1).prodMk (hasDerivAt_const x.1 x.2))).unique d1
  have e2 : fderiv ℝ (polarMark t θ l R) x (0, 1) = _ := (HasFDerivAt.comp_hasDerivAt (f := fun s => (x.1, s)) x.2 hd.hasFDerivAt ((hasDerivAt_const x.2 x.1).prodMk (hasDerivAt_id x.2))).unique d2
  unfold planeJac
  rw [e1, e2]
  have h : R * (Real.exp x.1 * Real.cos x.2) / l * (R * (Real.exp x.1 * Real.cos x.2) / l) - R * (Real.exp x.1 * Real.sin x.2) / l * (R * (Real.exp x.1 * -Real.sin x.2) / l) = (R * Real.exp x.1 / l) ^ 2 := by
    have := Real.sin_sq_add_cos_sq x.2
    calc _ = (R * Real.exp x.1 / l) ^ 2 * (Real.sin x.2 ^ 2 + Real.cos x.2 ^ 2) := by ring
      _ = _ := by rw [this, mul_one]
  dsimp only
  rw [h]
  positivity

theorem centreCoord_centreMark {t θ l : ℝ} (hl : 0 < l) {z : ℂ} (hz : ‖z‖ < Real.pi * l) : centreCoord t θ l (centreMark t θ l z) = z := by
  have h : |z.im / l| < Real.pi := by
    rw [abs_div, abs_of_pos hl, div_lt_iff₀ hl]
    exact (Complex.abs_im_le_norm z).trans_lt hz
  unfold centreCoord centreMark
  dsimp only
  rw [add_sub_cancel_left, add_sub_cancel_left, wrap_of_abs_lt h]
  exact Complex.ext (mul_div_cancel₀ _ hl.ne') (mul_div_cancel₀ _ hl.ne')

theorem holeDist_centreMark {t θ l : ℝ} (hl : 0 < l) {z : ℂ} (hz : ‖z‖ < Real.pi * l) : holeDist t θ (centreMark t θ l z) = ‖z‖ / l := by
  rw [eq_div_iff hl.ne', mul_comm, ← norm_centreCoord hl, centreCoord_centreMark hl hz]

/-- **Near a centre the identification of the sheets carries the coordinate of the collar to that of the moved centre.** -/
theorem moveMap_centreMark {ι : Type*} [Fintype ι] {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1 / 4) {τ c : ι → ℝ} {Δ : ι → ℝ × ℝ} {μ : ι → ℝ} (ha : MovesApart ρ τ c) (j : ι) {l l' : ℝ} (hl : 0 < l) (e : (1 + μ j) * (1 / l) = 1 / l')
    {z : ℂ} (hz : ‖z‖ ≤ ρ * l) : moveMap ρ τ c Δ μ (centreMark (τ j) (c j) l z) = centreMark (τ j + (Δ j).1) (c j + (Δ j).2) l' z := by
  have hz' : ‖z‖ < Real.pi * l := hz.trans_lt (mul_lt_mul_of_pos_right (by linarith [Real.pi_gt_three]) hl)
  have h : |z.im / l| < Real.pi := by
    rw [abs_div, abs_of_pos hl, div_lt_iff₀ hl]
    exact (Complex.abs_im_le_norm z).trans_lt hz'
  rw [moveMap_near hρ _ _ ha j (by rw [holeDist_centreMark hl hz', div_le_iff₀ hl]; exact hz)]
  have e' (x : ℝ) : x / l' = (1 + μ j) * (x / l) := by
    rw [div_eq_mul_one_div x l', ← e]
    ring
  unfold centred centreMark
  dsimp only
  rw [add_sub_cancel_left, add_sub_cancel_left, wrap_of_abs_lt h, e', e']
  ext <;> simp <;> ring

section
variable {γ b : ℕ} [NeZero γ] [NeZero b]

/-- `X` is glued from the outer sheet `i` for the force `F` and the collar charts `Z`. -/
def HasCollars (d : ℝ) (i : Fin 2) (F : IndependentDoublingForces γ b) (X : ℝ × ℝ → ExteriorAmbient) (Z : Fin γ ⊕ Fin b → ℂ → ExteriorAmbient) : Prop :=
  ∃ z : AdmissibleCriticalDoublingCoordinates γ b d, z.val = input γ b (branchRadius γ b) d F ∧
    let A := ForceBallField.referenceData γ b d z
    X = gluedChart (5 / 2 * Real.sqrt (referenceWaist γ b d)) (sheetTau (β := b) (matchedHeights A)) (mixAngle (matchedFullAngles A) (matchedHalfAngles A))
      (fun j => annulusRadius (realizationCriticalParameter d) (sheetTau (β := b) (matchedHeights A) j)) (doublingOuter d (referenceWaist γ b d) A i) Z


/-- The holes are small against `ρ`, and the full centres are away from the edge. -/
theorem eventually_small_holes (γ b : ℕ) [NeZero γ] [NeZero b] {ρ : ℝ} (hρ : 0 < ρ) : ∀ᶠ d : ℝ in 𝓝[>] 0, 0 < realizationCriticalParameter d ∧ realizationCriticalParameter d < 1 ∧
    4 * (5 / 2 * Real.sqrt (referenceWaist γ b d)) ≤ ρ ∧ ∀ F : IndependentDoublingForces γ b, ‖F‖ ≤ d ^ 2 → ∀ z : AdmissibleCriticalDoublingCoordinates γ b d, z.val = input γ b (branchRadius γ b) d F →
      (∀ j, filledDoublingA d + 1 ≤ (matchedHeights (referenceData γ b d z) j).val) ∧ ∀ j, 1 / 2 ≤ annulusRadius (realizationCriticalParameter d) (sheetTau (β := b) (matchedHeights (referenceData γ b d z)) j) := by
  filter_upwards [eventually_normalized_geometry γ b (B := 1 / ρ) (by positivity) 0, eventually_matched_centres γ b, self_mem_nhdsWithin, (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 2)).filter_mono nhdsWithin_le_nhds]
    with d ⟨_, geo⟩ cen hd hd1
  change 0 < d at hd
  obtain ⟨c0, c1⟩ : realizationCriticalParameter d ∈ Ioo (0 : ℝ) 1 := realizationCriticalParameter_mem_Ioo ⟨hd, by linarith⟩
  have h0 : ‖(0 : IndependentDoublingForces γ b)‖ ≤ d ^ 2 := by rw [norm_zero]; positivity
  refine ⟨c0, c1, ?_, fun F hF z hz => ⟨fun j => ((geo F hF).1 j).trans_eq ((cen hd F hF z hz).1 j).symm, fun j => ?_⟩⟩
  · have h : 4 * (5 / 2 * Real.sqrt (referenceWaist γ b d)) * (1 / ρ * (1 + |Real.log (5 / 2 * Real.sqrt (referenceWaist γ b d))|) ^ 0) ≤ 1 := (geo 0 h0).2.2
    rwa [pow_zero, mul_one, mul_one_div, div_le_one hρ] at h
  · exact Jets.radius_half (realizationCriticalParameter_ge_half hd1.le) c1 (((matched_marks _).height j).symm ▸ (seamPole _ _).1.2)

/-- **The collar charts for the force `F` are the chart of the sheet on the sheet of the force `0`**, composed with the coordinate of the collar for the force `0`. -/
theorem doubling_collar_chart (γ b : ℕ) [NeZero γ] [NeZero b] {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1 / 4) : ∀ᶠ d : ℝ in 𝓝[>] 0,
    let R := 5 / 2 * Real.sqrt (referenceWaist γ b d)
    ∀ z₀ : AdmissibleCriticalDoublingCoordinates γ b d, z₀.val = input γ b (branchRadius γ b) d 0 →
      let τ := sheetTau (β := b) (matchedHeights (referenceData γ b d z₀))
      let c := mixAngle (matchedFullAngles (referenceData γ b d z₀)) (matchedHalfAngles (referenceData γ b d z₀))
      ForceMoves γ b d ρ τ c → ∀ F ∈ closedBall (0 : IndependentDoublingForces γ b) (d ^ 2), ∀ i X Z, HasCollars d i F X Z → ∀ j (z : ℂ), ‖z‖ < 37 / 20 * R →
        Z j z = X (moveMap ρ τ c (forceShift γ b d F) (heightDilation τ (forceShift γ b d F)) (centreMark (τ j) (c j) (annulusRadius (realizationCriticalParameter d) (τ j)) z)) := by
  obtain ⟨_, -, cmp⟩ := doubling_chart_comparison γ b (α := 0) (δ := 0) (C₁ := 0) le_rfl zero_le_one le_rfl one_pos le_rfl
  filter_upwards [cmp, eventually_small_holes γ b hρ, self_mem_nhdsWithin] with d cmp ⟨hu, hu1, small, geo⟩ hd
  change 0 < d at hd
  intro R z₀ hz₀ τ c mv F hF i X Z hX j z hz
  have hF' := mem_closedBall_zero_iff.mp hF
  have h0 : ‖(0 : IndependentDoublingForces γ b)‖ ≤ d ^ 2 := by rw [norm_zero]; positivity
  obtain ⟨z', hz', e⟩ := hX
  set A := referenceData γ b d z'
  have M := matched_marks A
  have M' := forceShift_marks hz₀ hz' (matched_marks (referenceData γ b d z₀))
  have e1 : sheetTau (β := b) (matchedHeights A) j = τ j + (forceShift γ b d F j).1 := (M.height j).trans (M'.height j).symm
  have e2 : ((mixAngle (matchedFullAngles A) (matchedHalfAngles A) j : ℝ) : Real.Angle) = ((c j + (forceShift γ b d F j).2 : ℝ) : Real.Angle) := (M.angle j).trans (M'.angle j).symm
  have l0 := (geo 0 h0 z₀ hz₀).2 j
  have l1 := (geo F hF' z' hz').2 j
  have R4 : 4 * R ≤ ρ := small
  have hzρ : ‖z‖ ≤ ρ * annulusRadius (realizationCriticalParameter d) (τ j) := by
    have : ρ * (1 / 2) ≤ ρ * annulusRadius (realizationCriticalParameter d) (τ j) := mul_le_mul_of_nonneg_left l0 hρ.le
    linarith
  have mm : moveMap ρ τ c (forceShift γ b d F) (heightDilation τ (forceShift γ b d F)) (centreMark (τ j) (c j) (annulusRadius (realizationCriticalParameter d) (τ j)) z) =
      centreMark (τ j + (forceShift γ b d F j).1) (c j + (forceShift γ b d F j).2) (annulusRadius (realizationCriticalParameter d) (τ j + (forceShift γ b d F j).1)) z :=
    moveMap_centreMark hρ hρ1 mv.apart j (lt_of_lt_of_le one_half_pos l0) (heightDilation_hole τ (forceShift γ b d F) j d 1) hzρ
  rw [e, mm]
  have k : centreCoord (sheetTau (β := b) (matchedHeights A) j) (mixAngle (matchedFullAngles A) (matchedHalfAngles A) j) (annulusRadius (realizationCriticalParameter d) (sheetTau (β := b) (matchedHeights A) j))
      (centreMark (τ j + (forceShift γ b d F j).1) (c j + (forceShift γ b d F j).2) (annulusRadius (realizationCriticalParameter d) (τ j + (forceShift γ b d F j).1)) z) = z := by
    rw [centreCoord_angle e2, e1]
    rw [e1] at l1
    refine centreCoord_centreMark (by linarith) (lt_of_lt_of_le hz ?_)
    nlinarith [Real.pi_gt_three]
  have ap := (cmp F hF' z' hz' i _ _ _ M).1
  have g := gluedChart_near (O := doublingOuter d (referenceWaist γ b d) A i) (Z := Z) ap (j := j) (by rw [k]; exact hz)
  rw [k] at g
  exact g.symm
end

theorem norm_polar (R : ℝ) (hR : 0 < R) (x : ℝ × ℝ) : ‖(R : ℂ) * Complex.exp (Jets.planeC x)‖ = R * Real.exp x.1 := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR, Complex.norm_exp, Jets.planeC_apply]

/-- **The collar charts near a cut are local charts**, at every point of the cut `ρ = 0` that lies on the closed half-plane; `S'` is a set of coordinates that is mapped to the half-plane near the point. -/
theorem doubling_cut_local_chart (γ b : ℕ) [NeZero γ] [NeZero b] {C ρ : ℝ} (hC : 0 < C) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1 / 4) : ∀ᶠ d : ℝ in 𝓝[>] 0,
    let u := realizationCriticalParameter d
    let R := 5 / 2 * Real.sqrt (referenceWaist γ b d)
    ∃ (hu : 0 < u) (hu1 : u < 1), ∀ z₀ : AdmissibleCriticalDoublingCoordinates γ b d, z₀.val = input γ b (branchRadius γ b) d 0 →
      let τ := sheetTau (β := b) (matchedHeights (referenceData γ b d z₀))
      let c := mixAngle (matchedFullAngles (referenceData γ b d z₀)) (matchedHalfAngles (referenceData γ b d z₀))
      ForceMoves γ b d ρ τ c → ∀ (r : Bool) (Y : IndependentDoublingForces γ b → ℝ × ℝ → ExteriorAmbient) (Z : IndependentDoublingForces γ b → Fin γ ⊕ Fin b → ℂ → ExteriorAmbient),
        (∀ F ∈ closedBall 0 (d ^ 2), IsGluedSheet hu hu1 r C F (Y F)) → (∀ F ∈ closedBall 0 (d ^ 2), HasCollars d (sideSheet (endSign r)) F (Y F) (Z F)) →
          ∀ F₀ ∈ closedBall (0 : IndependentDoublingForces γ b) (d ^ 2), ∀ (j : Fin γ ⊕ Fin b) (x : ℝ) (S' : Set (ℝ × ℝ)), let ψ := polarMark (τ j) (c j) (annulusRadius u (τ j)) R
            Real.artanh u ≤ (ψ (0, x)).1 → (∀ᶠ q in 𝓝[S'] (0, x), Real.artanh u ≤ (ψ q).1) →
              ∃ 𝒳, IsLocalChart (𝓝[closedBall 0 (d ^ 2)] F₀) (fun F => (referenceLift γ b d F, forceShift γ b d F, heightDilation τ (forceShift γ b d F))) F₀ S' (fun F => cutChart R (Z F j)) (0, x) 𝒳 := by
  filter_upwards [doubling_moved_sheet_local_chart γ b hC hρ hρ1, doubling_collar_chart γ b hρ hρ1, eventually_small_holes γ b hρ, self_mem_nhdsWithin] with d loc col ⟨_, _, small, geo⟩ hd
  change 0 < d at hd
  intro u R
  obtain ⟨hu, hu1, loc⟩ := loc
  refine ⟨hu, hu1, fun z₀ hz₀ => ?_⟩
  intro τ c mv r Y Z hY hZ F₀ hF₀ j x S' ψ edge half
  have h0' : ‖(0 : IndependentDoublingForces γ b)‖ ≤ d ^ 2 := by rw [norm_zero]; positivity
  have R0 : 0 < R := mul_pos (by norm_num) (Real.sqrt_pos.mpr (referenceWaist_pos (γ := γ) (b := b) d))
  have R4 : 4 * R ≤ ρ := small
  let l := fun i => annulusRadius u (τ i)
  have l2 (i) : 1 / 2 ≤ l i := (geo 0 h0' z₀ hz₀).2 i
  have l0 (i) : 0 < l i := lt_of_lt_of_le one_half_pos (l2 i)
  have hole (i) : R / l i ≤ ρ / 2 := by
    rw [div_le_iff₀ (l0 i)]
    have := mul_le_mul_of_nonneg_left (l2 i) (by positivity : 0 ≤ ρ / 2)
    linarith
  have dist : holeDist (τ j) (c j) (ψ (0, x)) = R / l j := by
    have n := norm_polar R R0 (0, x)
    rw [Real.exp_zero, mul_one] at n
    refine (holeDist_centreMark (l0 _) ?_).trans (by rw [n])
    rw [n]
    nlinarith [Real.pi_gt_three, l2 j]
  have mem : ψ (0, x) ∈ closedSheet (Real.artanh u) τ c fun i => R / l i := by
    refine ⟨edge, fun i => ?_⟩
    by_cases h : i = j
    · rw [h, dist]
    · have := mv.apart j i (Ne.symm h) (ψ (0, x)) (by rw [dist]; linarith [hole j])
      change R / l i ≤ _
      linarith [hole i]
  obtain ⟨𝒴, h𝒴⟩ := loc z₀ hz₀ mv F₀ hF₀ r (ψ (0, x)) mem
  refine ⟨_, (h𝒴 Y hY).comp_map (ψ := ψ) ((polarMark_contDiff _ _ _ _).of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt (polarMark_jac (l0 _).ne' R0.ne' _) ?_ ?_⟩
  · exact tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ((polarMark_contDiff _ _ _ _).continuous.continuousAt.mono_left nhdsWithin_le_nhds) half
  · have near : ∀ᶠ y : ℝ × ℝ in 𝓝[S'] (0, x), Real.exp y.1 < 37 / 20 :=
      nhdsWithin_le_nhds ((Real.continuous_exp.comp continuous_fst).continuousAt.eventually (gt_mem_nhds (by simp; norm_num)))
    filter_upwards [tendsto_fst.eventually (self_mem_nhdsWithin (s := closedBall 0 (d ^ 2)) (a := F₀)), tendsto_snd.eventually near] with y hy1 hy2
    refine col z₀ hz₀ mv y.1 hy1 _ (Y y.1) (Z y.1) (hZ y.1 hy1) j _ ?_
    rw [norm_polar _ R0]
    change R * _ < 37 / 20 * R
    nlinarith

/-- **lem:continuity, the conormals at the full cuts of the doubling.** On the sheet of the force `0` the difference of prop:operator at a full cut exists for all forces of the ball if it exists for the force `0`, and is continuous in the
force in the operator norm. `Z F` are the collar charts of the glued sheet `Y F`. -/
theorem doubling_full_cut_continuous (γ b : ℕ) [NeZero γ] [NeZero b] {α : ℝ≥0} (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) ≤ 1) (δ : ℝ) {C ρ : ℝ} (hC : 0 < C) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1 / 4) :
    ∀ᶠ d : ℝ in 𝓝[>] 0, ∃ (hd : 0 < d) (hd1 : d ≤ 1 / 2) (hu : 0 < realizationCriticalParameter d) (hu1 : realizationCriticalParameter d < 1),
      ∀ z₀ : AdmissibleCriticalDoublingCoordinates γ b d, z₀.val = input γ b (branchRadius γ b) d 0 → ∀ κ G,
        let m₀ := doublingSheetMarks z₀ κ G
        let B := doublingSheetBase γ b hd hd1 α δ
        let τ := sheetTau m₀.tF
        let c := mixAngle m₀.θF m₀.θH
        ForceMoves γ b d ρ τ c → ∀ {K : ℝ}, SheetHeightRadii τ c (sheetHole B.R m₀.tF) κ K → ∀ (r : Bool) (Y : IndependentDoublingForces γ b → ℝ × ℝ → ExteriorAmbient)
          (Z : IndependentDoublingForces γ b → Fin γ ⊕ Fin b → ℂ → ExteriorAmbient), (∀ F ∈ closedBall 0 (d ^ 2), IsGluedSheet hu hu1 r C F (Y F)) →
          (∀ F ∈ closedBall 0 (d ^ 2), HasCollars d (sideSheet (endSign r)) F (Y F) (Z F)) → ∀ (j : Fin γ) (L₀ : (B.sheet m₀).Space →L[ℝ] CircleC1Jet α),
            IsFullFlatDifference (B.sheet m₀) (m₀.tF j).val (m₀.θF j) (filledDoublingScale d (m₀.tF j).val) B.R (cutChart B.R (Z 0 (.inl j))) L₀ →
              ∃ L : IndependentDoublingForces γ b → (B.sheet m₀).Space →L[ℝ] CircleC1Jet α, L 0 = L₀ ∧ ContinuousOn L (closedBall 0 (d ^ 2)) ∧
                ∀ F ∈ closedBall 0 (d ^ 2), IsFullFlatDifference (B.sheet m₀) (m₀.tF j).val (m₀.θF j) (filledDoublingScale d (m₀.tF j).val) B.R (cutChart B.R (Z F (.inl j))) (L F) := by
  filter_upwards [doubling_cut_local_chart γ b hC hρ hρ1, eventually_small_holes γ b hρ, forceShift_continuousOn γ b, referenceLift_continuousOn γ b, self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 2)).filter_mono nhdsWithin_le_nhds] with d loc ⟨_, _, small, geo⟩ cs cl hd hd1
  change 0 < d at hd
  obtain ⟨hu, hu1, loc⟩ := loc
  refine ⟨hd, hd1.le, hu, hu1, fun z₀ hz₀ κ G => ?_⟩
  intro m₀ B τ c mv K hr r Y Z hY hZ j L₀ hL₀
  have h0' : ‖(0 : IndependentDoublingForces γ b)‖ ≤ d ^ 2 := by rw [norm_zero]; positivity
  have h0 : (0 : IndependentDoublingForces γ b) ∈ closedBall (0 : IndependentDoublingForces γ b) (d ^ 2) := mem_closedBall_zero_iff.mpr h0'
  obtain ⟨far, rad⟩ := geo 0 h0' z₀ hz₀
  have R0 : 0 < B.R := B.pos
  have R4 : 4 * B.R ≤ ρ := small
  have lc (F₀) (hF₀ : F₀ ∈ closedBall (0 : IndependentDoublingForces γ b) (d ^ 2)) (x : ℝ) : ∃ 𝒳, IsLocalChart (𝓝[closedBall 0 (d ^ 2)] F₀)
      (fun F => (referenceLift γ b d F, forceShift γ b d F, heightDilation τ (forceShift γ b d F))) F₀ univ (fun F => cutChart B.R (Z F (.inl j))) (0, x) 𝒳 := by
    have edge : Real.artanh (realizationCriticalParameter d) < (polarMark (τ (.inl j)) (c (.inl j)) (annulusRadius (realizationCriticalParameter d) (τ (.inl j))) B.R (0, x)).1 := by
      have l2 : 1 / 2 ≤ annulusRadius (realizationCriticalParameter d) (τ (.inl j)) := rad (.inl j)
      have h2 : Real.artanh (realizationCriticalParameter d) + 1 ≤ τ (.inl j) := far j
      have h3 : |B.R * (Real.exp 0 * Real.cos x) / annulusRadius (realizationCriticalParameter d) (τ (.inl j))| ≤ 1 / 2 := by
        rw [Real.exp_zero, one_mul, abs_div, abs_mul, abs_of_pos R0, abs_of_pos (lt_of_lt_of_le one_half_pos l2), div_le_iff₀ (lt_of_lt_of_le one_half_pos l2)]
        have := mul_le_mul_of_nonneg_left (Real.abs_cos_le_one x) R0.le
        linarith
      rw [polarMark_eq]
      linarith [(abs_le.mp h3).1]
    refine loc z₀ hz₀ mv r Y Z hY hZ F₀ hF₀ (.inl j) x univ edge.le ?_
    rw [nhdsWithin_univ]
    exact ((continuous_fst.comp (polarMark_contDiff _ _ _ _).continuous).tendsto _).eventually (Ici_mem_nhds edge)
  obtain ⟨L, hL, hL'⟩ := SheetHeightData.exists_continuous_full_cut (H := B.sheet m₀) (convex_closedBall (0 : IndependentDoublingForces γ b) (d ^ 2)).isPreconnected hα hα1 far hr j (cl.prodMk (cs τ))
    (W := fun F => cutChart B.R (Z F (.inl j))) (fun F ρ φ => by
      have h : Jets.planeC (ρ, φ + 2 * Real.pi) = Jets.planeC (ρ, φ) + 2 * Real.pi * Complex.I := by refine Complex.ext ?_ ?_ <;> simp [Jets.planeC_apply]
      simp only [cutChart]
      rw [h, Complex.exp_periodic]) lc h0 hL₀
  exact ⟨L, SheetHeightData.fullFlatDifference_unique (H := B.sheet m₀) hα hα1 far hr j (hL' 0 h0) hL₀, hL, hL'⟩


end Steklov.Realization.Analytic
