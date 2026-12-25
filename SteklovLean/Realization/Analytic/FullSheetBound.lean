module

public import SteklovLean.Realization.Analytic.DoublingSheetOperator
public import SteklovLean.Realization.Analytic.FullBase
public import SteklovLean.Realization.Finite.DoublingSheetWindow
public import SteklovLean.Realization.Finite.InitialDoublingInner
public import SteklovLean.Realization.Finite.InitialHalfDone

@[expose] public section

/-! **prop:operator, the heights of the outer sheets on the ring of a full centre.** `full_ring_region`: the points with marked coordinate `s w`, `1/2 < |w| < 2`, have chord distance at least
`s/(6λ)` from all centres, where `λ` is the radius of the catenoid at the centre. `full_height_ring`: the height of an outer sheet, as a function of `w`, is bounded by `C τ |log τ|` in `C³`,
uniformly for `√τ ≤ s ≤ 4 √τ`. -/
noncomputable section
open Set Metric Filter Topology Function
open scoped ContDiff
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.ScaledHolder SteklovLean.Realization.Finite.BridgeTail
open SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.InitialError SteklovLean.Realization.Finite.AnnulusGraph
open SteklovLean.Realization.Finite.ForceBallField SteklovLean.Realization.Finite.StackOuter SteklovLean.Realization.Finite.FieldChord
namespace Steklov.Realization.Analytic.Collar
open Jets
open SteklovLean.FraserSargentProperEmbedding (HalfCylinder)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option autoImplicit false

local notation "Plane" => ℝ × ℝ

/-- The point of the strip with marked coordinate `y` at the centre `p`. -/
def markStrip {c : ℝ} (p : HalfCylinder (Real.artanh c)) (y : ℂ) : Plane := (p.1 + y.re / annulusRadius c p.1, Real.Angle.toReal p.2 + y.im / annulusRadius c p.1)

theorem markStrip_coordinates {c : ℝ} (hc : 0 < c) (hc1 : c < 1) (p : HalfCylinder (Real.artanh c)) (hp : Real.artanh c + 1 ≤ (p.1 : ℝ)) (h12 : 12 ≤ annulusRadius c p.1) {y : ℂ} (hy : ‖y‖ ≤ 1) :
    Real.artanh c ≤ (markStrip p y).1 ∧ cylinderPoleCoordinates p (cylinderPoint (Real.artanh c) (markStrip p y)) = (y.re / annulusRadius c p.1, y.im / annulusRadius c p.1) ∧
      fullMark p (cylinderPoint (Real.artanh c) (markStrip p y)) = y := by
  have l0 : 0 < annulusRadius c p.1 := by linarith
  have a1 : |y.re / annulusRadius c p.1| ≤ 1 := by rw [abs_div, abs_of_pos l0, div_le_one l0]; linarith [Complex.abs_re_le_norm y]
  have a2 : |y.im / annulusRadius c p.1| ≤ 1 := by rw [abs_div, abs_of_pos l0, div_le_one l0]; linarith [Complex.abs_im_le_norm y]
  have h1 : Real.artanh c ≤ (markStrip p y).1 := by change _ ≤ (p.1 : ℝ) + _; linarith [(abs_le.mp a1).1]
  have h2 : cylinderPoleCoordinates p (cylinderPoint (Real.artanh c) (markStrip p y)) = (y.re / annulusRadius c p.1, y.im / annulusRadius c p.1) := by
    rw [cylinderPoint_eq h1]
    refine Prod.ext (add_sub_cancel_left _ _) ?_
    let φ : Real.Angle := p.2
    change Real.Angle.toReal (((Real.Angle.toReal φ + y.im / annulusRadius c p.1 : ℝ) : Real.Angle) - φ) = _
    rw [Real.Angle.coe_add, Real.Angle.coe_toReal, add_sub_cancel_left, Real.Angle.toReal_coe_eq_self_iff]
    have := Real.pi_gt_three
    constructor <;> linarith [(abs_le.mp a2).1, (abs_le.mp a2).2]
  refine ⟨h1, h2, ?_⟩
  unfold fullMark
  rw [h2]
  exact Complex.ext (mul_div_cancel₀ _ l0.ne') (mul_div_cancel₀ _ l0.ne')

variable {U V : Type} [Fintype U] [Fintype V]

omit [Fintype U] [Fintype V] in
/-- The ring of a full centre keeps the chord distance `s/(6λ)` from all centres. -/
theorem full_ring_region {d ε : ℝ} (hd : 0 < d) (hd1 : d < 1) (A : FiniteDoublingData (realizationCriticalParameter d) U V) (gap : seamGap A ε) (j : U)
    (hp : Real.artanh (realizationCriticalParameter d) + 1 ≤ ((A.fullPole j).val.1 : ℝ)) (h12 : 12 ≤ annulusRadius (realizationCriticalParameter d) (A.fullPole j).val.1)
    {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1 / 2) (hsε : s ≤ ε) {y : ℂ} (y1 : s / 2 < ‖y‖) (y2 : ‖y‖ < 2 * s) :
    markStrip (A.fullPole j).val y ∈ chordRegion A (s / (6 * annulusRadius (realizationCriticalParameter d) (A.fullPole j).val.1)) := by
  obtain ⟨c0, c1⟩ : realizationCriticalParameter d ∈ Ioo (0 : ℝ) 1 := realizationCriticalParameter_mem_Ioo ⟨hd, hd1⟩
  let p := (A.fullPole j).val
  let l := annulusRadius (realizationCriticalParameter d) p.1
  have l12 : 12 ≤ l := h12
  have l0 : 0 < l := by linarith
  obtain ⟨m1, m2, -⟩ := markStrip_coordinates c0 c1 p hp h12 (y := y) (by linarith)
  have flat : cylinderFlatPoleRadius p (cylinderPoint (Real.artanh (realizationCriticalParameter d)) (markStrip p y)) = ‖y‖ / l := by
    unfold cylinderFlatPoleRadius
    rw [m2, show (y.re / annulusRadius (realizationCriticalParameter d) p.1) ^ 2 + (y.im / annulusRadius (realizationCriticalParameter d) p.1) ^ 2 = (‖y‖ / l) ^ 2 by
      rw [div_pow, div_pow, div_pow, Complex.sq_norm, Complex.normSq_apply]; simp only [l]; ring]
    exact Real.sqrt_sq (by positivity)
  have low := cylinderPoleChordSeparation_ge_flatRadius_div_three p (cylinderPoint (Real.artanh (realizationCriticalParameter d)) (markStrip p y))
  have up := cylinderPoleChordSeparation_le_sqrt_two_mul_flatRadius p (cylinderPoint (Real.artanh (realizationCriticalParameter d)) (markStrip p y))
  rw [flat] at low up
  have s2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have u1 : ‖y‖ / l ≤ s / 6 := by rw [div_le_iff₀ l0]; nlinarith
  have u2 : cylinderPoleChordSeparation p (cylinderPoint (Real.artanh (realizationCriticalParameter d)) (markStrip p y)) ≤ s / 3 :=
    up.trans ((mul_le_mul_of_nonneg_right s2 (by positivity)).trans (by linarith))
  have sm : s / (6 * l) ≤ s / 72 := div_le_div_of_nonneg_left hs.le (by norm_num) (by linarith)
  refine ⟨m1, ?_, fun e => ?_⟩
  · have h1 := gap.1 (.inl j)
    change (p.1 : ℝ) ≤ _ at h1
    change (p.1 : ℝ) + y.re / l ≤ _
    have : y.re / l ≤ ‖y‖ / l := div_le_div_of_nonneg_right (Complex.re_le_norm y) l0.le
    linarith
  · rcases eq_or_ne e (.inl j) with rfl | hne
    · refine le_trans ?_ low
      rw [show s / (6 * l) = s / 2 / l / 3 by field_simp; norm_num]
      exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right y1.le l0.le) (by norm_num)
    · have h1 := gap.2 e (.inl j) hne
      have h2 := cylinder_chord_triangle (seamPole A e) (seamPole A (.inl j)) (cylinderPoint (Real.artanh (realizationCriticalParameter d)) (markStrip p y))
      change _ ≤ 3 * (_ + cylinderPoleChordSeparation p _) at h2
      linarith

/-- The radius of the catenoid at the full centres grows at most like an exponential of `1/d`. -/
theorem full_radius_log {d t : ℝ} (hd : 0 < d) (hd1 : d < 1 / 2) (h1 : 1 ≤ annulusRadius (realizationCriticalParameter d) t) (ht0 : 0 ≤ t) (ht : t ≤ realizationCriticalHeight d + 1) :
    Real.log (annulusRadius (realizationCriticalParameter d) t) ≤ 14 * d⁻¹ := by
  obtain ⟨c0, c1⟩ : realizationCriticalParameter d ∈ Ioo (0 : ℝ) 1 := realizationCriticalParameter_mem_Ioo ⟨hd, by linarith⟩
  have u3 : realizationCriticalParameter d ≤ 3 / 4 := by
    have : realizationCriticalParameter d ^ 2 = (1 - d) / 2 := Real.sq_sqrt (by linarith)
    nlinarith
  have at3 : Real.artanh (realizationCriticalParameter d) ≤ 2 := by
    unfold Real.artanh
    have hq : (1 + realizationCriticalParameter d) / (1 - realizationCriticalParameter d) ≤ 9 := by rw [div_le_iff₀ (by linarith)]; linarith
    have hq0 : 0 < (1 + realizationCriticalParameter d) / (1 - realizationCriticalParameter d) := div_pos (by linarith) (by linarith)
    have hs : Real.sqrt ((1 + realizationCriticalParameter d) / (1 - realizationCriticalParameter d)) ≤ 3 := Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
    linarith [Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hq0)]
  have d2 : 2 ≤ d⁻¹ := by rw [le_inv_comm₀ (by norm_num) hd]; linarith
  have lg : Real.log (1 / d) ≤ d⁻¹ := by
    have := Real.log_le_sub_one_of_pos (show 0 < 1 / d by positivity)
    rw [one_div] at this ⊢; linarith
  have n1 := neckScale_le_one c0 c1
  have n0 := neckScale_pos c0 c1
  have hle : annulusRadius (realizationCriticalParameter d) t ≤ Real.exp t := by
    unfold annulusRadius
    refine (mul_le_of_le_one_left (Real.cosh_pos t).le n1).trans ?_
    rw [Real.cosh_eq]
    linarith [Real.exp_le_exp.mpr (show -t ≤ t by linarith)]
  have := Real.log_le_log (by linarith) hle
  rw [Real.log_exp] at this
  unfold realizationCriticalHeight at ht
  linarith

/-- **The heights of the outer sheets on the ring of a full centre**, in the marked coordinate of the centre. -/
theorem full_height_ring (γ b : ℕ) [NeZero γ] [NeZero b] : ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ F : IndependentDoublingForces γ b, ‖F‖ ≤ d ^ 2 →
    ∀ z : AdmissibleCriticalDoublingCoordinates γ b d, z.val = input γ b (branchRadius γ b) d F →
      let c := realizationCriticalParameter d
      let A := referenceData γ b d z
      let τ := referenceWaist γ b d
      ∀ (i : Fin 2) (j : ZMod γ) (s : ℝ), Real.sqrt τ ≤ s → s ≤ 4 * Real.sqrt τ →
        let f := fun w : ℂ => doublingSheets τ d A i (cylinderPoint (Real.artanh c) (markStrip (A.fullPole j).val (s • w)))
        ContDiffOn ℝ 3 f (unitRing false) ∧ ∀ k ≤ 3, ∀ w ∈ unitRing false, ‖iteratedFDerivWithin ℝ k f (unitRing false) w‖ ≤ C * (τ * |Real.log τ|) := by
  obtain ⟨C₁, hC₁, bound⟩ := doubling_height_bound (I := ZMod γ) (J := ZMod b)
  obtain ⟨L, hL, win⟩ := matched_normal_window γ b one_pos one_pos
  obtain ⟨ε, hε, -, seam⟩ := matched_seam_gap γ b
  have gp := half_pos (doublingSourceGamma_pos γ b)
  let G := doublingSourceGamma γ b / 2
  have hG : 0 < G := gp
  refine ⟨216 * (C₁ * ((1 + 3 * L) * (15 / G + 6))), by positivity, ?_⟩
  filter_upwards [bound, win, seam, matched_centres γ b, full_centres_far 1, waist_eventually gp (root_log_small (show 0 < min (ε / 4) (1 / 8) by positivity)),
    self_mem_nhdsWithin, (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 2)).filter_mono nhdsWithin_le_nhds]
    with d bound win seam cen far small hd hd1 F hF z hz c A τ i j s s1 s2 f
  change 0 < d at hd
  have ht : 0 < τ := finiteDoublingWaistScale_pos _ _
  have hρ : 0 < Real.sqrt τ := Real.sqrt_pos.mpr ht
  obtain ⟨hv, w1, w2, w3, hp, -⟩ := win F hF z hz
  obtain ⟨sm, -, lg1⟩ := small _ hv
  change Real.sqrt τ ≤ _ at sm
  change 1 ≤ |Real.log τ| at lg1
  obtain ⟨sm1, sm2⟩ := le_min_iff.mp sm
  have low : d⁻¹ ≤ |Real.log τ| / G := (waist_log_lower hG hd hv).2
  obtain ⟨gap, -⟩ := seam F hF z hz
  have hA := cen F hF z hz
  let p := (A.fullPole j).val
  let l := annulusRadius c p.1
  have h12 : 12 ≤ l := far _ (hA j)
  have l0 : 0 < l := by linarith
  have hs : 0 < s := hρ.trans_le s1
  let r := s / (6 * l)
  have hr : 0 < r := by positivity
  have r1 : r ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  let D : Set (ℝ × ℝ) := {v | 3 < ‖(⟨v.1, v.2⟩ : ℂ)‖ ∧ ‖(⟨v.1, v.2⟩ : ℂ)‖ < 12}
  have pt (v : ℝ × ℝ) : ((p.1 : ℝ) + r * v.1, Real.Angle.toReal p.2 + r * v.2) = markStrip p ((s / 6) • (⟨v.1, v.2⟩ : ℂ)) := by
    refine Prod.ext ?_ ?_
    · change (p.1 : ℝ) + s / (6 * l) * v.1 = p.1 + ((s / 6) • (⟨v.1, v.2⟩ : ℂ)).re / l
      rw [Complex.smul_re, smul_eq_mul]; field_simp
    · change Real.Angle.toReal p.2 + s / (6 * l) * v.2 = Real.Angle.toReal p.2 + ((s / 6) • (⟨v.1, v.2⟩ : ℂ)).im / l
      rw [Complex.smul_im, smul_eq_mul]; field_simp
  obtain ⟨⟨h1, h2⟩, h3⟩ := bound A hA τ r r p.1 (Real.Angle.toReal p.2) i D ht hr r1 hr le_rfl fun v hv => by
    rw [pt v]
    have n : ‖(s / 6) • (⟨v.1, v.2⟩ : ℂ)‖ = s / 6 * ‖(⟨v.1, v.2⟩ : ℂ)‖ := by rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    refine full_ring_region hd (by linarith) A gap j (hp j) h12 hs (by linarith) (by linarith) ?_ ?_
    · rw [n]; have := mul_lt_mul_of_pos_left hv.1 (show 0 < s / 6 by positivity); linarith
    · rw [n]; have := mul_lt_mul_of_pos_left hv.2 (show 0 < s / 6 by positivity); linarith
  -- the size of the bound
  have size : C₁ * heightBound τ d r A ≤ C₁ * ((1 + 3 * L) * (15 / G + 6)) * (τ * |Real.log τ|) := by
    have m : mass A ≤ 3 * L := by unfold mass; linarith
    have t0 : 0 ≤ (p.1 : ℝ) := by linarith [hp j, Real.artanh_nonneg (realizationCriticalParameter_mem_Ioo ⟨hd, by linarith⟩ : c ∈ Ioo (0 : ℝ) 1).1.le]
    have lr := full_radius_log hd hd1 (show 1 ≤ annulusRadius c p.1 from (by norm_num : (1 : ℝ) ≤ 12).trans h12) t0 (by linarith [(abs_le.mp (hA j)).2])
    have l1 : 0 ≤ Real.log l := Real.log_nonneg (by linarith)
    have e1 : Real.log r = Real.log s - (Real.log 6 + Real.log l) := by simp only [r]; rw [Real.log_div hs.ne' (by positivity), Real.log_mul (by norm_num) l0.ne']
    have l6 : 0 ≤ Real.log 6 := Real.log_nonneg (by norm_num)
    have l6' : Real.log 6 ≤ 5 := by linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 6 by norm_num)]
    have ls : Real.log τ / 2 ≤ Real.log s := by rw [← Real.log_sqrt ht.le]; exact Real.log_le_log hρ s1
    have ls' : Real.log s ≤ 0 := Real.log_nonpos hs.le (by linarith)
    have ab := neg_abs_le (Real.log τ)
    have lr' : |Real.log r| ≤ |Real.log τ| + 5 + 14 * d⁻¹ := by
      rw [e1, abs_of_nonpos (by linarith)]
      change Real.log l ≤ _ at lr
      linarith
    have tot : d⁻¹ + |Real.log r| ≤ (15 / G + 6) * |Real.log τ| := by
      have : 15 * d⁻¹ ≤ 15 / G * |Real.log τ| := by
        calc 15 * d⁻¹ ≤ 15 * (|Real.log τ| / G) := by linarith
          _ = _ := by ring
      linarith
    have m0 := mass_nonneg A
    calc C₁ * heightBound τ d r A = C₁ * (τ * ((1 + mass A) * (d⁻¹ + |Real.log r|))) := rfl
      _ ≤ C₁ * (τ * ((1 + 3 * L) * ((15 / G + 6) * |Real.log τ|))) := by gcongr
      _ = _ := by ring
  -- the dilation
  let Λ : ℂ →L[ℝ] ℝ × ℝ := (6 : ℝ) • (Complex.reCLM.prod Complex.imCLM)
  have nΛ : ‖Λ‖ ≤ 6 := ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun w => by
    change ‖(6 : ℝ) • (w.re, w.im)‖ ≤ _
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    exact mul_le_mul_of_nonneg_left (max_le (Complex.abs_re_le_norm w) (Complex.abs_im_le_norm w)) (by norm_num)
  have eΛ (w : ℂ) : (⟨(Λ w).1, (Λ w).2⟩ : ℂ) = (6 : ℝ) • w := by
    refine Complex.ext ?_ ?_
    · rw [Complex.smul_re]; rfl
    · rw [Complex.smul_im]; rfl
  have mΛ : MapsTo Λ (unitRing false) D := fun w hw => by
    change 3 < ‖(⟨(Λ w).1, (Λ w).2⟩ : ℂ)‖ ∧ ‖(⟨(Λ w).1, (Λ w).2⟩ : ℂ)‖ < 12
    have a1 := hw.2.1
    have a2 := hw.2.2
    rw [eΛ, norm_smul, Real.norm_of_nonneg (by norm_num)]
    constructor <;> linarith
  have cC : Continuous fun v : ℝ × ℝ => ‖(⟨v.1, v.2⟩ : ℂ)‖ := (Complex.equivRealProdCLM.symm.continuous).norm
  have oD : IsOpen D := (isOpen_lt continuous_const cC).inter (isOpen_lt cC continuous_const)
  have oR : IsOpen (unitRing false) := by
    have : unitRing false = {w : ℂ | 1 / 2 < ‖w‖ ∧ ‖w‖ < 2} := by ext w; exact ⟨fun h => h.2, fun h => ⟨mem_univ _, h⟩⟩
    rw [this]
    exact (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have ef : EqOn f (doublingHeight τ d A i p.1 (Real.Angle.toReal p.2) r ∘ Λ) (unitRing false) := fun w hw => by
    rw [Function.comp_apply, ← h3 _ (mΛ hw), pt, eΛ, smul_smul, div_mul_cancel₀ _ (by norm_num)]
  refine ⟨(h1.comp Λ.contDiff.contDiffOn mΛ).congr ef, fun k hk w hw => ?_⟩
  rw [iteratedFDerivWithin_congr ef hw, iteratedFDerivWithin_of_isOpen k oR hw, ← iteratedFDerivWithin_of_isOpen k (oD.preimage Λ.continuous) (mΛ hw),
    Λ.iteratedFDerivWithin_comp_right h1 oD.uniqueDiffOn (oD.preimage Λ.continuous).uniqueDiffOn (mΛ hw) (by exact_mod_cast hk), iteratedFDerivWithin_of_isOpen k oD (mΛ hw)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have p6 : ‖Λ‖ ^ k ≤ 216 := (pow_le_pow_left₀ (norm_nonneg _) nΛ k).trans ((pow_le_pow_right₀ (by norm_num) hk).trans (by norm_num))
  calc _ ≤ C₁ * ((1 + 3 * L) * (15 / G + 6)) * (τ * |Real.log τ|) * 216 := mul_le_mul ((h2 k hk _ (mΛ hw)).trans size) p6 (by positivity) (by positivity)
    _ = _ := by ring


end Steklov.Realization.Analytic.Collar
