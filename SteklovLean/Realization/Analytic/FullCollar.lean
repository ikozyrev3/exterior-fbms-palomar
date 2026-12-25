module

public import SteklovLean.Realization.Analytic.CollarChart
public import SteklovLean.Realization.Analytic.DoublingCut
public import SteklovLean.Realization.Analytic.FullCentre
public import SteklovLean.Realization.Finite.StackGraphChart

/-! This module is a part of a module of the full development: only the declarations needed for the main theorem are kept.
A name mentioned in a comment below and not declared in this repository belongs to the full development. -/
@[expose] public section

/-! **prop:operator, the collars of the cuts at the full centres of the doubling.** `full_collar_operator`: in the ring of the cut the surface is the normal graph `S y (H y)` over the catenoid;
the collar map `Φ` of `doubling_cuts` carries the round cut to the actual cut of the plateau, and in the coordinate `z ↦ S (Φ z) (H (Φ z))` the operator and the normalized conormals of the
surface differ from those of the catenoid by `C √τ |log τ| d⁻¹⁰` on patches of size `s ≥ σ R`. -/
noncomputable section
open Set Metric Filter Topology Function Manifold
open scoped ContDiff
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.ScaledHolder SteklovLean.Realization.Finite.BridgeTail
open SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.InitialError SteklovLean.Realization.Finite.AnnulusGraph
open SteklovLean.Realization.Finite.ForceBallField
open SteklovLean.Realization.Finite.StackOuter hiding planeC
namespace Steklov.Realization.Analytic.Collar
open Jets
open SteklovLean.FraserSargentProperEmbedding (HalfCylinder)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option autoImplicit false

local notation "Plane" => ℝ × ℝ

/-- The radius of the catenoid at the full centres is polynomial in `1/d`. -/
theorem full_radius_power {d t : ℝ} (hd : 0 < d) (hd1 : d < 1 / 2) (ht0 : 0 ≤ t) (ht : t ≤ realizationCriticalHeight d + 1) :
    annulusRadius (realizationCriticalParameter d) t ≤ Real.exp 3 * d⁻¹ ^ 10 := by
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
  have hle : annulusRadius (realizationCriticalParameter d) t ≤ Real.exp t := by
    unfold annulusRadius
    refine (mul_le_of_le_one_left (Real.cosh_pos t).le (neckScale_le_one c0 c1)).trans ?_
    rw [Real.cosh_eq]
    linarith [Real.exp_le_exp.mpr (show -t ≤ t by linarith)]
  refine hle.trans ?_
  unfold realizationCriticalHeight at ht
  have e : Real.exp (3 + 10 * Real.log (1 / d)) = Real.exp 3 * d⁻¹ ^ 10 := by
    rw [Real.exp_add, show (10 : ℝ) * Real.log (1 / d) = ((10 : ℕ) : ℝ) * Real.log (1 / d) by norm_num, Real.exp_nat_mul, Real.exp_log (by positivity), one_div]
  rw [← e]
  exact Real.exp_le_exp.mpr (by linarith)

/-- The point of a graph over the tangent plane that lies on the normal at `y` with height `s`, in the coordinates of the tube. -/
theorem place_tube {c : ℝ} (hc : 0 < c) (hc1 : c < 1) (p : HalfCylinder (Real.artanh c)) {v : Plane → ℝ} {x y : ℂ} {s : ℝ}
    (h : fullPlace hc hc1 p (articlePregluingVerticalGraphPoint v (x.re, x.im)) = endpoint (normalPhase c (centreMark p.1 (Real.Angle.toReal p.2) (annulusRadius c p.1) y), s)) :
    fullTube hc hc1 p.1 (Real.Angle.toReal p.2) (y, s) = (x, pull v x) := by
  have e : annulusCylinderPosition c p = annulusPosition c p.1 (Real.Angle.toReal p.2) := by
    have h := annulusCylinderPosition_coe c p.1 (Real.Angle.toReal p.2)
    rwa [show ((Real.Angle.toReal p.2 : ℝ) : AddCircle (2 * Real.pi)) = p.2 from Real.Angle.coe_toReal p.2] at h
  change chartSplit ((fullFrame hc hc1 p.1 (Real.Angle.toReal p.2)).symm (endpoint (normalPhase c (centreMark p.1 (Real.Angle.toReal p.2) (annulusRadius c p.1) y), s) - annulusPosition c p.1 (Real.Angle.toReal p.2))) = _
  rw [← h, fullPlace_apply, e, add_sub_cancel_left]
  change chartSplit ((fullFrame hc hc1 p.1 (Real.Angle.toReal p.2)).symm (fullFrame hc hc1 p.1 (Real.Angle.toReal p.2) _)) = _
  rw [LinearIsometryEquiv.symm_apply_apply]
  refine Prod.ext (Complex.ext ?_ ?_) ?_ <;> simp [chartSplit, articlePregluingVerticalGraphPoint, pull]

theorem graphPoint_congr {f g : Plane → ℝ} {x : Plane} (h : f x = g x) : articlePregluingVerticalGraphPoint f x = articlePregluingVerticalGraphPoint g x := by
  unfold articlePregluingVerticalGraphPoint; rw [h]

/-- A bounded function on an open set, read on a patch. -/
theorem open_patch {Ω : Set ℂ} (oM : IsOpen Ω) {H : ℂ → ℝ} {R s κ : ℝ} (hR : 0 < R) (hs : 0 < s) (hsR : s ≤ R / 2) (cH : ContDiffOn ℝ 3 H (Ω))
    (bH : ∀ j ≤ 3, ∀ x ∈ Ω, ‖iteratedFDerivWithin ℝ j H (Ω) x‖ ≤ κ) {z₀ : ℂ} {D : Set Plane} (hD : IsOpen D)
    (m : ∀ v ∈ D, R⁻¹ • (z₀ + s • planeC v) ∈ Ω) : C3Bound D κ fun v => H (R⁻¹ • (z₀ + s • planeC v)) := by
  let L : Plane →L[ℝ] ℂ := (s / R) • planeC
  let a : ℂ := R⁻¹ • z₀
  have hL : ‖L‖ ≤ 1 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    have : s / R ≤ 1 / 2 := by rw [div_le_iff₀ hR]; linarith
    calc s / R * ‖planeC‖ ≤ 1 / 2 * 2 := mul_le_mul this planeC_norm (norm_nonneg _) (by norm_num)
      _ = 1 := by norm_num
  have e (v : Plane) : R⁻¹ • (z₀ + s • planeC v) = a + L v := by
    change _ = R⁻¹ • z₀ + (s / R) • planeC v
    rw [smul_add, smul_smul]; congr 2; field_simp
  let K : ℂ → ℝ := fun x => H (a + x)
  let O : Set ℂ := (fun x => a + x) ⁻¹' Ω
  have oO : IsOpen O := oM.preimage (continuous_const.add continuous_id)
  have cK : ContDiffOn ℝ 3 K O := cH.comp (contDiff_const.add contDiff_id).contDiffOn fun _ h => h
  have mO (v) (hv : v ∈ D) : L v ∈ O := by change a + L v ∈ Ω; rw [← e]; exact m v hv
  have eq : (fun v => H (R⁻¹ • (z₀ + s • planeC v))) = K ∘ L := funext fun v => by rw [e]; rfl
  rw [eq]
  refine ⟨(cK.comp L.contDiff.contDiffOn fun _ h => h).mono mO, fun j hj v hv => ?_⟩
  have mv := mO v hv
  rw [← iteratedFDerivWithin_of_isOpen j (oO.preimage L.continuous) mv, L.iteratedFDerivWithin_comp_right cK oO.uniqueDiffOn (oO.preimage L.continuous).uniqueDiffOn mv (by exact_mod_cast hj),
    iteratedFDerivWithin_of_isOpen j oO mv]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  refine (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hL)).trans ?_
  have e2 : iteratedFDeriv ℝ j K (L v) = iteratedFDeriv ℝ j H (a + L v) := iteratedFDeriv_comp_add_left j a (L v)
  rw [e2, ← iteratedFDerivWithin_of_isOpen j oM mv]
  exact bH j hj _ mv

theorem midRing_open : IsOpen (midRing false) := by
  have : midRing false = {p : ℂ | 13 / 20 < ‖p‖ ∧ ‖p‖ < 37 / 20} := by ext w; exact ⟨fun h => h.2, fun h => ⟨mem_univ _, h⟩⟩
  rw [this]; exact (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

/-- A bounded function on the ring, read on a patch. -/
theorem ring_patch {H : ℂ → ℝ} {R s κ : ℝ} (hR : 0 < R) (hs : 0 < s) (hsR : s ≤ R / 2) (cH : ContDiffOn ℝ 3 H (midRing false))
    (bH : ∀ j ≤ 3, ∀ x ∈ midRing false, ‖iteratedFDerivWithin ℝ j H (midRing false) x‖ ≤ κ) {z₀ : ℂ} {D : Set Plane} (hD : IsOpen D)
    (m : ∀ v ∈ D, R⁻¹ • (z₀ + s • Jets.planeC v) ∈ midRing false) : C3Bound D κ fun v => H (R⁻¹ • (z₀ + s • Jets.planeC v)) := open_patch midRing_open hR hs hsR cH bH hD m

/-- **The surface and its operator in the collars of the full centres.** `S y s` is the point at distance `s` on the normal of the catenoid at the marked coordinate `y`. The graph `f` over
the tangent plane is the plateau, the interpolation of the construction and the outer sheet. The collar map `Φ` is determined by its values on the cut `|y| = R`, and `H` is small. -/
theorem full_collar_operator_explicit (γ b : ℕ) [NeZero γ] [NeZero b] {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (hs : ∀ r, χ r ≠ 0 → 2 / 3 ≤ r ∧ r ≤ 3 / 2) (h1 : χ 1 = 1)
    {α₀ K₀ σ : ℝ} (ha : 0 < α₀) (ha1 : α₀ < 1) (hσ : 0 < σ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ F : IndependentDoublingForces γ b, ‖F‖ ≤ d ^ 2 →
      ∀ z : AdmissibleCriticalDoublingCoordinates γ b d, z.val = input γ b (branchRadius γ b) d F →
      let c := realizationCriticalParameter d
      let A := referenceData γ b d z
      let τ := referenceWaist γ b d
      let R := 5 / 2 * Real.sqrt τ
      ∃ (hc : 0 < c) (hc1 : c < 1), ∀ (h : fullGraphs A τ d) (i : ZMod γ) (B gap : Plane → ℝ), fullMatchedData A τ d α₀ K₀ i B gap → ∀ sign : ℝ, |sign| = 1 →
        let p := (A.fullPole i).val
        let l := annulusRadius c p.1
        let mark := centreMark p.1 (Real.Angle.toReal p.2) l
        let S := fun (y : ℂ) (s : ℝ) => endpoint (normalPhase c (mark y), s)
        let X := fun (f : Plane → ℝ) (x : ℂ) => fullPlace hc hc1 p (articlePregluingVerticalGraphPoint f (x.re, x.im))
        ∃ (Φ : ℂ → ℂ) (f : Plane → ℝ) (ξ : ℂ → ℂ) (H : ℂ → ℝ),
          (∀ x : ℂ, 5 / 4 * Real.sqrt τ < ‖x‖ → ‖x‖ ≤ 3 * Real.sqrt τ → articlePregluingPlateauGraph sign B gap (x.re, x.im) = f (x.re, x.im)) ∧
          (∀ x : ℂ, 2 * Real.sqrt τ ≤ ‖x‖ → ‖x‖ < 4 * Real.sqrt τ → ∀ (χ : ℝ → ℝ) (a k b' c' : ℝ),
            fullInterpolant χ a k b' c' (Real.sqrt τ) (curry B) gap (h.outer hc hc1 i) sign (x.re, x.im) = f (x.re, x.im)) ∧
          (∀ x : ℂ, 4 * Real.sqrt τ ≤ ‖x‖ → ‖x‖ < 5 * Real.sqrt τ → ∃ y : ℂ, ‖y - x‖ ≤ R / 10 ∧
            X f x = S y (doublingSheets τ d A (sideSheet sign) (cylinderPoint (Real.artanh c) (mark y)))) ∧
          (∀ y : ℂ, 13 / 20 * R < ‖y‖ → ‖y‖ < 37 / 20 * R → ‖ξ y‖ ≤ C * τ ∧ X f (y + ξ y) = S y (H y)) ∧
          (∀ y : ℂ, 33 / 20 * R ≤ ‖y‖ → ‖y‖ < 37 / 20 * R → H y = doublingSheets τ d A (sideSheet sign) (cylinderPoint (Real.artanh c) (mark y))) ∧
          (∀ y : ℂ, y ≠ 0 → Φ y = y + χ (‖y‖ / R) • (Φ (R • dir y) - R • dir y)) ∧
          (∀ y : ℂ, 13 / 20 * R < ‖y‖ → ‖y‖ < 37 / 20 * R → |H y| ≤ C * (τ * |Real.log τ|)) ∧
          BijOn Φ univ univ ∧ (∀ y, ¬ (2 / 3 * R ≤ ‖y‖ ∧ ‖y‖ ≤ 3 / 2 * R) → Φ y = y) ∧ (∀ y, ‖Φ y - y‖ ≤ C * τ) ∧
          (∀ x : ℂ, ‖x‖ = R → X f x = S (Φ x) (H (Φ x))) ∧
          ∀ (α s : ℝ) (z₀ : ℂ) (D : Set Plane), 0 ≤ α → α ≤ 1 → σ * R ≤ s → s ≤ R / 2 → IsOpen D → Convex ℝ D → D ⊆ ball 0 (1 / 2) →
            (∀ v ∈ ball (0 : Plane) 1, 13 / 20 * R < ‖z₀ + s • planeC v‖ ∧ ‖z₀ + s • planeC v‖ < 37 / 20 * R) →
            CollarComparison α (annulusRadius c (p.1 + z₀.re / l) * (s / l)) (C * (Real.sqrt τ * |Real.log τ| * d⁻¹ ^ 10)) D (fun v => (normalPhase c (mark (z₀ + s • planeC v))).1)
              fun v => S (Φ (z₀ + s • planeC v)) (H (Φ (z₀ + s • planeC v))) := by
  obtain ⟨C₂, hC₂, centre⟩ := full_centre_height γ b (K₀ := K₀) ha ha1
  obtain ⟨_, rG, _, -, hrG, -, invG⟩ := full_tube_inverse
  obtain ⟨Ch, hCh, ringh⟩ := full_height_ring γ b
  obtain ⟨_, C₁, _, hC₁, cuts⟩ := doubling_cuts γ b hχ hs h1 (K := K₀) (K' := 1) ha ha1
  obtain ⟨ε₀, C₃, hε₀, hC₃, chart⟩ := Jets.collar_chart
  obtain ⟨_, _, win⟩ := matched_normal_window γ b one_pos one_pos
  have gp := half_pos (doublingSourceGamma_pos γ b)
  let E := Real.exp 3
  have hE : 0 < E := Real.exp_pos _
  let C₁' := C₁ + 1
  have hC₁' : 0 < C₁' := by positivity
  let C₄ := C₂ * E / σ + C₁' / σ
  have hC₄ : 0 < C₄ := by positivity
  refine ⟨C₃ * C₄ + 5 / 2 * C₂ + 5 / 2 * C₁', by positivity, ?_⟩
  filter_upwards [ringh, waist_eventually gp (root_log_small (show 0 < min 1 (min (1 / (20 * C₂)) (rG / (6 + Ch + C₂))) by positivity)), centre, cuts, win, matched_centres γ b, full_centres_far 1,
    waist_eventually gp (root_log_small (show 0 < min (min (1 / 10) (ε₀ * σ / C₁')) (min (min (σ / 2 / C₁') (1 / 10 / C₁')) (1 / 5)) by positivity)),
    waist_power gp (show 0 < ε₀ * σ / (C₂ * E) by positivity) 1 10,
    self_mem_nhdsWithin, (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 2)).filter_mono nhdsWithin_le_nhds]
    with d ringh small2 centre cuts win cen far small power hd hd1 F hF z hz c A τ R
  change 0 < d at hd
  have ht : 0 < τ := finiteDoublingWaistScale_pos _ _
  let ρ := Real.sqrt τ
  have hρ : 0 < ρ := Real.sqrt_pos.mpr ht
  have ρ2 : ρ * ρ = τ := Real.mul_self_sqrt ht.le
  obtain ⟨hv, _, _, _, hp, _⟩ := win F hF z hz
  obtain ⟨sm, _, lg⟩ := small _ hv
  obtain ⟨sm2, sl2, -⟩ := small2 _ hv
  change ρ ≤ _ at sm2
  change ρ * |Real.log τ| ≤ _ at sl2
  simp only [le_min_iff] at sm2 sl2
  change ρ ≤ _ at sm
  change 1 ≤ |Real.log τ| at lg
  simp only [le_min_iff] at sm
  obtain ⟨⟨s1, s2⟩, ⟨s3, s4⟩, s5⟩ := sm
  rw [le_div_iff₀ hC₁'] at s2 s3 s4
  have pw : ρ * ((d⁻¹ + |Real.log τ|) ^ 1 * d⁻¹ ^ 10) ≤ ε₀ * σ / (C₂ * E) := power _ hv
  obtain ⟨hc, hc1, cuts, -⟩ := cuts F hF z hz
  refine ⟨hc, hc1, fun h i B gap hdata sign hsg => ?_⟩
  intro p l mark S X
  have eR : R = 5 / 2 * ρ := rfl
  have hR : 0 < R := by positivity
  have R0 := hR.ne'
  have hA := cen F hF z hz i
  have h12 : 12 ≤ l := far _ hA
  have l0 : 0 < l := by linarith
  have c2 : 1 / 2 ≤ c := realizationCriticalParameter_ge_half hd1.le
  have t0 : 0 ≤ (p.1 : ℝ) := by linarith [hp i, Real.artanh_nonneg hc.le]
  have lE : l ≤ E * d⁻¹ ^ 10 := full_radius_power hd hd1 t0 (by linarith [(abs_le.mp hA).2])
  obtain ⟨g, ξ, H, g1, g2, g3, -, g4, g5, g6⟩ := centre F hF z hz hc hc1 h i B gap hdata sign hsg
  obtain ⟨P, -, ⟨a1, -, a3, -, a5, a6, -⟩, a8⟩ := cuts i B gap hdata sign hsg
  let Φ := collarMap χ R (cutShift P R fun e => pull B (R • dir e) + sign * pull gap (R • dir e))
  let ε := C₁' * ρ
  have hε : 0 < ε := by positivity
  have a6' (j) (hj : j ≤ 4) (w) (hw : w ∈ side false) : ‖iteratedFDerivWithin ℝ j (fun w => R⁻¹ • Φ (R • w) - w) (side false) w‖ ≤ ε :=
    (a6 j hj w hw).trans (mul_le_mul_of_nonneg_right (by linarith) hρ.le)
  have scale (x : ℂ) : R • (R⁻¹ • x) = x := by rw [smul_smul, mul_inv_cancel₀ R0, one_smul]
  have unscale (x : ℂ) : R⁻¹ • (R • x) = x := by rw [smul_smul, inv_mul_cancel₀ R0, one_smul]
  have nscale (x : ℂ) : R * ‖R⁻¹ • x‖ = ‖x‖ := by rw [norm_smul, Real.norm_of_nonneg (by positivity)]; field_simp
  have move (y : ℂ) : ‖Φ y - y‖ ≤ R * ε := by
    have h0 := a6' 0 (by norm_num) (R⁻¹ • y) (mem_univ _)
    rw [norm_iteratedFDerivWithin_zero] at h0
    simp only [scale] at h0
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ hR] at h0
    exact h0
  have Rε : R * ε = 5 / 2 * C₁' * τ := by simp only [ε]; rw [eR, ← ρ2]; ring
  let f : Plane → ℝ := fun q => g (R⁻¹ • (⟨q.1, q.2⟩ : ℂ))
  have ef (x : ℂ) : f (x.re, x.im) = g (R⁻¹ • x) := rfl
  let Hy : ℂ → ℝ := fun y => H (R⁻¹ • y)
  have mem_unit {x : ℂ} (x1 : 5 / 4 * ρ < ‖x‖) (x2 : ‖x‖ < 5 * ρ) : R⁻¹ • x ∈ unitRing false := by
    have n := nscale x
    rw [eR] at n
    refine ⟨mem_univ _, ?_, ?_⟩
    · by_contra hh
      have := mul_le_mul_of_nonneg_left (not_lt.mp hh) (show 0 ≤ 5 / 2 * ρ by positivity)
      linarith
    · by_contra hh
      have := mul_le_mul_of_nonneg_left (not_lt.mp hh) (show 0 ≤ 5 / 2 * ρ by positivity)
      linarith
  have mem_mid {y : ℂ} (y1 : 13 / 20 * R < ‖y‖) (y2 : ‖y‖ < 37 / 20 * R) : R⁻¹ • y ∈ midRing false := by
    have n := nscale y
    refine ⟨mem_univ _, ?_, ?_⟩
    · by_contra hh
      have := mul_le_mul_of_nonneg_left (not_lt.mp hh) hR.le
      linarith
    · by_contra hh
      have := mul_le_mul_of_nonneg_left (not_lt.mp hh) hR.le
      linarith
  have T0 : 0 ≤ τ * |Real.log τ| := by positivity
  have formula (y : ℂ) (y0 : y ≠ 0) : Φ y = y + χ (‖y‖ / R) • (Φ (R • dir y) - R • dir y) := by
    have n1 : ‖R • dir y‖ = R := by rw [norm_smul, norm_dir y0, mul_one, Real.norm_of_nonneg hR.le]
    have n2 : dir (R • dir y) = dir y := by
      nth_rw 1 [dir]
      rw [n1, smul_smul, inv_mul_cancel₀ R0, one_smul]
    simp only [Φ, collarMap, n1, n2, div_self R0, h1, one_smul, add_sub_cancel_left]
  have boundH (y : ℂ) (y1 : 13 / 20 * R < ‖y‖) (y2 : ‖y‖ < 37 / 20 * R) : |Hy y| ≤ (C₃ * C₄ + 5 / 2 * C₂ + 5 / 2 * C₁') * (τ * |Real.log τ|) := by
    have h0 := g6 0 (by norm_num) _ (mem_mid y1 y2)
    rw [norm_iteratedFDerivWithin_zero, Real.norm_eq_abs] at h0
    exact h0.trans (mul_le_mul_of_nonneg_right (by linarith [show 0 ≤ C₃ * C₄ + 5 / 2 * C₁' by positivity]) T0)
  refine ⟨Φ, f, fun y => R • ξ (R⁻¹ • y), Hy, fun x x1 x2 => ?_, fun x x1 x2 χ a k b' c' => ?_, fun x x1 x2 => ?_, fun y y1 y2 => ?_, fun y y1 y2 => ?_, formula, boundH, a1, a3, fun y => ?_, fun x hx => ?_, ?_⟩
  · have := g1 (R⁻¹ • x) (mem_unit x1 (by change _ ≤ 3 * ρ at x2; linarith)) (by rw [scale]; exact x2)
    rwa [scale] at this
  · have := g2 (R⁻¹ • x) (mem_unit (by change 2 * ρ ≤ _ at x1; linarith) (by change _ < 4 * ρ at x2; linarith)) (by rw [scale]; exact x1) (by rw [scale]; exact x2) χ a k b' c'
    rwa [scale] at this
  · obtain ⟨y, y1, y2⟩ := g3 (R⁻¹ • x) (mem_unit (by change 4 * ρ ≤ _ at x1; linarith) x2) (by rw [scale]; exact x1)
    rw [scale] at y1 y2
    exact ⟨y, y1, fullTube_space hc hc1 p (f := f) y2⟩
  · obtain ⟨-, b2, b3, -⟩ := g4 _ (mem_mid y1 y2)
    rw [scale] at b3
    refine ⟨?_, ?_⟩
    · rw [norm_smul, Real.norm_of_nonneg hR.le]
      calc R * ‖ξ (R⁻¹ • y)‖ ≤ R * (C₂ * ρ) := mul_le_mul_of_nonneg_left b2 hR.le
        _ = 5 / 2 * C₂ * τ := by rw [eR, ← ρ2]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith [show 0 ≤ C₃ * C₄ + 5 / 2 * C₁' by positivity]) ht.le
    · have e : R • (R⁻¹ • y + ξ (R⁻¹ • y)) = y + R • ξ (R⁻¹ • y) := by rw [smul_add, scale]
      rw [e] at b3
      refine fullTube_space hc hc1 p (f := f) (b3.trans (Prod.ext rfl ?_))
      rw [ef, ← e, unscale]
  · -- beyond the collar the height is the one of the sheet
    have y1' : 13 / 20 * R < ‖y‖ := by linarith
    obtain ⟨c1, c3, c4, -⟩ := g4 _ (mem_mid y1' y2)
    set w := R⁻¹ • y with hw
    have w0 : R • w = y := scale y
    have m1 : ρ * (20 * C₂) ≤ 1 := by have := sm2.2.1; rwa [le_div_iff₀ (by positivity)] at this
    have m3 : ρ * (6 + Ch + C₂) ≤ rG := by have := sm2.2.2; rwa [le_div_iff₀ (by positivity)] at this
    have nw : 33 / 20 ≤ ‖w‖ := by
      have h1 := nscale y
      rw [← h1, mul_comm R] at y1
      exact le_of_mul_le_mul_right y1 hR
    have nw2 : ‖w‖ < 37 / 20 := by
      have h1 := nscale y
      rw [← h1, mul_comm R] at y2
      exact lt_of_mul_lt_mul_right y2 hR.le
    have nξ : ‖ξ w‖ ≤ 1 / 20 := c3.trans (by change C₂ * ρ ≤ _; linarith)
    have nX : 8 / 5 ≤ ‖w + ξ w‖ := by
      have := norm_sub_norm_le w (-ξ w)
      rw [norm_neg, sub_neg_eq_add] at this
      linarith
    have X2 : ‖w + ξ w‖ < 37 / 20 + 1 / 20 := (norm_add_le _ _).trans_lt (by linarith)
    have nRX : ‖R • (w + ξ w)‖ = R * ‖w + ξ w‖ := by rw [norm_smul, Real.norm_of_nonneg hR.le]
    have k1 : R * (8 / 5) ≤ R * ‖w + ξ w‖ := mul_le_mul_of_nonneg_left nX hR.le
    have k2 : R * ‖w + ξ w‖ < R * (37 / 20 + 1 / 20) := mul_lt_mul_of_pos_left X2 hR
    obtain ⟨y', y'1, y'3⟩ := g3 (w + ξ w) c1 (by rw [nRX]; change 4 * ρ ≤ _; linarith)
    change ‖y' - R • (w + ξ w)‖ ≤ R / 10 at y'1
    have ny1 : ‖y'‖ < 2 * R := by
      have h1 := norm_sub_norm_le y' (R • (w + ξ w))
      rw [nRX] at h1
      linarith
    have ny2 : 3 / 2 * R ≤ ‖y'‖ := by
      have h1 := norm_sub_norm_le (R • (w + ξ w)) y'
      rw [nRX, norm_sub_rev] at h1
      linarith
    have ny3 : R⁻¹ • y' ∈ unitRing false := by
      have n := nscale y'
      rw [← n] at ny1 ny2
      rw [mul_comm R] at ny1 ny2
      exact ⟨mem_univ _, by linarith [le_of_mul_le_mul_right ny2 hR], lt_of_mul_lt_mul_right ny1 hR.le⟩
    have τL : τ * |Real.log τ| ≤ ρ := by
      calc τ * |Real.log τ| = ρ * |Real.log τ| * ρ := by rw [← ρ2]; ring
        _ ≤ 1 * ρ := mul_le_mul_of_nonneg_right sl2.1 hρ.le
        _ = ρ := one_mul ρ
    have p1 : 0 ≤ ρ * Ch := by positivity
    have p2 : 0 ≤ ρ * C₂ := by positivity
    have bH : |H w| ≤ C₂ * ρ := by
      have h1 := g6 0 (by norm_num) w (mem_mid y1' y2)
      rw [norm_iteratedFDerivWithin_zero, Real.norm_eq_abs] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left τL hC₂.le)
    have bF : |doublingSheets τ d A (sideSheet sign) (cylinderPoint (Real.artanh c) (markStrip p y'))| ≤ Ch * ρ := by
      have h1 := (ringh F hF z hz (sideSheet sign) i R (by change ρ ≤ R; linarith) (by change R ≤ 4 * ρ; linarith)).2 0 (by norm_num) (R⁻¹ • y') ny3
      rw [norm_iteratedFDerivWithin_zero, Real.norm_eq_abs] at h1
      simp only [scale] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left τL hCh.le)
    obtain ⟨G, inv, -⟩ := invG c hc hc1 p.1 (Real.Angle.toReal p.2) h12
    have t1 : ((y', doublingSheets τ d A (sideSheet sign) (cylinderPoint (Real.artanh c) (markStrip p y'))) : ℂ × ℝ) ∈ tube false rG := by
      rw [tube_false]
      exact mem_ball_zero_iff.mpr (max_lt (by change ‖y'‖ < _; linarith) (by change |_| < _; linarith))
    have t2 : ((R • w, H w) : ℂ × ℝ) ∈ tube false rG := by
      rw [tube_false]
      exact mem_ball_zero_iff.mpr (max_lt (by change ‖R • w‖ < _; rw [w0]; linarith) (by change |_| < _; linarith))
    have inj := (inv.left _ t2).2.1
    rw [c4, ← y'3] at inj
    have inj := inj.symm.trans (inv.left _ t1).2.1
    have i1 : R • w = y' := congrArg Prod.fst inj
    have i2 : H w = doublingSheets τ d A (sideSheet sign) (cylinderPoint (Real.artanh c) (markStrip p y')) := congrArg Prod.snd inj
    rw [← i1, w0] at i2
    exact i2
  · refine (move y).trans ?_
    rw [Rε]
    exact mul_le_mul_of_nonneg_right (by linarith [show 0 ≤ C₃ * C₄ + 5 / 2 * C₂ by positivity]) ht.le
  · -- the cut
    let e : ℂ := R⁻¹ • x
    have ne : ‖e‖ = 1 := by simp only [e]; rw [norm_smul, Real.norm_of_nonneg (by positivity), hx, inv_mul_cancel₀ R0]
    have ex : R • e = x := scale x
    obtain ⟨s, s7, hs'⟩ := a8 e ne
    rw [ex] at hs'
    have x3 : ‖x‖ ≤ 3 * ρ := by rw [hx, eR]; linarith
    have er : e ∈ unitRing false := ⟨mem_univ _, by rw [ne]; norm_num, by rw [ne]; norm_num⟩
    have gx := g1 e er (by rw [ex]; exact x3)
    rw [ex] at gx
    have tube := place_tube hc hc1 p (y := Φ x) (s := s) hs'
    have clo : ‖e - R⁻¹ • Φ x‖ ≤ 1 / 10 := by
      have := move x
      have e1 : e - R⁻¹ • Φ x = -(R⁻¹ • (Φ x - x)) := by simp only [e]; rw [smul_sub]; abel
      rw [e1, norm_neg, norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ hR]
      exact this.trans (mul_le_mul_of_nonneg_left (by simp only [ε]; linarith) hR.le)
    have mp : R⁻¹ • Φ x ∈ midRing false := by
      have t1 := norm_sub_norm_le e (R⁻¹ • Φ x)
      have t2 := norm_sub_norm_le (R⁻¹ • Φ x) e
      rw [norm_sub_rev] at t2
      exact ⟨mem_univ _, by linarith, by linarith⟩
    obtain ⟨-, -, -, uni⟩ := g4 _ mp
    obtain ⟨-, sH⟩ := uni e clo s s7 (by rw [scale, ex]; exact tube.trans (Prod.ext rfl gx))
    have e2 : X f x = X (articlePregluingPlateauGraph sign B gap) x := by
      change fullPlace hc hc1 p _ = fullPlace hc hc1 p _
      rw [graphPoint_congr (f := f) (g := articlePregluingPlateauGraph sign B gap) (x := (x.re, x.im)) ((ef x).trans gx.symm)]
    rw [e2]
    change _ = S (Φ x) (H (R⁻¹ • Φ x))
    rw [← sH]
    exact hs'
  · intro α s z₀ D hα hα1 sσ sR hD hDc hDb hz
    have s0 : 0 < s := lt_of_lt_of_le (by positivity) sσ
    have qσ : σ ≤ s / R := by rw [le_div_iff₀ hR]; exact sσ
    let κ := C₂ * (τ * |Real.log τ|)
    have hκ : 0 < κ := by positivity
    have dp : 1 ≤ d⁻¹ ^ 10 := one_le_pow₀ ((one_le_inv₀ hd).mpr (by linarith))
    let W := ρ * |Real.log τ| * d⁻¹ ^ 10
    have hW : 0 ≤ W := by positivity
    have W1 : W ≤ ε₀ * σ / (C₂ * E) := by
      refine le_trans ?_ pw
      simp only [W]
      rw [pow_one, mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (by positivity)) hρ.le
    have W2 : ρ ≤ W := by
      calc ρ = ρ * 1 * 1 := by ring
        _ ≤ ρ * |Real.log τ| * d⁻¹ ^ 10 := mul_le_mul (mul_le_mul_of_nonneg_left lg hρ.le) dp zero_le_one (by positivity)
    have κl : κ * l ≤ C₂ * E * W * ρ := by
      calc κ * l ≤ κ * (E * d⁻¹ ^ 10) := mul_le_mul_of_nonneg_left lE hκ.le
        _ = _ := by simp only [κ, W]; rw [← ρ2]; ring
    have ρs : ρ ≤ s / σ := by rw [le_div_iff₀ hσ]; rw [eR] at sσ; nlinarith [mul_pos hσ hρ]
    have κl2 : κ * l ≤ C₂ * E * W / σ * s := by
      calc κ * l ≤ C₂ * E * W * (s / σ) := κl.trans (mul_le_mul_of_nonneg_left ρs (by positivity))
        _ = _ := by ring
    have z00 : ‖z₀‖ < 37 / 20 * R := by have := (hz 0 (mem_ball_self one_pos)).2; rwa [map_zero, smul_zero, add_zero] at this
    have R1 : R ≤ 1 / 2 := by rw [eR]; linarith
    have height (y : ℂ) (hy : ‖y‖ < 37 / 20 * R) : Real.artanh c ≤ (p.1 : ℝ) + y.re / l := by
      have : |y.re / l| ≤ 1 := by rw [abs_div, abs_of_pos l0, div_le_one l0]; linarith [Complex.abs_re_le_norm y]
      linarith [hp i, (abs_le.mp this).1]
    have cmp := chart false α c p.1 (Real.Angle.toReal p.2) l R s κ ε Φ Hy z₀ D (ball 0 1) hD hDc isOpen_ball (hDb.trans (ball_subset_ball (by norm_num))) Subset.rfl c2 hc1 hα hα1 l0 hR s0 sR (by linarith)
      hκ (by
        rw [← mul_div_assoc, le_div_iff₀ l0]
        refine κl2.trans (mul_le_mul_of_nonneg_right ?_ s0.le)
        rw [div_le_iff₀ hσ]
        rw [le_div_iff₀ (by positivity)] at W1
        linarith) hε ((show ε ≤ ε₀ * σ by simp only [ε]; linarith).trans (mul_le_mul_of_nonneg_left qσ hε₀.le)) a5 a6' (height z₀ z00)
      (fun v hv => ⟨mem_univ _, height _ (hz v hv).2⟩) (fun v hv => ?_) (ring_patch hR s0 sR g5 (fun j hj x hx => (g6 j hj x hx)) isOpen_ball fun v hv => mem_mid (hz v hv).1 (hz v hv).2)
    · refine cmp.mono ?_
      have e1 : κ / (s / l) ≤ C₂ * E / σ * W := by
        rw [div_le_iff₀ (by positivity), ← mul_div_assoc, le_div_iff₀ l0]
        exact κl2.trans (le_of_eq (by ring))
      have e2 : ε / (s / R) ≤ C₁' / σ * W := by
        calc ε / (s / R) ≤ ε / σ := div_le_div_of_nonneg_left hε.le hσ qσ
          _ = C₁' / σ * ρ := by simp only [ε]; ring
          _ ≤ _ := mul_le_mul_of_nonneg_left W2 (by positivity)
      calc C₃ * (κ / (s / l) + ε / (s / R)) ≤ C₃ * (C₂ * E / σ * W + C₁' / σ * W) := mul_le_mul_of_nonneg_left (add_le_add e1 e2) hC₃
        _ = C₃ * C₄ * W := by simp only [C₄]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith [show 0 ≤ 5 / 2 * C₂ + 5 / 2 * C₁' by positivity]) hW
    · -- the collar map stays in the patch
      let y := z₀ + s • planeC v
      let u : ℂ := s⁻¹ • (Φ y - y)
      have nu : ‖u‖ ≤ 1 / 2 := by
        simp only [u]
        rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ s0]
        refine (move y).trans ?_
        have : ε ≤ σ / 2 := by simp only [ε]; linarith
        calc R * ε ≤ R * (σ / 2) := mul_le_mul_of_nonneg_left this hR.le
          _ ≤ _ := by linarith
      refine ⟨v + (u.re, u.im), mem_ball_zero_iff.mpr ?_, ?_⟩
      · refine (norm_add_le _ _).trans_lt ?_
        have := mem_ball_zero_iff.mp (hDb hv)
        have := (plane_norm u).trans nu
        linarith
      · change z₀ + s • planeC (v + (u.re, u.im)) = Φ y
        have e3 : planeC (u.re, u.im) = u := rfl
        rw [map_add, smul_add, e3, ← add_assoc]
        change y + s • (s⁻¹ • (Φ y - y)) = _
        rw [smul_smul, mul_inv_cancel₀ s0.ne', one_smul, add_sub_cancel]


end Steklov.Realization.Analytic.Collar
