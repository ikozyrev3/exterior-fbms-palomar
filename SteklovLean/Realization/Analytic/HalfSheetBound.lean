module

public import SteklovLean.Realization.Analytic.CentreHeight
public import SteklovLean.Realization.Analytic.CutHeight
public import SteklovLean.Realization.Analytic.DoublingFamily
public import SteklovLean.Realization.Analytic.DoublingSheetOperator
public import SteklovLean.Realization.Analytic.HalfBase
public import SteklovLean.Realization.Analytic.PlateauRing
public import SteklovLean.Realization.Finite.DoublingSheetWindow

/-! This module is a part of a module of the full development: only the declarations needed for the main theorem are kept.
A name mentioned in a comment below and not declared in this repository belongs to the full development. -/
@[expose] public section

/-! **prop:operator, bounds for the outer sheets and the plateaus on the half ring of a half centre.** `half_height_ring`: the height of an outer sheet in the tube of a half centre, the value of
the sheet divided by the length of the position, is bounded by `C τ |log τ|` with three derivatives up to the edge. `half_gap_wide_ring`: the gap of the plateaus at the half centres of the
doubling, continued to the whole half ring, is bounded by `C τ |log τ|`. -/
noncomputable section
open Set Metric Filter Topology Function Manifold
open scoped ContDiff
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.ScaledHolder SteklovLean.Realization.Finite.BridgeTail
open SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.InitialError SteklovLean.Realization.Finite.AnnulusGraph
open SteklovLean.Realization.Finite.ForceBallField SteklovLean.Realization.Finite.FieldChord
open SteklovLean.Realization.Finite.StackOuter hiding planeC
namespace Steklov.Realization.Analytic.Collar
open Jets
open SteklovLean.FraserSargentProperEmbedding (HalfCylinder)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option autoImplicit false

local notation "Plane" => ℝ × ℝ
local notation "V" => ℂ × ℝ

/-- The parameters of the half centres. -/
def markBox : Set (ℝ × ℝ) := Icc (1 / 2 : ℝ) (3 / 4) ×ˢ Icc (-Real.pi) Real.pi

theorem markBox_compact : IsCompact markBox := isCompact_Icc.prod isCompact_Icc

theorem markBox_range : ∀ p ∈ markBox, 0 < p.1 ∧ p.1 < 1 := fun _ hp => ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩

theorem mem_markBox {d : ℝ} (hd : 0 < d) (hd1 : d < 1 / 2) (φ : Real.Angle) : (realizationCriticalParameter d, φ.toReal) ∈ markBox := by
  have u3 : realizationCriticalParameter d ≤ 3 / 4 := by
    have : realizationCriticalParameter d ^ 2 = (1 - d) / 2 := Real.sq_sqrt (by linarith)
    nlinarith
  exact ⟨⟨realizationCriticalParameter_ge_half hd1.le, u3⟩, (Real.Angle.neg_pi_lt_toReal φ).le, Real.Angle.toReal_le_pi φ⟩

/-- A smooth function of the length of the position on the half ring. -/
theorem length_jets_on {K : Set (ℝ × ℝ)} (hK : IsCompact K) (hK1 : ∀ p ∈ K, 0 < p.1 ∧ p.1 < 1) {e : ℝ → ℝ} (he : ∀ t ≠ 0, ContDiffAt ℝ ∞ e t) :
    ∃ r C : ℝ, 0 < r ∧ 0 ≤ C ∧ ∀ p ∈ K, ∀ s : ℝ, 0 < s → s ≤ 1 → 2 * s ≤ r → RingJets true 3 C fun w => e (halfLength p.1 p.2 (s • w)) := by
  let Z := (ℝ × ℝ) × V
  let O₁ : Set Z := {z | 0 < z.1.1 ∧ z.1.1 < 1}
  have oO₁ : IsOpen O₁ := (isOpen_lt continuous_const continuous_fst.fst).inter (isOpen_lt continuous_fst.fst continuous_const)
  let N : Z → ExteriorAmbient × ExteriorAmbient := fun z => normalPhase z.1.1 (markPoint z.1.1 z.1.2 z.2.1)
  have sN : ContDiffOn ℝ ∞ N O₁ := by
    intro z hz
    have hz1 : z.1.1 ≠ 0 := hz.1.ne'
    have a1 : ContDiffAt ℝ ∞ (fun z : Z => z.1.1) z := contDiffAt_fst.fst
    have a2 : ContDiffAt ℝ ∞ (fun z : Z => Real.artanh z.1.1) z := by
      have h : ContDiffAt ℝ ∞ (fun u : ℝ => Real.artanh u) z.1.1 := by
        have hp : 0 < (1 + z.1.1) / (1 - z.1.1) := div_pos (by linarith [hz.1]) (by linarith [hz.2])
        have hq : 1 - z.1.1 ≠ 0 := by linarith [hz.2]
        unfold Real.artanh
        exact (((contDiffAt_const.add contDiffAt_id).div (contDiffAt_const.sub contDiffAt_id) hq).sqrt hp.ne').log (Real.sqrt_pos.mpr hp).ne'
      exact ContDiffAt.comp z (g := fun u : ℝ => Real.artanh u) (f := fun z : Z => z.1.1) h a1
    have a3 : ContDiffAt ℝ ∞ (fun z : Z => z.2.1.re) z := (Complex.reCLM.contDiff.comp (contDiff_fst.comp contDiff_snd)).contDiffAt
    have a4 : ContDiffAt ℝ ∞ (fun z : Z => z.2.1.im) z := (Complex.imCLM.contDiff.comp (contDiff_fst.comp contDiff_snd)).contDiffAt
    have a5 : ContDiffAt ℝ ∞ (fun z : Z => (z.1.1, markPoint z.1.1 z.1.2 z.2.1, (0 : ℝ))) z :=
      a1.prodMk (((a2.add (a3.div a1 hz1)).prodMk (contDiffAt_fst.snd.add (a4.div a1 hz1))).prodMk contDiffAt_const)
    exact (ContDiffAt.comp z (g := fun z : ℝ × (ℝ × ℝ) × ℝ => normalPhase z.1 z.2.1) (f := fun z : Z => (z.1.1, markPoint z.1.1 z.1.2 z.2.1, (0 : ℝ)))
      (tube_phase_smooth hz.1 hz.2 _ _) a5).contDiffWithinAt
  let O₂ : Set Z := O₁ ∩ N ⁻¹' {q | q.1 ≠ 0}
  have oO₂ : IsOpen O₂ := sN.continuousOn.isOpen_inter_preimage oO₁ (isOpen_ne_fun continuous_fst continuous_const)
  have sF : ContDiffOn ℝ ∞ (fun z : Z => e ‖(N z).1‖) O₂ := fun z hz =>
    ContDiffAt.comp_contDiffWithinAt z (g := e) (f := fun z : Z => ‖(N z).1‖) (he _ (norm_ne_zero_iff.mpr hz.2))
      (((sN.mono (inter_subset_left : O₂ ⊆ O₁)).fst.norm ℝ fun z hz => hz.2) z hz)
  obtain ⟨r, hr, -, bd⟩ := uniform_slices oO₂ sF hK fun p hp => by
    obtain ⟨h0, h1⟩ := hK1 p hp
    refine ⟨⟨h0, h1⟩, norm_ne_zero_iff.mp ?_⟩
    have := halfLength_one h0 h1 p.2 (x := 0) le_rfl
    exact (zero_lt_one.trans_le this).ne'
  obtain ⟨M, hM, h⟩ := bd 3
  refine ⟨r, M, hr, hM, fun p hp s hs hs1 hsr => ?_⟩
  let g : V → ℝ := fun y => e ‖(N (p, y)).1‖
  let L : ℂ →L[ℝ] V := s • ContinuousLinearMap.inl ℝ ℂ ℝ
  have Lv (w : ℂ) : L w = (s • w, 0) := by simp [L]
  have nL : ‖L‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w => by
    rw [Lv, Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _), norm_smul, Real.norm_of_nonneg hs.le]
    exact mul_le_mul_of_nonneg_right hs1 (norm_nonneg w)
  have mL (w : ℂ) (hw : w ∈ unitRing true) : L w ∈ ball (0 : V) r := by
    rw [mem_ball_zero_iff, Lv, Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _), norm_smul, Real.norm_of_nonneg hs.le]
    have := mul_lt_mul_of_pos_left hw.2.2 hs
    linarith
  have sg : ContDiffOn ℝ 3 g (ball 0 r) := fun y hy => ((h 0 (by norm_num) p hp y hy).1.of_le (WithTop.coe_le_coe.mpr (le_top : ((3 : ℕ) : ℕ∞) ≤ ⊤))).contDiffWithinAt
  have eq : (fun w => e (halfLength p.1 p.2 (s • w))) = g ∘ L := funext fun w => by rw [Function.comp_apply, Lv]; rfl
  rw [eq]
  have oP : IsOpen (L ⁻¹' ball (0 : V) r) := isOpen_ball.preimage L.continuous
  refine ⟨(sg.comp L.contDiff.contDiffOn fun _ h => h).mono mL, fun j hj w hw => ?_⟩
  have cw : ContDiffAt ℝ 3 (g ∘ L) w := (sg.comp L.contDiff.contDiffOn fun _ h => h).contDiffAt (oP.mem_nhds (mL w hw))
  rw [iteratedFDerivWithin_eq_iteratedFDeriv (unitRing_unique true) (cw.of_le (by exact_mod_cast hj)) hw, ← iteratedFDerivWithin_of_isOpen j oP (mL w hw),
    L.iteratedFDerivWithin_comp_right sg isOpen_ball.uniqueDiffOn oP.uniqueDiffOn (mL w hw) (by exact_mod_cast hj), iteratedFDerivWithin_of_isOpen j isOpen_ball (mL w hw)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) nL)).trans (h j hj p hp _ (mL w hw)).2

theorem length_jets {e : ℝ → ℝ} (he : ∀ t ≠ 0, ContDiffAt ℝ ∞ e t) :
    ∃ r C : ℝ, 0 < r ∧ 0 ≤ C ∧ ∀ p ∈ markBox, ∀ s : ℝ, 0 < s → s ≤ 1 → 2 * s ≤ r → RingJets true 3 C fun w => e (halfLength p.1 p.2 (s • w)) :=
  length_jets_on markBox_compact markBox_range he

variable {U W : Type} [Fintype U] [Fintype W]

omit [Fintype U] [Fintype W] in
/-- The half ring of a half centre keeps the chord distance `s/(6c)` from all centres. -/
theorem half_ring_region {d ε : ℝ} (hd : 0 < d) (hd1 : d < 1 / 2) (A : FiniteDoublingData (realizationCriticalParameter d) U W) (gap : seamGap A ε) (j : W)
    {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1 / 8) (hsε : 5 * s ≤ ε) {y : ℂ} (y0 : 0 ≤ y.re) (y1 : s / 2 < ‖y‖) (y2 : ‖y‖ < 2 * s) :
    markPoint (realizationCriticalParameter d) (Real.Angle.toReal (A.boundaryAngle j)) y ∈ chordRegion A (s / (6 * realizationCriticalParameter d)) := by
  let c := realizationCriticalParameter d
  obtain ⟨c0, c1⟩ : c ∈ Ioo (0 : ℝ) 1 := realizationCriticalParameter_mem_Ioo ⟨hd, by linarith⟩
  have c2 : 1 / 2 ≤ c := realizationCriticalParameter_ge_half hd1.le
  let φ : Real.Angle := A.boundaryAngle j
  let p := boundaryCylinderPoint c φ
  let x := markPoint c φ.toReal y
  have a2 : |y.im / c| ≤ 1 := by rw [abs_div, abs_of_pos c0, div_le_one c0]; linarith [Complex.abs_im_le_norm y]
  have m1 : Real.artanh c ≤ x.1 := le_add_of_nonneg_right (by positivity)
  have m2 : cylinderPoleCoordinates p (cylinderPoint (Real.artanh c) x) = (y.re / c, y.im / c) := by
    rw [cylinderPoint_eq m1]
    refine Prod.ext (add_sub_cancel_left _ _) ?_
    change Real.Angle.toReal (((φ.toReal + y.im / c : ℝ) : Real.Angle) - φ) = _
    rw [Real.Angle.coe_add, Real.Angle.coe_toReal, add_sub_cancel_left, Real.Angle.toReal_coe_eq_self_iff]
    have := Real.pi_gt_three
    constructor <;> linarith [(abs_le.mp a2).1, (abs_le.mp a2).2]
  have flat : cylinderFlatPoleRadius p (cylinderPoint (Real.artanh c) x) = ‖y‖ / c := by
    unfold cylinderFlatPoleRadius
    rw [m2, show (y.re / c) ^ 2 + (y.im / c) ^ 2 = (‖y‖ / c) ^ 2 by rw [div_pow, div_pow, div_pow, Complex.sq_norm, Complex.normSq_apply]; ring]
    exact Real.sqrt_sq (by positivity)
  have low := cylinderPoleChordSeparation_ge_flatRadius_div_three p (cylinderPoint (Real.artanh c) x)
  have up := cylinderPoleChordSeparation_le_sqrt_two_mul_flatRadius p (cylinderPoint (Real.artanh c) x)
  rw [flat] at low up
  have s2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have u1 : ‖y‖ / c ≤ 4 * s := by rw [div_le_iff₀ c0]; nlinarith
  have u2 : cylinderPoleChordSeparation p (cylinderPoint (Real.artanh c) x) ≤ 8 * s := up.trans ((mul_le_mul_of_nonneg_right s2 (by positivity)).trans (by linarith))
  have sm : s / (6 * c) ≤ s / 3 := div_le_div_of_nonneg_left hs.le (by norm_num) (by linarith)
  refine ⟨m1, ?_, fun e => ?_⟩
  · have h1 := gap.1 (.inr j)
    change Real.artanh c ≤ _ at h1
    change Real.artanh c + y.re / c ≤ _
    have : y.re / c ≤ ‖y‖ / c := div_le_div_of_nonneg_right (Complex.re_le_norm y) c0.le
    linarith
  · rcases eq_or_ne e (.inr j) with rfl | hne
    · refine le_trans ?_ low
      rw [show s / (6 * realizationCriticalParameter d) = s / 2 / c / 3 by change s / (6 * c) = _; field_simp; norm_num]
      exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right y1.le c0.le) (by norm_num)
    · have h1 := gap.2 e (.inr j) hne
      have h2 := cylinder_chord_triangle (seamPole A e) (seamPole A (.inr j)) (cylinderPoint (Real.artanh c) x)
      change _ ≤ 3 * (_ + cylinderPoleChordSeparation p _) at h2
      change s / (6 * c) ≤ cylinderPoleChordSeparation (seamPole A e) (cylinderPoint (Real.artanh c) x)
      linarith

/-- For every family of doublings: **The heights of the outer sheets on the half ring of a half centre**, up to the edge. -/
theorem half_height_ring_family {U W : Type} [Fintype U] [Fintype W] {G₀ : ℝ} {Fm : DoublingDataFamily U W} (DF : DoublingFamily G₀ Fm) : ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ A v₀, Fm d A v₀ →
      let c := realizationCriticalParameter d
      let τ := finiteDoublingWaistScale v₀ d
      ∀ (i : Fin 2) (j : W) (s : ℝ), Real.sqrt τ ≤ s → s ≤ 4 * Real.sqrt τ →
        let θ := Real.Angle.toReal (A.boundaryAngle j)
        RingJets true 3 (C * (τ * |Real.log τ|)) fun w => doublingSheets τ d A i (cylinderPoint (Real.artanh c) (markPoint c θ (s • w))) / halfLength c θ (s • w) := by
  obtain ⟨C₁, hC₁, bound⟩ := doubling_height_bound (I := U) (J := W)
  obtain ⟨L, hL, win⟩ := DF.weights
  obtain ⟨ε, hε, seam⟩ := DF.seam
  obtain ⟨r₁, C₂, hr₁, hC₂, len⟩ := length_jets (e := fun t => t⁻¹) fun t ht => contDiffAt_inv ℝ ht
  have gp := DF.pos
  let G := G₀
  have hG : 0 < G := gp
  let C₃ := 216 * (C₁ * ((1 + 3 * L) * (1 / G + 6)))
  have hC₃ : 0 < C₃ := by positivity
  refine ⟨8 * C₃ * (C₂ + 1), by positivity, ?_⟩
  filter_upwards [bound, DF.waist, win, seam, DF.centres, waist_eventually gp (root_log_small (show 0 < min (ε / 20) (min (1 / 32) (r₁ / 8)) by positivity)),
    self_mem_nhdsWithin, (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 2)).filter_mono nhdsWithin_le_nhds]
    with d bound waist win seam cen small hd hd1 A v₀ hA c τ i j s s1 s2 θ
  change 0 < d at hd
  have ht : 0 < τ := finiteDoublingWaistScale_pos _ _
  have hρ : 0 < Real.sqrt τ := Real.sqrt_pos.mpr ht
  have hv := waist A v₀ hA
  obtain ⟨w1, w2, w3⟩ := win A v₀ hA
  obtain ⟨sm, -, lg1⟩ := small _ hv
  change Real.sqrt τ ≤ _ at sm
  change 1 ≤ |Real.log τ| at lg1
  obtain ⟨sm1, sm2⟩ := le_min_iff.mp sm
  obtain ⟨sm2, sm3⟩ := le_min_iff.mp sm2
  have low : d⁻¹ ≤ |Real.log τ| / G := (waist_log_lower hG hd hv).2
  have gap := seam A v₀ hA
  obtain ⟨c0, c1⟩ : c ∈ Ioo (0 : ℝ) 1 := realizationCriticalParameter_mem_Ioo ⟨hd, by linarith⟩
  have c2 : 1 / 2 ≤ c := realizationCriticalParameter_ge_half hd1.le
  have hs : 0 < s := hρ.trans_le s1
  let r := s / (6 * c)
  have hr : 0 < r := by positivity
  have rs : r ≤ s / 3 := div_le_div_of_nonneg_left hs.le (by norm_num) (by linarith)
  let D : Set (ℝ × ℝ) := {v | 0 ≤ v.1 ∧ 3 < ‖(⟨v.1, v.2⟩ : ℂ)‖ ∧ ‖(⟨v.1, v.2⟩ : ℂ)‖ < 12}
  have pt (v : ℝ × ℝ) : (Real.artanh c + r * v.1, θ + r * v.2) = markPoint c θ ((s / 6) • (⟨v.1, v.2⟩ : ℂ)) := by
    refine Prod.ext ?_ ?_
    · change Real.artanh c + s / (6 * c) * v.1 = Real.artanh c + ((s / 6) • (⟨v.1, v.2⟩ : ℂ)).re / c
      rw [Complex.smul_re, smul_eq_mul]; field_simp
    · change θ + s / (6 * c) * v.2 = θ + ((s / 6) • (⟨v.1, v.2⟩ : ℂ)).im / c
      rw [Complex.smul_im, smul_eq_mul]; field_simp
  obtain ⟨⟨h1, h2⟩, h3⟩ := bound A (cen A v₀ hA) τ r r (Real.artanh c) θ i D ht hr (by linarith) hr le_rfl fun v hv => by
    rw [pt v]
    have n : ‖(s / 6) • (⟨v.1, v.2⟩ : ℂ)‖ = s / 6 * ‖(⟨v.1, v.2⟩ : ℂ)‖ := by rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    refine half_ring_region hd hd1 A gap j hs (by linarith) (by linarith) ?_ ?_ ?_
    · rw [Complex.smul_re, smul_eq_mul]; exact mul_nonneg (by positivity) hv.1
    · rw [n]; have := mul_lt_mul_of_pos_left hv.2.1 (show 0 < s / 6 by positivity); linarith
    · rw [n]; have := mul_lt_mul_of_pos_left hv.2.2 (show 0 < s / 6 by positivity); linarith
  -- the size of the bound
  have size : C₁ * heightBound τ d r A ≤ C₁ * ((1 + 3 * L) * (1 / G + 6)) * (τ * |Real.log τ|) := by
    have m : mass A ≤ 3 * L := by unfold mass; linarith
    have e1 : Real.log r = Real.log s - Real.log (6 * c) := Real.log_div hs.ne' (by positivity)
    have l6 : 0 ≤ Real.log (6 * c) := Real.log_nonneg (by linarith)
    have l6' : Real.log (6 * c) ≤ 5 := by linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 6 * c by positivity)]
    have ls : Real.log τ / 2 ≤ Real.log s := by rw [← Real.log_sqrt ht.le]; exact Real.log_le_log hρ s1
    have ls' : Real.log s ≤ 0 := Real.log_nonpos hs.le (by linarith)
    have ab := neg_abs_le (Real.log τ)
    have lr' : |Real.log r| ≤ |Real.log τ| + 5 := by rw [e1, abs_of_nonpos (by linarith)]; linarith
    have tot : d⁻¹ + |Real.log r| ≤ (1 / G + 6) * |Real.log τ| := by
      have : d⁻¹ ≤ 1 / G * |Real.log τ| := low.trans (le_of_eq (by ring))
      linarith
    have m0 := mass_nonneg A
    calc C₁ * heightBound τ d r A = C₁ * (τ * ((1 + mass A) * (d⁻¹ + |Real.log r|))) := rfl
      _ ≤ C₁ * (τ * ((1 + 3 * L) * ((1 / G + 6) * |Real.log τ|))) := by gcongr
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
  have mΛ : MapsTo Λ (unitRing true) D := fun w hw => by
    have a0 : 0 ≤ w.re := hw.1
    have a1 := hw.2.1
    have a2 := hw.2.2
    refine ⟨mul_nonneg (by norm_num) a0, ?_⟩
    rw [eΛ, norm_smul, Real.norm_of_nonneg (by norm_num)]
    constructor <;> linarith
  let D' : Set (ℝ × ℝ) := {v | 0 < v.1 ∧ 3 < ‖(⟨v.1, v.2⟩ : ℂ)‖ ∧ ‖(⟨v.1, v.2⟩ : ℂ)‖ < 12}
  have cC : Continuous fun v : ℝ × ℝ => ‖(⟨v.1, v.2⟩ : ℂ)‖ := (Complex.equivRealProdCLM.symm.continuous).norm
  have oD : IsOpen D' := (isOpen_lt continuous_const continuous_fst).inter ((isOpen_lt continuous_const cC).inter (isOpen_lt cC continuous_const))
  have sD : D' ⊆ D := fun v hv => ⟨hv.1.le, hv.2⟩
  let g : ℂ → ℝ := doublingHeight τ d A i (Real.artanh c) θ r ∘ Λ
  have cg : ContDiffOn ℝ 3 g (unitRing true) := h1.comp Λ.contDiff.contDiffOn mΛ
  have bg : ∀ k ≤ 3, ∀ w ∈ unitRing true, ‖iteratedFDerivWithin ℝ k g (unitRing true) w‖ ≤ C₃ * (τ * |Real.log τ|) := by
    refine within_of_interior (unitRing_unique true) (side_closure true ring_open) cg fun k hk w hw => ?_
    have hw' := interior_subset hw
    have re : 0 < w.re := by
      have h : w ∈ interior {z : ℂ | 0 ≤ z.re} := interior_mono (fun z hz => hz.1) hw
      rwa [Complex.interior_setOfPred_le_re] at h
    have mw : Λ w ∈ D' := ⟨mul_pos (by norm_num) re, (mΛ hw').2⟩
    rw [← iteratedFDerivWithin_of_isOpen k (oD.preimage Λ.continuous) mw,
      Λ.iteratedFDerivWithin_comp_right (h1.mono sD) oD.uniqueDiffOn (oD.preimage Λ.continuous).uniqueDiffOn mw (by exact_mod_cast hk), iteratedFDerivWithin_of_isOpen k oD mw]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have p6 : ‖Λ‖ ^ k ≤ 216 := (pow_le_pow_left₀ (norm_nonneg _) nΛ k).trans ((pow_le_pow_right₀ (by norm_num) hk).trans (by norm_num))
    calc _ ≤ C₁ * ((1 + 3 * L) * (1 / G + 6)) * (τ * |Real.log τ|) * 216 := mul_le_mul ((h2 k hk _ (sD mw)).trans size) p6 (by positivity) (by positivity)
      _ = _ := by ring
  obtain ⟨l1, l2⟩ := len (c, θ) (mem_markBox hd hd1 _) s hs (by linarith) (by linarith)
  have T0 : 0 ≤ C₃ * (τ * |Real.log τ|) := by positivity
  have pr := within_mul (unitRing_unique true) T0 hC₂ cg l1 bg l2
  have ef : EqOn (fun w => doublingSheets τ d A i (cylinderPoint (Real.artanh c) (markPoint c θ (s • w))) / halfLength c θ (s • w)) (fun w => g w * (halfLength c θ (s • w))⁻¹) (unitRing true) := fun w hw => by
    have := h3 _ (mΛ hw)
    rw [pt, eΛ, smul_smul, div_mul_cancel₀ _ (by norm_num)] at this
    change _ / _ = _ * _
    rw [div_eq_mul_inv]
    exact congrArg (· * _) this
  refine ⟨(cg.mul l1).congr ef, fun k hk w hw => ?_⟩
  rw [iteratedFDerivWithin_congr ef hw]
  refine (pr k hk w hw).trans ?_
  calc 8 * (C₃ * (τ * |Real.log τ|)) * C₂ = 8 * C₃ * C₂ * (τ * |Real.log τ|) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) (by positivity)

/-- **The heights of the outer sheets on the half ring of a half centre**, up to the edge. -/
theorem half_height_ring (γ b : ℕ) [NeZero γ] [NeZero b] : ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ F : IndependentDoublingForces γ b, ‖F‖ ≤ d ^ 2 →
    ∀ z : AdmissibleCriticalDoublingCoordinates γ b d, z.val = input γ b (branchRadius γ b) d F →
      let c := realizationCriticalParameter d
      let A := referenceData γ b d z
      let τ := referenceWaist γ b d
      ∀ (i : Fin 2) (j : ZMod b) (s : ℝ), Real.sqrt τ ≤ s → s ≤ 4 * Real.sqrt τ →
        let θ := Real.Angle.toReal (A.boundaryAngle j)
        RingJets true 3 (C * (τ * |Real.log τ|)) fun w => doublingSheets τ d A i (cylinderPoint (Real.artanh c) (markPoint c θ (s • w))) / halfLength c θ (s • w) := by
  obtain ⟨C, hC, h⟩ := half_height_ring_family (matched_doublingFamily γ b)
  exact ⟨C, hC, h.mono fun d h F hF z hz => h _ _ ⟨⟨F, z, hF, hz, rfl⟩, rfl⟩⟩

/-- The gap of the plateau in terms of the field on the catenoid, up to the edge. -/
theorem half_gap_edge : ∃ ε : ℝ, 0 < ε ∧ ∀ d : ℝ, 0 < d → d ≤ 1 / 2 → ∀ τ : ℝ, 0 < τ → Real.sqrt τ ≤ ε → ∀ {U W : Type} [Fintype U] [Fintype W]
    (A : FiniteDoublingData (realizationCriticalParameter d) U W) (α K : ℝ) (j : W) (B : ℝ → ℝ → ℝ) (v : ℂ → ℝ), forcedHalfData A τ d α K j B v →
    let c := realizationCriticalParameter d
    let θ := Real.Angle.toReal (A.boundaryAngle j)
    let ρ := Real.sqrt τ
    ∀ (B' : Plane → ℝ) (W : Plane → Plane), EqOn (uncurry B) B' (closedBall 0 (4 * ρ)) →
      (∀ x : Plane, ‖x‖ ≤ 32 * ρ → 0 ≤ x.1 → nativeBoundaryHorizontal c θ (W x) = x ∧ ‖W x‖ ≤ 4 * ‖x‖ ∧ 0 ≤ (W x).1) →
      ∀ z : ℂ, 0 ≤ z.re → ρ < ‖z‖ → ‖z‖ < 4 * ρ → v z = heightGraphAreaDensity (pull B') z * finiteDoublingVerticalHalfGapPullback θ τ d A (W (z.re, z.im)) := by
  obtain ⟨r, _, hr, _, chart⟩ := criticalBranch_nativeBoundary_uniform_halfDisk_inverse
  refine ⟨r / 32, by positivity, ?_⟩
  intro d hd hd1 τ ht hτ U V₁ _ _ A α K j B v hdata c θ ρ B' W eB hW z z0 z1 z2
  have hρ : 0 < ρ := Real.sqrt_pos.mpr ht
  change ρ ≤ _ at hτ
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hgap⟩ := hdata
  have nz : ‖((z.re, z.im) : Plane)‖ ≤ ‖z‖ := plane_norm z
  have mz : ((z.re, z.im) : Plane) ∈ halfCollar ρ := by
    refine ⟨z0, ?_⟩
    rw [show articlePregluingRadiusSq (z.re, z.im) = ‖z‖ ^ 2 by rw [Complex.sq_norm, Complex.normSq_apply]; unfold articlePregluingRadiusSq; ring]
    exact ⟨pow_le_pow_left₀ hρ.le z1.le 2, pow_le_pow_left₀ (norm_nonneg _) z2.le 2⟩
  obtain ⟨_, w, _, h₁, h₂, _, h₄⟩ := hgap (z.re, z.im) mz
  obtain ⟨e₁, e₂, _⟩ := hW (z.re, z.im) (by linarith) z0
  have ew : w = W (z.re, z.im) := (chart d hd hd1 (A.boundaryAngle j)).1 (by rw [mem_ball_zero_iff]; linarith) (by rw [mem_ball_zero_iff]; linarith) (h₂.trans e₁.symm)
  have eG : (fun z : ℂ => uncurry B (z.re, z.im)) =ᶠ[𝓝 z] pull B' := by
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds z2] with y hy
    exact eB (by rw [mem_closedBall_zero_iff]; exact (plane_norm y).trans (le_of_lt hy))
  have h₅ : v z = heightGraphAreaDensity (fun z : ℂ => uncurry B (z.re, z.im)) z * finiteDoublingVerticalHalfGapPullback θ τ d A w := h₄
  rw [h₅, ew]
  unfold heightGraphAreaDensity
  rw [eG.fderiv_eq]

/-- For every family of doublings: **The gap of the plateaus at the half centres**, continued to the whole half ring by the field on the catenoid. -/
theorem half_gap_wide_ring_family {U W : Type} [Fintype U] [Fintype W] {G₀ : ℝ} {Fm : DoublingDataFamily U W} (DF : DoublingFamily G₀ Fm) {α K₀ : ℝ} (ha : 0 < α) (ha1 : α < 1) :
    ∃ (r₀ K C : ℝ), 0 < r₀ ∧ 0 < K ∧ 0 < C ∧ ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ A v₀, Fm d A v₀ →
      let c := realizationCriticalParameter d
      let τ := finiteDoublingWaistScale v₀ d
      ∀ (j : W) (B : ℝ → ℝ → ℝ) (v : ℂ → ℝ), forcedHalfData A τ d α K₀ j B v →
        ∃ (B' : Plane → ℝ) (k : ℝ) (v' : ℂ → ℝ), EqOn (uncurry B) B' (closedBall 0 (4 * Real.sqrt τ)) ∧ BridgeTail.MiddleGraph true α K r₀ k 0 0 B' ∧
          (∀ x ∈ ball (0 : Plane) r₀, ∃ w : Plane, ‖w‖ ≤ 4 * ‖x‖ ∧ nativeBoundaryHorizontal c (Real.Angle.toReal (A.boundaryAngle j)) w = x ∧
            nativeBoundaryChartHeight c (Real.Angle.toReal (A.boundaryAngle j)) w = B' x) ∧
          (∀ x : ℂ, 0 ≤ x.re → Real.sqrt τ < ‖x‖ → ‖x‖ < 4 * Real.sqrt τ → v x = v' x) ∧
          ∀ s : ℝ, Real.sqrt τ / 4 ≤ s → s ≤ 8 * Real.sqrt τ → RingJets true 4 (C * (τ * |Real.log τ|)) fun w => v' (s • w) := by
  obtain ⟨ε₀, r₀, K, hε₀, hr₀, hK, data⟩ := doubling_half_data ha ha1
  obtain ⟨C₁, h₁, wide⟩ := DF.wide ha ha1 hr₀
  obtain ⟨εg, hεg, gapeq⟩ := half_gap_edge
  have gp := DF.pos
  refine ⟨r₀, K, 4096 * C₁, hr₀, hK, by positivity, ?_⟩
  filter_upwards [DF.waist, DF.above, wide, waist_eventually gp (root_log_small (show 0 < min ε₀ εg by positivity)),
    self_mem_nhdsWithin, (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 2)).filter_mono nhdsWithin_le_nhds]
    with d waist above wide small hd hd1 A v₀ hA c τ j B v hdata
  change 0 < d at hd
  have ht : 0 < τ := finiteDoublingWaistScale_pos _ _
  have hρ : 0 < Real.sqrt τ := Real.sqrt_pos.mpr ht
  have hv := waist A v₀ hA
  have hp := above A v₀ hA
  have sm := (small _ hv).1
  change Real.sqrt τ ≤ _ at sm
  obtain ⟨t₁, t₂⟩ := le_min_iff.mp sm
  obtain ⟨B', k, eB, mid, -, native⟩ := data d hd hd1.le τ ht t₁ A hp K₀ j B v hdata
  obtain ⟨w', hw', wideB⟩ := wide A v₀ hA j
  obtain ⟨mu, nu⟩ := wideB B' native
  have geq := gapeq d hd hd1.le τ ht t₂ A α K₀ j B v hdata B' w' eB hw'
  refine ⟨B', k, _, eB, mid, native, geq, fun s s1 s2 => ?_⟩
  obtain ⟨r1, r2⟩ := wide_ring true (u := fun x : ℂ => heightGraphAreaDensity (pull B') x * finiteDoublingVerticalHalfGapPullback (Real.Angle.toReal (A.boundaryAngle j)) τ d A (w' (x.re, x.im))) hρ s1 s2 mu nu
  exact ⟨r1, fun j hj w hw => (r2 j hj w hw).trans (le_of_eq (by ring))⟩


end Steklov.Realization.Analytic.Collar
