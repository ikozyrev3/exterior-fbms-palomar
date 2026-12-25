module

public import SteklovLean.Realization.Analytic.DoublingCut
public import SteklovLean.Realization.Analytic.EdgeHeight
public import SteklovLean.Realization.Analytic.FullCentre
public import SteklovLean.Realization.Analytic.HalfSheetBound
public import SteklovLean.Realization.Finite.DoublingEdgeNeumann
public import SteklovLean.Realization.Nonlinear.RingHeightFour
public import SteklovLean.Realization.Nonlinear.SheetHeightsFour

@[expose] public section

/-! **The doubling near its centres as a normal graph over the catenoid, through order four**, for lem:nonlinear in the collars. These are `full_centre_height` and `half_centre_height_family` with the
lemmas they rest on, stated there through order three, with the same proofs. -/
noncomputable section
open Set Metric Filter Topology Function Manifold
open scoped ContDiff
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.ScaledHolder SteklovLean.Realization.Finite.BridgeTail
open SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.InitialError SteklovLean.Realization.Finite.AnnulusGraph
open SteklovLean.Realization.Finite.ForceBallField SteklovLean.Realization.Finite.FieldChord
open SteklovLean.Realization.Finite.StackOuter hiding planeC
namespace Steklov.Realization.Nonlinear
open Analytic Analytic.Jets Analytic.Collar
open SteklovLean.FraserSargentProperEmbedding (HalfCylinder)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option autoImplicit false

local notation "Plane" => ℝ × ℝ
theorem open_patch_four {Ω : Set ℂ} (oM : IsOpen Ω) {H : ℂ → ℝ} {R s κ : ℝ} (hR : 0 < R) (hs : 0 < s) (hsR : s ≤ R / 2) (cH : ContDiffOn ℝ 4 H (Ω))
    (bH : ∀ j ≤ 4, ∀ x ∈ Ω, ‖iteratedFDerivWithin ℝ j H (Ω) x‖ ≤ κ) {z₀ : ℂ} {D : Set Plane} (hD : IsOpen D)
    (m : ∀ v ∈ D, R⁻¹ • (z₀ + s • planeC v) ∈ Ω) : C4Bound D κ fun v => H (R⁻¹ • (z₀ + s • planeC v)) := by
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
  have cK : ContDiffOn ℝ 4 K O := cH.comp (contDiff_const.add contDiff_id).contDiffOn fun _ h => h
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

theorem within_open_four {S O : Set ℂ} (hS : UniqueDiffOn ℝ S) (hO : IsOpen O) (sub : O ⊆ S) {f : ℂ → ℝ} {M : ℝ} (cf : ContDiffOn ℝ 4 f S)
    (bf : ∀ j ≤ 4, ∀ x ∈ S, ‖iteratedFDerivWithin ℝ j f S x‖ ≤ M) : ContDiffOn ℝ 4 f O ∧ ∀ j ≤ 4, ∀ x ∈ O, ‖iteratedFDerivWithin ℝ j f O x‖ ≤ M := by
  refine ⟨cf.mono sub, fun j hj x hx => ?_⟩
  have := bf j hj x (sub hx)
  rwa [iteratedFDerivWithin_eq_iteratedFDeriv hS ((cf.contDiffAt (mem_of_superset (hO.mem_nhds hx) sub)).of_le (by exact_mod_cast hj)) (sub hx),
    ← iteratedFDerivWithin_of_isOpen j hO hx] at this

theorem length_jets_on_four {K : Set (ℝ × ℝ)} (hK : IsCompact K) (hK1 : ∀ p ∈ K, 0 < p.1 ∧ p.1 < 1) {e : ℝ → ℝ} (he : ∀ t ≠ 0, ContDiffAt ℝ ∞ e t) :
    ∃ r C : ℝ, 0 < r ∧ 0 ≤ C ∧ ∀ p ∈ K, ∀ s : ℝ, 0 < s → s ≤ 1 → 2 * s ≤ r → RingJets true 4 C fun w => e (halfLength p.1 p.2 (s • w)) := by
  let Z := (ℝ × ℝ) × (ℂ × ℝ)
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
  obtain ⟨M, hM, h⟩ := bd 4
  refine ⟨r, M, hr, hM, fun p hp s hs hs1 hsr => ?_⟩
  let g : (ℂ × ℝ) → ℝ := fun y => e ‖(N (p, y)).1‖
  let L : ℂ →L[ℝ] (ℂ × ℝ) := s • ContinuousLinearMap.inl ℝ ℂ ℝ
  have Lv (w : ℂ) : L w = (s • w, 0) := by simp [L]
  have nL : ‖L‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w => by
    rw [Lv, Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _), norm_smul, Real.norm_of_nonneg hs.le]
    exact mul_le_mul_of_nonneg_right hs1 (norm_nonneg w)
  have mL (w : ℂ) (hw : w ∈ unitRing true) : L w ∈ ball (0 : (ℂ × ℝ)) r := by
    rw [mem_ball_zero_iff, Lv, Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _), norm_smul, Real.norm_of_nonneg hs.le]
    have := mul_lt_mul_of_pos_left hw.2.2 hs
    linarith
  have sg : ContDiffOn ℝ 4 g (ball 0 r) := fun y hy => ((h 0 (by norm_num) p hp y hy).1.of_le (WithTop.coe_le_coe.mpr (le_top : ((4 : ℕ) : ℕ∞) ≤ ⊤))).contDiffWithinAt
  have eq : (fun w => e (halfLength p.1 p.2 (s • w))) = g ∘ L := funext fun w => by rw [Function.comp_apply, Lv]; rfl
  rw [eq]
  have oP : IsOpen (L ⁻¹' ball (0 : (ℂ × ℝ)) r) := isOpen_ball.preimage L.continuous
  refine ⟨(sg.comp L.contDiff.contDiffOn fun _ h => h).mono mL, fun j hj w hw => ?_⟩
  have cw : ContDiffAt ℝ 4 (g ∘ L) w := (sg.comp L.contDiff.contDiffOn fun _ h => h).contDiffAt (oP.mem_nhds (mL w hw))
  rw [iteratedFDerivWithin_eq_iteratedFDeriv (unitRing_unique true) (cw.of_le (by exact_mod_cast hj)) hw, ← iteratedFDerivWithin_of_isOpen j oP (mL w hw),
    L.iteratedFDerivWithin_comp_right sg isOpen_ball.uniqueDiffOn oP.uniqueDiffOn (mL w hw) (by exact_mod_cast hj), iteratedFDerivWithin_of_isOpen j isOpen_ball (mL w hw)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) nL)).trans (h j hj p hp _ (mL w hw)).2

theorem length_jets_four {e : ℝ → ℝ} (he : ∀ t ≠ 0, ContDiffAt ℝ ∞ e t) :
    ∃ r C : ℝ, 0 < r ∧ 0 ≤ C ∧ ∀ p ∈ markBox, ∀ s : ℝ, 0 < s → s ≤ 1 → 2 * s ≤ r → RingJets true 4 C fun w => e (halfLength p.1 p.2 (s • w)) :=
  length_jets_on_four markBox_compact markBox_range he

theorem full_height_ring_four (γ b : ℕ) [NeZero γ] [NeZero b] : ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ F : IndependentDoublingForces γ b, ‖F‖ ≤ d ^ 2 →
    ∀ z : AdmissibleCriticalDoublingCoordinates γ b d, z.val = input γ b (branchRadius γ b) d F →
      let c := realizationCriticalParameter d
      let A := referenceData γ b d z
      let τ := referenceWaist γ b d
      ∀ (i : Fin 2) (j : ZMod γ) (s : ℝ), Real.sqrt τ ≤ s → s ≤ 4 * Real.sqrt τ →
        let f := fun w : ℂ => doublingSheets τ d A i (cylinderPoint (Real.artanh c) (markStrip (A.fullPole j).val (s • w)))
        ContDiffOn ℝ 4 f (unitRing false) ∧ ∀ k ≤ 4, ∀ w ∈ unitRing false, ‖iteratedFDerivWithin ℝ k f (unitRing false) w‖ ≤ C * (τ * |Real.log τ|) := by
  obtain ⟨C₁, hC₁, bound⟩ := doubling_height_bound_four (I := ZMod γ) (J := ZMod b)
  obtain ⟨L, hL, win⟩ := matched_normal_window γ b one_pos one_pos
  obtain ⟨ε, hε, -, seam⟩ := matched_seam_gap γ b
  have gp := half_pos (doublingSourceGamma_pos γ b)
  let G := doublingSourceGamma γ b / 2
  have hG : 0 < G := gp
  refine ⟨1296 * (C₁ * ((1 + 3 * L) * (15 / G + 6))), by positivity, ?_⟩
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
  have p6 : ‖Λ‖ ^ k ≤ 1296 := (pow_le_pow_left₀ (norm_nonneg _) nΛ k).trans ((pow_le_pow_right₀ (by norm_num) hk).trans (by norm_num))
  calc _ ≤ C₁ * ((1 + 3 * L) * (15 / G + 6)) * (τ * |Real.log τ|) * 1296 := mul_le_mul ((h2 k hk _ (mΛ hw)).trans size) p6 (by positivity) (by positivity)
    _ = _ := by ring

theorem half_height_ring_family_four {U W : Type} [Fintype U] [Fintype W] {G₀ : ℝ} {Fm : DoublingDataFamily U W} (DF : DoublingFamily G₀ Fm) : ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ A v₀, Fm d A v₀ →
      let c := realizationCriticalParameter d
      let τ := finiteDoublingWaistScale v₀ d
      ∀ (i : Fin 2) (j : W) (s : ℝ), Real.sqrt τ ≤ s → s ≤ 4 * Real.sqrt τ →
        let θ := Real.Angle.toReal (A.boundaryAngle j)
        RingJets true 4 (C * (τ * |Real.log τ|)) fun w => doublingSheets τ d A i (cylinderPoint (Real.artanh c) (markPoint c θ (s • w))) / halfLength c θ (s • w) := by
  obtain ⟨C₁, hC₁, bound⟩ := doubling_height_bound_four (I := U) (J := W)
  obtain ⟨L, hL, win⟩ := DF.weights
  obtain ⟨ε, hε, seam⟩ := DF.seam
  obtain ⟨r₁, C₂, hr₁, hC₂, len⟩ := length_jets_four (e := fun t => t⁻¹) fun t ht => contDiffAt_inv ℝ ht
  have gp := DF.pos
  let G := G₀
  have hG : 0 < G := gp
  let C₃ := 1296 * (C₁ * ((1 + 3 * L) * (1 / G + 6)))
  have hC₃ : 0 < C₃ := by positivity
  refine ⟨16 * C₃ * (C₂ + 1), by positivity, ?_⟩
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
  have cg : ContDiffOn ℝ 4 g (unitRing true) := h1.comp Λ.contDiff.contDiffOn mΛ
  have bg : ∀ k ≤ 4, ∀ w ∈ unitRing true, ‖iteratedFDerivWithin ℝ k g (unitRing true) w‖ ≤ C₃ * (τ * |Real.log τ|) := by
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
    have p6 : ‖Λ‖ ^ k ≤ 1296 := (pow_le_pow_left₀ (norm_nonneg _) nΛ k).trans ((pow_le_pow_right₀ (by norm_num) hk).trans (by norm_num))
    calc _ ≤ C₁ * ((1 + 3 * L) * (1 / G + 6)) * (τ * |Real.log τ|) * 1296 := mul_le_mul ((h2 k hk _ (sD mw)).trans size) p6 (by positivity) (by positivity)
      _ = _ := by ring
  obtain ⟨l1, l2⟩ := len (c, θ) (mem_markBox hd hd1 _) s hs (by linarith) (by linarith)
  have T0 : 0 ≤ C₃ * (τ * |Real.log τ|) := by positivity
  have pr := within_mul_four (unitRing_unique true) T0 hC₂ cg l1 bg l2
  have ef : EqOn (fun w => doublingSheets τ d A i (cylinderPoint (Real.artanh c) (markPoint c θ (s • w))) / halfLength c θ (s • w)) (fun w => g w * (halfLength c θ (s • w))⁻¹) (unitRing true) := fun w hw => by
    have := h3 _ (mΛ hw)
    rw [pt, eΛ, smul_smul, div_mul_cancel₀ _ (by norm_num)] at this
    change _ / _ = _ * _
    rw [div_eq_mul_inv]
    exact congrArg (· * _) this
  refine ⟨(cg.mul l1).congr ef, fun k hk w hw => ?_⟩
  rw [iteratedFDerivWithin_congr ef hw]
  refine (pr k hk w hw).trans ?_
  calc 16 * (C₃ * (τ * |Real.log τ|)) * C₂ = 16 * C₃ * C₂ * (τ * |Real.log τ|) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) (by positivity)

theorem full_centre_height_four (γ b : ℕ) [NeZero γ] [NeZero b] {α K₀ : ℝ} (ha : 0 < α) (ha1 : α < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ F : IndependentDoublingForces γ b, ‖F‖ ≤ d ^ 2 →
      ∀ z : AdmissibleCriticalDoublingCoordinates γ b d, z.val = input γ b (branchRadius γ b) d F →
      let c := realizationCriticalParameter d
      let A := referenceData γ b d z
      let τ := referenceWaist γ b d
      let R := 5 / 2 * Real.sqrt τ
      ∀ (hc : 0 < c) (hc1 : c < 1) (h : fullGraphs A τ d) (i : ZMod γ) (B gap : Plane → ℝ), fullMatchedData A τ d α K₀ i B gap → ∀ sign : ℝ, |sign| = 1 →
        let p := (A.fullPole i).val
        let T := fullTube hc hc1 p.1 (Real.Angle.toReal p.2)
        ∃ (g : ℂ → ℝ) (ξ : ℂ → ℂ) (H : ℂ → ℝ),
          (∀ w ∈ unitRing false, ‖R • w‖ ≤ 3 * Real.sqrt τ → articlePregluingPlateauGraph sign B gap ((R • w).re, (R • w).im) = g w) ∧
          (∀ w ∈ unitRing false, 2 * Real.sqrt τ ≤ ‖R • w‖ → ‖R • w‖ < 4 * Real.sqrt τ → ∀ (χ : ℝ → ℝ) (a k b' c' : ℝ),
            fullInterpolant χ a k b' c' (Real.sqrt τ) (curry B) gap (h.outer hc hc1 i) sign ((R • w).re, (R • w).im) = g w) ∧
          (∀ w ∈ unitRing false, 4 * Real.sqrt τ ≤ ‖R • w‖ → ∃ x : ℂ, ‖x - R • w‖ ≤ R / 10 ∧
            T (x, doublingSheets τ d A (sideSheet sign) (cylinderPoint (Real.artanh c) (markStrip p x))) = (R • w, g w)) ∧
          ContinuousOn ξ (midRing false) ∧
          (∀ x ∈ midRing false, x + ξ x ∈ unitRing false ∧ ‖ξ x‖ ≤ C * Real.sqrt τ ∧ T (R • x, H x) = (R • (x + ξ x), g (x + ξ x)) ∧
            ∀ y : ℂ, ‖y - x‖ ≤ 1 / 10 → ∀ s : ℝ, |s| ≤ 7 * Real.sqrt τ → T (R • x, s) = (R • y, g y) → y = x + ξ x ∧ s = H x) ∧
          ContDiffOn ℝ 4 H (midRing false) ∧ ∀ j ≤ 4, ∀ x ∈ midRing false, ‖iteratedFDerivWithin ℝ j H (midRing false) x‖ ≤ C * (τ * |Real.log τ|) := by
  obtain ⟨ε₀, r₀, K, C₁, hε₀, hr₀, hK, hC₁, gapring⟩ := full_gap_wide_ring γ b (K₀ := K₀) ha ha1
  obtain ⟨C₂, hC₂, sheet⟩ := full_height_ring_four γ b
  obtain ⟨r', M, hr', hM, bT⟩ := tube_bounds_full
  obtain ⟨r₁, r₂, N, hr₁, hr₂, hN, inv⟩ := full_tube_inverse
  let r := min r' (min (1 / 2) ε₀)
  have hr : 0 < r := by positivity
  obtain ⟨ρ₀, C₃, hρ₀, hC₃, main⟩ := centre_height_four false cutWeight_smooth cutWeight_one hr hr₀ hr₁ hr₂ hM hN hK.le
  obtain ⟨δ, hδ, near⟩ := full_sheet_near (show (0 : ℝ) < 1 / 4 by norm_num)
  obtain ⟨_, _, win⟩ := matched_normal_window γ b one_pos one_pos
  have gp := half_pos (doublingSourceGamma_pos γ b)
  let C₀ := max C₁ C₂
  have hC₀ : 0 < C₀ := lt_max_of_lt_left hC₁
  refine ⟨C₃ * 3 + C₃ * C₀ + 1, by positivity, ?_⟩
  filter_upwards [gapring, sheet, win, matched_centres γ b, full_centres_far 1, waist_eventually gp (cut_sizes hC₀.le hρ₀), waist_eventually gp (root_log_small (show 0 < min δ (r₂ / (8 + C₃)) by positivity)),
    self_mem_nhdsWithin, (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 2)).filter_mono nhdsWithin_le_nhds]
    with d gapring sheet win cen far sizes small hd hd1 F hF z hz c A τ R hc hc1 h i B gap hdata sign hsg p T
  change 0 < d at hd
  have ht : 0 < τ := finiteDoublingWaistScale_pos _ _
  let ρ := Real.sqrt τ
  have hρ : 0 < ρ := Real.sqrt_pos.mpr ht
  obtain ⟨hv, _, _, _, _, _, _, _, _, _, _, _, ctrl, _⟩ := win F hF z hz
  obtain ⟨sm, _, lg⟩ := small _ hv
  obtain ⟨sm, smr⟩ := le_min_iff.mp sm
  change ρ ≤ δ at sm
  change ρ ≤ r₂ / (8 + C₃) at smr
  rw [le_div_iff₀ (by positivity)] at smr
  change 1 ≤ |Real.log τ| at lg
  obtain ⟨z1, z2, -, z4, z5, z6, z7⟩ := sizes _ hv
  let κ := C₀ * (τ * |Real.log τ|)
  have hκ : 0 < κ := by positivity
  change 0 < R at z1
  change R ≤ ρ₀ at z2
  change κ ≤ ρ₀ at z4
  change κ ^ 2 ≤ ρ₀ * R at z5
  change R + κ ^ 2 / R ≤ 3 * ρ at z6
  change κ ≤ ρ at z7
  have eR : R = 5 / 2 * ρ := rfl
  have h12 : 12 ≤ annulusRadius c p.1 := far _ (cen F hF z hz i)
  obtain ⟨B', k, v, eB, mid, native, egap, jv⟩ := gapring F hF z hz i B gap hdata
  obtain ⟨v1, v2⟩ := jv R (by rw [eR]; linarith) (by rw [eR]; linarith)
  obtain ⟨f1, f2⟩ := sheet F hF z hz (sideSheet sign) i (5 / 4 * R) (by rw [eR]; linarith) (by rw [eR]; linarith)
  have T0 : 0 ≤ τ * |Real.log τ| := by positivity
  have ja : RingJets false 4 κ (fun w => sign * v (R • w)) := by
    refine (RingJets.smul (f := fun w => v (R • w)) ⟨v1, v2⟩ sign).mono ?_
    rw [hsg, one_mul]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) T0
  let Fh : ℂ → ℝ := fun x => doublingSheets τ d A (sideSheet sign) (cylinderPoint (Real.artanh c) (markStrip p x))
  obtain ⟨G, iG, bG⟩ := inv c hc hc1 p.1 (Real.Angle.toReal p.2) h12
  have hT := (bT c hc hc1 p.1 (Real.Angle.toReal p.2) h12).mono hr (min_le_left _ _)
  obtain ⟨o, ξ, H, -, o1, c1, c2, c3, -, c5⟩ := main T G B' (fun w => sign * v (R • w)) Fh R κ hT iG bG (fun _ _ => mem_univ _) (MiddleJets.of_graph mid)
    (fun x hx hx' => by
      have n := (norm_fst_le _).trans_lt (mem_ball_zero_iff.mp hx.2)
      exact full_base_graph hc hc1 p native h12 (n.trans_le ((min_le_right _ _).trans (min_le_left _ _))) (n.trans_le ((min_le_right _ _).trans (min_le_right _ _))) hx')
    z1 z2 hκ z4 z5 (ja.1.of_le (by norm_num)) (fun j hj w hw => ja.2 j (by omega) w hw) f1
    (fun j hj w hw => (f2 j hj w hw).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) T0))
  have nRw (w : ℂ) : ‖R • w‖ = 5 / 2 * ρ * ‖w‖ := by rw [norm_smul, Real.norm_of_nonneg z1.le]
  let g : ℂ → ℝ := fun w => cutWeight w * (pull B' (R • w) + sign * v (R • w)) + (1 - cutWeight w) * o w
  have plate (w : ℂ) (w1 : ρ < ‖R • w‖) (w4 : ‖R • w‖ < 4 * ρ) : articlePregluingPlateauGraph sign (uncurry (curry B)) gap ((R • w).re, (R • w).im) = pull B' (R • w) + sign * v (R • w) := by
    have : (((R • w).re, (R • w).im) : Plane) ∈ closedBall (0 : Plane) (4 * ρ) := mem_closedBall_zero_iff.mpr ((plane_norm _).trans w4.le)
    unfold articlePregluingPlateauGraph
    rw [uncurry_curry, eB this, ← egap _ ⟨w1, w4, fun h => absurd h (by simp)⟩]
    rfl
  refine ⟨g, ξ, H, fun w hw w3 => ?_, fun w hw w2 w4 χ a k' b' c' => ?_, fun w hw w4 => ?_, c1, fun x hx => ?_, c3, fun j hj x hx => ?_⟩
  · -- the plateau
    change _ ≤ 3 * ρ at w3
    have w1 : ρ < ‖R • w‖ := by
      rw [nRw]; have := mul_lt_mul_of_pos_left hw.2.1 (show 0 < 5 / 2 * ρ by positivity); linarith
    have w6 : ‖w‖ ≤ 6 / 5 := by
      rw [nRw] at w3
      by_contra hc'
      have := mul_lt_mul_of_pos_left (not_le.mp hc') (show 0 < 5 / 2 * ρ by positivity)
      linarith
    have := plate w w1 (by linarith)
    rw [uncurry_curry] at this
    rw [this]
    simp only [g, cutWeight_one w w6, sub_self, zero_mul, one_mul, add_zero]
  · -- the interpolation of the construction
    change 2 * ρ ≤ _ at w2
    change _ < 4 * ρ at w4
    have wρ : ρ < ‖R • w‖ := by linarith
    have three : fullInterpolant χ a k' b' c' ρ (curry B) gap (h.outer hc hc1 i) sign ((R • w).re, (R • w).im) =
        articlePregluingGraphBlend (3 * ρ) (4 * ρ) (articlePregluingPlateauGraph sign (uncurry (curry B)) gap) (h.outer hc hc1 i sign) ((R • w).re, (R • w).im) := by
      unfold fullInterpolant articlePregluingThreeStageInterpolation
      refine articlePregluingGraphBlend_eq_outer hρ.le (by linarith) _ _ _ ?_
      rw [Collar.radius_sq]
      exact pow_le_pow_left₀ (by positivity) w2 2
    change fullInterpolant χ a k' b' c' ρ (curry B) gap (h.outer hc hc1 i) sign ((R • w).re, (R • w).im) = _
    rw [three]
    unfold articlePregluingGraphBlend
    rw [plate w wρ w4, cutWeight_scale hρ]
    change _ = cutWeight w * (pull B' (R • w) + sign * v (R • w)) + (1 - cutWeight w) * o w
    rcases le_or_gt ‖w‖ (6 / 5) with h6 | h6
    · simp only [cutWeight_one w h6, sub_self, zero_mul]
    · have an : ((R • w).re, (R • w).im) ∈ fullAnnulus ρ := by
        change articlePregluingRadiusSq ((R • w).re, (R • w).im) ∈ Icc (ρ ^ 2) ((4 * ρ) ^ 2)
        rw [Collar.radius_sq]
        exact ⟨pow_le_pow_left₀ hρ.le wρ.le 2, pow_le_pow_left₀ (norm_nonneg _) w4.le 2⟩
      obtain ⟨q, -, q2, -, q4⟩ := near hc hc1 (critical_neck_lower hd hd1) ht sm ctrl h (sideSheet sign) i h12 (R • w) an
      have eq1 : Fh (fullMark p q) = doublingSheets τ d A (sideSheet sign) q := by
        change doublingSheets τ d A _ (cylinderPoint _ (markStrip p (fullMark p q))) = _
        rw [markStrip_fullMark hc hc1]
      have q5 : T (fullMark p q, Fh (fullMark p q)) = (R • w, pull (h.graph hc hc1 (sideSheet sign) i) (R • w)) := by rw [eq1]; exact q4
      have := (o1 w ⟨hw.1, by linarith, hw.2.2⟩).2 (fullMark p q) (mem_univ _) (q2.trans (by rw [eR]; linarith)) (congrArg Prod.fst q5)
      rw [q5] at this
      have e : h.outer hc hc1 i sign ((R • w).re, (R • w).im) = o w := this
      rw [e]
  · -- beyond the interpolation
    change 4 * ρ ≤ _ at w4
    rw [nRw] at w4
    have w8 : 8 / 5 ≤ ‖w‖ := by
      by_contra hc'
      have := mul_lt_mul_of_pos_left (not_le.mp hc') (show 0 < 5 / 2 * ρ by positivity)
      linarith
    obtain ⟨⟨x, -, x2, x3⟩, -⟩ := o1 w ⟨hw.1, by linarith, hw.2.2⟩
    refine ⟨x, x2, ?_⟩
    simp only [g, cutWeight_zero w w8, zero_mul, zero_add, sub_zero, one_mul]
    exact x3
  · obtain ⟨b1, b2, b3, b4⟩ := c2 x hx
    refine ⟨b1, b2.trans ((mul_le_mul_of_nonneg_left z6 hC₃).trans ?_), b3, fun y hy s hs he => ?_⟩
    · change _ ≤ _ * ρ
      have : 0 ≤ (C₃ * C₀ + 1) * ρ := by positivity
      nlinarith
    change |s| ≤ 7 * ρ at hs
    have nx : ‖R • x‖ < r₂ := by
      have := mul_lt_mul_of_pos_left hx.2.2 (show 0 < 5 / 2 * ρ by positivity)
      rw [nRw]; nlinarith [mul_nonneg hρ.le hC₃]
    have mem (σ : ℝ) (hσ : |σ| < r₂) : ((R • x, σ) : ℂ × ℝ) ∈ tube false r₂ := ⟨⟨mem_univ _, mem_univ _⟩, mem_ball_zero_iff.mpr (max_lt nx hσ)⟩
    have m1 := mem s (hs.trans_lt (by nlinarith [mul_nonneg hρ.le hC₃]))
    have m2 := mem (H x) (by
      have h0 := c5 0 (by norm_num) x hx
      rw [norm_iteratedFDerivWithin_zero] at h0
      refine h0.trans_lt ((mul_le_mul_of_nonneg_left z7 hC₃).trans_lt ?_)
      nlinarith)
    have e1 : G (R • y, g y) = (R • x, s) := by rw [← he]; exact (iG.left _ m1).2.1
    have e2 := b4 y (mem_univ _) hy (congrArg Prod.fst e1)
    refine ⟨e2, ?_⟩
    have e3 : T (R • x, s) = T (R • x, H x) := by rw [he, b3, ← e2]
    have e4 := congrArg G e3
    rw [(iG.left _ m1).2.1, (iG.left _ m2).2.1] at e4
    exact congrArg Prod.snd e4
  · refine (c5 j hj x hx).trans ?_
    calc C₃ * κ = C₃ * C₀ * (τ * |Real.log τ|) := by simp only [κ]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) T0

theorem half_centre_height_family_four {U W : Type} [Fintype U] [Fintype W] {G₀ : ℝ} {Fm : DoublingDataFamily U W} (DF : DoublingFamily G₀ Fm) {α K₀ r₃ : ℝ} (ha : 0 < α) (ha1 : α < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ A v₀, Fm d A v₀ →
      let c := realizationCriticalParameter d
      let τ := finiteDoublingWaistScale v₀ d
      let R := 5 / 2 * Real.sqrt τ
      ∀ (h : collarAtlas A τ d r₃) (i : W) (B : ℝ → ℝ → ℝ) (gap : ℂ → ℝ), forcedHalfData A τ d α K₀ i B gap → ∀ sign : ℝ, |sign| = 1 →
        let θ := Real.Angle.toReal (A.boundaryAngle i)
        let T := halfTube c θ
        ∃ (g : ℂ → ℝ) (ξ : ℂ → ℂ) (H : ℂ → ℝ),
          (∀ w ∈ unitRing true, ‖R • w‖ ≤ 3 * Real.sqrt τ → articlePregluingPlateauGraph sign (uncurry B) (gapPlane gap) ((R • w).re, (R • w).im) = g w) ∧
          (∀ w ∈ unitRing true, 2 * Real.sqrt τ ≤ ‖R • w‖ → ‖R • w‖ < 4 * Real.sqrt τ → ∀ (χ : ℝ → ℝ) (a k c' : ℝ),
            interpolant χ a k c' (Real.sqrt τ) B (gapPlane gap) (h.outerData i) sign ((R • w).re, (R • w).im) = g w) ∧
          (∀ w ∈ unitRing true, 4 * Real.sqrt τ ≤ ‖R • w‖ → ∃ x ∈ side true, ‖x - R • w‖ ≤ R / 10 ∧
            T (x, doublingSheets τ d A (sideSheet sign) (cylinderPoint (Real.artanh c) (markPoint c θ x)) / halfLength c θ x) = (R • w, g w)) ∧
          ContinuousOn ξ (midRing true) ∧
          (∀ x ∈ midRing true, x + ξ x ∈ unitRing true ∧ ‖ξ x‖ ≤ C * Real.sqrt τ ∧ T (R • x, H x) = (R • (x + ξ x), g (x + ξ x)) ∧
            ∀ y ∈ side true, ‖y - x‖ ≤ 1 / 10 → ∀ s : ℝ, |s| ≤ 7 * Real.sqrt τ → T (R • x, s) = (R • y, g y) → y = x + ξ x ∧ s = H x) ∧
          ContDiffOn ℝ 4 H (midRing true) ∧ (∀ j ≤ 4, ∀ x ∈ midRing true, ‖iteratedFDerivWithin ℝ j H (midRing true) x‖ ≤ C * (τ * |Real.log τ|)) ∧
          ∀ x ∈ midRing true, x.re = 0 → EdgeFlat H x := by
  obtain ⟨r₀, K, C₁, hr₀, hK, hC₁, gapring⟩ := half_gap_wide_ring_family DF (K₀ := K₀) ha ha1
  obtain ⟨C₂, hC₂, sheet⟩ := half_height_ring_family_four DF
  obtain ⟨r', M, hr', hM, bT⟩ := tube_bounds_half markBox_compact markBox_range
  obtain ⟨r₁, r₂, G, hr₁, hr₂, inv, bG⟩ := half_tube_inverse markBox_compact markBox_range
  choose N hN bG using bG
  obtain ⟨δ₁, hδ₁, base⟩ := half_base_graph hr₀
  have M2 := hM 2
  obtain ⟨r₅, hr₅, conormal⟩ := half_tube_conormal markBox_compact markBox_range
  obtain ⟨ε₁, hε₁, neu⟩ := doubling_plateau_neumann U W
  obtain ⟨ε₂, hε₂, seam⟩ := DF.seam
  let r := min (min r' r₅) (min (δ₁ / 2) (1 / (8 * (M 2 + 1))))
  have hr : 0 < r := by positivity
  have r2 : r ≤ δ₁ / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have r3' : M 2 * r ≤ 1 / 8 := by
    have h : r ≤ 1 / (8 * (M 2 + 1)) := (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h
    nlinarith
  have r3 : M 2 * r ≤ 1 := by linarith
  obtain ⟨ρ₀, C₃, hρ₀, hC₃, main⟩ := centre_height_four true cutWeight_smooth cutWeight_one hr hr₀ hr₁ hr₂ hM hN hK.le
  obtain ⟨δ, hδ, near⟩ := half_sheet_near markBox_compact markBox_range (show (0 : ℝ) < 1 / 4 by norm_num)
  have gp := DF.pos
  let C₀ := max C₁ C₂
  have hC₀ : 0 < C₀ := lt_max_of_lt_left hC₁
  refine ⟨C₃ * 3 + C₃ * C₀ + 1, by positivity, ?_⟩
  filter_upwards [gapring, sheet, DF.waist, DF.above, DF.centres, DF.window, DF.shells, seam, baseAway_separated (U := U) (V := W) gp, waist_eventually gp (cut_sizes hC₀.le hρ₀), waist_eventually gp (root_log_small (show 0 < min (min δ (r₂ / (8 + C₃))) (min (min (min (r / 13) (r₀ / 6)) (min (1 / (175 * (M 2 + 1))) (1 / (4 * (C₃ * C₀ + 1))))) (min (min ε₁ (ε₂ / 20)) (1 / 32))) by positivity)),
    self_mem_nhdsWithin, (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 2)).filter_mono nhdsWithin_le_nhds]
    with d gapring sheet waist above cen window shells' seam away sizes small hd hd1 A v₀ hA c τ R h i B gap hdata sign hsg θ T
  change 0 < d at hd
  have ht : 0 < τ := finiteDoublingWaistScale_pos _ _
  let ρ := Real.sqrt τ
  have hρ : 0 < ρ := Real.sqrt_pos.mpr ht
  have hv := waist A v₀ hA
  have hlow := above A v₀ hA
  have hh (k) : ((A.fullPole k).val.1 : ℝ) ≤ realizationCriticalHeight d + 2 := by linarith [(abs_le.mp (cen A v₀ hA k)).2]
  have sw := window A v₀ hA
  have shells := shells' A v₀ hA
  obtain ⟨sm, sl, lg⟩ := small _ hv
  simp only [le_min_iff] at sm sl
  obtain ⟨⟨sm, smr⟩, ⟨⟨q1, q2⟩, q3, -⟩, ⟨q5, q6⟩, q7⟩ := sm
  have q4 := sl.2.1.2.2
  change ρ ≤ _ at q1 q2 q3 q5 q6 q7
  change ρ * |Real.log τ| ≤ _ at q4
  rw [le_div_iff₀ (by positivity)] at q3 q4
  change ρ ≤ δ at sm
  change ρ ≤ r₂ / (8 + C₃) at smr
  rw [le_div_iff₀ (by positivity)] at smr
  change 1 ≤ |Real.log τ| at lg
  obtain ⟨z1, z2, -, z4, z5, z6, z7⟩ := sizes _ hv
  let κ := C₀ * (τ * |Real.log τ|)
  have hκ : 0 < κ := by positivity
  change 0 < R at z1
  change R ≤ ρ₀ at z2
  change κ ≤ ρ₀ at z4
  change κ ^ 2 ≤ ρ₀ * R at z5
  change R + κ ^ 2 / R ≤ 3 * ρ at z6
  change κ ≤ ρ at z7
  have eR : R = 5 / 2 * ρ := rfl
  obtain ⟨c0, c1⟩ : c ∈ Ioo (0 : ℝ) 1 := realizationCriticalParameter_mem_Ioo ⟨hd, by linarith⟩
  have hp : (c, θ) ∈ markBox := mem_markBox hd hd1 _
  obtain ⟨B', k, v, eB, mid, native, egap, jv⟩ := gapring A v₀ hA i B gap hdata
  obtain ⟨v1, v2⟩ := jv R (by rw [eR]; linarith) (by rw [eR]; linarith)
  obtain ⟨f1, f2⟩ := sheet A v₀ hA (sideSheet sign) i (5 / 4 * R) (by rw [eR]; linarith) (by rw [eR]; linarith)
  have T0 : 0 ≤ τ * |Real.log τ| := by positivity
  have ja : RingJets true 4 κ (fun w => sign * v (R • w)) := by
    refine (RingJets.smul (f := fun w => v (R • w)) ⟨v1, v2⟩ sign).mono ?_
    rw [hsg, one_mul]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) T0
  let Fh : ℂ → ℝ := fun x => doublingSheets τ d A (sideSheet sign) (cylinderPoint (Real.artanh c) (markPoint c θ x)) / halfLength c θ x
  have iG := inv _ hp
  have hT : TubeBounds true T r M := (bT _ hp).mono hr ((min_le_left _ _).trans (min_le_left _ _))
  obtain ⟨o, ξ, H, so, o1, c1', c2, c3, -, c5⟩ := main T (G (c, θ)) B' (fun w => sign * v (R • w)) Fh R κ hT iG (fun n j hj y hy => bG n _ hp j hj y hy) (tube_side hT le_rfl r3 M2) (MiddleJets.of_graph mid)
    (fun x hx _ => by
      have nx := mem_ball_zero_iff.mp hx.2
      have n := (norm_fst_le _).trans_lt nx
      have t2 := tube_second hT hr M2 hx
      have t3 : ‖T (x, 0)‖ ≤ 2 * ‖((x, 0) : ℂ × ℝ)‖ := by
        have a1 := norm_le_insert' (T (x, 0)) ((x, 0) : ℂ × ℝ)
        have a2 : M 2 * ‖((x, 0) : ℂ × ℝ)‖ ≤ 1 := (mul_le_mul_of_nonneg_left nx.le M2).trans r3
        have a3 := mul_le_mul_of_nonneg_right a2 (norm_nonneg ((x, 0) : ℂ × ℝ))
        linarith only [a1, a3, t2]
      exact base d hd hd1.le (A.boundaryAngle i) B' native x hx.1.1 (n.trans_le (by linarith)) (((norm_fst_le _).trans t3).trans_lt (by linarith)))
    z1 z2 hκ z4 z5 (ja.1.of_le (by norm_num)) (fun j hj w hw => ja.2 j (by omega) w hw) f1
    (fun j hj w hw => (f2 j hj w hw).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) T0))
  have nRw (w : ℂ) : ‖R • w‖ = 5 / 2 * ρ * ‖w‖ := by rw [norm_smul, Real.norm_of_nonneg z1.le]
  have ctrl (q) (hq : q ∈ collarSet A (Real.sqrt τ)) : |doublingSheets τ d A (sideSheet sign) q| ≤ Real.sqrt τ := by
    have htime : (q.1 : ℝ) ≤ realizationCriticalHeight d + 2 := by
      rw [realizationCriticalHeight]
      linarith [hq.2, Real.log_nonneg ((one_le_div hd).mpr (show d ≤ 1 by linarith))]
    have ha' := sw q htime (away _ hv A hh q hq.1)
    rw [one_mul] at ha'
    unfold doublingSheets
    split <;> simpa only [abs_neg] using ha'
  let g : ℂ → ℝ := fun w => cutWeight w * (pull B' (R • w) + sign * v (R • w)) + (1 - cutWeight w) * o w
  have side_smul {w : ℂ} (hw : 0 ≤ w.re) : 0 ≤ (R • w).re := by rw [Complex.smul_re, smul_eq_mul]; exact mul_nonneg z1.le hw
  have plate (w : ℂ) (w0 : 0 ≤ w.re) (w1 : ρ < ‖R • w‖) (w4 : ‖R • w‖ < 4 * ρ) : articlePregluingPlateauGraph sign (uncurry B) (gapPlane gap) ((R • w).re, (R • w).im) = pull B' (R • w) + sign * v (R • w) := by
    have : (((R • w).re, (R • w).im) : Plane) ∈ closedBall (0 : Plane) (4 * ρ) := mem_closedBall_zero_iff.mpr ((plane_norm _).trans w4.le)
    unfold articlePregluingPlateauGraph
    rw [eB this, ← egap _ (side_smul w0) w1 w4]
    rfl
  refine ⟨g, ξ, H, fun w hw w3 => ?_, fun w hw w2 w4 χ a k' c' => ?_, fun w hw w4 => ?_, c1', fun x hx => ?_, c3, fun j hj x hx => ?_, fun x hx x0 => ?_⟩
  · -- the plateau
    change _ ≤ 3 * ρ at w3
    have w1 : ρ < ‖R • w‖ := by
      rw [nRw]; have := mul_lt_mul_of_pos_left hw.2.1 (show 0 < 5 / 2 * ρ by positivity); linarith
    have w6 : ‖w‖ ≤ 6 / 5 := by
      rw [nRw] at w3
      by_contra hc'
      have := mul_lt_mul_of_pos_left (not_le.mp hc') (show 0 < 5 / 2 * ρ by positivity)
      linarith
    rw [plate w hw.1 w1 (by linarith)]
    simp only [g, cutWeight_one w w6, sub_self, zero_mul, one_mul, add_zero]
  · -- the interpolation of the construction
    change 2 * ρ ≤ _ at w2
    change _ < 4 * ρ at w4
    have wρ : ρ < ‖R • w‖ := by linarith
    have three : interpolant χ a k' c' ρ B (gapPlane gap) (h.outerData i) sign ((R • w).re, (R • w).im) =
        articlePregluingGraphBlend (3 * ρ) (4 * ρ) (articlePregluingPlateauGraph sign (uncurry B) (gapPlane gap)) (h.outerData i sign) ((R • w).re, (R • w).im) := by
      unfold interpolant articlePregluingThreeStageInterpolation
      refine articlePregluingGraphBlend_eq_outer hρ.le (by linarith) _ _ _ ?_
      rw [Collar.radius_sq]
      exact pow_le_pow_left₀ (by positivity) w2 2
    change interpolant χ a k' c' ρ B (gapPlane gap) (h.outerData i) sign ((R • w).re, (R • w).im) = _
    rw [three]
    unfold articlePregluingGraphBlend
    rw [plate w hw.1 wρ w4, cutWeight_scale hρ]
    change _ = cutWeight w * (pull B' (R • w) + sign * v (R • w)) + (1 - cutWeight w) * o w
    rcases le_or_gt ‖w‖ (6 / 5) with h6 | h6
    · simp only [cutWeight_one w h6, sub_self, zero_mul]
    · have an : (((R • w).re, (R • w).im) : Plane) ∈ halfAnnulus ρ := by
        have e : physicalRadiusFlatDisplacement ((R • w).re, (R • w).im) = ‖R • w‖ := by rw [Complex.norm_eq_sqrt_sq_add_sq]; rfl
        refine ⟨side_smul hw.1, ?_, by rw [e]; exact w4.le⟩
        rw [e, nRw]
        have := mul_lt_mul_of_pos_left h6 (show 0 < 5 / 2 * ρ by positivity)
        linarith
      obtain ⟨q, q2, q4⟩ := near (critical_neck_lower hd hd1) ht sm h (sideSheet sign) i hp ctrl (R • w) an
      obtain ⟨-, m2, m3⟩ := halfMark_point c0 (A.boundaryAngle i) q
      have q5 : T (halfMark c (A.boundaryAngle i) q, Fh (halfMark c (A.boundaryAngle i) q)) = (R • w, h.height (sideSheet sign) i ((R • w).re, (R • w).im)) := by
        have eq1 : Fh (halfMark c (A.boundaryAngle i) q) = doublingSheets τ d A (sideSheet sign) q / halfLength c θ (halfMark c (A.boundaryAngle i) q) := by
          change doublingSheets τ d A _ (cylinderPoint _ (markPoint c (Real.Angle.toReal (A.boundaryAngle i)) _)) / _ = _
          rw [m2]
        rw [eq1]; exact q4
      have := (o1 w ⟨hw.1, by linarith, hw.2.2⟩).2 (halfMark c (A.boundaryAngle i) q) m3 (q2.trans (by rw [eR]; linarith)) (congrArg Prod.fst q5)
      rw [q5] at this
      have e : h.outerData i sign ((R • w).re, (R • w).im) = o w := this
      rw [e]
  · -- beyond the interpolation
    change 4 * ρ ≤ _ at w4
    rw [nRw] at w4
    have w8 : 8 / 5 ≤ ‖w‖ := by
      by_contra hc'
      have := mul_lt_mul_of_pos_left (not_le.mp hc') (show 0 < 5 / 2 * ρ by positivity)
      linarith
    obtain ⟨⟨x, x1, x2, x3⟩, -⟩ := o1 w ⟨hw.1, by linarith, hw.2.2⟩
    refine ⟨x, x1, x2, ?_⟩
    simp only [g, cutWeight_zero w w8, zero_mul, zero_add, sub_zero, one_mul]
    exact x3
  · obtain ⟨b1, b2, b3, b4⟩ := c2 x hx
    refine ⟨b1, b2.trans ((mul_le_mul_of_nonneg_left z6 hC₃).trans ?_), b3, fun y y0 hy s hs he => ?_⟩
    · change _ ≤ _ * ρ
      have : 0 ≤ (C₃ * C₀ + 1) * ρ := by positivity
      linarith only [this]
    change |s| ≤ 7 * ρ at hs
    have nx : ‖R • x‖ < r₂ := by
      have := mul_lt_mul_of_pos_left hx.2.2 (show 0 < 5 / 2 * ρ by positivity)
      rw [nRw]; linarith only [this, smr, hρ, mul_nonneg hρ.le hC₃]
    have mem (σ : ℝ) (hσ : |σ| < r₂) : ((R • x, σ) : ℂ × ℝ) ∈ tube true r₂ := ⟨⟨side_smul hx.1, mem_univ _⟩, mem_ball_zero_iff.mpr (max_lt nx hσ)⟩
    have m1 := mem s (hs.trans_lt (by linarith only [smr, hρ, mul_nonneg hρ.le hC₃]))
    have m2 := mem (H x) (by
      have h0 := c5 0 (by norm_num) x hx
      rw [norm_iteratedFDerivWithin_zero] at h0
      refine h0.trans_lt ((mul_le_mul_of_nonneg_left z7 hC₃).trans_lt ?_)
      linarith only [smr, hρ])
    have e1 : G (c, θ) (R • y, g y) = (R • x, s) := by rw [← he]; exact (iG.left _ m1).2.1
    have e2 := b4 y y0 hy (congrArg Prod.fst e1)
    refine ⟨e2, ?_⟩
    have e3 : T (R • x, s) = T (R • x, H x) := by rw [he, b3, ← e2]
    have e4 := congrArg (G (c, θ)) e3
    rw [(iG.left _ m1).2.1, (iG.left _ m2).2.1] at e4
    exact congrArg Prod.snd e4
  · refine (c5 j hj x hx).trans ?_
    calc C₃ * κ = C₃ * C₀ * (τ * |Real.log τ|) := by simp only [κ]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) T0
  · -- the edge condition
    have ρ2 : ρ * ρ = τ := Real.mul_self_sqrt ht.le
    have κR : C₃ * κ ≤ R / 8 := by
      calc C₃ * κ = C₃ * C₀ * (ρ * |Real.log τ|) * ρ := by simp only [κ]; rw [← ρ2]; ring
        _ ≤ 1 / 4 * ρ := mul_le_mul_of_nonneg_right (by linarith only [q4, show 0 ≤ ρ * |Real.log τ| by positivity]) hρ.le
        _ ≤ _ := by rw [eR]; linarith
    have uM : UniqueDiffOn ℝ (midRing true) := (side_unique true).inter ((isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const))
    have gapS := seam A v₀ hA
    have q0 : 0 < 5 / 4 * R := by positivity
    have re_scale (y : ℂ) : (5 / 4 * R) • ((5 / 4 * R)⁻¹ • y) = y := by rw [smul_smul, mul_inv_cancel₀ q0.ne', one_smul]
    have ringF (y : ℂ) (y0 : y ∈ side true) (y1 : 9 / 10 * R < ‖y‖) (y2 : ‖y‖ < 11 / 5 * R) : (5 / 4 * R)⁻¹ • y ∈ unitRing true := by
      refine ⟨?_, ?_, ?_⟩
      · change 0 ≤ ((5 / 4 * R)⁻¹ • y).re; rw [Complex.smul_re, smul_eq_mul]; exact mul_nonneg (by positivity) y0
      · rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_eq_div, lt_div_iff₀ q0]; linarith
      · rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_eq_div, div_lt_iff₀ q0]; linarith
    refine height_edge (o := o) (F := Fh) (a := fun w => pull B' (R • w) + sign * v (R • w)) (ξ := ξ) (χ := cutWeight) (EdgeMap.of_bounds hT hr M2 r3' (conormal _ hp r ((min_le_left _ _).trans (min_le_right _ _)))
      (tube_side hT le_rfl r3 M2)) z1 (by rw [eR]; linarith) (fun y hy ny => (tube_second hT hr M2 hy).trans (by
        have RM : M 2 * (70 * R) ≤ 1 := by rw [eR]; linarith only [q3, hρ]
        calc M 2 * ‖y‖ ^ 2 ≤ M 2 * (11 / 5 * R) ^ 2 := by gcongr
          _ = M 2 * (70 * R) * (121 / 1750 * R) := by ring
          _ ≤ 1 * (121 / 1750 * R) := mul_le_mul_of_nonneg_right RM (by positivity)
          _ ≤ _ := by linarith only [z1])) (cutWeight_smooth.differentiable (by simp)) ?_ cutWeight_one cutWeight_zero ?_ (fun w hw w0 w8 => ?_)
      (so.differentiableOn (by norm_num)) o1 (fun y y0 y1 y2 => ?_) (fun y y0 y1 y2 => ?_) (fun p hp => ⟨(c2 p hp).1, (c2 p hp).2.2.1⟩) (c3.differentiableOn (by norm_num)) (fun p hp => ?_)
      (fun p hp => ?_) hx x0
    · -- the weight is even
      intro w w0
      have d := (cutWeight_smooth.differentiable (by simp) w).hasFDerivAt
      have l1 : HasDerivAt (fun s : ℝ => w + (s : ℂ)) 1 0 := Complex.ofRealCLM.hasDerivAt.const_add w
      have l2 : HasDerivAt (fun s : ℝ => w - (s : ℂ)) (-1) 0 := Complex.ofRealCLM.hasDerivAt.const_sub w
      have e1 : HasDerivAt (fun s : ℝ => cutWeight (w + (s : ℂ))) (fderiv ℝ cutWeight w 1) 0 := HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) d l1 (by simp)
      have e2 : HasDerivAt (fun s : ℝ => cutWeight (w - (s : ℂ))) (fderiv ℝ cutWeight w (-1)) 0 := HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) d l2 (by simp)
      have e3 : (fun s : ℝ => cutWeight (w - (s : ℂ))) = fun s : ℝ => cutWeight (w + (s : ℂ)) := by
        funext s
        unfold cutWeight articlePregluingRadialWeight articlePregluingRadiusSq
        simp [w0]
      rw [e3] at e2
      have := e1.unique e2
      rw [map_neg] at this
      linarith
    · have sB : ContDiffOn ℝ 1 (fun w => pull B' (R • w)) (unitRing true) := fun w hw => by
        have m : ContDiffAt ℝ ∞ (pull B') (R • w) := (MiddleJets.of_graph mid).pull_at (by
          rw [nRw]
          have := mul_lt_mul_of_pos_left hw.2.2 (show 0 < 5 / 2 * ρ by positivity)
          linarith)
        exact ((m.comp w (contDiffAt_id.const_smul R)).of_le (by simp)).contDiffWithinAt
      exact (sB.differentiableOn (by simp)).add (ja.1.differentiableOn (by norm_num))
    · -- the plateau
      have w1 : ρ < ‖R • w‖ := by
        rw [nRw]; have := mul_lt_mul_of_pos_left hw.2.1 (show 0 < 5 / 2 * ρ by positivity); linarith
      have w4 : ‖R • w‖ < 4 * ρ := by
        rw [nRw]; have := mul_lt_mul_of_pos_left w8 (show 0 < 5 / 2 * ρ by positivity); linarith
      have e : R • w = ⟨0, (R • w).im⟩ := Complex.ext (by rw [Complex.smul_re, w0, smul_zero]) rfl
      have ab : ‖R • w‖ = |(R • w).im| := by
        rw [Complex.norm_eq_sqrt_sq_add_sq, Complex.smul_re, w0, smul_zero]; simp [Real.sqrt_sq_eq_abs]
      obtain ⟨n1, n2⟩ := edge_transfer (neu d hd hd1 τ ht q5 A hlow shells α K₀ i B gap hdata sign (R • w).im (by rw [← ab]; exact w1) (by rw [← ab]; exact w4))
      rw [← e] at n1 n2
      refine (EdgeFlat.scale z1.le ⟨_, n1.hasFDerivWithinAt, n2⟩).congr ?_ hw.1
      have cn : Continuous fun w : ℂ => ‖R • w‖ := (continuous_const_smul R).norm
      filter_upwards [eventually_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (((isOpen_lt continuous_const cn).inter (isOpen_lt cn continuous_const)).mem_nhds ⟨w1, w4⟩)] with y y0 y1
      exact (plate y y0 y1.1 y1.2).symm
    · -- the outer sheet
      let φ := θ + y.im / c
      have mem : markPoint c θ y = (Real.artanh c, φ) := markPoint_edge c θ y0
      have reg := half_ring_region hd hd1 A gapS i (s := 4 * ρ) (by positivity) (by linarith) (by linarith) (y := y) y0.ge (by rw [eR] at y1; linarith) (by rw [eR] at y2; linarith)
      have rob := sheet_robin (τ := τ) (φ := φ) hd hd1.le A (sideSheet sign) fun l hl => by
        have h1 := reg.2.2 (.inr l)
        have h2 : cylinderPoint (Real.artanh c) (markPoint c θ y) = seamPole A (.inr l) := by
          rw [mem, cylinderPoint_eq (y := (Real.artanh c, φ)) (le_refl (Real.artanh c))]
          exact Prod.ext rfl hl
        have h3 : cylinderPoleChordSeparation (seamPole A (.inr l)) (cylinderPoint (Real.artanh c) (markPoint c θ y)) = 0 := by rw [cylinderPoleChordSeparation_eq_zero_iff]; exact h2
        have h4 : 4 * ρ / (6 * c) ≤ 0 := h1.trans h3.le
        have : 0 < 4 * ρ / (6 * c) := by positivity
        linarith
      refine quotient_flat c0 c1 θ (u := fun p => doublingSheets τ d A (sideSheet sign) (cylinderPoint (Real.artanh c) p)) y0 rob ?_
      have m := ringF y y0.ge y1 y2
      have d1 : DifferentiableWithinAt ℝ (fun w => Fh ((5 / 4 * R) • w)) (side true) ((5 / 4 * R)⁻¹ • y) :=
        (f1.differentiableOn (by norm_num) _ m).mono_of_mem_nhdsWithin (by rw [← unitRing_nhds m]; exact self_mem_nhdsWithin)
      have d2 := DifferentiableWithinAt.comp y (g := fun w => Fh ((5 / 4 * R) • w)) (f := fun y : ℂ => (5 / 4 * R)⁻¹ • y) d1
        ((differentiableWithinAt_id (𝕜 := ℝ)).const_smul (5 / 4 * R)⁻¹ : DifferentiableWithinAt ℝ (fun z : ℂ => (5 / 4 * R)⁻¹ • z) (side true) y) fun z hz => by
          change 0 ≤ ((5 / 4 * R)⁻¹ • z).re; rw [Complex.smul_re, smul_eq_mul]; exact mul_nonneg (by positivity) hz
      exact d2.congr (fun z _ => by simp only [comp_apply, re_scale]; rfl) (by simp only [comp_apply, re_scale]; rfl)
    · have := f2 0 (by norm_num) _ (ringF y y0 y1 y2)
      rw [norm_iteratedFDerivWithin_zero] at this
      simp only [re_scale] at this
      refine this.trans ((mul_le_mul_of_nonneg_right (le_max_right _ _) T0).trans (z7.trans ?_))
      rw [eR]; linarith
    · have := c5 0 (by norm_num) p hp
      rw [norm_iteratedFDerivWithin_zero] at this
      exact this.trans (κR.trans (by linarith))
    · have := c5 1 (by norm_num) p hp
      rw [norm_iteratedFDerivWithin_one _ (uM p hp)] at this
      exact this.trans κR


end Steklov.Realization.Nonlinear
