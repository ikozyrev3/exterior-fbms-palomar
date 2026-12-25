module

public import SteklovLean.Realization.Analytic.ClosedHolder
public import SteklovLean.Realization.Analytic.EdgeLimits

@[expose] public section

/-! **prop:operator, the closed half cut.** The comparison `CollarPiece.cut_coefficients` extends to the closed half cut, and at its end points the difference of the coefficients `Ω⁻¹ con₂` and the
derivative of the difference of the coefficients `Ω⁻¹ con₁` vanish (`CollarPiece.closed_cut_coefficients`): the condition of the trace space `T¹` at a half cut. -/
noncomputable section
open scoped NNReal Topology ContDiff
namespace Steklov.Realization.Analytic
open Holder Neck Set Filter Jets Metric Collar SteklovLean.Realization.Finite SteklovLean.Realization.Finite.AnnulusGraph SteklovLean.Realization.Finite.StackOuter
open SteklovLean.Realization.Finite.BridgeScale
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "T₀" => Real.artanh (4 / 5 : ℝ)

/-- A map of the coordinate of a mark that meets the unit sphere orthogonally along the edge, near the circle of radius `R`. -/
def EdgeOrthogonal (R : ℝ) (Z : ℂ → ExteriorAmbient) : Prop :=
  ∀ y : ℂ, y.re = 0 → 3 / 4 * R < ‖y‖ → ‖y‖ < 7 / 4 * R → ‖Z y‖ = 1 ∧ ∃ (D : ℂ →L[ℝ] ExteriorAmbient) (m : ℝ), 0 < m ∧ HasFDerivWithinAt Z D (side true) y ∧ D 1 = m • Z y

/-- The critical catenoid meets the sphere orthogonally. -/
theorem catenoid_edgeOrthogonal (R θ : ℝ) : EdgeOrthogonal R fun y => (normalPhase (4 / 5) (markPoint (4 / 5) θ y)).1 := by
  intro y hy _ _
  have c0 : (0 : ℝ) < 4 / 5 := by norm_num
  have c1 : (4 / 5 : ℝ) < 1 := by norm_num
  have e : markPoint (4 / 5) θ y = (T₀, θ + y.im / (4 / 5)) := by simp [markPoint, hy]
  have dm : HasFDerivAt (markPoint (4 / 5) θ) (((4 / 5 : ℝ)⁻¹ • Complex.reCLM).prod ((4 / 5 : ℝ)⁻¹ • Complex.imCLM)) y := by
    have h1 := (Complex.reCLM.hasFDerivAt (x := y)).const_smul (4 / 5 : ℝ)⁻¹ |>.const_add T₀
    have h2 := (Complex.imCLM.hasFDerivAt (x := y)).const_smul (4 / 5 : ℝ)⁻¹ |>.const_add θ
    refine (h1.prodMk h2).congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)
    refine Prod.ext ?_ ?_ <;> simp [markPoint, div_eq_inv_mul]
  have cp : ContDiff ℝ ∞ (fun x : ℝ × ℝ => annulusPosition (4 / 5) x.1 x.2) := by
    apply (contDiff_piLp 2).2
    intro i
    fin_cases i <;> simp [annulusPosition, annulusCoordinates, annulusRadius, annulusHeight] <;> fun_prop
  have dp := (cp.differentiable (by simp) (T₀, θ + y.im / (4 / 5))).hasFDerivAt
  have dt : fderiv ℝ (fun x : ℝ × ℝ => annulusPosition (4 / 5) x.1 x.2) (T₀, θ + y.im / (4 / 5)) (1, 0) = (4 / 5 : ℝ) • annulusPosition (4 / 5) T₀ (θ + y.im / (4 / 5)) := by
    rw [← annulusTimeVector_boundary _ c0 c1]
    have l : HasDerivAt (fun t : ℝ => (t, θ + y.im / (4 / 5))) ((1 : ℝ), (0 : ℝ)) T₀ := (hasDerivAt_id _).prodMk (hasDerivAt_const _ _)
    exact (dp.comp_hasDerivAt T₀ l).unique (annulus_time_derivative (4 / 5) T₀ (θ + y.im / (4 / 5)))
  rw [← e] at dp
  refine ⟨?_, _, 1, one_pos, (dp.comp y dm).hasFDerivWithinAt, ?_⟩
  · dsimp only
    rw [e]
    have h := annulus_boundary_norm_sq c0 c1 (θ + y.im / (4 / 5))
    rw [real_inner_self_eq_norm_sq] at h
    change ‖annulusPosition (4 / 5) T₀ (θ + y.im / (4 / 5))‖ = 1
    nlinarith [norm_nonneg (annulusPosition (4 / 5) T₀ (θ + y.im / (4 / 5)))]
  · rw [e]
    have : ((((4 / 5 : ℝ)⁻¹ • Complex.reCLM).prod ((4 / 5 : ℝ)⁻¹ • Complex.imCLM)) (1 : ℂ)) = (4 / 5 : ℝ)⁻¹ • ((1 : ℝ), (0 : ℝ)) := by
      refine Prod.ext ?_ ?_ <;> simp
    rw [ContinuousLinearMap.comp_apply, this, map_smul, dt, smul_smul]
    norm_num
    rw [e]
    rfl

/-- **The limits at an end of the half cut**, for a regular chart that is orthogonal to the sphere along the edge. -/
theorem EdgeOrthogonal.limits {R φ₀ : ℝ} {W : ℂ → ExteriorAmbient} (hE : EdgeOrthogonal R W) (hR : 0 < R) (he : φ₀ = Real.pi / 2 ∨ φ₀ = -(Real.pi / 2))
    (hreg : RegularChart (polarCutDomain φ₀) fun v => W (polarCutPoint R φ₀ v)) :
    Tendsto (fun φ => aux2 (chartEntries (cutChart R W) (0, φ))) (𝓝[Ioo (-(Real.pi / 2)) (Real.pi / 2)] φ₀) (𝓝 0) ∧
    Tendsto (deriv fun φ => aux1 (chartEntries (cutChart R W) (0, φ))) (𝓝[Ioo (-(Real.pi / 2)) (Real.pi / 2)] φ₀) (𝓝 0) ∧
    ∀ᶠ φ in 𝓝[Ioo (-(Real.pi / 2)) (Real.pi / 2)] φ₀, DifferentiableAt ℝ (fun φ => aux1 (chartEntries (cutChart R W) (0, φ))) φ := by
  have pi3 := Real.pi_gt_three
  let P : ℝ × ℝ → ExteriorAmbient := fun v => W (polarCutPoint R φ₀ v)
  obtain ⟨B, m, hB, hm, bY, bO, hdet⟩ := hreg
  -- the side of the edge on which the sheet lies
  let I : ℝ → Set ℝ := fun δ => {s | |s| < δ ∧ |φ₀ + s / 40| < Real.pi / 2}
  obtain ⟨a, b, hab, he0, hI, hJ⟩ : ∃ a b : ℝ → ℝ, (∀ δ, 0 < δ → a δ < b δ ∧ -δ ≤ a δ ∧ b δ ≤ δ) ∧ (∀ δ, 0 < δ → (0 : ℝ) = a δ ∨ (0 : ℝ) = b δ) ∧
      (∀ δ, 0 < δ → δ ≤ 1 → ∀ s ∈ Icc (a δ) (b δ), s ≠ 0 → |φ₀ + s / 40| < Real.pi / 2) ∧ ∀ δ, 0 < δ → ∀ s, |s| < δ → |φ₀ + s / 40| < Real.pi / 2 → s ∈ Ioo (a δ) (b δ) := by
    rcases he with rfl | rfl
    · refine ⟨fun δ => -δ, fun _ => 0, fun δ h => ⟨by linarith, le_rfl, h.le⟩, fun δ _ => .inr rfl, fun δ h h1 s hs hs0 => ?_, fun δ h s hs hs' => ?_⟩
      · have : s < 0 := lt_of_le_of_ne hs.2 hs0
        have : -δ ≤ s := hs.1
        rw [abs_lt]; constructor <;> linarith
      · exact ⟨(abs_lt.mp hs).1, by have := (abs_lt.mp hs').2; linarith⟩
    · refine ⟨fun _ => 0, fun δ => δ, fun δ h => ⟨h, by linarith, le_rfl⟩, fun δ _ => .inl rfl, fun δ h h1 s hs hs0 => ?_, fun δ h s hs hs' => ?_⟩
      · have : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm hs0)
        have : s ≤ δ := hs.2
        rw [abs_lt]; constructor <;> linarith
      · exact ⟨by have := (abs_lt.mp hs').1; linarith, (abs_lt.mp hs).2⟩
  have zI (δ : ℝ) (h : 0 < δ) : (0 : ℝ) ∈ Icc (a δ) (b δ) := by
    have := (hab δ h).1
    rcases he0 δ h with h | h <;> rw [h] <;> constructor <;> linarith
  have cpt : Continuous (polarCutPoint R φ₀) := by
    have : polarCutPoint R φ₀ = fun v => (R : ℂ) * Complex.exp (Jets.planeC (patchPoint 0 φ₀ (1 / 40) v)) := funext fun v => polarCutPoint_patch R φ₀ v
    rw [this]
    simp only [patchPoint]
    fun_prop
  have cosz : Real.cos φ₀ = 0 := by rcases he with rfl | rfl <;> simp
  have re0 (t : ℝ) : (polarCutPoint R φ₀ (t, 0)).re = 0 := by rw [polarCutPoint_re]; simp [cosz]
  have side' (δ : ℝ) (h : 0 < δ) (h1 : δ ≤ 1) (t s : ℝ) (hs : s ∈ Icc (a δ) (b δ)) : polarCutPoint R φ₀ (t, s) ∈ side true := by
    change 0 ≤ (polarCutPoint R φ₀ (t, s)).re
    by_cases h0 : s = 0
    · rw [h0, re0]
    · rw [polarCutPoint_re]
      have h2 := abs_lt.mp (hI δ h h1 s hs h0)
      exact mul_nonneg (by positivity) (Real.cos_pos_of_mem_Ioo ⟨by linarith [h2.1], h2.2⟩).le
  have edge (t : ℝ) (ht : |t| ≤ 1) := hE (polarCutPoint R φ₀ (t, 0)) (re0 t)
    (by
      rw [norm_polarCutPoint hR.le]
      have := Real.add_one_le_exp (t / 40)
      have := (abs_le.mp ht).1
      have : 3 / 4 < Real.exp (t / 40) := by linarith
      dsimp only; nlinarith)
    (by
      rw [norm_polarCutPoint hR.le]
      have h1 : Real.exp (t / 40) ≤ Real.exp (1 / 40) := Real.exp_le_exp.mpr (by linarith [(abs_le.mp ht).2])
      have h2 : Real.exp (1 / 40) < 7 / 4 := by
        have := Real.exp_bound_div_one_sub_of_interval (x := 1 / 40) (by norm_num) (by norm_num)
        refine this.trans_lt (by norm_num)
      dsimp only; nlinarith)
  -- continuity up to the edge
  have cP (δ : ℝ) (h : 0 < δ) (h1 : δ ≤ 1 / 2) : ContinuousOn P (Icc (-δ) δ ×ˢ Icc (a δ) (b δ)) := by
    rintro ⟨t, s⟩ ⟨ht, hs⟩
    have ht' : |t| ≤ δ := abs_le.mpr ht
    by_cases h0 : s = 0
    · subst h0
      obtain ⟨-, D, -, -, d, -⟩ := edge t (ht'.trans (by linarith))
      exact d.continuousWithinAt.comp cpt.continuousWithinAt fun v hv => side' δ h (by linarith) v.1 v.2 hv.2
    · have h2 : (t, s) ∈ polarCutDomain φ₀ := by
        refine ⟨mem_ball_zero_iff.mpr ?_, hI δ h (by linarith) s hs h0⟩
        have h3 := hab δ h
        have : |s| ≤ δ := abs_le.mpr ⟨h3.2.1.trans hs.1, hs.2.trans h3.2.2⟩
        rw [Prod.norm_def, max_lt_iff]
        exact ⟨ht'.trans_lt (by linarith), this.trans_lt (by linarith)⟩
      exact (bY.smooth.continuousOn.continuousAt ((isOpen_polarCutDomain φ₀).mem_nhds h2)).continuousWithinAt
  obtain ⟨δ, δ0, δ1, near⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧ ∀ p ∈ Icc (-δ) δ ×ˢ Icc (a δ) (b δ), 0 < ‖P p‖ ∧ ‖P p‖ ≤ 2 := by
    have c0 := (cP (1 / 2) (by norm_num) le_rfl).norm (0, 0) ⟨by constructor <;> norm_num, zI _ (by norm_num)⟩
    have n0 : ‖P (0, 0)‖ = 1 := (edge 0 (by norm_num)).1
    obtain ⟨r, r0, hr⟩ := Metric.continuousWithinAt_iff.mp c0 (1 / 2) (by norm_num)
    refine ⟨min (r / 2) (1 / 2), by positivity, min_le_right _ _, ?_⟩
    rintro ⟨t, s⟩ ⟨ht, hs⟩
    set δ := min (r / 2) (1 / 2) with hδ
    have δ0 : 0 < δ := by positivity
    have δ2 : δ ≤ 1 / 2 := min_le_right _ _
    have δr : δ < r := (min_le_left _ _).trans_lt (by linarith)
    have h3 := hab δ δ0
    have hs' : |s| ≤ δ := abs_le.mpr ⟨h3.2.1.trans hs.1, hs.2.trans h3.2.2⟩
    have ms : s ∈ Icc (a (1 / 2)) (b (1 / 2)) := by
      by_cases h0 : s = 0
      · rw [h0]; exact zI _ (by norm_num)
      · by_cases h4 : |s| < 1 / 2
        · exact Ioo_subset_Icc_self (hJ _ (by norm_num) s h4 (hI δ δ0 (by linarith) s hs h0))
        · have : δ = 1 / 2 := le_antisymm δ2 ((not_lt.mp h4).trans hs')
          rwa [this] at hs
    have := hr (x := (t, s)) ⟨⟨by linarith [ht.1], ht.2.trans δ2⟩, ms⟩ (by
      rw [dist_zero_right (a := ((t, s) : ℝ × ℝ)) |> fun h => (show dist (t, s) ((0 : ℝ), (0 : ℝ)) = ‖(t, s)‖ from h), Prod.norm_def, max_lt_iff]
      exact ⟨(abs_le.mpr ht).trans_lt δr, hs'.trans_lt δr⟩)
    rw [n0, Real.dist_eq, abs_lt] at this
    constructor <;> linarith [this.1, this.2]
  have sub : Ioo (-δ) δ ×ˢ Ioo (a δ) (b δ) ⊆ polarCutDomain φ₀ := by
    rintro ⟨t, s⟩ ⟨ht, hs⟩
    have h3 := hab δ δ0
    have s0 : s ≠ 0 := by rcases he0 δ δ0 with h | h <;> [exact (h ▸ hs.1).ne'; exact (h ▸ hs.2).ne]
    refine ⟨mem_ball_zero_iff.mpr ?_, hI δ δ0 (by linarith) s (Ioo_subset_Icc_self hs) s0⟩
    rw [Prod.norm_def, max_lt_iff]
    exact ⟨(abs_lt.mpr ht).trans_le (by linarith), (abs_lt.mpr ⟨h3.2.1.trans_lt hs.1, hs.2.trans_le h3.2.2⟩).trans_le (by linarith)⟩
  have ed (t : ℝ) (ht : t ∈ Icc (-δ) δ) : ‖P (t, 0)‖ = 1 ∧ ∃ μ : ℝ, HasDerivWithinAt (fun s => P (t, s)) (μ • P (t, 0)) (Icc (a δ) (b δ)) 0 := by
    obtain ⟨n, D, m', -, d, d1⟩ := edge t ((abs_le.mpr ht).trans (by linarith))
    refine ⟨n, -(polarCutPoint R φ₀ (t, 0)).im / 40 * m', ?_⟩
    have dl : HasDerivAt (fun s : ℝ => polarCutPoint R φ₀ (t, s)) (polarCutPoint R φ₀ (t, 0) * (Complex.I / 40)) 0 := by
      have e (s : ℝ) : polarCutPoint R φ₀ (t, s) = polarCutPoint R φ₀ (t, 0) * Complex.exp ((s : ℂ) * (Complex.I / 40)) := by
        rw [polarCutPoint_patch, polarCutPoint_patch, mul_assoc, ← Complex.exp_add]
        congr 2
        refine Complex.ext ?_ ?_ <;> simp [patchPoint, Jets.planeC_apply] <;> ring
      have h1 : HasDerivAt (fun s : ℝ => (s : ℂ) * (Complex.I / 40)) (Complex.I / 40) 0 := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const (Complex.I / 40)
      have h2 := (h1.cexp.const_mul (polarCutPoint R φ₀ (t, 0)))
      refine (h2.congr_deriv (by simp)).congr_of_eventuallyEq (Eventually.of_forall e)
    have val : polarCutPoint R φ₀ (t, 0) * (Complex.I / 40) = (-(polarCutPoint R φ₀ (t, 0)).im / 40) • (1 : ℂ) := by
      refine Complex.ext ?_ ?_
      · simp [Complex.div_re, Complex.div_im, Complex.normSq]; ring
      · have := re0 t
        simp [Complex.div_re, Complex.div_im, this]
    have h := d.comp_hasDerivWithinAt (0 : ℝ) dl.hasDerivWithinAt (s := Icc (a δ) (b δ)) fun s hs => side' δ δ0 (by linarith) t s hs
    rw [val, map_smul, d1, smul_smul] at h
    exact h
  have bY' : C3Bound (Ioo (-δ) δ ×ˢ Ioo (a δ) (b δ)) B P := ⟨bY.smooth.mono sub, fun j hj p hp => bY.bound j hj p (sub hp)⟩
  have bO' : C3Bound (Ioo (-δ) δ ×ˢ Ioo (a δ) (b δ)) B fun v => scalarEmb (articleAuxiliaryRadialOmegaAmbient (P v)) := ⟨bO.smooth.mono sub, fun j hj p hp => bO.bound j hj p (sub hp)⟩
  obtain ⟨l1, l2⟩ := edge_limits δ0 (hab δ δ0).1 (he0 δ δ0) hB bY' bO' hm (fun p hp => hdet p (sub hp)) (cP δ δ0 δ1)
    (fun p hp => near p ⟨Ioo_subset_Icc_self hp.1, Ioo_subset_Icc_self hp.2⟩) ed
  -- the coefficients in the coordinate `φ`
  have eP : P = fun v => cutChart R W (patchPoint 0 φ₀ (1 / 40) v) := funext fun v => by simp only [P]; rw [polarCutPoint_patch]; rfl
  have pp (s : ℝ) : patchPoint 0 φ₀ (1 / 40) (0, s) = (0, φ₀ + s / 40) := by simp [patchPoint]; ring
  have k1 (s : ℝ) := (aux_patch (cutChart R W) 0 φ₀ (show (0 : ℝ) < 1 / 40 by norm_num) (0, s)).1
  have k2 (s : ℝ) := (aux_patch (cutChart R W) 0 φ₀ (show (0 : ℝ) < 1 / 40 by norm_num) (0, s)).2
  simp only [← eP, pp] at k1 k2
  have back (φ : ℝ) : φ₀ + 40 * (φ - φ₀) / 40 = φ := by ring
  have j1 (φ : ℝ) : aux1 (chartEntries (cutChart R W) (0, φ)) = 1 / 40 * aux1 (chartEntries P (0, 40 * (φ - φ₀))) := by rw [k1, back]; ring
  have j2 (φ : ℝ) : aux2 (chartEntries (cutChart R W) (0, φ)) = 1 / 40 * aux2 (chartEntries P (0, 40 * (φ - φ₀))) := by rw [k2, back]; ring
  have ev : ∀ᶠ φ in 𝓝[Ioo (-(Real.pi / 2)) (Real.pi / 2)] φ₀, 40 * (φ - φ₀) ∈ Ioo (a δ) (b δ) := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds φ₀ (show 0 < δ / 40 by positivity))] with φ h1 h2
    rw [mem_ball, Real.dist_eq] at h2
    refine hJ δ δ0 _ ?_ (by rw [back]; exact abs_lt.mpr h1)
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 40)]
    linarith
  have tl : Tendsto (fun φ => 40 * (φ - φ₀)) (𝓝[Ioo (-(Real.pi / 2)) (Real.pi / 2)] φ₀) (𝓝[Ioo (a δ) (b δ)] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ev⟩
    have : Tendsto (fun φ => 40 * (φ - φ₀)) (𝓝 φ₀) (𝓝 (40 * (φ₀ - φ₀))) := (Continuous.tendsto (by fun_prop) φ₀)
    rw [sub_self, mul_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have oD : IsOpen (Ioo (-δ) δ ×ˢ Ioo (a δ) (b δ)) := isOpen_Ioo.prod isOpen_Ioo
  have dv (s : ℝ) (hs : s ∈ Ioo (a δ) (b δ)) : HasDerivAt (fun s => aux1 (chartEntries P (0, s))) (daux1 (chartEntries P (0, s))) s := by
    have mp : ((0 : ℝ), s) ∈ Ioo (-δ) δ ×ˢ Ioo (a δ) (b δ) := ⟨⟨by linarith, δ0⟩, hs⟩
    have g := hm.trans_le (hdet _ (sub mp))
    have h := (hasDerivWithinAt_aux (isJet_jetOf oD (bY'.smooth.of_le (by norm_num))) (isJet_jetOf oD (bO'.smooth.of_le (by norm_num)) 0) mp g (i11_pos g)
      (by
        have : 0 < articleAuxiliaryRadialOmegaAmbient (P (0, s)) := articleAuxiliaryRadialOmegaProfile_pos _
        simpa [jetOf, scalarEmb] using this)).1
    refine h.hasDerivAt ?_
    exact (oD.preimage (by fun_prop : Continuous fun s : ℝ => ((0 : ℝ), s))).mem_nhds mp
  have dφ (φ : ℝ) (h : 40 * (φ - φ₀) ∈ Ioo (a δ) (b δ)) : HasDerivAt (fun φ => aux1 (chartEntries (cutChart R W) (0, φ))) (daux1 (chartEntries P (0, 40 * (φ - φ₀)))) φ := by
    have l : HasDerivAt (fun φ => 40 * (φ - φ₀)) 40 φ := by simpa using ((hasDerivAt_id φ).sub_const φ₀).const_mul (40 : ℝ)
    refine (((dv _ h).comp φ l).const_mul (1 / 40 : ℝ)).congr_of_eventuallyEq (Eventually.of_forall fun φ => j1 φ) |>.congr_deriv (by ring)
  refine ⟨?_, (l2.comp tl).congr' ?_, ?_⟩
  · have := (l1.comp tl).const_mul (1 / 40 : ℝ)
    rw [mul_zero] at this
    exact this.congr fun φ => (j2 φ).symm
  · filter_upwards [ev] with φ h using (dφ φ h).deriv.symm
  · filter_upwards [ev] with φ h using (dφ φ h).differentiableAt

/-- **The coefficients on the closed half cut.** `F₁`, `F₂` are the differences of the coefficients of the auxiliary conormal of the critical catenoid and of the surface: `F₁` is in `T¹`, and `F₂`
vanishes at the end points. -/
theorem CollarPiece.closed_cut_coefficients {σ C₁ : ℝ} (hσ : σ ≤ 1 / 5) (hC₁ : 0 ≤ C₁) : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ (θ : ℝ) (u : stackCylinder → ℝ) (Z : ℂ → ExteriorAmbient), CollarPiece σ C₁ τ θ u Z →
    ∀ α : ℝ, 0 < α → α ≤ 1 → let R := 5 / 2 * Real.sqrt τ
      let Y := cutChart R fun y => (normalPhase (4 / 5) (markPoint (4 / 5) θ y)).1
      ∃ F₁ F₂ : ℝ → ℝ, InT1 α (C * (Real.sqrt τ * |Real.log τ|)) F₁ ∧ HB1 HalfAngle α (C * (Real.sqrt τ * |Real.log τ|)) F₂ ∧ F₂ (Real.pi / 2) = 0 ∧ F₂ (-(Real.pi / 2)) = 0 ∧
        (∀ φ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2), R * aux1 (chartEntries Y (0, φ)) - R * aux1 (chartEntries (cutChart R Z) (0, φ)) = F₁ φ) ∧
        ∀ φ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2), R * aux2 (chartEntries Y (0, φ)) - R * aux2 (chartEntries (cutChart R Z) (0, φ)) = F₂ φ := by
  obtain ⟨C, hC, main⟩ := CollarPiece.cut_coefficients hσ hC₁
  obtain ⟨C', -, pol⟩ := CollarPiece.polar hσ hC₁
  refine ⟨C, hC, ?_⟩
  filter_upwards [main, pol, self_mem_nhdsWithin] with τ main pol ht
  have ht : 0 < τ := ht
  intro θ u Z hZ α hα hα1 R Y
  have hR : 0 < R := by positivity
  have hpi : -(Real.pi / 2) < Real.pi / 2 := by linarith [Real.pi_pos]
  obtain ⟨a1, a2⟩ := main θ u Z hZ α hα.le hα1
  obtain ⟨F₁, F₁', c1, c1', d1, b1, b1', e1, e1'⟩ := HB1.exists_closed hpi hα a1
  obtain ⟨F₂, F₂', c2, -, d2, b2, b2', e2, -⟩ := HB1.exists_closed hpi hα a2
  have lim (φ₀ : ℝ) (he : φ₀ = Real.pi / 2 ∨ φ₀ = -(Real.pi / 2)) : F₁' φ₀ = 0 ∧ F₂ φ₀ = 0 := by
    obtain ⟨-, -, r1, r2⟩ := pol θ u Z hZ α φ₀ hα.le hα1 (by
      have := Real.pi_pos
      rcases he with rfl | rfl
      · rw [abs_of_pos (by linarith)]
      · rw [abs_neg, abs_of_pos (by linarith)])
    obtain ⟨m1, m2, m3⟩ := (catenoid_edgeOrthogonal R θ).limits hR he r1
    obtain ⟨n1, n2, n3⟩ := EdgeOrthogonal.limits (W := Z) hZ.1.2 hR he r2
    have nb : (𝓝[Ioo (-(Real.pi / 2)) (Real.pi / 2)] φ₀).NeBot := by
      refine mem_closure_iff_nhdsWithin_neBot.mp ?_
      rw [closure_Ioo hpi.ne]
      rcases he with rfl | rfl <;> constructor <;> linarith
    constructor
    · refine tendsto_nhds_unique (l := 𝓝[Ioo (-(Real.pi / 2)) (Real.pi / 2)] φ₀) ((c1'.tendsto φ₀).mono_left nhdsWithin_le_nhds) ?_
      have := (m2.const_mul R).sub (n2.const_mul R)
      rw [mul_zero, sub_zero] at this
      refine this.congr' ?_
      filter_upwards [self_mem_nhdsWithin, m3, n3] with φ h1 h2 h3
      rw [← e1' h1]
      exact ((h2.hasDerivAt.const_mul R).sub (h3.hasDerivAt.const_mul R)).deriv.symm
    · refine tendsto_nhds_unique (l := 𝓝[Ioo (-(Real.pi / 2)) (Real.pi / 2)] φ₀) ((c2.tendsto φ₀).mono_left nhdsWithin_le_nhds) ?_
      have := (m1.const_mul R).sub (n1.const_mul R)
      rw [mul_zero, sub_zero] at this
      refine this.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with φ h1 using e2 h1
  exact ⟨F₁, F₂, ⟨F₁', d1, b1, b1', (lim _ (.inl rfl)).1, (lim _ (.inr rfl)).1⟩, ⟨b2, F₂', d2, b2'⟩, (lim _ (.inl rfl)).2, (lim _ (.inr rfl)).2, e1, e2⟩


end Steklov.Realization.Analytic
