module

public import SteklovLean.Realization.Analytic.DoublingCut

@[expose] public section

/-! **prop:operator, cuts in recentred frames.** In the stacking the frame of a bridge is recentred at the middle of its two sheets, so that the base is displaced by
`κ = O(τ |log τ|)` in it. The transition `Λ_q` to the frame of the base is conformal, preserves the edge and its normal line, and is the identity for `q = 0`.
The identification of the cut holds with the additional relative error `κ / R`. -/
noncomputable section
open Set Metric Filter Topology Function
open scoped ContDiff
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.AnnulusGraph SteklovLean.Realization.Finite.InitialError SteklovLean.Realization.Finite.ScaledHolder SteklovLean.Realization.Finite.BridgeTail SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.ForceBallField SteklovLean.Realization.Finite.StackOuter SteklovLean.Realization.Finite.BridgeCurvature
namespace Steklov.Realization.Analytic.Collar
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option autoImplicit false

local notation "V" => ℂ × ℝ
local notation "E₃" => ExteriorAmbient

/-- Bounds of all derivatives through order `n` on a set. -/
def JetsOn {X G : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup G] [NormedSpace ℝ G] (s : Set X) (n : ℕ) (μ : ℝ) (f : X → G) : Prop :=
  ContDiffOn ℝ n f s ∧ ∀ j ≤ n, ∀ x ∈ s, ‖iteratedFDerivWithin ℝ j f s x‖ ≤ μ

section jets
variable {X G H : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
  {s : Set X} {n : ℕ} {μ ν : ℝ} {f g : X → G}

theorem JetsOn.mono (h : JetsOn s n μ f) (hν : μ ≤ ν) : JetsOn s n ν f := ⟨h.1, fun j hj x hx => (h.2 j hj x hx).trans hν⟩

theorem JetsOn.add (hs : UniqueDiffOn ℝ s) (h : JetsOn s n μ f) (k : JetsOn s n ν g) : JetsOn s n (μ + ν) (fun x => f x + g x) := by
  refine ⟨h.1.add k.1, fun j hj x hx => ?_⟩
  have : iteratedFDerivWithin ℝ j (fun x => f x + g x) s x = iteratedFDerivWithin ℝ j f s x + iteratedFDerivWithin ℝ j g s x :=
    iteratedFDerivWithin_add_apply ((h.1 x hx).of_le (by exact_mod_cast hj)) ((k.1 x hx).of_le (by exact_mod_cast hj)) hs hx
  rw [this]
  exact (norm_add_le _ _).trans (add_le_add (h.2 j hj x hx) (k.2 j hj x hx))

theorem JetsOn.clm (hs : UniqueDiffOn ℝ s) (h : JetsOn s n μ f) (L : G →L[ℝ] H) : JetsOn s n (‖L‖ * μ) (fun x => L (f x)) := by
  refine ⟨L.contDiff.comp_contDiffOn h.1, fun j hj x hx => ?_⟩
  have e := L.iteratedFDerivWithin_comp_left (h.1 x hx) hs hx (i := j) (by exact_mod_cast hj)
  change ‖iteratedFDerivWithin ℝ j (L ∘ f) s x‖ ≤ _
  rw [e]
  exact (ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _).trans (mul_le_mul_of_nonneg_left (h.2 j hj x hx) (norm_nonneg _))

theorem JetsOn.const (hs : UniqueDiffOn ℝ s) (n : ℕ) (a : G) : JetsOn s n ‖a‖ (fun _ : X => a) := by
  refine ⟨contDiffOn_const, fun j _ x hx => ?_⟩
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rw [norm_iteratedFDerivWithin_zero]
  · rw [iteratedFDerivWithin_eq_iteratedFDeriv hs contDiffAt_const hx, iteratedFDeriv_const_of_ne (by omega)]
    simp

end jets

/-- **The size of the displacement for a displaced chart map.** -/
theorem cutShift_bound_displaced (half : Bool) (n : ℕ) {r₀ K : ℝ} (hr₀ : 0 < r₀) (hK : 0 ≤ K) :
    ∃ ρ₀ C : ℝ, 0 < ρ₀ ∧ 0 ≤ C ∧ ∀ (P : V → ℂ) (R μ κ : ℝ) (h : ℂ → ℝ), JetsOn (tube half r₀) (n + 2) K P → ‖P 0‖ ≤ κ →
      ‖fderivWithin ℝ P (tube half r₀) 0 - ContinuousLinearMap.fst ℝ ℂ ℝ‖ ≤ κ → κ ≤ 1 → 0 < R → R ≤ ρ₀ → 0 ≤ μ → μ ≤ ρ₀ → JetsOn (unitRing half) n μ h →
      (∀ e ∈ unitRing half, (R • e, h e) ∈ tube half r₀) ∧ JetsOn (unitRing half) n (C * (R ^ 2 + μ ^ 2 + κ)) (cutShift P R h) := by
  have uT := tube_unique half r₀
  have uR := unitRing_unique half
  have zT := zero_mem_tube half hr₀
  obtain ⟨D₁, hD₁, d₁⟩ := smooth_ball (E := V) (f := fun y => y) contDiff_id (n + 2) r₀
  obtain ⟨D₂, hD₂, d₂⟩ := smooth_ball (E := ℂ) (f := fun e => e) contDiff_id n 2
  have K'0 : 0 ≤ K + (1 + 1 * D₁) := by positivity
  obtain ⟨ρ₁, C, hρ₁, hC, main⟩ := cutShift_bound half n hr₀ K'0
  refine ⟨min ρ₁ 1, C + (1 + (D₂ + 1)), by positivity, by positivity, fun P R μ κ h jP P0 dP hκ hR hRρ hμ hμρ jh => ?_⟩
  obtain ⟨R1, R2⟩ := le_min_iff.mp hRρ
  obtain ⟨μ1, μ2⟩ := le_min_iff.mp hμρ
  have κ0 : 0 ≤ κ := (norm_nonneg _).trans P0
  let L : V →L[ℝ] ℂ := fderivWithin ℝ P (tube half r₀) 0 - ContinuousLinearMap.fst ℝ ℂ ℝ
  let P' : V → ℂ := fun y => P y + (-(P 0) + (-L) y)
  have jid : JetsOn (tube half r₀) (n + 2) D₁ (fun y : V => y) := ⟨contDiffOn_id, fun j hj y hy => d₁ _ uT j hj y hy (mem_ball_zero_iff.mp hy.2).le⟩
  have jP' : JetsOn (tube half r₀) (n + 2) (K + (1 + 1 * D₁)) P' := by
    refine jP.add uT (((JetsOn.const uT _ _).mono ?_).add uT ((jid.clm uT (-L)).mono ?_))
    · rw [norm_neg]; exact P0.trans hκ
    · rw [norm_neg]; exact mul_le_mul_of_nonneg_right (dP.trans hκ) (by linarith)
  have P'0 : P' 0 = 0 := by simp [P']
  have dP' : fderivWithin ℝ P' (tube half r₀) 0 = ContinuousLinearMap.fst ℝ ℂ ℝ := by
    have h1 := ((jP.1.differentiableOn (by simp)) 0 zT).hasFDerivWithinAt
    have h2 : HasFDerivWithinAt P' _ (tube half r₀) 0 := h1.add (((-L).hasFDerivWithinAt).const_add (-(P 0)))
    rw [h2.fderivWithin (uT 0 zT)]
    simp only [L]; abel
  obtain ⟨a1, a2, a3⟩ := main P' R μ h jP'.1 jP'.2 P'0 dP' hR R1 hμ μ1 jh.1 jh.2
  have je : JetsOn (unitRing half) n D₂ (fun e : ℂ => e) := ⟨contDiffOn_id, fun j hj e he => d₂ _ uR j hj e he he.2.2.le⟩
  have j1 := je.clm uR (R • ContinuousLinearMap.inl ℝ ℂ ℝ)
  have j2 := jh.clm uR (ContinuousLinearMap.inr ℝ ℂ ℝ)
  have j3 := ((JetsOn.const uR n (P 0)).add uR ((j1.add uR j2).clm uR L)).mono (ν := (1 + (D₂ + 1)) * κ) (by
    have n1 : ‖R • ContinuousLinearMap.inl ℝ ℂ ℝ‖ ≤ 1 := by
      rw [norm_smul, Real.norm_of_nonneg hR.le]
      exact mul_le_one₀ R2 (norm_nonneg _) (ContinuousLinearMap.norm_inl_le_one ℝ ℂ ℝ)
    have q1 : ‖R • ContinuousLinearMap.inl ℝ ℂ ℝ‖ * D₂ + ‖ContinuousLinearMap.inr ℝ ℂ ℝ‖ * μ ≤ D₂ + 1 := by
      refine add_le_add (mul_le_of_le_one_left (by linarith) n1) (mul_le_one₀ (ContinuousLinearMap.norm_inr_le_one ℝ ℂ ℝ) hμ μ2)
    have q2 := mul_le_mul dP q1 (by positivity) κ0
    change ‖P 0‖ + ‖L‖ * _ ≤ _
    change ‖L‖ * _ ≤ _ at q2
    linarith)
  have eq : cutShift P R h = fun e => cutShift P' R h e + (P 0 + L ((R • ContinuousLinearMap.inl ℝ ℂ ℝ) e + ContinuousLinearMap.inr ℝ ℂ ℝ (h e))) := by
    funext e
    have : (R • ContinuousLinearMap.inl ℝ ℂ ℝ) e + ContinuousLinearMap.inr ℝ ℂ ℝ (h e) = (R • e, h e) := by
      refine Prod.ext ?_ ?_ <;> simp
    rw [this]
    simp only [cutShift, P', ContinuousLinearMap.neg_apply]
    ring
  refine ⟨a1, ?_⟩
  rw [eq]
  refine (JetsOn.add uR ⟨a2, a3⟩ j3).mono ?_
  have : 0 ≤ C * κ := by positivity
  have : 0 ≤ (1 + (D₂ + 1)) * (R ^ 2 + μ ^ 2) := by positivity
  linarith

/-- **The identification of a displaced cut.** The conclusions are those of `cut_identification`; the relative scaled size has the additional term `κ / R`. -/
theorem cut_identification_displaced {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (hs : ∀ r, χ r ≠ 0 → 2 / 3 ≤ r ∧ r ≤ 3 / 2) (h1 : χ 1 = 1) {r₀ K : ℝ} (hr₀ : 0 < r₀) (hK : 0 ≤ K) :
    ∃ ρ₀ C : ℝ, 0 < ρ₀ ∧ 0 ≤ C ∧ ∀ (P : V → ℂ) (R μ κ : ℝ) (h : ℂ → ℝ), JetsOn (tube true r₀) 6 K P → ‖P 0‖ ≤ κ →
      ‖fderivWithin ℝ P (tube true r₀) 0 - ContinuousLinearMap.fst ℝ ℂ ℝ‖ ≤ κ → (∀ y ∈ tube true r₀, y.1.re = 0 → (P y).re = 0) →
      (∀ y ∈ tube true r₀, y.1.re = 0 → (fderivWithin ℝ P (tube true r₀) y (1, 0)).im = 0) → 0 < R → R ≤ ρ₀ → 0 ≤ μ → μ ≤ ρ₀ → μ ^ 2 ≤ ρ₀ * R → κ ≤ ρ₀ * R →
      JetsOn (unitRing true) 4 μ h → (∀ e : ℂ, ‖e‖ = 1 → e.re = 0 → fderivWithin ℝ h (unitRing true) e 1 = 0) →
      CutIdentified true χ R (C * (R + μ ^ 2 / R + κ / R)) P h := by
  obtain ⟨ε₀, C₁, hε₀, hC₁, main⟩ := collar_map hχ hs h1 true (n := 4) (by norm_num)
  obtain ⟨ρ₁, C₂, hρ₁, hC₂, size⟩ := cutShift_bound_displaced true 4 hr₀ hK
  refine ⟨min (min ρ₁ 1) (ε₀ / (3 * (C₂ + 1))), C₁ * C₂, by positivity, by positivity, ?_⟩
  intro P R μ κ h jP P0 dP eP nP hR hRρ hμ hμρ hμR hκR jh nh
  obtain ⟨R1, R2⟩ := le_min_iff.mp hRρ
  obtain ⟨R1, R1'⟩ := le_min_iff.mp R1
  let t := ε₀ / (3 * (C₂ + 1))
  have ht : 0 < t := by positivity
  have κ1 : κ ≤ 1 := hκR.trans (mul_le_one₀ ((min_le_left _ _).trans (min_le_right _ _)) hR.le R1')
  have κ0 : 0 ≤ κ := (norm_nonneg _).trans P0
  obtain ⟨mT, jS⟩ := size P R μ κ h jP P0 dP κ1 hR R1 hμ (hμρ.trans ((min_le_left _ _).trans (min_le_left _ _))) jh
  let ε := C₂ * (R + μ ^ 2 / R + κ / R)
  have hε : 0 ≤ ε := by positivity
  have hεε : ε ≤ ε₀ := by
    have q1 : μ ^ 2 / R ≤ t := by rw [div_le_iff₀ hR]; exact hμR.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hR.le)
    have q2 : κ / R ≤ t := by rw [div_le_iff₀ hR]; exact hκR.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hR.le)
    calc ε ≤ (C₂ + 1) * (t + t + t) := by simp only [ε]; gcongr; linarith
      _ = ε₀ := by simp only [t]; field_simp; ring
  have eR : ε * R = C₂ * (R ^ 2 + μ ^ 2 + κ) := by simp only [ε]; field_simp
  have ring1 {e : ℂ} (n1 : ‖e‖ = 1) (h0 : e.re = 0) : e ∈ unitRing true := ⟨(le_of_eq h0.symm : 0 ≤ e.re), by rw [n1]; norm_num, by rw [n1]; norm_num⟩
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8⟩ := main R ε (cutShift P R h) hR hε hεε jS.1 (fun j hj e he => by rw [eR]; exact jS.2 j hj e he) fun _ e n1 h0 =>
    cutShift_edge eP (mT e (ring1 n1 h0)) h0
  refine ⟨g1, fun e _ n1 => ?_, g5, fun z hz w hw => ?_, g6, fun j hj w hw => (g7 j hj w hw).trans (le_of_eq (by simp only [ε]; ring)), fun _ => ?_⟩
  · refine (g4 e n1).trans ?_
    rw [cutShift, add_sub_cancel]
  · obtain ⟨a1, a2⟩ := g2 z hz w hw
    have := mul_le_mul_of_nonneg_right g3 (norm_nonneg (z - w))
    constructor <;> linarith
  · exact ⟨(g8 rfl).1, (g8 rfl).2 fun e n1 h0 => cutShift_normal (jP.1.differentiableOn (by simp)) nP mT (jh.1.differentiableOn (by simp)) (ring1 n1 h0) h0 (nh e n1 h0)⟩

/-- The vector with given chart coordinates. -/
def chartVec : V →L[ℝ] E₃ :=
  (Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℝ)).smulRight sphereChartXAxis +
    (Complex.imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℝ)).smulRight (EuclideanSpace.single 1 1) + (ContinuousLinearMap.snd ℝ ℂ ℝ).smulRight (EuclideanSpace.single 2 1)

theorem chartVec_coord (y : V) : (chartVec y).ofLp 0 = y.1.re ∧ (chartVec y).ofLp 1 = y.1.im ∧ (chartVec y).ofLp 2 = y.2 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [chartVec, sphereChartXAxis]

theorem chartSplit_vec (y : V) : chartSplit (chartVec y) = y := by
  obtain ⟨h0, h1, h2⟩ := chartVec_coord y
  exact Prod.ext (Complex.ext h0 h1) h2

/-- The frame rotation `Q(b, p)` of the recentring. -/
def recentreFrame (q : ℝ × ℝ) : E₃ ≃ₗᵢ[ℝ] E₃ := (articleHalfRecenteringQTransposeLinearIsometryEquiv q.1 q.2).symm

/-- The transition from the recentred chart to the chart of the base. -/
def recentre (q : ℝ × ℝ) (y : V) : V := chartSplit (sphereChartInverse (recentreFrame q (sphereChart (chartVec y))))

theorem recentreFrame_coord (q : ℝ × ℝ) (X : E₃) (i : Fin 3) :
    (recentreFrame q X).ofLp i = inner ℝ X (articleHalfRecenteringQTranspose q.1 q.2 (EuclideanSpace.single i 1)) := by
  let L := articleHalfRecenteringQTransposeLinearIsometryEquiv q.1 q.2
  have h1 : inner ℝ (L (L.symm X)) (L (EuclideanSpace.single i 1)) = inner ℝ (L.symm X) (EuclideanSpace.single i (1 : ℝ)) := L.inner_map_map _ _
  rw [L.apply_symm_apply] at h1
  have h2 : inner ℝ (L.symm X) (EuclideanSpace.single i (1 : ℝ)) = (L.symm X).ofLp i := by simp [EuclideanSpace.inner_single_right]
  exact (h1.trans h2).symm

theorem slice_smooth {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {g : X × Y → Z} (hg : ContDiff ℝ ∞ g) (y : Y) : ContDiff ℝ ∞ (fun x => g (x, y)) := hg.comp (contDiff_id.prodMk contDiff_const)

theorem recentreColumn_smooth (v : E₃) : ContDiff ℝ ∞ (fun q : ℝ × ℝ => articleHalfRecenteringQTranspose q.1 q.2 v) :=
  slice_smooth articleHalfRecenteringQTranspose_joint_contDiff v

theorem recentreFrame_joint : ContDiff ℝ ∞ (fun z : (ℝ × ℝ) × E₃ => recentreFrame z.1 z.2) := by
  refine contDiff_euclidean.mpr fun i => ?_
  have h : (fun z : (ℝ × ℝ) × E₃ => (recentreFrame z.1 z.2).ofLp i) =
      fun z => inner ℝ z.2 ((fun q : ℝ × ℝ => articleHalfRecenteringQTranspose q.1 q.2 (EuclideanSpace.single i 1)) z.1) :=
    funext fun z => recentreFrame_coord z.1 z.2 i
  rw [h]
  generalize hg : (fun q : ℝ × ℝ => articleHalfRecenteringQTranspose q.1 q.2 (EuclideanSpace.single i 1)) = g
  have sg : ContDiff ℝ ∞ g := hg ▸ recentreColumn_smooth (EuclideanSpace.single i 1)
  exact ContDiff.inner ℝ contDiff_snd (sg.comp contDiff_fst)

theorem recentreFrame_zero (X : E₃) : recentreFrame 0 X = X := by
  let L := articleHalfRecenteringQTransposeLinearIsometryEquiv 0 0
  have h : L X = X := articleHalfRecenteringQTranspose_zero_parameters X
  change L.symm X = X
  rw [L.symm_apply_eq, h]

/-- The regular set of the transition. -/
def recentreOpen : Set ((ℝ × ℝ) × V) := {z | 0 < sphereChartDenom (chartVec z.2) ∧ recentreFrame z.1 (sphereChart (chartVec z.2)) + sphereChartXAxis ≠ 0}

theorem recentre_joint : IsOpen recentreOpen ∧ ContDiffOn ℝ ∞ (fun z : (ℝ × ℝ) × V => recentre z.1 z.2) recentreOpen ∧ ((0 : ℝ × ℝ), (0 : V)) ∈ recentreOpen := by
  let O₁ : Set ((ℝ × ℝ) × V) := {z | 0 < sphereChartDenom (chartVec z.2)}
  have o₁ : IsOpen O₁ := isOpen_lt continuous_const (sphereChartDenom_contDiff.continuous.comp (chartVec.continuous.comp continuous_snd))
  let Y : (ℝ × ℝ) × V → E₃ := fun z => recentreFrame z.1 (sphereChart (chartVec z.2))
  have sY : ContDiffOn ℝ ∞ Y O₁ := fun z hz => by
    have hc : ContDiffAt ℝ ∞ sphereChart (chartVec z.2) := (sphereChart_contDiffAt_of_denom_ne _ (ne_of_gt hz)).of_le (by simp)
    exact (recentreFrame_joint.contDiffAt.comp z (contDiffAt_fst.prodMk (hc.comp z (chartVec.contDiff.contDiffAt.comp z contDiffAt_snd)))).contDiffWithinAt
  have eO : recentreOpen = O₁ ∩ Y ⁻¹' {X | X + sphereChartXAxis ≠ 0} := rfl
  have oO : IsOpen recentreOpen := by
    rw [eO]
    exact sY.continuousOn.isOpen_inter_preimage o₁ (isOpen_ne_fun (continuous_id.add continuous_const) continuous_const)
  refine ⟨oO, fun z hz => ?_, ?_⟩
  · have h1 : ContDiffAt ℝ ∞ sphereChartInverse (Y z) := (sphereChartInverse_contDiffAt_of_not_southPole _ hz.2).of_le (by simp)
    exact (chartSplit.contDiff.contDiffAt.comp z (h1.comp z (sY.contDiffAt (o₁.mem_nhds hz.1)))).contDiffWithinAt
  · refine ⟨?_, ?_⟩
    · change 0 < sphereChartDenom (chartVec 0); rw [map_zero]; simp [sphereChartDenom]
    · change recentreFrame 0 (sphereChart (chartVec 0)) + sphereChartXAxis ≠ 0
      rw [recentreFrame_zero, map_zero, sphereChart_zero]; exact axis_double

/-- The transition preserves the side and the edge, and maps the normal line of the edge to itself. -/
theorem recentre_edge {q : ℝ × ℝ} {y : V} (hy : (q, y) ∈ recentreOpen) :
    (0 ≤ y.1.re → 0 ≤ (recentre q y).1.re) ∧ (y.1.re = 0 → (recentre q y).1.re = 0) ∧
      (y.1.re = 0 → ∃ k : ℝ, fderiv ℝ (recentre q) y (1, 0) = k • ((1, 0) : V)) := by
  obtain ⟨hd, hs⟩ := hy
  change 0 < sphereChartDenom (chartVec y) at hd
  let X := chartVec y
  let Z := recentreFrame q (sphereChart X)
  change Z + sphereChartXAxis ≠ 0 at hs
  have X0 : X.ofLp 0 = y.1.re := (chartVec_coord y).1
  have nZ : ‖Z‖ ^ 2 - 1 = 2 * y.1.re / sphereChartDenom X := by
    rw [show ‖Z‖ = ‖sphereChart X‖ from (recentreFrame q).norm_map _, sphereChart_norm_sq_sub_one X hd.ne', X0]
  have e : (recentre q y).1.re = 2 / ‖Z + sphereChartXAxis‖ ^ 2 * (2 * y.1.re / sphereChartDenom X) := by
    rw [← nZ]; exact sphereChartInverse_axis_coord Z
  refine ⟨fun h => by rw [e]; positivity, fun h => by rw [e, h]; simp, fun h => ?_⟩
  have d1 : HasFDerivAt sphereChart (fderiv ℝ sphereChart X) X := ((sphereChart_contDiffAt_of_denom_ne X hd.ne').differentiableAt (by simp)).hasFDerivAt
  have d2 : HasFDerivAt sphereChartInverse (fderiv ℝ sphereChartInverse Z) Z := ((sphereChartInverse_contDiffAt_of_not_southPole Z hs).differentiableAt (by simp)).hasFDerivAt
  let L : E₃ →L[ℝ] E₃ := (recentreFrame q).toContinuousLinearEquiv
  have d3 : HasFDerivAt (fun y : V => sphereChart (chartVec y)) ((fderiv ℝ sphereChart X).comp chartVec) y :=
    HasFDerivAt.comp (g := sphereChart) (f := fun y : V => chartVec y) y d1 chartVec.hasFDerivAt
  have d4 : HasFDerivAt (fun y : V => L (sphereChart (chartVec y))) (L.comp ((fderiv ℝ sphereChart X).comp chartVec)) y := HasFDerivAt.comp (g := fun X => L X) (f := fun y : V => sphereChart (chartVec y)) y L.hasFDerivAt d3
  have d5 : HasFDerivAt (fun y : V => sphereChartInverse (L (sphereChart (chartVec y)))) ((fderiv ℝ sphereChartInverse Z).comp (L.comp ((fderiv ℝ sphereChart X).comp chartVec))) y :=
    HasFDerivAt.comp y (g := sphereChartInverse) d2 d4
  have d6 : HasFDerivAt (recentre q) (chartSplit.comp ((fderiv ℝ sphereChartInverse Z).comp (L.comp ((fderiv ℝ sphereChart X).comp chartVec)))) y :=
    HasFDerivAt.comp (g := fun X => chartSplit X) (f := fun y : V => sphereChartInverse (L (sphereChart (chartVec y)))) y chartSplit.hasFDerivAt d5
  have v1 : chartVec ((1, 0) : V) = sphereChartXAxis := by simp [chartVec]
  have hX0 : X.ofLp 0 = 0 := X0.trans h
  have nZ1 : ‖Z‖ ^ 2 = 1 := by have := nZ; rw [h, mul_zero, zero_div] at this; linarith
  refine ⟨(sphereChartDenom X)⁻¹ * (4 / ‖Z + sphereChartXAxis‖ ^ 2), ?_⟩
  rw [d6.fderiv]
  change chartSplit (fderiv ℝ sphereChartInverse Z (L (fderiv ℝ sphereChart X (chartVec ((1, 0) : V))))) = _
  rw [v1, chart_radial hX0 hd, map_smul]
  change chartSplit (fderiv ℝ sphereChartInverse Z ((sphereChartDenom X)⁻¹ • Z)) = _
  rw [map_smul, sphereChartInverse_fderiv_radial_unit Z nZ1 hs, map_smul, map_smul, chartSplit_axis, smul_smul]

theorem recentre_id {y : V} (hy : 0 < sphereChartDenom (chartVec y)) : recentre 0 y = y := by
  rw [recentre, recentreFrame_zero, sphereChartInverse_leftInverse_of_denom_pos _ hy, chartSplit_vec]

/-- **The transition, uniformly for small parameters.** -/
theorem recentre_uniform {r₁ : ℝ} (hr₁ : 0 < r₁) :
    ∃ r δ D : ℝ, 0 < r ∧ 0 < δ ∧ 0 ≤ D ∧ (∀ q : ℝ × ℝ, ‖q‖ ≤ δ → ∀ y ∈ ball (0 : V) r, (q, y) ∈ recentreOpen ∧ recentre q y ∈ ball (0 : V) r₁ ∧ ‖recentre q y - y‖ ≤ D * ‖q‖) ∧
      (∀ q : ℝ × ℝ, ‖q‖ ≤ δ → ‖fderiv ℝ (recentre q) 0 - ContinuousLinearMap.id ℝ V‖ ≤ D * ‖q‖) ∧
      ∀ n : ℕ, ∃ M : ℝ, 0 ≤ M ∧ ∀ j ≤ n, ∀ q : ℝ × ℝ, ‖q‖ ≤ δ → ∀ y ∈ ball (0 : V) r, ContDiffAt ℝ ∞ (recentre q) y ∧ ‖iteratedFDeriv ℝ j (recentre q) y‖ ≤ M := by
  obtain ⟨oO, sO, zO⟩ := recentre_joint
  let G : (ℝ × ℝ) × V → V := fun z => recentre z.1 z.2
  have d0 : ∀ᶠ y : V in 𝓝 0, 0 < sphereChartDenom (chartVec y) :=
    (sphereChartDenom_contDiff.continuous.comp chartVec.continuous).continuousAt.eventually_const_lt (by simp [sphereChartDenom])
  have id0 : recentre 0 =ᶠ[𝓝 (0 : V)] fun y => y := by filter_upwards [d0] with y hy using recentre_id hy
  have sG : ContDiffAt ℝ ∞ G (0, 0) := sO.contDiffAt (oO.mem_nhds zO)
  let O' := recentreOpen ∩ G ⁻¹' ball 0 r₁
  have oO' : IsOpen O' := sO.continuousOn.isOpen_inter_preimage oO isOpen_ball
  have zO' : ((0 : ℝ × ℝ), (0 : V)) ∈ O' := ⟨zO, by change recentre 0 0 ∈ ball (0 : V) r₁; rw [id0.self_of_nhds]; exact mem_ball_self hr₁⟩
  -- Lipschitz bounds in the parameter
  obtain ⟨K₁, t₁, ht₁, L₁⟩ := (sG.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).exists_lipschitzOnWith
  have sD : ContDiffAt ℝ 1 (fun q : ℝ × ℝ => (fderiv ℝ G (q, 0)).comp (ContinuousLinearMap.inr ℝ (ℝ × ℝ) V)) 0 := by
    have h1 : ContDiffAt ℝ 1 (fderiv ℝ G) ((0 : ℝ × ℝ), (0 : V)) := (sG.fderiv_right (m := ∞) (by simp)).of_le (by simp)
    have h2 : ContDiffAt ℝ 1 (fun q : ℝ × ℝ => (q, (0 : V))) 0 := contDiffAt_id.prodMk contDiffAt_const
    have h3 : ContDiffAt ℝ 1 (fun q : ℝ × ℝ => fderiv ℝ G (q, 0)) 0 := ContDiffAt.comp (g := fderiv ℝ G) (0 : ℝ × ℝ) h1 h2
    exact h3.clm_comp contDiffAt_const
  obtain ⟨K₂, t₂, ht₂, L₂⟩ := sD.exists_lipschitzOnWith
  have slice {q : ℝ × ℝ} (hq : (q, (0 : V)) ∈ recentreOpen) : fderiv ℝ (recentre q) 0 = (fderiv ℝ G (q, 0)).comp (ContinuousLinearMap.inr ℝ (ℝ × ℝ) V) := by
    have h1 : HasFDerivAt G (fderiv ℝ G (q, 0)) (q, 0) := ((sO.contDiffAt (oO.mem_nhds hq)).differentiableAt (by simp)).hasFDerivAt
    exact (HasFDerivAt.comp (g := G) (0 : V) h1 (hasFDerivAt_prodMk_right q (0 : V))).fderiv
  have ev : ∀ᶠ z : (ℝ × ℝ) × V in 𝓝 (0, 0), z ∈ O' ∧ z ∈ t₁ ∧ (0, z.2) ∈ t₁ ∧ 0 < sphereChartDenom (chartVec z.2) ∧ z.1 ∈ t₂ := by
    have c2 : Tendsto (fun z : (ℝ × ℝ) × V => ((0 : ℝ × ℝ), z.2)) (𝓝 (0, 0)) (𝓝 (0, 0)) :=
      (continuous_const.prodMk continuous_snd).tendsto' _ _ rfl
    have c3 : Tendsto (fun z : (ℝ × ℝ) × V => z.2) (𝓝 (0, 0)) (𝓝 0) := continuous_snd.tendsto' _ _ rfl
    have c4 : Tendsto (fun z : (ℝ × ℝ) × V => z.1) (𝓝 (0, 0)) (𝓝 0) := continuous_fst.tendsto' _ _ rfl
    filter_upwards [oO'.mem_nhds zO', ht₁, c2 ht₁, c3 d0, c4 ht₂] with z a b c d e using ⟨a, b, c, d, e⟩
  obtain ⟨η, hη, ball_ev⟩ := Metric.eventually_nhds_iff_ball.mp ev
  have hδ : 0 < η / 2 := half_pos hη
  have KO : ∀ q ∈ closedBall (0 : ℝ × ℝ) (η / 2), (q, (0 : V)) ∈ O' := fun q hq =>
    (ball_ev (q, 0) (by rw [mem_ball, Prod.dist_eq, dist_self]; exact max_lt (by have := mem_closedBall.mp hq; change dist q 0 < η; linarith) hη)).1
  obtain ⟨r, hr, mO, bd⟩ := uniform_slices (F := G) oO' (sO.mono inter_subset_left) (isCompact_closedBall (0 : ℝ × ℝ) (η / 2)) KO
  refine ⟨min r η, η / 2, max K₁ K₂, lt_min hr hη, hδ, le_max_of_le_left K₁.2, fun q hq y hy => ?_, fun q hq => ?_, fun n => ?_⟩
  · have hy2 := mem_ball_zero_iff.mp hy
    obtain ⟨a1, a2, a3, a4, -⟩ := ball_ev (q, y) (by
      rw [mem_ball, Prod.dist_eq, dist_zero_right, dist_zero_right]; exact max_lt (by linarith) (hy2.trans_le (min_le_right _ _)))
    refine ⟨a1.1, a1.2, ?_⟩
    have h := L₁.dist_le_mul (q, y) a2 (0, y) a3
    rw [dist_eq_norm, Prod.dist_eq, dist_self, dist_zero_right, max_eq_left (norm_nonneg q)] at h
    change ‖recentre q y - recentre 0 y‖ ≤ _ at h
    rw [recentre_id a4] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  · obtain ⟨a1, -, -, -, a5⟩ := ball_ev (q, 0) (by
      rw [mem_ball, Prod.dist_eq, dist_zero_right, dist_self]; exact max_lt (by linarith) hη)
    have h := L₂.dist_le_mul q a5 0 (mem_of_mem_nhds ht₂)
    simp only [dist_eq_norm, sub_zero] at h
    rw [← slice a1.1, ← slice zO, id0.fderiv_eq, fderiv_fun_id] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
  · obtain ⟨M, hM, h⟩ := bd n
    exact ⟨M, hM, fun j hj q hq y hy => h j hj q (mem_closedBall_zero_iff.mpr hq) y (ball_subset_ball (min_le_left _ _) hy)⟩

/-- **The chart maps of the recentred frames**, uniformly in the centre and in small parameters of the recentring. -/
theorem recentred_chart_uniform {K : Set (ℝ × ℝ)} (hK : IsCompact K) (hK1 : ∀ p ∈ K, 0 < p.1 ∧ p.1 < 1) :
    ∃ (r δ D : ℝ) (P : ℝ × ℝ → V → ℂ), 0 < r ∧ 0 < δ ∧ 0 ≤ D ∧ ∀ p ∈ K, ∀ q : ℝ × ℝ, ‖q‖ ≤ δ →
      let P' := fun y => P p (recentre q y)
      JetsOn (tube true r) 6 D P' ∧ ‖P' 0‖ ≤ D * ‖q‖ ∧ ‖fderivWithin ℝ P' (tube true r) 0 - ContinuousLinearMap.fst ℝ ℂ ℝ‖ ≤ D * ‖q‖ ∧
      (∀ y ∈ tube true r, y.1.re = 0 → (P' y).re = 0) ∧ (∀ y ∈ tube true r, y.1.re = 0 → (fderivWithin ℝ P' (tube true r) y (1, 0)).im = 0) ∧
      ∀ y ∈ tube true r, (q, y) ∈ recentreOpen ∧ ‖recentre q y - y‖ ≤ D * ‖q‖ ∧ ∃ s : ℝ, ‖(P' y, s)‖ ≤ 2 * ‖recentre q y‖ ∧ halfTube p.1 p.2 (P' y, s) = recentre q y := by
  obtain ⟨r₁, r₂, P, hr₁, hr₂, facts, bd⟩ := half_chart_map_uniform hK hK1
  obtain ⟨r, δ, D, hr, hδ, hD, near, dn, jet⟩ := recentre_uniform hr₁
  obtain ⟨M, hM, bM⟩ := bd 6
  obtain ⟨N, hN, bN⟩ := jet 6
  let N' := max 1 N
  have N1 : 1 ≤ N' := le_max_left _ _
  let J := (Nat.factorial 6 : ℝ) * M * N' ^ 6
  have hJ : 0 ≤ J := by positivity
  refine ⟨r, δ, max (max D J) (M * D * N + D + M * D), P, hr, hδ, le_max_of_le_left (le_max_of_le_left hD), fun p hp q hq => ?_⟩
  intro P'
  obtain ⟨f1, f2, f3, f4, f5, -, f7⟩ := facts p hp
  have uT := tube_unique true r
  have uT₁ := tube_unique true r₁
  have z₁ := zero_mem_tube true hr₁
  have z := zero_mem_tube true hr
  have maps : MapsTo (recentre q) (tube true r) (tube true r₁) := fun y hy =>
    ⟨⟨(recentre_edge (near q hq y hy.2).1).1 hy.1.1, mem_univ _⟩, (near q hq y hy.2).2.1⟩
  have sR (y) (hy : y ∈ tube true r) : ContDiffAt ℝ ∞ (recentre q) y := (bN 0 (by norm_num) q hq y hy.2).1
  have sR' : ContDiffOn ℝ ∞ (recentre q) (tube true r) := fun y hy => (sR y hy).contDiffWithinAt
  have dR (y) (hy : y ∈ tube true r) : ‖fderiv ℝ (recentre q) y‖ ≤ N := by
    have := (bN 1 (by norm_num) q hq y hy.2).2
    rwa [norm_iteratedFDeriv_one] at this
  have chain (y) (hy : y ∈ tube true r) : fderivWithin ℝ P' (tube true r) y = (fderivWithin ℝ (P p) (tube true r₁) (recentre q y)).comp (fderiv ℝ (recentre q) y) := by
    have h1 : HasFDerivWithinAt (P p) (fderivWithin ℝ (P p) (tube true r₁) (recentre q y)) (tube true r₁) (recentre q y) :=
      ((f1.differentiableOn (by simp)) _ (maps hy)).hasFDerivWithinAt
    have h2 : HasFDerivWithinAt (recentre q) (fderiv ℝ (recentre q) y) (tube true r) y := ((sR y hy).differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt
    exact (HasFDerivWithinAt.comp y h1 h2 maps).fderivWithin (uT y hy)
  have DP (y) (hy : y ∈ tube true r₁) : ‖fderivWithin ℝ (P p) (tube true r₁) y‖ ≤ M := by
    have := bM p hp 1 (by norm_num) y hy
    rwa [norm_iteratedFDerivWithin_one _ (uT₁ y hy)] at this
  have sDP : ContDiffOn ℝ ∞ (fderivWithin ℝ (P p) (tube true r₁)) (tube true r₁) := f1.fderivWithin uT₁ (by simp)
  have DDP (y) (hy : y ∈ tube true r₁) : ‖fderivWithin ℝ (fderivWithin ℝ (P p) (tube true r₁)) (tube true r₁) y‖ ≤ M := by
    rw [← norm_iteratedFDerivWithin_one _ (uT₁ y hy), norm_iteratedFDerivWithin_fderivWithin uT₁ hy]
    exact bM p hp 2 (by norm_num) y hy
  have R0 : ‖recentre q 0‖ ≤ D * ‖q‖ := by have := (near q hq 0 z.2).2.2; rwa [sub_zero] at this
  have b1 : ‖P' 0‖ ≤ M * (D * ‖q‖) := by
    have h := (tube_convex true r₁).norm_image_sub_le_of_norm_fderivWithin_le (𝕜 := ℝ) (f1.differentiableOn (by simp)) DP z₁ (maps z)
    rw [f2, sub_zero, sub_zero] at h
    exact h.trans (mul_le_mul_of_nonneg_left R0 hM)
  have b2 : ‖fderivWithin ℝ P' (tube true r) 0 - ContinuousLinearMap.fst ℝ ℂ ℝ‖ ≤ (M * D * N + D) * ‖q‖ := by
    have h := (tube_convex true r₁).norm_image_sub_le_of_norm_fderivWithin_le (𝕜 := ℝ) (sDP.differentiableOn (by simp)) DDP z₁ (maps z)
    rw [f3, sub_zero] at h
    have e : fderivWithin ℝ P' (tube true r) 0 - ContinuousLinearMap.fst ℝ ℂ ℝ =
        (fderivWithin ℝ (P p) (tube true r₁) (recentre q 0) - ContinuousLinearMap.fst ℝ ℂ ℝ).comp (fderiv ℝ (recentre q) 0) +
          (ContinuousLinearMap.fst ℝ ℂ ℝ).comp (fderiv ℝ (recentre q) 0 - ContinuousLinearMap.id ℝ V) := by
      rw [chain 0 z]; ext v <;> simp
    rw [e]
    have t1 : ‖(fderivWithin ℝ (P p) (tube true r₁) (recentre q 0) - ContinuousLinearMap.fst ℝ ℂ ℝ).comp (fderiv ℝ (recentre q) 0)‖ ≤ M * (D * ‖q‖) * N :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul (h.trans (mul_le_mul_of_nonneg_left R0 hM)) (dR 0 z) (norm_nonneg _) (by positivity))
    have t2 : ‖(ContinuousLinearMap.fst ℝ ℂ ℝ).comp (fderiv ℝ (recentre q) 0 - ContinuousLinearMap.id ℝ V)‖ ≤ 1 * (D * ‖q‖) :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul (ContinuousLinearMap.norm_fst_le ℝ ℂ ℝ) (dn q hq) (norm_nonneg _) zero_le_one)
    refine (norm_add_le _ _).trans ((add_le_add t1 t2).trans (le_of_eq (by ring)))
  have up {t : ℝ} (h : t ≤ max (max D J) (M * D * N + D + M * D)) : t * ‖q‖ ≤ max (max D J) (M * D * N + D + M * D) * ‖q‖ := mul_le_mul_of_nonneg_right h (norm_nonneg _)
  have MD : 0 ≤ M * D := by positivity
  have MDN : 0 ≤ M * D * N := by positivity
  have w1 : M * D ≤ M * D * N + D + M * D := by linarith
  have w2 : M * D * N + D ≤ M * D * N + D + M * D := by linarith
  refine ⟨⟨contDiffOn_infty.mp (f1.comp sR' maps) 6, fun j hj y hy => ?_⟩, ?_, b2.trans (up (le_max_of_le_right w2)), fun y hy h0 => ?_, fun y hy h0 => ?_, fun y hy => ?_⟩
  · have h := norm_iteratedFDerivWithin_comp_le (N := ∞) (n := j) f1 sR' (by exact_mod_cast le_top) uT₁ uT maps hy (C := M) (D := N') (fun i hi => bM p hp i (hi.trans hj) _ (maps hy))
      (fun i hi hi' => by
        rw [iteratedFDerivWithin_eq_iteratedFDeriv uT ((sR y hy).of_le (by exact_mod_cast le_top)) hy]
        exact ((bN i (hi'.trans hj) q hq y hy.2).2.trans (le_max_right _ _)).trans (le_self_pow₀ N1 (by omega)))
    refine h.trans (le_trans ?_ ((le_max_right D J).trans (le_max_left _ _)))
    have g1 : (Nat.factorial j : ℝ) ≤ Nat.factorial 6 := by exact_mod_cast Nat.factorial_le hj
    have g2 : N' ^ j ≤ N' ^ 6 := pow_le_pow_right₀ N1 hj
    simp only [J]
    gcongr
  · exact b1.trans (by rw [← mul_assoc]; exact up (le_max_of_le_right w1))
  · exact f4 _ (maps hy) ((recentre_edge (near q hq y hy.2).1).2.1 h0)
  · obtain ⟨k, hk⟩ := (recentre_edge (near q hq y hy.2).1).2.2 h0
    rw [chain y hy, ContinuousLinearMap.comp_apply, hk, map_smul, Complex.smul_im, f5 _ (maps hy) ((recentre_edge (near q hq y hy.2).1).2.1 h0), smul_zero]
  · obtain ⟨n1, n2, n3⟩ := near q hq y hy.2
    exact ⟨n1, n3.trans (up ((le_max_left _ _).trans (le_max_left _ _))), f7 _ (maps hy)⟩

/-- A point of the recentred frame on the auxiliary normal through a point of the catenoid. -/
theorem recentred_space {c : ℝ} {θ : Real.Angle} {q : ℝ × ℝ} {y : V} (hy : (q, y) ∈ recentreOpen) (h0 : recentre q y ≠ 0) {p : ℂ} {s : ℝ} (h : halfTube c θ.toReal (p, s) = recentre q y) :
    halfFrame c θ (recentreFrame q (sphereChart (chartVec y))) = endpoint (halfPhase c θ.toReal p, s) := by
  let Z := endpoint (halfPhase c θ.toReal p, s)
  let Y := (halfFrame c θ).symm Z
  let X := recentreFrame q (sphereChart (chartVec y))
  have hY : chartSplit (sphereChartInverse Y) = chartSplit (sphereChartInverse X) := h
  have ne : Y + sphereChartXAxis ≠ 0 := by
    intro h1
    have : sphereChartInverse Y = 0 := by simp [sphereChartInverse, h1]
    rw [this, map_zero] at hY
    exact h0 hY.symm
  have e : sphereChartInverse Y = sphereChartInverse X := by
    have e0 := congrArg (fun z : V => z.1.re) hY
    have e1 := congrArg (fun z : V => z.1.im) hY
    have e2 := congrArg (fun z : V => z.2) hY
    ext i; fin_cases i
    · exact e0
    · exact e1
    · exact e2
  have : X = Y := by rw [← sphereChart_rightInverse X hy.2, ← e, sphereChart_rightInverse Y ne]
  change halfFrame c θ X = Z
  rw [this]
  exact (halfFrame c θ).apply_symm_apply Z

/-- The frame of a bridge of the stacking is the recentred frame of the mark. -/
theorem stackFrame_recentre (θ : Real.Angle) (b p : ℝ) (X : E₃) : SteklovLean.Realization.Finite.BridgeScale.stackFrame θ b p X = halfFrame (4 / 5) θ (recentreFrame (b, p) X) := by
  unfold halfFrame
  rw [Real.Angle.coe_toReal]
  rfl

/-- **The cuts in recentred frames**, uniformly in the centre and in the parameters `q` of the recentring, `|q| ≤ ρ₀ R`. The relative scaled size of the
identification is `C (R + μ² / R + |q| / R)`, and the cut of the base is the projection of the actual cut along the auxiliary normals. -/
theorem recentred_cut_uniform {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (hs : ∀ r, χ r ≠ 0 → 2 / 3 ≤ r ∧ r ≤ 3 / 2) (h1 : χ 1 = 1)
    {K : Set (ℝ × ℝ)} (hK : IsCompact K) (hK1 : ∀ p ∈ K, 0 < p.1 ∧ p.1 < 1) :
    ∃ (ρ₀ C : ℝ) (P : ℝ × ℝ → V → ℂ), 0 < ρ₀ ∧ 0 ≤ C ∧ ∀ (c : ℝ) (θ : Real.Angle), (c, θ.toReal) ∈ K → ∀ (q : ℝ × ℝ) (R μ : ℝ) (h : ℂ → ℝ), 0 < R → R ≤ ρ₀ → 0 ≤ μ → μ ≤ ρ₀ →
      μ ^ 2 ≤ ρ₀ * R → ‖q‖ ≤ ρ₀ * R → RingJets true 4 μ h → (∀ e : ℂ, ‖e‖ = 1 → e.re = 0 → fderivWithin ℝ h (unitRing true) e 1 = 0) →
      let P' := fun y => P (c, θ.toReal) (recentre q y)
      CutIdentified true χ R (C * (R + μ ^ 2 / R + ‖q‖ / R)) P' h ∧
      ∀ e ∈ side true, ‖e‖ = 1 → ∃ s : ℝ, |s| ≤ C * (R + μ + ‖q‖) ∧
        halfFrame c θ (recentreFrame q (sphereChart (chartVec (R • e, h e)))) = endpoint (halfPhase c θ.toReal (collarMap χ R (cutShift P' R h) (R • e)), s) := by
  obtain ⟨r, δ, D, P, hr, hδ, hD, facts⟩ := recentred_chart_uniform hK hK1
  obtain ⟨ρ₁, C, hρ₁, hC, main⟩ := cut_identification_displaced hχ hs h1 hr hD
  let ρ₀ := min (min ρ₁ (r / 2)) (min (δ / (r + 1)) (min ρ₁ (1 / 2) / (D + 1)))
  have a1 : ρ₀ ≤ ρ₁ := (min_le_left _ _).trans (min_le_left _ _)
  have a2 : ρ₀ ≤ r / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have a3 : ρ₀ ≤ δ / (r + 1) := (min_le_right _ _).trans (min_le_left _ _)
  have a4 : ρ₀ ≤ min ρ₁ (1 / 2) / (D + 1) := (min_le_right _ _).trans (min_le_right _ _)
  have p0 : 0 < ρ₀ := by positivity
  refine ⟨ρ₀, C * (D + 1) + 2 * (D + 1), P, p0, by positivity, fun c θ hp q R μ h hR hRρ hμ hμρ hμR hq jh nh => ?_⟩
  intro P'
  have q1 : ‖q‖ ≤ δ := by
    rw [le_div_iff₀ (by positivity)] at a3
    refine hq.trans ((mul_le_mul_of_nonneg_left (show R ≤ r + 1 by linarith) p0.le).trans a3)
  have q2 : D * ‖q‖ ≤ min ρ₁ (1 / 2) * R := by
    rw [le_div_iff₀ (by positivity)] at a4
    calc D * ‖q‖ ≤ (D + 1) * (ρ₀ * R) := mul_le_mul (by linarith) hq (norm_nonneg _) (by positivity)
      _ = ρ₀ * (D + 1) * R := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right a4 hR.le
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := facts _ hp q q1
  have id := main P' R μ (D * ‖q‖) h f1 f2 f3 f4 f5 hR (hRρ.trans a1) hμ (hμρ.trans a1) (hμR.trans (mul_le_mul_of_nonneg_right a1 hR.le))
    (q2.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hR.le)) jh nh
  obtain ⟨i1, i2, i3, i4, i5, i6, i7⟩ := id
  have X0 : 0 ≤ R + μ ^ 2 / R + ‖q‖ / R := by positivity
  refine ⟨⟨i1, i2, i3, i4, i5, fun j hj w hw => (i6 j hj w hw).trans ?_, i7⟩, fun e he n1 => ?_⟩
  · have t1 : R + μ ^ 2 / R + D * ‖q‖ / R ≤ (D + 1) * (R + μ ^ 2 / R + ‖q‖ / R) := by
      have : 0 ≤ D * (R + μ ^ 2 / R) := by positivity
      have : 0 ≤ ‖q‖ / R := by positivity
      rw [mul_div_assoc]; linarith
    have t2 := mul_le_mul_of_nonneg_left t1 hC
    have : 0 ≤ 2 * (D + 1) * (R + μ ^ 2 / R + ‖q‖ / R) := by positivity
    linarith
  · have er : e ∈ unitRing true := ⟨he, by rw [n1]; norm_num, by rw [n1]; norm_num⟩
    have h0 := jh.2 0 (by norm_num) e er
    rw [norm_iteratedFDerivWithin_zero] at h0
    have nR : ‖R • e‖ = R := by rw [norm_smul, Real.norm_of_nonneg hR.le, n1, mul_one]
    have ny : ‖(R • e, h e)‖ ≤ max R μ := max_le_max nR.le h0
    have ny' : R ≤ ‖(R • e, h e)‖ := nR.symm.le.trans (norm_fst_le (R • e, h e))
    have m : (R • e, h e) ∈ tube true r := ⟨⟨by rw [Complex.real_smul]; exact side_smul hR.le he, mem_univ _⟩,
      mem_ball_zero_iff.mpr (ny.trans_lt (max_lt (by linarith) (by linarith)))⟩
    obtain ⟨m1, m2, s, m3, m4⟩ := f6 _ m
    have half : D * ‖q‖ ≤ 1 / 2 * R := q2.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hR.le)
    have ne : recentre q (R • e, h e) ≠ 0 := by
      intro h
      rw [h, zero_sub, norm_neg] at m2
      linarith
    refine ⟨s, ?_, ?_⟩
    · have b1 := (norm_snd_le (P' (R • e, h e), s)).trans m3
      have b2 : ‖recentre q (R • e, h e)‖ ≤ ‖(R • e, h e)‖ + D * ‖q‖ := by
        have := norm_add_le (R • e, h e) (recentre q (R • e, h e) - (R • e, h e))
        rw [add_sub_cancel] at this
        linarith
      have b3 : max R μ ≤ R + μ := max_le (by linarith) (by linarith)
      change |s| ≤ _ at b1
      have b4 : 0 ≤ C * (D + 1) * (R + μ + ‖q‖) := by positivity
      have b5 : 0 ≤ D * (R + μ) := by positivity
      have b6 := norm_nonneg q
      linarith
    · rw [i2 e he n1]
      exact recentred_space m1 ne m4


end Steklov.Realization.Analytic.Collar
