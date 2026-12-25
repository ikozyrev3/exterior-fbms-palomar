module

public import SteklovLean.Realization.Analytic.SheetImmersion

@[expose] public section

/-! **The charts of the necks are immersions up to the ends and the edges.** The comparison with the catenoid gives a lower bound of the area element on the open neck; it passes to the limit. -/
noncomputable section
open scoped Topology ContDiff
namespace Steklov.Realization.Analytic
open Set Filter Jets Metric
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.BridgeCurvature
open SteklovLean.Realization.Finite.BridgeTail (bridgeCentre)
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

/-- The unit vectors of the jets. -/
def unitJet (m : Fin 6) : Fin 6 → ℝ := Pi.single m 1

theorem unitJet_abs (m n : Fin 6) : |unitJet m n| ≤ 1 := by
  unfold unitJet
  by_cases h : n = m
  · subst h; simp
  · simp [h]

/-- **A lower bound of the area element** from the comparison of the operators. -/
theorem cat_gdet_lower {a : Entry → ℝ} (h0 : a (.inr 0) ≠ 0) (hg : 0 < gdet a) {A : ℝ} {σ : ℝ} (h : ∀ m, |catOperator σ (unitJet m) - A * conjJacobi a (unitJet m)| ≤ 1 / 4) : A ^ 2 ≤ 2 * gdet a := by
  have c3 : conjJacobi a (unitJet 3) = i11 a := by
    rw [conjJacobi_eq]
    simp [unitJet, Pi.single_apply, coef, recip]
    field_simp
  have c5 : conjJacobi a (unitJet 5) = i22 a := by
    rw [conjJacobi_eq]
    simp [unitJet, Pi.single_apply, coef, recip]
    field_simp
  have h3 := h 3
  have h5 := h 5
  rw [c3] at h3
  rw [c5] at h5
  have k3 : catOperator σ (unitJet 3) = 1 := by simp [catOperator, unitJet]
  have k5 : catOperator σ (unitJet 5) = 1 := by simp [catOperator, unitJet]
  rw [k3] at h3
  rw [k5] at h5
  have l3 := abs_le.mp h3
  have l5 := abs_le.mp h5
  have id : (i11 a * i22 a - i12 a ^ 2) * gdet a = 1 := by
    have e : dot a 0 0 * dot a 1 1 - dot a 0 1 * dot a 0 1 = gdet a := rfl
    simp only [i11, i22, i12]
    field_simp
    linarith
  have p1 : A * i11 a * (A * i22 a) ≤ 5 / 4 * (5 / 4) := mul_le_mul (by linarith) (by linarith) (by linarith) (by norm_num)
  have e2 : A ^ 2 = (A * i11 a * (A * i22 a) - (A * i12 a) ^ 2) * gdet a := by linear_combination (-A ^ 2) * id
  rw [e2]
  refine mul_le_mul_of_nonneg_right ?_ hg.le
  nlinarith [sq_nonneg (A * i12 a)]

/-- The area element depends on the germ of the chart only. -/
theorem gdet_germ {Y Z : ℝ × ℝ → ExteriorAmbient} {p : ℝ × ℝ} (h : Y =ᶠ[𝓝 p] Z) (w w' : Fin 6 → ℝ × ℝ → ℝ) : gdet (entries (jetOf Y) w p) = gdet (entries (jetOf Z) w' p) := by
  have e (k : Fin 3) (j : Fin 6) : jetOf Y k j p = jetOf Z k j p := by
    fin_cases j <;> simp [jetOf, h.eq_of_nhds, h.fderiv_eq, h.fderiv.fderiv_eq]
  simp only [gdet, dot, entries, Sum.elim_inl, e]

/-- **The limit at a point of the closure.** -/
theorem gdet_pos_of_comparison {D : Set (ℝ × ℝ)} (hD : IsOpen D) {q₀ : ℝ × ℝ} (cl : q₀ ∈ closure D) {𝒳 Y : ℝ × ℝ → ExteriorAmbient} (h𝒳 : ContDiffAt ℝ 3 𝒳 q₀) (e : ∀ q ∈ D, 𝒳 q = Y q) {w : Fin 6 → ℝ × ℝ → ℝ} {a : ℝ}
    (ha : 0 < a) (pos : ∀ q ∈ D, 0 < gdet (entries (jetOf Y) w q)) (w0 : ∀ q ∈ D, w 0 q ≠ 0)
    (h : ∀ m, ∀ q ∈ D, |catOperator q.1 (unitJet m) - (a * Real.cosh q.1) ^ 2 * conjJacobi (entries (jetOf Y) w q) (unitJet m)| ≤ 1 / 4) : 0 < gdet (entries (jetOf 𝒳) 0 q₀) := by
  have low (q) (hq : q ∈ D) : a ^ 4 / 2 ≤ gdet (entries (jetOf 𝒳) 0 q) := by
    rw [gdet_germ (Filter.eventuallyEq_of_mem (hD.mem_nhds hq) e) 0 w]
    have c1 := Real.one_le_cosh q.1
    have h1 : a ≤ a * Real.cosh q.1 := le_mul_of_one_le_right ha.le c1
    have h2 := cat_gdet_lower (a := entries (jetOf Y) w q) (w0 q hq) (pos q hq) (A := (a * Real.cosh q.1) ^ 2) fun m => h m q hq
    have h3 : a ^ 4 ≤ (a * Real.cosh q.1) ^ 4 := pow_le_pow_left₀ ha.le h1 4
    have h4 : ((a * Real.cosh q.1) ^ 2) ^ 2 = (a * Real.cosh q.1) ^ 4 := by ring
    linarith
  have : (𝓝[D] q₀).NeBot := mem_closure_iff_nhdsWithin_neBot.mp cl
  exact lt_of_lt_of_le (by positivity) (ge_of_tendsto ((gdet_continuousAt (h𝒳.of_le (by norm_num))).mono_left nhdsWithin_le_nhds) (eventually_nhdsWithin_of_forall low))

/-- The open neck, slightly longer than the actual one. -/
def openNeck (half : Bool) (S : ℝ) : Set (ℝ × ℝ) := {q | |q.1| < S + 1 / 8 ∧ (half = true → |q.2| < Real.pi / 2)}

theorem openNeck_eq (half : Bool) (S : ℝ) : openNeck half S = Ioo (-(S + 1 / 8)) (S + 1 / 8) ×ˢ (if half then Ioo (-(Real.pi / 2)) (Real.pi / 2) else univ) := by
  ext q; cases half <;> simp [openNeck, abs_lt]

theorem openNeck_open (half : Bool) (S : ℝ) : IsOpen (openNeck half S) := by
  rw [openNeck_eq]; cases half
  · exact isOpen_Ioo.prod isOpen_univ
  · exact isOpen_Ioo.prod isOpen_Ioo

theorem openNeck_convex (half : Bool) (S : ℝ) : Convex ℝ (openNeck half S) := by
  rw [openNeck_eq]; cases half
  · exact (convex_Ioo _ _).prod convex_univ
  · exact (convex_Ioo _ _).prod (convex_Ioo _ _)

theorem mem_closure_openNeck {half : Bool} {S : ℝ} (hS : 0 < S) {q : ℝ × ℝ} (h1 : |q.1| ≤ S) (h2 : half = true → |q.2| ≤ Real.pi / 2) : q ∈ closure (openNeck half S) := by
  rw [openNeck_eq, closure_prod_eq, closure_Ioo (by linarith)]
  have h := abs_le.mp h1
  refine ⟨⟨by linarith [h.1], by linarith [h.2]⟩, ?_⟩
  cases half
  · simp
  · have hπ := Real.pi_pos
    simp only [ite_true]
    rw [closure_Ioo (by linarith)]
    exact abs_le.mp (h2 rfl)

/-- **The placed charts of a neck are immersions up to the ends and the edges**: every function that is three times differentiable at a point `q₀` of the closed neck and agrees with the placed chart on the open neck near `q₀` is an
immersion at `q₀`, and its value is close to the centre of the bridge. -/
theorem neck_immersion {half : Bool} {χ ψ : ℝ → ℝ} {S a k b c α ρ C : ℝ} {B : ℝ × ℝ → ℝ} {I : ℝ → ℂ → ℝ} (h : NeckPieceComparison half χ ψ S a k b c α ρ C B I) (ha : 0 < a) (hS : 0 < S)
    (hcut : a * Real.cosh S = 5 / 2 * ρ) (small : 5 / 2 * |C| * ρ ≤ 1 / 4) {q₀ : ℝ × ℝ} (h1 : |q₀.1| ≤ S) (h2 : |q₀.2| ≤ 4) (h3 : half = true → |q₀.2| ≤ Real.pi / 2) {𝒳 : ℝ × ℝ → ExteriorAmbient}
    (h𝒳 : ContDiffAt ℝ 3 𝒳 q₀) (e : ∀ᶠ q in 𝓝[openNeck half S] q₀, 𝒳 q = neckPiece half χ ψ S a k b c B I q) :
    0 < gdet (entries (jetOf 𝒳) 0 q₀) ∧ ‖𝒳 q₀ - bridgeCentre half‖ ≤ 1 / 4 := by
  obtain ⟨V, hV, hq₀, hVe⟩ := mem_nhdsWithin.mp e
  obtain ⟨r, hr, hrV⟩ := Metric.isOpen_iff.mp hV q₀ hq₀
  let D := ball q₀ (min r 1) ∩ openNeck half S
  have oD : IsOpen D := isOpen_ball.inter (openNeck_open half S)
  have cc : a * Real.cosh q₀.1 ≤ 5 / 2 * ρ := by
    rw [← hcut]
    exact mul_le_mul_of_nonneg_left (Real.cosh_le_cosh.mpr (h1.trans (le_abs_self S))) ha.le
  have c0 : 0 < a * Real.cosh q₀.1 := mul_pos ha (Real.cosh_pos _)
  have cl : q₀ ∈ closure D := by
    refine mem_closure_iff_nhds.mpr fun t ht => ?_
    obtain ⟨x, hx1, hx2⟩ := mem_closure_iff_nhds.mp (mem_closure_openNeck hS h1 h3) (t ∩ ball q₀ (min r 1)) (inter_mem ht (ball_mem_nhds _ (lt_min hr one_pos)))
    exact ⟨x, hx1.1, hx1.2, hx2⟩
  -- a placement far from the origin
  let P : ExteriorAmbient := EuclideanSpace.single 0 (1 + ‖bridgeCentre half‖)
  have hP : 1 ≤ ‖P + LinearIsometryEquiv.refl ℝ ExteriorAmbient (bridgeCentre half)‖ := by
    have n : ‖P‖ = 1 + ‖bridgeCentre half‖ := by
      have := (Real.norm_of_nonneg (show 0 ≤ 1 + ‖bridgeCentre half‖ by positivity))
      simpa [P] using this
    have := norm_sub_le_norm_add P (LinearIsometryEquiv.refl ℝ ExteriorAmbient (bridgeCentre half))
    rw [LinearIsometryEquiv.norm_map] at this
    linarith
  have main (m : Fin 6) := h q₀ D h2 oD ((convex_ball _ _).inter (openNeck_convex half S)) (inter_subset_left.trans (ball_subset_ball (min_le_right _ _))) (by linarith) (fun q hq => hq.2) 1 (fun n _ => unitJet m n) zero_le_one
    (fun n => (HB.const (hd_nonneg α) (unitJet m n)).mono (hd_nonneg α) (unitJet_abs m n)) P (LinearIsometryEquiv.refl ℝ ExteriorAmbient) hP
  have eD (q) (hq : q ∈ D) : 𝒳 q = neckPiece half χ ψ S a k b c B I q := hVe ⟨hrV (ball_subset_ball (min_le_left _ _) hq.1), hq.2⟩
  have le : C * (a * Real.cosh q₀.1) ≤ 1 / 4 := by
    have : C * (a * Real.cosh q₀.1) ≤ |C| * (5 / 2 * ρ) := mul_le_mul (le_abs_self C) cc c0.le (abs_nonneg C)
    linarith
  constructor
  · refine gdet_pos_of_comparison oD cl h𝒳 eD ha (main 0).2.2.1 (fun q _ => ?_) fun m q hq => ((main m).2.2.2.1.bound q hq).trans (by linarith)
    exact (articleAuxiliaryRadialOmegaProfile_pos _).ne'
  · have : (𝓝[D] q₀).NeBot := mem_closure_iff_nhdsWithin_neBot.mp cl
    have t : Tendsto (fun q => ‖𝒳 q - bridgeCentre half‖) (𝓝[D] q₀) (𝓝 ‖𝒳 q₀ - bridgeCentre half‖) := (h𝒳.continuousAt.sub continuousAt_const).norm.mono_left nhdsWithin_le_nhds
    refine le_of_tendsto t (eventually_nhdsWithin_of_forall fun q hq => ?_)
    have := (main 0).2.2.2.2.2 q hq
    rw [eD q hq]
    exact this.trans le

/-- The same for full necks at the angles `|φ| ≤ 6`. -/
theorem neck_immersion_full {χ ψ : ℝ → ℝ} {S a k b c α ρ C : ℝ} {B : ℝ × ℝ → ℝ} {I : ℝ → ℂ → ℝ} (h : NeckPieceComparison false χ ψ S a k b c α ρ C B I) (ha : 0 < a) (hS : 0 < S)
    (hcut : a * Real.cosh S = 5 / 2 * ρ) (small : 5 / 2 * |C| * ρ ≤ 1 / 4) {q₀ : ℝ × ℝ} (h1 : |q₀.1| ≤ S) (h2 : |q₀.2| ≤ 6) {𝒳 : ℝ × ℝ → ExteriorAmbient}
    (h𝒳 : ContDiffAt ℝ 3 𝒳 q₀) (e : ∀ᶠ q in 𝓝 q₀, 𝒳 q = neckPiece false χ ψ S a k b c B I q) :
    0 < gdet (entries (jetOf 𝒳) 0 q₀) ∧ ‖𝒳 q₀ - bridgeCentre false‖ ≤ 1 / 4 := by
  -- a shift by a period
  have shift (t : ℝ) (ht : ∀ x : ℝ × ℝ, neckPiece false χ ψ S a k b c B I (x + (0, t)) = neckPiece false χ ψ S a k b c B I x) (h3 : |q₀.2 - t| ≤ 4) :
      0 < gdet (entries (jetOf 𝒳) 0 q₀) ∧ ‖𝒳 q₀ - bridgeCentre false‖ ≤ 1 / 4 := by
    let σ : ℝ × ℝ → ℝ × ℝ := fun q => q + (0, t)
    have cσ : ContDiff ℝ 3 σ := contDiff_id.add contDiff_const
    have σ0 : σ (q₀ - (0, t)) = q₀ := sub_add_cancel _ _
    have c3 : ContDiffAt ℝ 3 (fun q => 𝒳 (σ q)) (q₀ - (0, t)) := ContDiffAt.comp (q₀ - (0, t)) (g := 𝒳) (by rw [σ0]; exact h𝒳) cσ.contDiffAt
    have ev : ∀ᶠ q in 𝓝 (q₀ - (0, t)), 𝒳 (σ q) = neckPiece false χ ψ S a k b c B I q := by
      have t1 : Tendsto σ (𝓝 (q₀ - (0, t))) (𝓝 q₀) := by
        have := cσ.continuous.continuousAt (x := q₀ - (0, t)); rwa [ContinuousAt, σ0] at this
      filter_upwards [t1.eventually e] with q hq
      rw [hq]; exact ht q
    obtain ⟨m1, m2⟩ := neck_immersion h ha hS hcut small (q₀ := q₀ - (0, t)) (by simpa using h1) (by simpa using h3) (by simp) c3 (ev.filter_mono nhdsWithin_le_nhds)
    have g := gdet_comp (Y := 𝒳) (ψ := σ) 0 0 (v := q₀ - (0, t)) (by rw [σ0]; exact h𝒳.differentiableAt (by norm_num)) (cσ.differentiable (by norm_num) _)
    rw [g, σ0] at m1
    beta_reduce at m2
    rw [σ0] at m2
    exact ⟨pos_of_mul_pos_right m1 (sq_nonneg _), m2⟩
  have per := neckPiece_periodic χ ψ S a k b c B I
  have h6 := abs_le.mp h2
  have p1 := Real.pi_gt_three
  have p2 := Real.pi_lt_d2
  rcases le_or_gt |q₀.2| 4 with h4 | h4
  · exact shift 0 (fun x => congrArg _ (by rw [show ((0 : ℝ), (0 : ℝ)) = 0 from rfl, add_zero])) (by simpa using h4)
  rcases lt_abs.mp h4 with h5 | h5
  · exact shift (2 * Real.pi) per (abs_le.mpr ⟨by linarith, by linarith⟩)
  · refine shift (-(2 * Real.pi)) (fun x => ?_) (abs_le.mpr ⟨by linarith, by linarith⟩)
    rw [← per (x + (0, -(2 * Real.pi)))]
    congr 1
    ext <;> simp


end Steklov.Realization.Analytic
