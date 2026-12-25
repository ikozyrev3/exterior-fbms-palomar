module

public import SteklovLean.Realization.Nonlinear.CurvatureReading

@[expose] public section

/-! **The initial error on a neck.** `chart_source_bounds`: a bound of `Ω R² H` in the scaled norm of the surface gives a bound of `chartCurvature` of the zero height in the chart of a neck, if the scale of the chart and the scale `R` of the surface are comparable
and their ratio is Lipschitz. `half_neck_initial`: the resulting source on a half neck. -/
noncomputable section
open scoped NNReal ContDiff Topology
open Set Filter Metric Function
namespace Steklov.Realization.Nonlinear
open Analytic Holder Neck Analytic.Jets
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.FreeBoundary SteklovLean.Realization.Finite.InitialError SteklovLean.Realization.Finite.AnnulusGraph
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option autoImplicit false
local instance localInstance_1de70bbd_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
local notation "Pl" => ℝ × ℝ
local notation "Phase" => ExteriorAmbient × ExteriorAmbient
local notation "Ω" => articleSectionTwoAuxiliaryAmbientOmega
local notation "W" => articleAuxiliaryRadialOmegaAmbient
local notation "⟪" x ", " y "⟫" => inner ℝ x y

/-- What is used of a chart `X` on an open convex set `D`: it is an immersion into the surface `M`, and `r x` bounds its derivative on patches of size `κ₁`. -/
structure SurfacePiece (M : Set ExteriorAmbient) (X : Pl → ExteriorAmbient) (D : Set Pl) (r : Pl → ℝ) (L κ₁ : ℝ) : Prop where
  isOpen : IsOpen D
  convex : Convex ℝ D
  smooth : ∀ x ∈ D, ContDiffAt ℝ 2 X x
  inj : ∀ x ∈ D, Injective (fderiv ℝ X x)
  mem : ∀ x ∈ D, X x ∈ M
  pos : ∀ x ∈ D, 0 < r x
  upper : ∀ x ∈ D, ∀ y ∈ D, dist x y ≤ κ₁ → ∀ v, ‖fderiv ℝ X y v‖ ≤ L * r x * ‖v‖

theorem SurfacePiece.lipschitz {M : Set ExteriorAmbient} {X : Pl → ExteriorAmbient} {D : Set Pl} {r : Pl → ℝ} {L κ₁ : ℝ} (h : SurfacePiece M X D r L κ₁) (hL : 0 ≤ L) {x y : Pl} (hx : x ∈ D) (hy : y ∈ D) (d : dist x y ≤ κ₁) : ‖X x - X y‖ ≤ L * r x * dist x y := by
  have cv : Convex ℝ (D ∩ closedBall x κ₁) := h.convex.inter (convex_closedBall _ _)
  have k0 : 0 ≤ κ₁ := dist_nonneg.trans d
  have r0 := (h.pos x hx).le
  have := cv.norm_image_sub_le_of_norm_hasFDerivWithin_le (f := X) (f' := fun z => fderiv ℝ X z) (C := L * r x) (fun z hz => ((h.smooth z hz.1).differentiableAt (by norm_num)).hasFDerivAt.hasFDerivWithinAt)
    (fun z hz => ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => h.upper x hx z hz.1 (by rw [dist_comm]; exact hz.2) v) (x := y) (y := x) ⟨hy, by rw [mem_closedBall, dist_comm]; exact d⟩ ⟨hx, mem_closedBall_self k0⟩
  simpa only [← dist_eq_norm] using this

/-- **The sign between the normal of a chart and the normal of the surface is constant** on a convex set. -/
theorem SurfacePiece.sign {M : Set ExteriorAmbient} {X : Pl → ExteriorAmbient} {D : Set Pl} {r : Pl → ℝ} {L κ₁ : ℝ} (h : SurfacePiece M X D r L κ₁) {ν : ExteriorAmbient → ExteriorAmbient} (hν : unitNormalOn M ν)
    (one : ∀ x ∈ D, |⟪chartNormal X x, ν (X x)⟫| = 1) : ∃ σ : ℝ, |σ| = 1 ∧ ∀ x ∈ D, ⟪chartNormal X x, ν (X x)⟫ = σ := by
  rcases D.eq_empty_or_nonempty with rfl | ⟨x₀, h₀⟩
  · exact ⟨1, abs_one, fun x hx => hx.elim⟩
  refine ⟨⟪chartNormal X x₀, ν (X x₀)⟫, one x₀ h₀, fun x hx => ?_⟩
  have c1 : ContinuousOn (fun x => chartNormal X x) D := fun x hx =>
    ((unitCross_continuousAt (h.inj x hx)).comp (((h.smooth x hx).fderiv_right (m := 1) (by norm_num)).continuousAt)).continuousWithinAt
  have c2 : ContinuousOn (fun x => ν (X x)) D := hν.1.comp (fun x hx => (h.smooth x hx).continuousAt.continuousWithinAt) h.mem
  have c := ContinuousOn.inner (𝕜 := ℝ) c1 c2
  have ab (x) (hx : x ∈ D) : ⟪chartNormal X x, ν (X x)⟫ = 1 ∨ ⟪chartNormal X x, ν (X x)⟫ = -1 := eq_or_eq_neg_of_abs_eq (one x hx)
  have iv {u v : Pl} (hu : u ∈ D) (hv : v ∈ D) (e1 : ⟪chartNormal X u, ν (X u)⟫ = 1) (e2 : ⟪chartNormal X v, ν (X v)⟫ = -1) : False := by
    obtain ⟨z, hz, e⟩ := h.convex.isPreconnected.intermediate_value hv hu c (show (0 : ℝ) ∈ Icc _ _ by simp only [e1, e2]; constructor <;> norm_num)
    have := one z hz
    simp only at e
    rw [e, abs_zero] at this
    exact zero_ne_one this
  rcases ab x hx with e1 | e1 <;> rcases ab x₀ h₀ with e2 | e2
  · rw [e1, e2]
  · exact (iv hx h₀ e1 e2).elim
  · exact (iv h₀ hx e2 e1).elim
  · rw [e1, e2]

/-- **The bounds of the initial error in a chart.** `R` is the scale of the surface, `r` the scale of the chart, `r/R ≤ K` with Lipschitz constant `Λ` on patches of size `κ₁`. -/
theorem chart_source_bounds {η : ℝ} {V : Set Phase} {β : Phase × ℝ → Phase} (fl : auxiliaryFlow η V β) (hV : ∀ x n : ExteriorAmbient, 1 ≤ ‖x‖ → ‖n‖ = 1 → (x, (Ω x)⁻¹ • n) ∈ V) {M : Set ExteriorAmbient} {ν : ExteriorAmbient → ExteriorAmbient}
    {H R : ExteriorAmbient → ℝ} (hν : unitNormalOn M ν) (hH : ∀ Y ∈ M, curvatureAt M (ν Y) Y (H Y)) (ext : ∀ Y ∈ M, 1 ≤ ‖Y‖) (hR : ∀ Y ∈ M, 0 < R Y) {X : Pl → ExteriorAmbient} {D : Set Pl} {r : Pl → ℝ} {L κ₁ : ℝ} (h : SurfacePiece M X D r L κ₁)
    (hL : 0 ≤ L) {K Λ α κ B : ℝ} (hK : 0 ≤ K) (hΛ : 0 ≤ Λ) (hα : 0 ≤ α) (hB : 0 ≤ B) (ratio : ∀ x ∈ D, r x ≤ K * R (X x) ∧ R (X x) ≤ K * r x) (lip : ∀ x ∈ D, ∀ y ∈ D, dist x y ≤ κ₁ → |r x / R (X x) - r y / R (X y)| ≤ Λ * dist x y)
    (hq : ∀ x ∈ D, sourceBoundAt M (R (X x)) α κ B (fun Y => W Y * R Y ^ 2 * H Y) (X x)) :
    ∃ σ : ℝ, |σ| = 1 ∧ (∀ x ∈ D, chartCurvature β X (r x) (fun _ => 0) x = σ * ((r x / R (X x)) ^ 2 * (W (X x) * R (X x) ^ 2 * H (X x)))) ∧ (∀ x ∈ D, |chartCurvature β X (r x) (fun _ => 0) x| ≤ K ^ 2 * B) ∧
      ∀ x ∈ D, ∀ y ∈ D, dist x y ≤ κ₁ → L * K * dist x y ≤ κ →
        |chartCurvature β X (r x) (fun _ => 0) x - chartCurvature β X (r y) (fun _ => 0) y| ≤ B * (K ^ 2 * (L * K * dist x y) ^ α + 2 * K * (Λ * dist x y)) := by
  have into (x) (hx : x ∈ D) : ∀ᶠ q in 𝓝 x, X q ∈ M := by filter_upwards [h.isOpen.mem_nhds hx] with q hq using h.mem q hq
  have rd (x) (hx : x ∈ D) := chartCurvature_surface fl hV hν hH (r x) (h.smooth x hx) (h.inj x hx) (into x hx) ((into x hx).mono fun q hq => ext _ hq)
  obtain ⟨σ, s1, s2⟩ := h.sign hν fun x hx => (rd x hx).1
  have eq (x) (hx : x ∈ D) : chartCurvature β X (r x) (fun _ => 0) x = σ * ((r x / R (X x)) ^ 2 * (W (X x) * R (X x) ^ 2 * H (X x))) := by
    have R0 := (hR _ (h.mem x hx)).ne'
    rw [(rd x hx).2, s2 x hx]
    field_simp
  have m0 (x) (hx : x ∈ D) : |r x / R (X x)| ≤ K := by
    have R0 := hR _ (h.mem x hx)
    rw [abs_of_pos (div_pos (h.pos x hx) R0), div_le_iff₀ R0]
    exact (ratio x hx).1
  refine ⟨σ, s1, eq, fun x hx => ?_, fun x hx y hy d1 d2 => ?_⟩
  · rw [eq x hx, abs_mul, s1, one_mul, abs_mul, abs_pow]
    exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (m0 x hx) 2) (hq x hx).1 (abs_nonneg _) (by positivity)
  · rw [eq x hx, eq y hy]
    have sg : segment ℝ x y ⊆ D := h.convex.segment_subset hx hy
    have sd (z) (hz : z ∈ segment ℝ x y) : dist x z ≤ dist x y := by
      have := (convex_closedBall x (dist x y)).segment_subset (mem_closedBall_self dist_nonneg) (by rw [mem_closedBall, dist_comm]) hz
      rwa [mem_closedBall, dist_comm] at this
    have k := surface_holder_chart (L := L * K) (hR _ (h.mem x hx)) hα hB (by positivity) (hq x hx) (fun z hz => h.mem z (sg hz)) (fun z hz => (h.smooth z (sg hz)).continuousAt.continuousWithinAt)
      (fun z hz => (h.lipschitz hL hx (sg hz) ((sd z hz).trans d1)).trans (by
        have := mul_le_mul_of_nonneg_left (ratio x hx).1 hL
        refine mul_le_mul_of_nonneg_right (this.trans_eq (by ring)) dist_nonneg)) d2
    exact ratio_holder hK s1 (m0 x hx) (m0 y hy) (hq y hy).1 (lip x hx y hy d1) k hΛ dist_nonneg

/-- The same with one constant for all points at distance at most `κ₁ ≤ 1`: beyond the size `κ` of the patches the bound of the values is used. -/
theorem chart_source_holder {L K Λ α κ κ₁ : ℝ} (hL : 0 ≤ L) (hK : 0 ≤ K) (hΛ : 0 ≤ Λ) (hα : 0 < α) (hα1 : α ≤ 1) (hκ : 0 < κ) (hκ₁ : κ₁ ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {η : ℝ} {V : Set Phase} {β : Phase × ℝ → Phase}, auxiliaryFlow η V β → (∀ x n : ExteriorAmbient, 1 ≤ ‖x‖ → ‖n‖ = 1 → (x, (Ω x)⁻¹ • n) ∈ V) → ∀ {M : Set ExteriorAmbient} {ν : ExteriorAmbient → ExteriorAmbient}
      {H R : ExteriorAmbient → ℝ}, unitNormalOn M ν → (∀ Y ∈ M, curvatureAt M (ν Y) Y (H Y)) → (∀ Y ∈ M, 1 ≤ ‖Y‖) → (∀ Y ∈ M, 0 < R Y) → ∀ {X : Pl → ExteriorAmbient} {D : Set Pl} {r : Pl → ℝ}, SurfacePiece M X D r L κ₁ → ∀ {B : ℝ}, 0 ≤ B →
      (∀ x ∈ D, r x ≤ K * R (X x) ∧ R (X x) ≤ K * r x) → (∀ x ∈ D, ∀ y ∈ D, dist x y ≤ κ₁ → |r x / R (X x) - r y / R (X y)| ≤ Λ * dist x y) →
      (∀ x ∈ D, sourceBoundAt M (R (X x)) α κ B (fun Y => W Y * R Y ^ 2 * H Y) (X x)) →
      ∀ x ∈ D, |chartCurvature β X (r x) (fun _ => 0) x| ≤ C * B ∧ ∀ y ∈ D, dist x y ≤ κ₁ → |chartCurvature β X (r x) (fun _ => 0) x - chartCurvature β X (r y) (fun _ => 0) y| ≤ C * B * dist x y ^ α := by
  let T := K ^ 2 * (L * K) ^ α + 2 * K * Λ + 2 * K ^ 2 * (L * K / κ) ^ α
  have T0 : 0 ≤ T := by positivity
  refine ⟨K ^ 2 + T, by positivity, ?_⟩
  intro η V β fl hV M ν H R hν hH ext hR X D r h B hB ratio lip hq x hx
  obtain ⟨σ, -, -, b1, b2⟩ := chart_source_bounds fl hV hν hH ext hR h hL hK hΛ hα.le hB ratio lip hq
  have TB : 0 ≤ T * B := by positivity
  have KB : 0 ≤ K ^ 2 * B := by positivity
  refine ⟨(b1 x hx).trans (by linarith), fun y hy d => ?_⟩
  have d0 : 0 ≤ dist x y := dist_nonneg
  have da : 0 ≤ dist x y ^ α := by positivity
  suffices |chartCurvature β X (r x) (fun _ => 0) x - chartCurvature β X (r y) (fun _ => 0) y| ≤ T * B * dist x y ^ α from this.trans (mul_le_mul_of_nonneg_right (by linarith) da)
  have LK : 0 ≤ L * K := by positivity
  have p1 : 0 ≤ K ^ 2 * (L * K) ^ α := by positivity
  have p2 : 0 ≤ 2 * K * Λ := by positivity
  have p3 : 0 ≤ 2 * K ^ 2 * (L * K / κ) ^ α := by positivity
  rcases le_or_gt (L * K * dist x y) κ with q | q
  · refine (b2 x hx y hy d q).trans ?_
    have dl : dist x y ≤ dist x y ^ α := by
      calc dist x y = dist x y ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ dist x y ^ α := Real.rpow_le_rpow_of_exponent_ge' d0 (d.trans hκ₁) hα.le hα1
    rw [Real.mul_rpow LK d0]
    have := mul_le_mul_of_nonneg_left dl p2
    calc B * (K ^ 2 * ((L * K) ^ α * dist x y ^ α) + 2 * K * (Λ * dist x y)) ≤ B * ((K ^ 2 * (L * K) ^ α + 2 * K * Λ) * dist x y ^ α) := mul_le_mul_of_nonneg_left (by linarith) hB
      _ ≤ B * (T * dist x y ^ α) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by simp only [T]; linarith) da) hB
      _ = _ := by ring
  · have one : 1 ≤ (L * K / κ) ^ α * dist x y ^ α := by
      rw [← Real.mul_rpow (by positivity) d0]
      refine Real.one_le_rpow ?_ hα.le
      rw [div_mul_eq_mul_div, le_div_iff₀ hκ, one_mul]
      exact q.le
    have k := (abs_sub _ _).trans (add_le_add (b1 x hx) (b1 y hy))
    have := mul_le_mul_of_nonneg_left one (show 0 ≤ 2 * (K ^ 2 * B) by positivity)
    calc _ ≤ 2 * (K ^ 2 * B) * ((L * K / κ) ^ α * dist x y ^ α) := by linarith
      _ = 2 * K ^ 2 * (L * K / κ) ^ α * B * dist x y ^ α := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by simp only [T]; linarith) hB) da


end Steklov.Realization.Nonlinear
