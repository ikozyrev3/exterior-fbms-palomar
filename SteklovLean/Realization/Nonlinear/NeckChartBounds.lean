module

public import SteklovLean.Realization.Analytic.ForcedNeck
public import SteklovLean.Realization.Analytic.NeckConormal
public import SteklovLean.Realization.Nonlinear.ChartEstimate

@[expose] public section

/-! **The chart bounds of the middle part of a neck**, for lem:nonlinear. Bounded derivatives to order four give `ChartBounds` (`chartBounds_of_jets`). The forced bridge, divided by the scale
`r = a cosh σ₀`, is close to the catenoid in `C^{4,α}` of a unit patch, so its bounds do not depend on the patch, on the neck and on its placement in space (`forced_neck_chartBounds`). -/
noncomputable section
namespace Steklov.Realization.Nonlinear
open Analytic Analytic.Jets SteklovLean.Realization.Finite SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.FreeBoundary Filter Set Metric
open SteklovLean.Realization.Finite.ScaledHolder SteklovLean.Realization.Finite.BridgeCurvature SteklovLean.Realization.Finite.BridgeTail SteklovLean.Realization.Finite.InitialError
open scoped Topology ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxSynthPendingDepth 4
local notation "Phase'" => ExteriorAmbient × ExteriorAmbient

theorem VB.subset {X V : Type*} [NormedAddCommGroup V] {D E : Set X} {h : X → X → ℝ} {B : ℝ} {f : X → V} (v : VB D h B f) (hE : E ⊆ D) : VB E h B f :=
  ⟨fun p hp => v.bound p (hE hp), fun p hp q hq => v.incr p (hE hp) q (hE hq)⟩

section Jets
variable {C : Type} [NormedAddCommGroup C] [NormedSpace ℝ C]

theorem norm_vjet_le {f : ℝ × ℝ → C} {p : ℝ × ℝ} {e : ℝ} (h0 : ‖f p‖ ≤ e) (h1 : ‖fderiv ℝ f p‖ ≤ e) (h2 : ‖fderiv ℝ (fderiv ℝ f) p‖ ≤ e) : ‖vjet f p‖ ≤ e := by
  have e0 : 0 ≤ e := (norm_nonneg _).trans h0
  have a : ‖((1 : ℝ), (0 : ℝ))‖ ≤ 1 := by simp [Prod.norm_def]
  have b : ‖((0 : ℝ), (1 : ℝ))‖ ≤ 1 := by simp [Prod.norm_def]
  have k1 {w : ℝ × ℝ} (hw : ‖w‖ ≤ 1) : ‖fderiv ℝ f p w‖ ≤ e := ((fderiv ℝ f p).le_opNorm w).trans ((mul_le_of_le_one_right (norm_nonneg _) hw).trans h1)
  have k2 {v w : ℝ × ℝ} (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1) : ‖fderiv ℝ (fderiv ℝ f) p v w‖ ≤ e :=
    ((fderiv ℝ (fderiv ℝ f) p v).le_opNorm w).trans ((mul_le_of_le_one_right (norm_nonneg _) hw).trans (((fderiv ℝ (fderiv ℝ f) p).le_opNorm v).trans ((mul_le_of_le_one_right (norm_nonneg _) hv).trans h2)))
  refine (pi_norm_le_iff_of_nonneg e0).mpr fun m => ?_
  fin_cases m
  exacts [h0, k1 a, k1 b, k2 a a, k2 b a, k2 b b]

theorem vjet_sub_le {f : ℝ × ℝ → C} {p q : ℝ × ℝ} {e : ℝ} (h0 : ‖f p - f q‖ ≤ e) (h1 : ‖fderiv ℝ f p - fderiv ℝ f q‖ ≤ e) (h2 : ‖fderiv ℝ (fderiv ℝ f) p - fderiv ℝ (fderiv ℝ f) q‖ ≤ e) :
    ‖vjet f p - vjet f q‖ ≤ e := by
  have e0 : 0 ≤ e := (norm_nonneg _).trans h0
  have a : ‖((1 : ℝ), (0 : ℝ))‖ ≤ 1 := by simp [Prod.norm_def]
  have b : ‖((0 : ℝ), (1 : ℝ))‖ ≤ 1 := by simp [Prod.norm_def]
  have k1 {w : ℝ × ℝ} (hw : ‖w‖ ≤ 1) : ‖fderiv ℝ f p w - fderiv ℝ f q w‖ ≤ e :=
    ((fderiv ℝ f p - fderiv ℝ f q).le_opNorm w).trans ((mul_le_of_le_one_right (norm_nonneg _) hw).trans h1)
  have k2 {v w : ℝ × ℝ} (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1) : ‖fderiv ℝ (fderiv ℝ f) p v w - fderiv ℝ (fderiv ℝ f) q v w‖ ≤ e :=
    (((fderiv ℝ (fderiv ℝ f) p - fderiv ℝ (fderiv ℝ f) q) v).le_opNorm w).trans ((mul_le_of_le_one_right (norm_nonneg _) hw).trans
      (((fderiv ℝ (fderiv ℝ f) p - fderiv ℝ (fderiv ℝ f) q).le_opNorm v).trans ((mul_le_of_le_one_right (norm_nonneg _) hv).trans h2)))
  refine (pi_norm_le_iff_of_nonneg e0).mpr fun m => ?_
  fin_cases m
  exacts [h0, k1 a, k1 b, k2 a a, k2 b a, k2 b b]

/-- Derivatives to order three bounded by `e` bound the jet with its increments by `2 e`. -/
theorem VB_vjet {D : Set (ℝ × ℝ)} (hD : IsOpen D) (hDc : Convex ℝ D) {f : ℝ × ℝ → C} {e α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) (he : 0 ≤ e) (hf : ContDiffOn ℝ 3 f D)
    (h : ∀ j ≤ 3, ∀ p ∈ D, ‖iteratedFDeriv ℝ j f p‖ ≤ e) : VB D (hd α) (2 * e) (vjet f) := by
  have c0 (p) (hp : p ∈ D) : ContDiffAt ℝ 3 f p := hf.contDiffAt (hD.mem_nhds hp)
  have c1 (p) (hp : p ∈ D) : ContDiffAt ℝ 2 (fderiv ℝ f) p := (c0 p hp).fderiv_right (by norm_num)
  have c2 (p) (hp : p ∈ D) : ContDiffAt ℝ 1 (fderiv ℝ (fderiv ℝ f)) p := (c1 p hp).fderiv_right (by norm_num)
  have b0 (p) (hp : p ∈ D) : ‖f p‖ ≤ e := by simpa using h 0 (by norm_num) p hp
  have b1 (p) (hp : p ∈ D) : ‖fderiv ℝ f p‖ ≤ e := by rw [← norm_iteratedFDeriv_one]; exact h 1 (by norm_num) p hp
  have b2 (p) (hp : p ∈ D) : ‖fderiv ℝ (fderiv ℝ f) p‖ ≤ e := by rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]; exact h 2 (by norm_num) p hp
  have b3 (p) (hp : p ∈ D) : ‖fderiv ℝ (fderiv ℝ (fderiv ℝ f)) p‖ ≤ e := by
    rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_fderiv]; exact h 3 (by norm_num) p hp
  have two : e ≤ 2 * e := by linarith
  refine ⟨fun p hp => (norm_vjet_le (b0 p hp) (b1 p hp) (b2 p hp)).trans two, fun p hp q hq => ?_⟩
  have lip : ‖vjet f p - vjet f q‖ ≤ e * ‖p - q‖ := vjet_sub_le
    (hDc.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (fun x hx => (c0 x hx).differentiableAt (by norm_num)) b1 hq hp)
    (hDc.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (fun x hx => (c1 x hx).differentiableAt (by norm_num)) b2 hq hp)
    (hDc.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (fun x hx => (c2 x hx).differentiableAt (by norm_num)) b3 hq hp)
  have sup : ‖vjet f p - vjet f q‖ ≤ 2 * e :=
    (norm_sub_le _ _).trans (by linarith [norm_vjet_le (b0 p hp) (b1 p hp) (b2 p hp), norm_vjet_le (b0 q hq) (b1 q hq) (b2 q hq)])
  rw [← dist_eq_norm p q] at lip
  unfold hd
  rcases le_total (dist p q) 1 with k | k
  · rcases (dist_nonneg (x := p) (y := q)).eq_or_lt with k2 | k2
    · rw [← k2, mul_zero] at lip
      exact lip.trans (mul_nonneg (by linarith) (Real.rpow_nonneg dist_nonneg _))
    · have := Real.rpow_le_rpow_of_exponent_ge k2 k hα1
      rw [Real.rpow_one] at this
      exact lip.trans ((mul_le_mul_of_nonneg_left this he).trans (mul_le_mul_of_nonneg_right two (Real.rpow_nonneg k2.le _)))
  · exact sup.trans (le_mul_of_one_le_right (by linarith) (Real.one_le_rpow k hα))
end Jets

/-- **Bounded derivatives to order four give the bounds of a chart**, on every part `E` of the convex patch `D`. -/
theorem chartBounds_of_jets {D E : Set (ℝ × ℝ)} (hD : IsOpen D) (hDc : Convex ℝ D) {Y : ℝ × ℝ → ExteriorAmbient} {e α c r : ℝ} {P : ExteriorAmbient} (hα : 0 ≤ α) (hα1 : α ≤ 1) (he : 0 ≤ e)
    (hP : ‖P‖ ≤ 2 * e) (hY : ContDiffOn ℝ 4 Y D) (h : ∀ j ≤ 4, ∀ p ∈ D, ‖iteratedFDeriv ℝ j Y p‖ ≤ e) (area : ∀ p ∈ D, c ≤ ‖crossOf (fderiv ℝ Y p)‖ ^ 2) (hE : E ⊆ D)
    (ext : ∀ p ∈ E, 1 ≤ ‖P + r • Y p‖) : ChartBounds (2 * e) c (2 * e) E (hd α) r P Y := by
  have h3 : ContDiffOn ℝ 3 Y D := hY.of_le (by norm_num)
  have v0 := (VB_vjet hD hDc hα hα1 he h3 fun j hj => h j (by omega)).subset hE
  have v1 := (VB_vjet hD hDc hα hα1 he (hY.fderiv_of_isOpen hD (by norm_num)) fun j hj p hp => by rw [norm_iteratedFDeriv_fderiv]; exact h (j + 1) (by omega) p hp).subset hE
  exact ⟨hP, fun p hp => h3.contDiffAt (hD.mem_nhds (hE hp)), fun p hp => area p (hE hp), ext, v0, v0.incr, v1, v1.incr⟩

/-- The area element is preserved by an isometry. -/
theorem cross_isometry (Q : ExteriorAmbient ≃ₗᵢ[ℝ] ExteriorAmbient) (D : ℝ × ℝ →L[ℝ] ExteriorAmbient) :
    ‖crossOf ((Q.toContinuousLinearEquiv : ExteriorAmbient →L[ℝ] ExteriorAmbient).comp D)‖ ^ 2 = ‖crossOf D‖ ^ 2 := by
  have k (D : ℝ × ℝ →L[ℝ] ExteriorAmbient) : ‖crossOf D‖ ^ 2 = ⟪D (1, 0), D (1, 0)⟫ * ⟪D (0, 1), D (0, 1)⟫ - ⟪D (1, 0), D (0, 1)⟫ * ⟪D (1, 0), D (0, 1)⟫ := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [inner_eq_sp, sp, crossOf, articleAmbientCross]
    simp [cross_apply]
    ring
  rw [k, k]
  have q (x y : ExteriorAmbient) : ⟪(Q.toContinuousLinearEquiv : ExteriorAmbient →L[ℝ] ExteriorAmbient) x, (Q.toContinuousLinearEquiv : ExteriorAmbient →L[ℝ] ExteriorAmbient) y⟫ = ⟪x, y⟫ := Q.inner_map_map x y
  simp only [ContinuousLinearMap.comp_apply, q]

/-- **Charts near the catenoid.** If `Y`, divided by `r = a cosh σ₀`, is `C r`-close to the catenoid `b₀ + Cat_a` with four derivatives on a convex patch `D`, then the surface `P + Q Y` has the chart `P' + r Z`,
`P' = P + Q b₀`, and `Z` satisfies `ChartBounds` on every part `E` of `D` where the surface is in the exterior. The constants depend only on `C` and on the bound `R₀` of `P'`. -/
theorem near_cat_chartBounds {α C R₀ : ℝ} (ha : 0 ≤ α) (ha1 : α ≤ 1) (hC : 0 ≤ C) (hR : 0 ≤ R₀) :
    ∃ ε M c : ℝ, 0 < ε ∧ 0 ≤ M ∧ 0 < c ∧ ∀ (a : ℝ) (x₀ : ℝ × ℝ) (Y : ℝ × ℝ → ExteriorAmbient) (b₀ : ExteriorAmbient) (D E : Set (ℝ × ℝ)), 0 < a → |x₀.2| ≤ 4 → let r := a * Real.cosh x₀.1
        r ≤ ε → IsOpen D → Convex ℝ D → D ⊆ ball x₀ 1 → E ⊆ D → ContDiffOn ℝ 4 (fun x => r⁻¹ • (Y x - (b₀ + a • cat x.1 x.2))) D →
        (∀ j ≤ 4, ∀ x ∈ D, ‖iteratedFDeriv ℝ j (fun x => r⁻¹ • (Y x - (b₀ + a • cat x.1 x.2))) x‖ ≤ C * r) →
        ∀ (P : ExteriorAmbient) (Q : ExteriorAmbient ≃ₗᵢ[ℝ] ExteriorAmbient), ‖P + Q b₀‖ ≤ R₀ → (∀ x ∈ E, 1 ≤ ‖P + Q (Y x)‖) → let Z := fun x => Q (r⁻¹ • (Y x - b₀))
          ChartBounds M c M E (hd α) r (P + Q b₀) Z ∧ ∀ x, P + Q (Y x) = P + Q b₀ + r • Z x := by
  obtain ⟨M₀, hM₀, pieces⟩ := piece_jets
  let e := M₀ + C * 1 + R₀
  have he0 : 0 ≤ e := by simp only [e]; linarith
  obtain ⟨L, hL, -, lip⟩ := exists_bound_lipschitz isOpen_univ (crossOf_contDiff.of_le (by simp)).contDiffOn (isCompact_closedBall (0 : ℝ × ℝ →L[ℝ] ExteriorAmbient) e) (subset_univ _)
  refine ⟨min 1 (1 / (18 * (L * C + 1))), 2 * e, (1 / 18) ^ 2, by positivity, by positivity, by positivity, ?_⟩
  intro a x₀ Y b₀ D E apos hx₀ r small hD hDc hDb hE sH nH P Q hP ext Z
  have r0 : 0 < r := mul_pos apos (Real.cosh_pos _)
  have rε : r ≤ 1 := small.trans (min_le_left _ _)
  have cat0 := (pieces x₀ hx₀).1
  let q := (Real.cosh x₀.1)⁻¹
  let G : ℝ × ℝ → ExteriorAmbient := fun x => q • cat x.1 x.2
  let H : ℝ × ℝ → ExteriorAmbient := fun x => r⁻¹ • (Y x - (b₀ + a • cat x.1 x.2))
  have qe : r⁻¹ * a = q := by simp only [r, q]; field_simp
  have dec (x : ℝ × ℝ) : r⁻¹ • (Y x - b₀) = G x + H x := by
    simp only [G, H, ← qe]
    module
  have cH : ContDiffOn ℝ 4 H D := sH
  have cG (x) (hx : x ∈ D) : ContDiffAt ℝ 4 G x := (cat0 x (hDb hx)).1.of_le (by simp)
  have cH' (x) (hx : x ∈ D) : ContDiffAt ℝ 4 H x := cH.contDiffAt (hD.mem_nhds hx)
  have bH (j : ℕ) (hj : j ≤ 4) (x) (hx : x ∈ D) : ‖iteratedFDeriv ℝ j H x‖ ≤ C * r := nH j hj x hx
  have Cr : C * r ≤ C * 1 := mul_le_mul_of_nonneg_left rε hC
  have cS (x) (hx : x ∈ D) : ContDiffAt ℝ 4 (fun x => G x + H x) x := (cG x hx).add (cH' x hx)
  have Ze : Z = fun x => Q (G x + H x) := funext fun x => congrArg Q (dec x)
  have jZ (j : ℕ) (hj : j ≤ 4) (x) (hx : x ∈ D) : ‖iteratedFDeriv ℝ j Z x‖ ≤ e := by
    have hj' : (j : WithTop ℕ∞) ≤ 4 := by exact_mod_cast hj
    have e1 : ‖iteratedFDeriv ℝ j Z x‖ = ‖iteratedFDeriv ℝ j (fun x => G x + H x) x‖ := by rw [Ze]; exact Q.norm_iteratedFDeriv_comp_left (fun x => G x + H x) x j
    have e2 : iteratedFDeriv ℝ j (fun x => G x + H x) x = iteratedFDeriv ℝ j G x + iteratedFDeriv ℝ j H x := iteratedFDeriv_add_apply ((cG x hx).of_le hj') ((cH' x hx).of_le hj')
    rw [e1, e2]
    refine (norm_add_le _ _).trans ((add_le_add ((cat0 x (hDb hx)).2 j (by omega)) (bH j hj x hx)).trans ?_)
    simp only [e]; linarith
  have cZ : ContDiffOn ℝ 4 Z D := fun x hx => by rw [Ze]; exact (Q.contDiff.contDiffAt.comp x (cS x hx)).contDiffWithinAt
  refine ⟨chartBounds_of_jets hD hDc ha ha1 he0 (hP.trans ?_) cZ jZ (fun x hx => ?_) hE fun x hx => ?_, fun x => ?_⟩
  · have : 0 ≤ C * 1 := by linarith
    simp only [e]; linarith
  · have dG := (cG x hx).differentiableAt (by norm_num)
    have dH := (cH' x hx).differentiableAt (by norm_num)
    have dZ : fderiv ℝ Z x = (Q.toContinuousLinearEquiv : ExteriorAmbient →L[ℝ] ExteriorAmbient).comp (fderiv ℝ G x + fderiv ℝ H x) := by
      rw [Ze]
      exact ((Q.toContinuousLinearEquiv : ExteriorAmbient →L[ℝ] ExteriorAmbient).hasFDerivAt.comp x (dG.hasFDerivAt.add dH.hasFDerivAt)).fderiv
    rw [dZ, cross_isometry]
    have g1 : ‖fderiv ℝ G x‖ ≤ M₀ := by rw [← norm_iteratedFDeriv_one]; exact (cat0 x (hDb hx)).2 1 (by norm_num)
    have g2 : ‖fderiv ℝ H x‖ ≤ C * r := by rw [← norm_iteratedFDeriv_one]; exact bH 1 (by norm_num) x hx
    have l := lip (fderiv ℝ G x + fderiv ℝ H x) (mem_closedBall_zero_iff.mpr ((norm_add_le _ _).trans (by simp only [e]; linarith))) (fderiv ℝ G x)
      (mem_closedBall_zero_iff.mpr (by have : 0 ≤ C * 1 := by linarith
                                       simp only [e]; linarith))
    rw [add_sub_cancel_left] at l
    have q0 : 0 < q := inv_pos.mpr (Real.cosh_pos _)
    have area : ‖crossOf (fderiv ℝ G x)‖ ^ 2 = (q * Real.cosh x.1) ^ 4 :=
      (gdet_chart G x).symm.trans (cat_conormal isOpen_univ q0 (scalarJet fun v => articleAuxiliaryRadialOmegaAmbient (G v)) 0 (mem_univ x)).2
    have near : |x₀.1 - x.1| ≤ 1 := by
      have := (norm_fst_le (x - x₀)).trans (mem_ball_iff_norm.mp (hDb hx)).le
      rwa [Prod.fst_sub, Real.norm_eq_abs, abs_sub_comm] at this
    have low : 1 / 3 ≤ q * Real.cosh x.1 := by
      have := cosh_le_three near
      rw [show q * Real.cosh x.1 = Real.cosh x.1 / Real.cosh x₀.1 from inv_mul_eq_div _ _, div_le_div_iff₀ (by norm_num) (Real.cosh_pos _)]
      linarith
    have low2 : 1 / 9 ≤ ‖crossOf (fderiv ℝ G x)‖ := by
      refine le_of_sq_le_sq ?_ (norm_nonneg _)
      rw [area]
      exact (by norm_num : (1 / 9 : ℝ) ^ 2 = (1 / 3) ^ 4).trans_le (pow_le_pow_left₀ (by norm_num) low 4)
    have low3 : L * (C * r) ≤ 1 / 18 := by
      have h1 := small.trans (min_le_right _ _)
      rw [le_div_iff₀ (by positivity)] at h1
      nlinarith
    have l2 : ‖crossOf (fderiv ℝ G x)‖ - 1 / 18 ≤ ‖crossOf (fderiv ℝ G x + fderiv ℝ H x)‖ := by
      have h1 := norm_sub_norm_le (crossOf (fderiv ℝ G x)) (crossOf (fderiv ℝ G x + fderiv ℝ H x))
      rw [norm_sub_rev] at h1
      have h2 := mul_le_mul_of_nonneg_left g2 hL
      linarith
    exact pow_le_pow_left₀ (by norm_num) (by linarith) 2
  all_goals
    have back (x : ℝ × ℝ) : P + Q (Y x) = P + Q (b₀) + r • Z x := by
      simp only [Z]
      rw [← map_smul, smul_smul, mul_inv_cancel₀ r0.ne', one_smul, map_sub]
      abel
  · rw [← back]; exact ext x hx
  · exact back x

/-- **The middle part of a neck.** The forced bridge, placed in space by `P + Q ·`, has on every unit patch the chart `P' + r Z`, `P' = P + Q(centre)`, `r = a cosh σ₀`, and `Z` satisfies `ChartBounds`
with constants that depend on neither the patch, nor the neck, nor the placement. -/
theorem forced_neck_chartBounds {χ : ℝ → ℝ} (hc : ContDiff ℝ ∞ χ) (he : ∀ x, χ (-x) = χ x) (hs : tsupport χ ⊆ Ioo (-1) 1) (hm : 0 < forceMass χ) (half : Bool)
    {α K r₀ U R₀ : ℝ} (ha : 0 < α) (ha1 : α < 1) (hK : 0 < K) (hr₀ : 0 < r₀) (hU : 0 < U) (hR : 0 ≤ R₀) :
    ∃ ε M c : ℝ, 0 < ε ∧ 0 ≤ M ∧ 0 < c ∧ ∀ (B : ℝ × ℝ → ℝ) (k t η a b c' : ℝ), MiddleGraph half α K r₀ k t η B → 0 < a → |b| + |c'| ≤ U * a →
      ∀ x₀ : ℝ × ℝ, |x₀.2| ≤ 4 → let r := a * Real.cosh x₀.1
        let Y := forcedBridge half χ a k b c' B
        r ≤ ε → ∀ (P : ExteriorAmbient) (Q : ExteriorAmbient ≃ₗᵢ[ℝ] ExteriorAmbient), ‖P + Q (bridgeCentre half)‖ ≤ R₀ → ∀ D : Set (ℝ × ℝ), IsOpen D → Convex ℝ D → D ⊆ ball x₀ 1 →
          (∀ x ∈ D, 1 ≤ ‖P + Q (Y x)‖) → let Z := fun x => Q (r⁻¹ • (Y x - bridgeCentre half))
            ChartBounds M c M D (hd α) r (P + Q (bridgeCentre half)) Z ∧ ∀ x, P + Q (Y x) = P + Q (bridgeCentre half) + r • Z x := by
  obtain ⟨ε₁, C, hε₁, hC, neck⟩ := forced_neck hc he hs hm half ha ha1 hK hr₀ hU
  obtain ⟨ε₂, M, c, hε₂, hM, hc0, near⟩ := near_cat_chartBounds ha.le ha1.le hC hR
  refine ⟨min ε₁ ε₂, M, c, lt_min hε₁ hε₂, hM, hc0, ?_⟩
  intro B k t η a b c' mid apos hbc x₀ hx₀ r Y small P Q hP D hD hDc hDb ext
  obtain ⟨m, n⟩ := neck B k t η a b c' mid apos hbc x₀ hx₀ (small.trans (min_le_left _ _))
  exact near a x₀ Y (bridgeCentre half) D D apos hx₀ (small.trans (min_le_right _ _)) hD hDc hDb Subset.rfl ((by exact_mod_cast m.2.2.2.1 : ContDiffOn ℝ 4 _ (ball x₀ 1)).mono hDb)
    (fun j hj x hx => (iteratedFDeriv_le_scaled isOpen_ball m hj (hDb hx)).trans n) P Q hP ext

/-- **The quadratic estimate on the middle part of a neck**: `(C/r) (|u| + |u'|) |u - u'|` for `|u|, |u'| ≤ ρ r`, `r = a cosh σ₀`, with one pair `ρ, C` for all necks, patches and placements. -/
theorem forced_neck_remainder {χ : ℝ → ℝ} (hc : ContDiff ℝ ∞ χ) (he : ∀ x, χ (-x) = χ x) (hs : tsupport χ ⊆ Ioo (-1) 1) (hm : 0 < forceMass χ) (half : Bool)
    {α K r₀ U R₀ : ℝ} (ha : 0 < α) (ha1 : α < 1) (hK : 0 < K) (hr₀ : 0 < r₀) (hU : 0 < U) (hR : 0 ≤ R₀) {η₀ : ℝ} {V : Set Phase'} {β : Phase' × ℝ → Phase'} (fl : auxiliaryFlow η₀ V β)
    (hβ : ContDiffOn ℝ ∞ β (V ×ˢ ball (0 : ℝ) η₀)) (hV : ∀ x n : ExteriorAmbient, 1 ≤ ‖x‖ → ‖n‖ = 1 → (x, (articleSectionTwoAuxiliaryAmbientOmega x)⁻¹ • n) ∈ V) :
    ∃ ε ρ C : ℝ, 0 < ε ∧ 0 < ρ ∧ 0 ≤ C ∧ ∀ (B : ℝ × ℝ → ℝ) (k t η a b c' : ℝ), MiddleGraph half α K r₀ k t η B → 0 < a → |b| + |c'| ≤ U * a →
      ∀ x₀ : ℝ × ℝ, |x₀.2| ≤ 4 → let r := a * Real.cosh x₀.1
        r ≤ ε → ∀ (P : ExteriorAmbient) (Q : ExteriorAmbient ≃ₗᵢ[ℝ] ExteriorAmbient), ‖P + Q (bridgeCentre half)‖ ≤ R₀ → ∀ D : Set (ℝ × ℝ), IsOpen D → Convex ℝ D → D ⊆ ball x₀ 1 →
          let X := fun x => P + Q (forcedBridge half χ a k b c' B x)
          (∀ x ∈ D, 1 ≤ ‖X x‖) → ∀ (u u' : ℝ × ℝ → ℝ) (m m' e : ℝ), (∀ p ∈ D, ContDiffAt ℝ 2 u p) → (∀ p ∈ D, ContDiffAt ℝ 2 u' p) → 0 ≤ m → 0 ≤ m' → 0 ≤ e →
            m ≤ ρ * r → m' ≤ ρ * r → VB D (hd α) m (vjet u) → VB D (hd α) m' (vjet u') → VB D (hd α) e (fun p => vjet u p - vjet u' p) →
            HB D (hd α) (C / r * ((m + m') * e)) fun p => chartRemainder β X r u p - chartRemainder β X r u' p := by
  obtain ⟨ε, M, c, hε, hM, hc0, neck⟩ := forced_neck_chartBounds hc he hs hm half ha ha1 hK hr₀ hU hR
  have sub : unitPhases (M + ε * M) ⊆ V := by
    rintro _ ⟨⟨x, n⟩, ⟨⟨-, hx⟩, hn⟩, rfl⟩
    exact hV x n hx (mem_sphere_zero_iff_norm.mp hn)
  obtain ⟨ρ, C, hρ, hC, est⟩ := exists_chart_estimate fl hβ (r₀ := ε) hM hc0 hM sub
  refine ⟨ε, ρ, C, hε, hρ, hC, ?_⟩
  intro B k t η a b c' mid apos hbc x₀ hx₀ r small P Q hP D hD hDc hDb X ext u u' m m' e
  obtain ⟨cb, eX⟩ := neck B k t η a b c' mid apos hbc x₀ hx₀ small P Q hP D hD hDc hDb ext
  have := est D (hd α) r _ _ (hd_nonneg α) (mul_pos apos (Real.cosh_pos _)) small cb u u' m m' e
  rwa [← funext eX] at this


end Steklov.Realization.Nonlinear
