module

public import SteklovLean.Realization.Nonlinear.NeckChartBounds
public import SteklovLean.Realization.Nonlinear.SheetHeightsFour
public import SteklovLean.Realization.Nonlinear.StraightRegion

@[expose] public section

/-! **The quadratic estimate on the patches of the sheets**, for lem:nonlinear. The surface is the auxiliary graph of a height `h` over the critical catenoid, `λ(t) = annulusRadius c t`. On a patch of size `r ≤ 1` at
`(t, θ)` the scale is `R = λ(t) r`, and `h` is small of order `R` with four derivatives. All constants are absolute: they do not depend on `c`, on the place of the patch or on `r`. -/
noncomputable section
open Set Metric Filter Topology
open scoped ContDiff
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.AnnulusGraph SteklovLean.Realization.Finite.FreeBoundary SteklovLean.Realization.Finite.BridgeScale
namespace Steklov.Realization.Nonlinear
open Analytic Analytic.Jets
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option maxHeartbeats 1600000
local notation "Phase" => ExteriorAmbient × ExteriorAmbient
local notation "Ω" => articleSectionTwoAuxiliaryAmbientOmega

/-- The graph of `h` over the patch of the catenoid. -/
def sheetPatch (c t θ r : ℝ) (h : ℝ × ℝ → ℝ) (v : ℝ × ℝ) : ExteriorAmbient := endpoint (patchPhase c t θ r v, h v)

/-- The same divided by the scale, about the centre of the patch. -/
def sheetScaled (c t θ r : ℝ) (h : ℝ × ℝ → ℝ) (v : ℝ × ℝ) : ExteriorAmbient := (annulusRadius c t * r)⁻¹ • (sheetPatch c t θ r h v - (patchPhase c t θ r 0).1)

/-- **The scaled patches are bounded with four derivatives, and their area elements from below**, if the displacement of the graph from the catenoid is small of order `R = λ(t) r`. -/
theorem exists_displaced_jets : ∃ ε M : ℝ, 0 < ε ∧ 1 ≤ M ∧ ∀ (c t θ r : ℝ) (h : ℝ × ℝ → ℝ) (D : Set (ℝ × ℝ)), 0 < c → c < 1 → 0 < r → r ≤ 1 → IsOpen D → D ⊆ ball 0 1 →
    C4Bound D (ε * (annulusRadius c t * r)) (fun v => sheetPatch c t θ r h v - (patchPhase c t θ r v).1) →
    C4Bound D M (sheetScaled c t θ r h) ∧ ∀ v ∈ D, (1 / 18) ^ 2 ≤ ‖crossOf (fderiv ℝ (sheetScaled c t θ r h) v)‖ ^ 2 := by
  obtain ⟨K, hK, geo⟩ := patch_geometry_four
  let M := 2 * K + 1
  obtain ⟨L, hL, -, lip⟩ := exists_bound_lipschitz isOpen_univ (crossOf_contDiff.of_le (by simp)).contDiffOn (isCompact_closedBall (0 : ℝ × ℝ →L[ℝ] ExteriorAmbient) M) (subset_univ _)
  refine ⟨min 1 (1 / (18 * (L + 1))), M, by positivity, by simp only [M]; linarith, ?_⟩
  intro c t θ r h D hc hc1 hr hr1 hD hDb hH
  have l0 := annulusRadius_pos hc hc1 t
  let R := annulusRadius c t * r
  have R0 : 0 < R := mul_pos l0 hr
  let ε := min 1 (1 / (18 * (L + 1)))
  have e2 : ε ≤ 1 := min_le_left _ _
  have e4 : ε ≤ 1 / (18 * (L + 1)) := min_le_right _ _
  let X := fun v => (patchPhase c t θ r v).1
  let H := fun v => sheetPatch c t θ r h v - X v
  have gX (v) (hv : v ∈ ball (0 : ℝ × ℝ) 1) := geo c t θ r hc hc1 hr hr1 v hv
  have cX (v) (hv : v ∈ ball (0 : ℝ × ℝ) 1) : ContDiffAt ℝ 4 X v := contDiffAt_fst.comp v (gX v hv).1
  have dis (v) (hv : v ∈ D) : ContDiffAt ℝ 4 H v ∧ ∀ j ≤ 4, ‖iteratedFDeriv ℝ j H v‖ ≤ ε * R := ⟨hH.smooth.contDiffAt (hD.mem_nhds hv), fun j hj => hH.bound j hj v hv⟩
  let G := fun v => R⁻¹ • (X v - X 0)
  let F := fun v => R⁻¹ • H v
  have dec : sheetScaled c t θ r h = fun v => G v + F v := by
    funext v
    change R⁻¹ • (sheetPatch c t θ r h v - X 0) = R⁻¹ • (X v - X 0) + R⁻¹ • (sheetPatch c t θ r h v - X v)
    rw [← smul_add]; congr 1; abel
  have cG (v) (hv : v ∈ ball (0 : ℝ × ℝ) 1) : ContDiffAt ℝ 4 G v := ((cX v hv).sub contDiffAt_const).const_smul _
  have cF (v) (hv : v ∈ D) : ContDiffAt ℝ 4 F v := (dis v hv).1.const_smul _
  have bF (j) (hj : j ≤ 4) (v) (hv : v ∈ D) : ‖iteratedFDeriv ℝ j F v‖ ≤ ε := by
    have e : iteratedFDeriv ℝ j F v = _ := iteratedFDeriv_const_smul_apply (a := R⁻¹) ((dis v hv).1.of_le (by exact_mod_cast hj : (j : WithTop ℕ∞) ≤ 4))
    rw [e, norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ R0]
    exact ((dis v hv).2 j hj).trans_eq (mul_comm _ _)
  have bG (j) (h1 : 1 ≤ j) (hj : j ≤ 4) (v) (hv : v ∈ ball (0 : ℝ × ℝ) 1) : ‖iteratedFDeriv ℝ j G v‖ ≤ K := by
    have hj' : (j : WithTop ℕ∞) ≤ 4 := by exact_mod_cast hj
    have e : iteratedFDeriv ℝ j G v = _ := iteratedFDeriv_const_smul_apply (a := R⁻¹) (((cX v hv).sub contDiffAt_const).of_le hj')
    have e' : iteratedFDeriv ℝ j (fun v => X v - X 0) v = _ := iteratedFDeriv_sub_apply ((cX v hv).of_le hj') contDiffAt_const
    rw [e, norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ R0]
    change ‖iteratedFDeriv ℝ j (fun v => X v - X 0) v‖ ≤ _
    rw [e', iteratedFDeriv_const_of_ne (by omega), Pi.zero_apply, sub_zero]
    exact ((gX v hv).2.2.1 j h1 hj).trans_eq (mul_comm _ _)
  have bG0 (v) (hv : v ∈ ball (0 : ℝ × ℝ) 1) : ‖G v‖ ≤ K := by
    have m := (convex_ball (0 : ℝ × ℝ) 1).norm_image_sub_le_of_norm_fderiv_le (f := G) (C := K) (fun x hx => (cG x hx).differentiableAt (by norm_num))
      (fun x hx => by rw [← norm_iteratedFDeriv_one]; exact bG 1 le_rfl (by norm_num) x hx) (mem_ball_self one_pos) hv
    have g0 : G 0 = 0 := by simp [G]
    rw [g0, sub_zero, sub_zero] at m
    exact m.trans (mul_le_of_le_one_right (by linarith) (mem_ball_zero_iff.mp hv).le)
  have cS (v) (hv : v ∈ D) : ContDiffAt ℝ 4 (fun v => G v + F v) v := (cG v (hDb hv)).add (cF v hv)
  refine ⟨⟨fun v hv => by rw [dec]; exact (cS v hv).contDiffWithinAt, fun j hj v hv => ?_⟩, fun v hv => ?_⟩
  · have hj' : (j : WithTop ℕ∞) ≤ 4 := by exact_mod_cast hj
    have e : iteratedFDeriv ℝ j (fun v => G v + F v) v = _ := iteratedFDeriv_add_apply ((cG v (hDb hv)).of_le hj') ((cF v hv).of_le hj')
    rw [dec, e]
    have g : ‖iteratedFDeriv ℝ j G v‖ ≤ K := by
      rcases Nat.eq_zero_or_pos j with rfl | h1
      · rw [norm_iteratedFDeriv_zero]; exact bG0 v (hDb hv)
      · exact bG j h1 hj v (hDb hv)
    refine (norm_add_le _ _).trans ((add_le_add g (bF j hj v hv)).trans ?_)
    simp only [M]; linarith
  · have dG := (cG v (hDb hv)).differentiableAt (by norm_num)
    have dF := (cF v hv).differentiableAt (by norm_num)
    have dS : fderiv ℝ (sheetScaled c t θ r h) v = fderiv ℝ G v + fderiv ℝ F v := by rw [dec]; exact (dG.hasFDerivAt.add dF.hasFDerivAt).fderiv
    have g1 : ‖fderiv ℝ G v‖ ≤ K := by rw [← norm_iteratedFDeriv_one]; exact bG 1 le_rfl (by norm_num) v (hDb hv)
    have g2 : ‖fderiv ℝ F v‖ ≤ ε := by rw [← norm_iteratedFDeriv_one]; exact bF 1 (by norm_num) v hv
    have l := lip (fderiv ℝ G v + fderiv ℝ F v) (mem_closedBall_zero_iff.mpr ((norm_add_le _ _).trans (by simp only [M]; linarith))) (fderiv ℝ G v) (mem_closedBall_zero_iff.mpr (by simp only [M]; linarith))
    rw [add_sub_cancel_left] at l
    have dX := (cX v (hDb hv)).differentiableAt (by norm_num)
    have eG : fderiv ℝ G v = R⁻¹ • fderiv ℝ X v := ((dX.hasFDerivAt.sub_const (X 0)).const_smul R⁻¹).fderiv
    have area : ‖crossOf (fderiv ℝ X v)‖ ^ 2 = (r * annulusRadius c (t + r * v.1)) ^ 4 := (gdet_chart X v).symm.trans (patch_det hc hc1 t θ r _ v dX)
    have s1 : |r * v.1| ≤ 1 := by
      rw [abs_mul, abs_of_pos hr]
      exact (mul_le_mul hr1 ((norm_fst_le v).trans (mem_ball_zero_iff.mp (hDb hv)).le) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
    have rat := radius_ratio hc hc1 (t := t) s1
    have l1 := annulusRadius_pos hc hc1 (t + r * v.1)
    have sq : ‖crossOf (fderiv ℝ X v)‖ = (r * annulusRadius c (t + r * v.1)) ^ 2 := by
      refine (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).mp ?_
      rw [area]; ring
    have low : 1 / 9 ≤ ‖crossOf (fderiv ℝ G v)‖ := by
      rw [eG, crossOf_smul, norm_smul, Real.norm_of_nonneg (by positivity), sq, ← mul_pow]
      have q : 1 / 3 ≤ R⁻¹ * (r * annulusRadius c (t + r * v.1)) := by
        rw [inv_mul_eq_div, div_le_div_iff₀ (by norm_num) R0]
        simp only [R]; nlinarith
      calc (1 / 9 : ℝ) = (1 / 3) ^ 2 := by norm_num
        _ ≤ _ := pow_le_pow_left₀ (by norm_num) q 2
    have small : L * ε ≤ 1 / 18 := by
      refine (mul_le_mul_of_nonneg_left e4 hL).trans ?_
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    have t1 := norm_sub_norm_le (crossOf (fderiv ℝ G v)) (crossOf (fderiv ℝ G v + fderiv ℝ F v))
    rw [norm_sub_rev] at t1
    have t2 := l.trans ((mul_le_mul_of_nonneg_left g2 hL).trans small)
    rw [dS]
    exact pow_le_pow_left₀ (by norm_num) (by linarith) 2

/-- The case of small heights, on patches of any size in the exterior. -/
theorem exists_sheet_jets : ∃ ε M : ℝ, 0 < ε ∧ 1 ≤ M ∧ ∀ (c t θ r κ : ℝ) (h : ℝ × ℝ → ℝ) (D : Set (ℝ × ℝ)), 0 < c → c < 1 → 0 < r → r ≤ 1 → IsOpen D → D ⊆ ball 0 1 → 0 < κ → κ ≤ ε → κ ≤ ε * (annulusRadius c t * r) →
    C4Bound D κ h → (∀ v ∈ D, 1 ≤ ‖(patchPhase c t θ r v).1‖) →
    C4Bound D M (sheetScaled c t θ r h) ∧ (∀ v ∈ D, (1 / 18) ^ 2 ≤ ‖crossOf (fderiv ℝ (sheetScaled c t θ r h) v)‖ ^ 2) ∧ ∀ v ∈ D, ‖sheetPatch c t θ r h v - (patchPhase c t θ r v).1‖ ≤ 1 := by
  obtain ⟨K, hK, geo⟩ := patch_geometry_four
  obtain ⟨η, C, hη, hC, disp⟩ := sheet_displacement_four (X := ℝ × ℝ) hK
  obtain ⟨ε, M, hε, hM, main⟩ := exists_displaced_jets
  refine ⟨min η (min (1 / (C + 1)) (ε / (C + 1))), M, by positivity, hM, ?_⟩
  intro c t θ r κ h D hc hc1 hr hr1 hD hDb hκ hκε hκR hh ext
  have R0 : 0 < annulusRadius c t * r := mul_pos (annulusRadius_pos hc hc1 t) hr
  have C1 : 0 < C + 1 := by linarith
  have dis (v) (hv : v ∈ D) : ContDiffAt ℝ 4 (fun v => sheetPatch c t θ r h v - (patchPhase c t θ r v).1) v ∧ ∀ j ≤ 4, ‖iteratedFDeriv ℝ j (fun v => sheetPatch c t θ r h v - (patchPhase c t θ r v).1) v‖ ≤ C * κ := by
    have g := geo c t θ r hc hc1 hr hr1 v (hDb hv)
    obtain ⟨a1, a2⟩ := disp (patchPhase c t θ r) h v κ hκ (hκε.trans (min_le_left _ _)) (fun y => patchPhase_unit c t θ r y) (ext v hv) g.1 (hh.smooth.contDiffAt (hD.mem_nhds hv)) g.2.1 g.2.2.2 fun j hj => hh.bound j hj v hv
    refine ⟨contDiffAt_fst.comp v a1, fun j hj => ?_⟩
    have := (ContinuousLinearMap.fst ℝ ExteriorAmbient ℝ).norm_iteratedFDeriv_comp_left (a1.of_le (by exact_mod_cast hj : (j : WithTop ℕ∞) ≤ 4)) (n := j) le_rfl
    exact this.trans ((mul_le_of_le_one_left (norm_nonneg _) (ContinuousLinearMap.norm_fst_le ..)).trans (a2 j hj))
  have small {q T : ℝ} (hT : 0 ≤ T) (hq : 0 ≤ q) (h1 : κ ≤ q / (C + 1) * T) : C * κ ≤ q * T := by
    have h2 := mul_le_mul_of_nonneg_left h1 C1.le
    have h3 : (C + 1) * (q / (C + 1) * T) = q * T := by field_simp
    rw [h3] at h2
    linarith
  obtain ⟨j1, j2⟩ := main c t θ r h D hc hc1 hr hr1 hD hDb ⟨fun v hv => (dis v hv).1.contDiffWithinAt, fun j hj v hv => ((dis v hv).2 j hj).trans
    (small R0.le hε.le (hκR.trans (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _)) R0.le)))⟩
  refine ⟨j1, j2, fun v hv => ?_⟩
  have b := (dis v hv).2 0 (by norm_num)
  rw [norm_iteratedFDeriv_zero] at b
  exact b.trans ((small zero_le_one zero_le_one (by rw [mul_one]; exact hκε.trans ((min_le_right _ _).trans (min_le_left _ _)))).trans_eq (mul_one 1))

/-- The case of heights that are small only compared with the scale, where `λ ≥ 30`. -/
theorem exists_end_jets : ∃ ε M : ℝ, 0 < ε ∧ 1 ≤ M ∧ ∀ (c t θ r κ : ℝ) (h : ℝ × ℝ → ℝ) (D : Set (ℝ × ℝ)), 0 < c → c < 1 → 0 < r → r ≤ 1 → IsOpen D → D ⊆ ball 0 1 → 30 ≤ annulusRadius c t → 0 < κ →
    κ ≤ ε * (annulusRadius c t * r) → C4Bound D κ h →
    C4Bound D M (sheetScaled c t θ r h) ∧ (∀ v ∈ D, (1 / 18) ^ 2 ≤ ‖crossOf (fderiv ℝ (sheetScaled c t θ r h) v)‖ ^ 2) ∧ ∀ v ∈ D, ‖sheetPatch c t θ r h v - (patchPhase c t θ r v).1‖ ≤ annulusRadius c t / 25 := by
  obtain ⟨K, hK, geo⟩ := patch_geometry_four
  obtain ⟨C, hC, disp⟩ := normal_displacement_four hK
  obtain ⟨ε, M, hε, hM, main⟩ := exists_displaced_jets
  refine ⟨min (1 / 25) (ε / C), M, by positivity, hM, ?_⟩
  intro c t θ r κ h D hc hc1 hr hr1 hD hDb l30 hκ hκR hh
  have l0 := annulusRadius_pos hc hc1 t
  have R0 : 0 < annulusRadius c t * r := mul_pos l0 hr
  have Rl : annulusRadius c t * r ≤ annulusRadius c t := mul_le_of_le_one_right l0.le hr1
  have κl : κ ≤ annulusRadius c t / 25 := by
    have := hκR.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) R0.le)
    linarith
  have hk (v) (hv : v ∈ D) : |h v| ≤ κ := by simpa using hh.bound 0 (by norm_num) v hv
  have flat (v) (hv : v ∈ D) : sheetPatch c t θ r h v - (patchPhase c t θ r v).1 = h v • (patchPhase c t θ r v).2 := by
    have s1 : |r * v.1| ≤ 1 := by
      rw [abs_mul, abs_of_pos hr]
      exact (mul_le_mul hr1 ((norm_fst_le v).trans (mem_ball_zero_iff.mp (hDb hv)).le) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
    have rat := radius_ratio hc hc1 (t := t) s1
    have n1 : annulusRadius c (t + r * v.1) ≤ ‖(patchPhase c t θ r v).1‖ := radius_le_norm c _ (θ + r * v.2)
    have hq : 3 + 2 * |h v| < ‖(patchPhase c t θ r v).1‖ := by linarith [hk v hv]
    have e : sheetPatch c t θ r h v = (patchPhase c t θ r v).1 + h v • (patchPhase c t θ r v).2 :=
      (relative_flat (p := (patchPhase c t θ r v).1) (v := (patchPhase c t θ r v).2) (h := h v) (by rw [patchPhase_unit, mul_one]; exact hq)).1
    rw [e, add_sub_cancel_left]
  have cd := disp (fun v => (patchPhase c t θ r v).2) h D κ hD hκ (fun v hv => ⟨patchPhase_unit c t θ r v, contDiffAt_snd.comp v (geo c t θ r hc hc1 hr hr1 v (hDb hv)).1, (geo c t θ r hc hc1 hr hr1 v (hDb hv)).2.1⟩) hh
  have le : C * κ ≤ ε * (annulusRadius c t * r) := by
    have h2 := mul_le_mul_of_nonneg_left (hκR.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) R0.le)) hC.le
    have h3 : C * (ε / C * (annulusRadius c t * r)) = ε * (annulusRadius c t * r) := by field_simp
    linarith
  obtain ⟨j1, j2⟩ := main c t θ r h D hc hc1 hr hr1 hD hDb ((cd.congr hD flat).mono le)
  refine ⟨j1, j2, fun v hv => ?_⟩
  rw [flat v hv, norm_smul, patchPhase_unit, mul_one, Real.norm_eq_abs]
  exact (hk v hv).trans κl

theorem sheetPatch_eq {c t r : ℝ} (hc : 0 < c) (hc1 : c < 1) (hr : 0 < r) (θ : ℝ) (h : ℝ × ℝ → ℝ) (v : ℝ × ℝ) :
    sheetPatch c t θ r h v = (patchPhase c t θ r 0).1 + (annulusRadius c t * r) • sheetScaled c t θ r h v := by
  have := (mul_pos (annulusRadius_pos hc hc1 t) hr).ne'
  rw [sheetScaled, smul_smul, mul_inv_cancel₀ this, one_smul, add_sub_cancel]

/-- The centre of a patch is at the distance at most `2 λ + 2`. -/
theorem norm_patch_centre {c : ℝ} (hc : 0 < c) (hc1 : c < 1) (t θ r : ℝ) : ‖(patchPhase c t θ r 0).1‖ ≤ 2 * annulusRadius c t + 2 := by
  have n0 := neckScale_pos hc hc1
  have l0 := annulusRadius_pos hc hc1 t
  have e : (patchPhase c t θ r 0).1 = annulusPosition c t θ := by simp [patchPhase, normalPhase]
  have k (x : ℝ) : |x| ≤ Real.cosh x := (Real.self_le_sinh_iff.mpr (abs_nonneg x)).trans ((Real.sinh_lt_cosh _).le.trans_eq (Real.cosh_abs x))
  have sq1 : c ^ 2 < 1 := by nlinarith
  have s0 : 0 < Real.sqrt (1 - c ^ 2) := Real.sqrt_pos.mpr (by linarith)
  have s1 : Real.sqrt (1 - c ^ 2) ≤ 1 := Real.sqrt_le_one.mpr (by nlinarith)
  have a1 : neckScale c * |Real.artanh c| ≤ 1 := by
    have h1 := mul_le_mul_of_nonneg_left (k (Real.artanh c)) n0.le
    rw [Real.cosh_artanh ⟨by linarith, hc1⟩] at h1
    refine h1.trans ?_
    have : neckScale c * (1 / Real.sqrt (1 - c ^ 2)) = c := by unfold neckScale; field_simp
    simp only [one_div] at this ⊢
    linarith
  have z : |annulusHeight c t| ≤ annulusRadius c t + 2 := by
    have h1 : neckScale c * |t| ≤ annulusRadius c t := mul_le_mul_of_nonneg_left (k t) n0.le
    have h2 : |neckScale c * (t - Real.artanh c)| ≤ neckScale c * |t| + neckScale c * |Real.artanh c| := by
      rw [abs_mul, abs_of_pos n0, ← mul_add]; exact mul_le_mul_of_nonneg_left (abs_sub _ _) n0.le
    unfold annulusHeight
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_pos s0]
    linarith
  rw [e]
  refine (abs_le_of_sq_le_sq' (a := ‖annulusPosition c t θ‖) ?_ (by linarith)).2
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  have e0 : (annulusPosition c t θ) 0 = annulusRadius c t * Real.cos θ := rfl
  have e1 : (annulusPosition c t θ) 1 = annulusRadius c t * Real.sin θ := rfl
  have e2 : (annulusPosition c t θ) 2 = annulusHeight c t := rfl
  rw [e0, e1, e2]
  simp only [Real.norm_eq_abs, sq_abs]
  have z2 : annulusHeight c t ^ 2 ≤ (annulusRadius c t + 2) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) z 2
  have p : (annulusRadius c t * Real.cos θ) ^ 2 + (annulusRadius c t * Real.sin θ) ^ 2 = annulusRadius c t ^ 2 := by
    rw [mul_pow, mul_pow, ← mul_add, Real.cos_sq_add_sin_sq, mul_one]
  nlinarith

/-- The quadratic estimate far from the sphere, given the bounds of the scaled chart. -/
theorem exists_far_estimate {η : ℝ} {V : Set Phase} {β : Phase × ℝ → Phase} (fl : auxiliaryFlow η V β) (hβ : ContDiffOn ℝ ∞ β (V ×ˢ ball (0 : ℝ) η)) (hη : 0 < η)
    (hV : ∀ x n : ExteriorAmbient, 1 ≤ ‖x‖ → ‖n‖ = 1 → (x, (Ω x)⁻¹ • n) ∈ V) {M : ℝ} (hM : 1 ≤ M) :
    ∃ ρ K : ℝ, 0 < ρ ∧ 0 ≤ K ∧ ∀ (α c t θ r : ℝ) (h : ℝ × ℝ → ℝ) (D : Set (ℝ × ℝ)), 0 ≤ α → α ≤ 1 → 0 < c → c < 1 → 0 < r → r ≤ 1 → IsOpen D → Convex ℝ D → D ⊆ ball 0 1 → 30 ≤ annulusRadius c t →
      C4Bound D M (sheetScaled c t θ r h) → (∀ v ∈ D, (1 / 18) ^ 2 ≤ ‖crossOf (fderiv ℝ (sheetScaled c t θ r h) v)‖ ^ 2) → (∀ v ∈ D, ‖sheetPatch c t θ r h v - (patchPhase c t θ r v).1‖ ≤ annulusRadius c t / 25) →
      ∀ (w w' : ℝ × ℝ → ℝ) (m m' e : ℝ), (∀ p ∈ D, ContDiffAt ℝ 2 w p) → (∀ p ∈ D, ContDiffAt ℝ 2 w' p) → 0 ≤ m → 0 ≤ m' → 0 ≤ e → m ≤ ρ → m' ≤ ρ → m ≤ ρ * (annulusRadius c t * r) → m' ≤ ρ * (annulusRadius c t * r) →
        VB D (hd α) m (vjet w) → VB D (hd α) m' (vjet w') → VB D (hd α) e (fun p => vjet w p - vjet w' p) →
        HB D (hd α) (K / (annulusRadius c t * r) * ((m + m') * e)) fun p =>
          Nonlinear.chartRemainder β (sheetPatch c t θ r h) (annulusRadius c t * r) w p - Nonlinear.chartRemainder β (sheetPatch c t θ r h) (annulusRadius c t * r) w' p := by
  let N := M + 30
  have hN : 0 ≤ 2 * N := by simp only [N]; linarith
  obtain ⟨ρ, K, hρ, hK, far⟩ := exists_straight_estimate fl hβ hη hV hN (by norm_num : (0 : ℝ) < (1 / 18) ^ 2) hN
  refine ⟨ρ, K, hρ, hK, ?_⟩
  intro α c t θ r h D hα hα1 hc hc1 hr hr1 hD hDc hDb l j1 j2 j3 w w' m m' e hw hw' hm hm' he hmρ hmρ' hmR hmR' jw jw' jd
  have l0 := annulusRadius_pos hc hc1 t
  have R0 : 0 < annulusRadius c t * r := mul_pos l0 hr
  have j1' : ∀ j ≤ 4, ∀ p ∈ D, ‖iteratedFDeriv ℝ j (sheetScaled c t θ r h) p‖ ≤ N := fun j hj p hp => (j1.bound j hj p hp).trans (by simp only [N]; linarith)
  have eV : sheetPatch c t θ r h = fun v => (patchPhase c t θ r 0).1 + (annulusRadius c t * r) • sheetScaled c t θ r h v := funext fun v => sheetPatch_eq hc hc1 hr θ h v
  let P' : ExteriorAmbient := EuclideanSpace.single 0 (2 * N)
  have nP : ‖P'‖ = 2 * N := by simp only [P', PiLp.norm_single, Real.norm_of_nonneg hN]
  have low (p) (hp : p ∈ D) : N ≤ ‖P' + sheetScaled c t θ r h p‖ := by
    have a := j1' 0 (by norm_num) p hp
    rw [norm_iteratedFDeriv_zero] at a
    have a2 := norm_sub_le (P' + sheetScaled c t θ r h p) (sheetScaled c t θ r h p)
    rw [add_sub_cancel_right, nP] at a2
    linarith
  have N30 : 30 ≤ N := by simp only [N]; linarith
  have b := chartBounds_of_jets (P := P') (r := 1) hD hDc hα hα1 (by linarith : 0 ≤ N) nP.le j1.smooth j1' j2 subset_rfl fun p hp => by rw [one_smul]; linarith [low p hp]
  have t := far D (hd α) (annulusRadius c t * r) (patchPhase c t θ r 0).1 P' _ hD (hd_nonneg α) R0 b (fun p hp => ⟨?_, by linarith [low p hp]⟩) w w' m m' e hw hw' hm hm' he hmρ hmρ'
    hmR hmR' jw jw' jd
  · rw [eV]
    exact t
  · rw [← sheetPatch_eq hc hc1 hr θ h p]
    have s1 : |r * p.1| ≤ 1 := by
      rw [abs_mul, abs_of_pos hr]
      exact (mul_le_mul hr1 ((norm_fst_le p).trans (mem_ball_zero_iff.mp (hDb hp)).le) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
    have rat := radius_ratio hc hc1 (t := t) s1
    have n1 : annulusRadius c (t + r * p.1) ≤ ‖(patchPhase c t θ r p).1‖ := radius_le_norm c _ (θ + r * p.2)
    have n2 := norm_sub_norm_le (patchPhase c t θ r p).1 (sheetPatch c t θ r h p)
    rw [norm_sub_rev] at n2
    linarith [j3 p hp]

/-- **The quadratic estimate on a patch of a sheet**, near the sphere and far from it. -/
theorem exists_sheet_estimate {η : ℝ} {V : Set Phase} {β : Phase × ℝ → Phase} (fl : auxiliaryFlow η V β) (hβ : ContDiffOn ℝ ∞ β (V ×ˢ ball (0 : ℝ) η)) (hη : 0 < η)
    (hV : ∀ x n : ExteriorAmbient, 1 ≤ ‖x‖ → ‖n‖ = 1 → (x, (Ω x)⁻¹ • n) ∈ V) :
    ∃ ε ρ K : ℝ, 0 < ε ∧ 0 < ρ ∧ 0 ≤ K ∧ ∀ (α c t θ r κ : ℝ) (h : ℝ × ℝ → ℝ) (D : Set (ℝ × ℝ)), 0 ≤ α → α ≤ 1 → 0 < c → c < 1 → 0 < r → r ≤ 1 → IsOpen D → Convex ℝ D → D ⊆ ball 0 1 → 0 < κ → κ ≤ ε →
      κ ≤ ε * (annulusRadius c t * r) → C4Bound D κ h → (∀ v ∈ D, 1 ≤ ‖(patchPhase c t θ r v).1‖ ∧ 1 ≤ ‖sheetPatch c t θ r h v‖) →
      ∀ (w w' : ℝ × ℝ → ℝ) (m m' e : ℝ), (∀ p ∈ D, ContDiffAt ℝ 2 w p) → (∀ p ∈ D, ContDiffAt ℝ 2 w' p) → 0 ≤ m → 0 ≤ m' → 0 ≤ e → m ≤ ρ → m' ≤ ρ → m ≤ ρ * (annulusRadius c t * r) → m' ≤ ρ * (annulusRadius c t * r) →
        VB D (hd α) m (vjet w) → VB D (hd α) m' (vjet w') → VB D (hd α) e (fun p => vjet w p - vjet w' p) →
        HB D (hd α) (K / (annulusRadius c t * r) * ((m + m') * e)) fun p =>
          Nonlinear.chartRemainder β (sheetPatch c t θ r h) (annulusRadius c t * r) w p - Nonlinear.chartRemainder β (sheetPatch c t θ r h) (annulusRadius c t * r) w' p := by
  obtain ⟨ε, M, hε, hM, jets⟩ := exists_sheet_jets
  let N := M + 30
  have hN : 0 ≤ 2 * N := by simp only [N]; linarith
  have cp : (0 : ℝ) < (1 / 18) ^ 2 := by norm_num
  have hZ : unitPhases (2 * N + 30 * (2 * N)) ⊆ V := by
    rintro _ ⟨⟨x, n⟩, ⟨⟨-, hx⟩, hn⟩, rfl⟩
    exact hV x n hx (mem_sphere_zero_iff_norm.mp hn)
  obtain ⟨ρ₁, K₁, hρ₁, hK₁, near⟩ := exists_chart_estimate fl hβ (r₀ := 30) hN cp hN hZ
  obtain ⟨ρ₂, K₂, hρ₂, hK₂, far⟩ := exists_far_estimate fl hβ hη hV hM
  refine ⟨ε, min ρ₁ ρ₂, max K₁ K₂, hε, lt_min hρ₁ hρ₂, le_max_of_le_left hK₁, ?_⟩
  intro α c t θ r κ h D hα hα1 hc hc1 hr hr1 hD hDc hDb hκ hκε hκR hh ext w w' m m' e hw hw' hm hm' he hmρ hmρ' hmR hmR' jw jw' jd
  obtain ⟨j1, j2, j3⟩ := jets c t θ r κ h D hc hc1 hr hr1 hD hDb hκ hκε hκR hh fun v hv => (ext v hv).1
  have l0 := annulusRadius_pos hc hc1 t
  have R0 : 0 < annulusRadius c t * r := mul_pos l0 hr
  have Q0 : 0 ≤ (m + m') * e := by positivity
  have j1' : ∀ j ≤ 4, ∀ p ∈ D, ‖iteratedFDeriv ℝ j (sheetScaled c t θ r h) p‖ ≤ N := fun j hj p hp => (j1.bound j hj p hp).trans (by simp only [N]; linarith)
  have eV : sheetPatch c t θ r h = fun v => (patchPhase c t θ r 0).1 + (annulusRadius c t * r) • sheetScaled c t θ r h v := funext fun v => sheetPatch_eq hc hc1 hr θ h v
  have lo {k : ℝ} (hk : k ≤ min ρ₁ ρ₂ * (annulusRadius c t * r)) : k ≤ ρ₁ * (annulusRadius c t * r) ∧ k ≤ ρ₂ * (annulusRadius c t * r) :=
    ⟨hk.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) R0.le), hk.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) R0.le)⟩
  rcases lt_or_ge (annulusRadius c t) 30 with l | l
  · have R1 : annulusRadius c t * r ≤ 30 := (mul_le_of_le_one_right l0.le hr1).trans l.le
    have b := chartBounds_of_jets (P := (patchPhase c t θ r 0).1) (r := annulusRadius c t * r) hD hDc hα hα1 (by simp only [N]; linarith : 0 ≤ N) ((norm_patch_centre hc hc1 t θ r).trans (by simp only [N]; linarith)) j1.smooth j1' j2 subset_rfl
      fun p hp => by rw [← sheetPatch_eq hc hc1 hr θ h p]; exact (ext p hp).2
    have t := near D (hd α) _ _ _ (hd_nonneg α) R0 R1 b w w' m m' e hw hw' hm hm' he (lo hmR).1 (lo hmR').1 jw jw' jd
    rw [eV]
    exact t.mono (hd_nonneg α) (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (le_max_left _ _) R0.le) Q0)
  · exact (far α c t θ r h D hα hα1 hc hc1 hr hr1 hD hDc hDb l j1 j2 (fun v hv => (j3 v hv).trans (by linarith)) w w' m m' e hw hw' hm hm' he (hmρ.trans (min_le_right _ _)) (hmρ'.trans (min_le_right _ _))
      (lo hmR).2 (lo hmR').2 jw jw' jd).mono (hd_nonneg α) (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (le_max_right _ _) R0.le) Q0)

/-- **The quadratic estimate on the ends of the sheets**: `λ ≥ 30`, and the height is small only compared with `λ r`. -/
theorem exists_end_estimate {η : ℝ} {V : Set Phase} {β : Phase × ℝ → Phase} (fl : auxiliaryFlow η V β) (hβ : ContDiffOn ℝ ∞ β (V ×ˢ ball (0 : ℝ) η)) (hη : 0 < η)
    (hV : ∀ x n : ExteriorAmbient, 1 ≤ ‖x‖ → ‖n‖ = 1 → (x, (Ω x)⁻¹ • n) ∈ V) :
    ∃ ε ρ K : ℝ, 0 < ε ∧ 0 < ρ ∧ 0 ≤ K ∧ ∀ (α c t θ r κ : ℝ) (h : ℝ × ℝ → ℝ) (D : Set (ℝ × ℝ)), 0 ≤ α → α ≤ 1 → 0 < c → c < 1 → 0 < r → r ≤ 1 → IsOpen D → Convex ℝ D → D ⊆ ball 0 1 → 30 ≤ annulusRadius c t →
      0 < κ → κ ≤ ε * (annulusRadius c t * r) → C4Bound D κ h →
      ∀ (w w' : ℝ × ℝ → ℝ) (m m' e : ℝ), (∀ p ∈ D, ContDiffAt ℝ 2 w p) → (∀ p ∈ D, ContDiffAt ℝ 2 w' p) → 0 ≤ m → 0 ≤ m' → 0 ≤ e → m ≤ ρ → m' ≤ ρ → m ≤ ρ * (annulusRadius c t * r) → m' ≤ ρ * (annulusRadius c t * r) →
        VB D (hd α) m (vjet w) → VB D (hd α) m' (vjet w') → VB D (hd α) e (fun p => vjet w p - vjet w' p) →
        HB D (hd α) (K / (annulusRadius c t * r) * ((m + m') * e)) fun p =>
          Nonlinear.chartRemainder β (sheetPatch c t θ r h) (annulusRadius c t * r) w p - Nonlinear.chartRemainder β (sheetPatch c t θ r h) (annulusRadius c t * r) w' p := by
  obtain ⟨ε, M, hε, hM, jets⟩ := exists_end_jets
  obtain ⟨ρ, K, hρ, hK, far⟩ := exists_far_estimate fl hβ hη hV hM
  refine ⟨ε, ρ, K, hε, hρ, hK, ?_⟩
  intro α c t θ r κ h D hα hα1 hc hc1 hr hr1 hD hDc hDb l hκ hκR hh
  obtain ⟨j1, j2, j3⟩ := jets c t θ r κ h D hc hc1 hr hr1 hD hDb l hκ hκR hh
  exact far α c t θ r h D hα hα1 hc hc1 hr hr1 hD hDc hDb l j1 j2 j3


end Steklov.Realization.Nonlinear
