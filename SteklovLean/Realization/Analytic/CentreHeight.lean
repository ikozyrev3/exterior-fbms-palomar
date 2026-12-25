module

public import SteklovLean.Realization.Analytic.BlendedHeight
public import SteklovLean.Realization.Analytic.FullBase

@[expose] public section

/-! **prop:operator, the pregluing near a centre as a normal graph over the catenoid.** `centre_height` combines `outer_graph_height` and `blended_height` for a middle graph `B` of the
pregluing: the outer sheet is a graph `o` over the tangent plane on the ring, the interpolation of the plateau `B + a` with `o` is a normal graph over the catenoid, and its height is bounded in
`C³` by `C κ`, where `κ` bounds the gap `a` and the height `F` of the sheet. Full and half centres. -/
noncomputable section
open Set Metric Filter Topology Function
open scoped ContDiff
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.BridgeScale
namespace Steklov.Realization.Analytic.Collar
open Jets
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option autoImplicit false

local notation "V" => ℂ × ℝ

/-- The properties of the middle graph used near the cuts. -/
structure MiddleJets (r₀ K : ℝ) (B : ℝ × ℝ → ℝ) : Prop where
  smooth : ContDiffOn ℝ ∞ B (ball 0 r₀)
  jets : ∀ j ≤ 5, ∀ x ∈ ball (0 : ℝ × ℝ) r₀, ‖iteratedFDeriv ℝ j B x‖ ≤ K
  value : B 0 = 0
  slope : fderiv ℝ B 0 = 0

theorem MiddleJets.of_graph {half : Bool} {α K r₀ k t η : ℝ} {B : ℝ × ℝ → ℝ} (h : BridgeTail.MiddleGraph half α K r₀ k t η B) : MiddleJets r₀ K B :=
  ⟨h.smooth, fun _ hj _ hx => h.jets (by omega) hx, h.value, h.slope⟩

theorem plane_norm (z : ℂ) : ‖((z.re, z.im) : ℝ × ℝ)‖ ≤ ‖z‖ := max_le (Complex.abs_re_le_norm z) (Complex.abs_im_le_norm z)

theorem pull_jet (B : ℝ × ℝ → ℝ) (z : ℂ) (j : ℕ) : ‖iteratedFDeriv ℝ j (pull B) z‖ ≤ ‖iteratedFDeriv ℝ j B (z.re, z.im)‖ := by
  let L : ℂ ≃L[ℝ] ℝ × ℝ := Complex.equivRealProdCLM
  have nL : ‖(L : ℂ →L[ℝ] ℝ × ℝ)‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => by rw [one_mul]; exact plane_norm z
  have e := L.iteratedFDerivWithin_comp_right B uniqueDiffOn_univ (x := z) (mem_univ _) j
  rw [preimage_univ, iteratedFDerivWithin_univ, iteratedFDerivWithin_univ] at e
  change ‖iteratedFDeriv ℝ j (B ∘ L) z‖ ≤ _
  rw [e]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) nL)

theorem MiddleJets.pull_at {r₀ K : ℝ} {B : ℝ × ℝ → ℝ} (h : MiddleJets r₀ K B) {z : ℂ} (hz : ‖z‖ < r₀) : ContDiffAt ℝ ∞ (pull B) z :=
  ContDiffAt.comp z (g := B) (f := fun z : ℂ => (z.re, z.im)) (h.smooth.contDiffAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr ((plane_norm z).trans_lt hz))))
    (Complex.equivRealProdCLM.contDiff.contDiffAt)

theorem MiddleJets.within {r₀ K r : ℝ} {B : ℝ × ℝ → ℝ} (h : MiddleJets r₀ K B) (hr : r ≤ r₀) (half : Bool) : ContDiffOn ℝ ∞ (pull B) (side half ∩ ball 0 r) ∧
    ∀ j ≤ 5, ∀ x ∈ side half ∩ ball 0 r, ‖iteratedFDerivWithin ℝ j (pull B) (side half ∩ ball 0 r) x‖ ≤ K := by
  have m {x : ℂ} (hx : x ∈ side half ∩ ball 0 r) : ‖x‖ < r₀ := (mem_ball_zero_iff.mp hx.2).trans_le hr
  refine ⟨fun x hx => (h.pull_at (m hx)).contDiffWithinAt, fun j hj x hx => ?_⟩
  rw [iteratedFDerivWithin_eq_iteratedFDeriv ((side_unique half).inter isOpen_ball) ((h.pull_at (m hx)).of_le (by exact_mod_cast le_top)) hx]
  exact (pull_jet B x j).trans (h.jets j hj _ (mem_ball_zero_iff.mpr ((plane_norm x).trans_lt (m hx))))

/-- The middle graph on the ring of size `R` is quadratically small. -/
theorem MiddleJets.ring {r₀ K R : ℝ} {B : ℝ × ℝ → ℝ} (h : MiddleJets r₀ K B) (hK : 0 ≤ K) (hR : 0 < R) (hR1 : R ≤ 1) (hr : 2 * R ≤ r₀) (half : Bool) :
    ContDiffOn ℝ 3 (fun w => pull B (R • w)) (unitRing half) ∧ ∀ j ≤ 3, ∀ w ∈ unitRing half, ‖iteratedFDerivWithin ℝ j (fun w => pull B (R • w)) (unitRing half) w‖ ≤ 4 * K * R ^ 2 := by
  have r0 : 0 < r₀ := by linarith
  have nz {w : ℂ} (hw : w ∈ unitRing half) : ‖R • w‖ ≤ 2 * R ∧ ‖R • w‖ < r₀ := by
    have h2 := hw.2.2
    rw [norm_smul, Real.norm_of_nonneg hR.le]
    constructor <;> nlinarith
  have sB {x : ℝ × ℝ} (hx : x ∈ ball (0 : ℝ × ℝ) r₀) : ContDiffAt ℝ ∞ B x := h.smooth.contDiffAt (isOpen_ball.mem_nhds hx)
  have slope {x : ℝ × ℝ} (hx : x ∈ ball (0 : ℝ × ℝ) r₀) : ‖fderiv ℝ B x‖ ≤ K * ‖x‖ := by
    have h := (convex_ball (0 : ℝ × ℝ) r₀).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := fderiv ℝ B) (C := K)
      (fun y hy => ((sB hy).fderiv_right (m := 1) (WithTop.coe_le_coe.mpr (le_top : ((2 : ℕ) : ℕ∞) ≤ ⊤))).differentiableAt (by simp))
      (fun y hy => by have := h.jets 2 (by norm_num) y hy; rwa [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one] at this) (mem_ball_self r0) hx
    rwa [‹MiddleJets r₀ K B›.slope, sub_zero, sub_zero] at h
  have value {x : ℝ × ℝ} (hx : x ∈ ball (0 : ℝ × ℝ) r₀) : ‖B x‖ ≤ K * ‖x‖ * ‖x‖ := by
    have sub : closedBall (0 : ℝ × ℝ) ‖x‖ ⊆ ball 0 r₀ := closedBall_subset_ball (mem_ball_zero_iff.mp hx)
    have h := (convex_closedBall (0 : ℝ × ℝ) ‖x‖).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := B) (C := K * ‖x‖)
      (fun y hy => (sB (sub hy)).differentiableAt (by simp)) (fun y hy => (slope (sub hy)).trans (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hy) hK))
      (mem_closedBall_self (norm_nonneg _)) (mem_closedBall_zero_iff.mpr le_rfl)
    rwa [‹MiddleJets r₀ K B›.value, sub_zero, sub_zero] at h
  have sg (w : ℂ) (hw : w ∈ unitRing half) : ContDiffAt ℝ ∞ (fun w : ℂ => pull B (R • w)) w :=
    ContDiffAt.comp w (g := pull B) (f := fun w : ℂ => R • w) (h.pull_at (nz hw).2) (contDiffAt_id.const_smul R)
  have three : (3 : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.mpr (le_top : ((3 : ℕ) : ℕ∞) ≤ ⊤)
  refine ⟨fun w hw => ((sg w hw).of_le three).contDiffWithinAt, fun j hj w hw => ?_⟩
  rw [iteratedFDerivWithin_eq_iteratedFDeriv (unitRing_unique half) ((sg w hw).of_le (by exact_mod_cast le_top)) hw]
  refine (dilate_jet_apply (pull B) w hR j).trans ((mul_le_mul_of_nonneg_left (pull_jet B (R • w) j) (by positivity)).trans ?_)
  have nx := (plane_norm (R • w)).trans (nz hw).1
  have hx : ((R • w).re, (R • w).im) ∈ ball (0 : ℝ × ℝ) r₀ := mem_ball_zero_iff.mpr ((plane_norm _).trans_lt (nz hw).2)
  have base : 0 ≤ K * R ^ 2 := by positivity
  rcases j with _ | _ | j
  · rw [pow_zero, one_mul, norm_iteratedFDeriv_zero]
    refine (value hx).trans ?_
    calc _ ≤ K * (2 * R) * (2 * R) := by gcongr
      _ = _ := by ring
  · rw [zero_add, pow_one, norm_iteratedFDeriv_one]
    calc _ ≤ R * (K * (2 * R)) := mul_le_mul_of_nonneg_left ((slope hx).trans (mul_le_mul_of_nonneg_left nx hK)) hR.le
      _ ≤ _ := by nlinarith
  · calc _ ≤ R ^ 2 * K := mul_le_mul (pow_le_pow_of_le_one hR.le hR1 (by omega)) (h.jets _ (by omega) _ hx) (norm_nonneg _) (by positivity)
      _ ≤ _ := by nlinarith

/-- **The pregluing near a centre as a normal graph over the catenoid.** -/
theorem centre_height (half : Bool) {χ : ℂ → ℝ} (sχ : ContDiff ℝ ∞ χ) (χ1 : ∀ w, ‖w‖ ≤ 6 / 5 → χ w = 1) {r r₀ r₁ r₂ K : ℝ} {M N : ℕ → ℝ} (hr : 0 < r) (hr₀ : 0 < r₀) (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hM : ∀ n, 0 ≤ M n) (hN : ∀ n, 0 ≤ N n) (hK : 0 ≤ K) :
    ∃ ρ₀ C : ℝ, 0 < ρ₀ ∧ 0 ≤ C ∧ ∀ (T G : V → V) (B : ℝ × ℝ → ℝ) (a F : ℂ → ℝ) (R κ : ℝ), TubeBounds half T r M → TubeInverse half T G r₁ r₂ →
      (∀ n, ∀ j ≤ n, ∀ y ∈ tube half r₁, ‖iteratedFDerivWithin ℝ j G (tube half r₁) y‖ ≤ N n) → MapsTo (fun y => (T y).1) (tube half r) (side half) → MiddleJets r₀ K B →
      (∀ x : ℂ, (x, (0 : ℝ)) ∈ tube half r → ‖(T (x, 0)).1‖ < r₀ → (T (x, 0)).2 = pull B (T (x, 0)).1) → 0 < R → R ≤ ρ₀ → 0 < κ → κ ≤ ρ₀ → κ ^ 2 ≤ ρ₀ * R →
      ContDiffOn ℝ 3 a (unitRing half) → (∀ j ≤ 3, ∀ w ∈ unitRing half, ‖iteratedFDerivWithin ℝ j a (unitRing half) w‖ ≤ κ) →
      ContDiffOn ℝ 3 (fun w => F ((5 / 4 * R) • w)) (unitRing half) →
      (∀ j ≤ 3, ∀ w ∈ unitRing half, ‖iteratedFDerivWithin ℝ j (fun w => F ((5 / 4 * R) • w)) (unitRing half) w‖ ≤ κ) →
      ∃ (o : ℂ → ℝ) (ξ : ℂ → ℂ) (H : ℂ → ℝ), ContDiffOn ℝ 3 o (outerRing half) ∧
        (∀ w ∈ outerRing half, (∃ x ∈ side half, ‖x - R • w‖ ≤ R / 10 ∧ T (x, F x) = (R • w, o w)) ∧
          ∀ x ∈ side half, ‖x - R • w‖ ≤ R / 10 → (T (x, F x)).1 = R • w → (T (x, F x)).2 = o w) ∧
        let g := fun w => χ w * (pull B (R • w) + a w) + (1 - χ w) * o w
        ContinuousOn ξ (midRing half) ∧
        (∀ p ∈ midRing half, p + ξ p ∈ unitRing half ∧ ‖ξ p‖ ≤ C * (R + κ ^ 2 / R) ∧ T (R • p, H p) = (R • (p + ξ p), g (p + ξ p)) ∧
          ∀ x ∈ side half, ‖x - p‖ ≤ 1 / 10 → (G (R • x, g x)).1 = R • p → x = p + ξ p) ∧
        ContDiffOn ℝ 3 H (midRing half) ∧ (∀ j ≤ 3, ∀ p ∈ interior (midRing half), ‖iteratedFDeriv ℝ j H p‖ ≤ C * κ) ∧
        ∀ j ≤ 3, ∀ p ∈ midRing half, ‖iteratedFDerivWithin ℝ j H (midRing half) p‖ ≤ C * κ := by
  -- the common radius
  let q := min (min r r₀) (min 1 (1 / (M 2 + 1)))
  have M2 := hM 2
  have hq : 0 < q := by positivity
  have q1 : q ≤ r := (min_le_left _ _).trans (min_le_left _ _)
  have q2 : q ≤ r₀ := (min_le_left _ _).trans (min_le_right _ _)
  have q3 : q ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have q4 : M 2 * q ≤ 1 := by
    have h : q ≤ 1 / (M 2 + 1) := (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h
    nlinarith
  obtain ⟨ρ₁, C₁, hρ₁, hC₁, outer⟩ := outer_graph_height half hq hM hK
  obtain ⟨ρ₂, C₂, hρ₂, hC₂, blend⟩ := blended_height half sχ χ1 (r₂ := r₂) hq hr₁ hM hN hK
  let m := min ρ₁ 1
  have hm : 0 < m := lt_min hρ₁ one_pos
  let ρ₀ := min (min (min (ρ₁ / 2) (ρ₂ / (4 * K + 1) ^ 2)) (min (q / 32) (r₂ / 8))) (min (min ρ₂ (1 / 2)) (1 / (50 * (C₁ + 1))))
  have hρ₀ : 0 < ρ₀ := by positivity
  refine ⟨ρ₀, C₂ * (2 * (4 * K) ^ 2 + 2), hρ₀, by positivity, ?_⟩
  intro T G B a F R κ hT hG bG mT hB base hR hRρ hκ hκρ hκR ca ba cF bF
  have l := le_refl ρ₀
  simp only [ρ₀, le_min_iff] at l
  change (((ρ₀ ≤ _ ∧ ρ₀ ≤ _) ∧ ρ₀ ≤ _ ∧ ρ₀ ≤ _) ∧ (ρ₀ ≤ _ ∧ ρ₀ ≤ _) ∧ ρ₀ ≤ _) at l
  obtain ⟨⟨⟨l1, l2⟩, l3, l4⟩, ⟨l5, l6⟩, l7⟩ := l
  have hT' := hT.mono hq q1
  have mT' : MapsTo (fun y => (T y).1) (tube half q) (side half) := fun y hy => mT (tube_mono half q1 hy)
  have nT (y) (hy : y ∈ tube half q) : ‖T y‖ ≤ 2 * ‖y‖ := by
    have h1 := tube_second hT' hq M2 hy
    have h2 : M 2 * ‖y‖ ^ 2 ≤ ‖y‖ := by
      have : M 2 * ‖y‖ ≤ 1 := (mul_le_mul_of_nonneg_left (mem_ball_zero_iff.mp hy.2).le M2).trans q4
      calc M 2 * ‖y‖ ^ 2 = M 2 * ‖y‖ * ‖y‖ := by ring
        _ ≤ 1 * ‖y‖ := mul_le_mul_of_nonneg_right this (norm_nonneg _)
        _ = _ := one_mul _
    have h3 := norm_le_norm_add_norm_sub y (T y)
    rw [norm_sub_rev] at h3
    linarith
  have zero_norm (x : ℂ) : ‖((x, 0) : V)‖ = ‖x‖ := by rw [Prod.norm_def, norm_zero]; exact max_eq_left (norm_nonneg _)
  have zB (x : ℂ) (hx : (x, (0 : ℝ)) ∈ tube half (q / 4)) : (T (x, 0)).2 = pull B (T (x, 0)).1 := by
    have hx' : (x, (0 : ℝ)) ∈ tube half q := tube_mono half (by linarith) hx
    refine base x (tube_mono half q1 hx') ?_
    have := (norm_fst_le _).trans (nT _ hx')
    have h2 := mem_ball_zero_iff.mp hx.2
    linarith
  obtain ⟨sB, bB⟩ := hB.within q2 half
  -- the points of the base over the ring
  have zG (w) (hw : w ∈ unitRing half) : (G (R • w, pull B (R • w))).2 = 0 := by
    have w1 := hw.2.1
    have w2 := hw.2.2
    have hR₂ : 0 < ‖w‖ * R := by have : 0 < ‖w‖ := by linarith
                                 positivity
    have R₂1 : ‖w‖ * R ≤ 2 * R := mul_le_mul_of_nonneg_right w2.le hR.le
    have m1 : m ≤ 1 := min_le_right _ _
    have m2 : m ≤ ρ₁ := min_le_left _ _
    let κ₂ := ‖w‖ * R * m
    have hκ₂ : 0 < κ₂ := by positivity
    have k1 : κ₂ ≤ m := mul_le_of_le_one_left hm.le (by linarith)
    have k2 : κ₂ ^ 2 ≤ ρ₁ * (‖w‖ * R) := by
      calc κ₂ ^ 2 = κ₂ * m * (‖w‖ * R) := by simp only [κ₂]; ring
        _ ≤ ρ₁ * (‖w‖ * R) := mul_le_mul_of_nonneg_right ((mul_le_of_le_one_left hm.le (k1.trans m1)).trans m2) hR₂.le
    obtain ⟨ξ, H, -, h2, -⟩ := outer T (pull B) (fun _ => 0) (‖w‖ * R) κ₂ hT' mT' nT sB bB zB hR₂ (by linarith) hκ₂ (k1.trans m2) k2 contDiffOn_const fun j _ y _ => by
      rw [iteratedFDerivWithin_fun_zero]; simp only [Pi.zero_apply, norm_zero]; exact hκ₂.le
    let p : ℂ := ‖w‖⁻¹ • w
    have np : ‖p‖ = 1 := by simp only [p]; rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (by linarith)]
    have hp : p ∈ midRing half := ⟨by simp only [p]; rw [Complex.real_smul]; exact side_smul (by positivity) hw.1, by rw [np]; norm_num, by rw [np]; norm_num⟩
    have ep : (‖w‖ * R) • p = R • w := by simp only [p]; rw [smul_smul]; congr 1; field_simp
    obtain ⟨u1, -, u3, -⟩ := h2 p hp
    rw [ep] at u3
    have nx : ‖(‖w‖ * R) • (p + ξ p)‖ < 4 * R := by
      rw [norm_smul, Real.norm_of_nonneg hR₂.le]
      calc _ < ‖w‖ * R * 2 := mul_lt_mul_of_pos_left u1.2.2 hR₂
        _ ≤ _ := by linarith
    have sx : (‖w‖ * R) • (p + ξ p) ∈ side half := by rw [Complex.real_smul]; exact side_smul hR₂.le u1.1
    have t1 : (((‖w‖ * R) • (p + ξ p), 0) : V) ∈ tube half (q / 4) := ⟨⟨sx, mem_univ _⟩, mem_ball_zero_iff.mpr (by rw [zero_norm]; linarith)⟩
    have t2 : (((‖w‖ * R) • (p + ξ p), 0) : V) ∈ tube half r₂ := ⟨⟨sx, mem_univ _⟩, mem_ball_zero_iff.mpr (by rw [zero_norm]; linarith)⟩
    have e1 := zB _ t1
    have e2 : T ((‖w‖ * R) • (p + ξ p), 0) = (R • w, pull B (R • w)) := by
      have f1 : (T ((‖w‖ * R) • (p + ξ p), 0)).1 = R • w := congrArg Prod.fst u3
      rw [f1] at e1
      exact Prod.ext f1 e1
    rw [← e2, (hG.left _ t2).2.1]
  -- the outer sheet
  have R1 : 0 < 5 / 4 * R := by positivity
  obtain ⟨ξ₁, H₁, -, d2, d3, -⟩ := outer T (pull B) (fun w => F ((5 / 4 * R) • w)) (5 / 4 * R) κ hT' mT' nT sB bB zB R1 (by linarith) hκ (by linarith) (by nlinarith) cF bF
  have mO (w) (hw : w ∈ outerRing half) : (4 / 5 : ℝ) • w ∈ midRing half := by
    refine ⟨by rw [Complex.real_smul]; exact side_smul (by norm_num) hw.1, ?_⟩
    have n : ‖(4 / 5 : ℝ) • w‖ = 4 / 5 * ‖w‖ := by rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    have h1 := hw.2.1
    have h2 := hw.2.2
    change 13 / 20 < ‖(4 / 5 : ℝ) • w‖ ∧ ‖(4 / 5 : ℝ) • w‖ < 37 / 20
    rw [n]; constructor <;> linarith
  have k1 (w : ℂ) : (5 / 4 * R) • ((4 / 5 : ℝ) • w) = R • w := by rw [smul_smul]; congr 1; ring
  let o : ℂ → ℝ := fun w => pull B (R • w) + H₁ ((4 / 5 : ℝ) • w)
  have small : C₁ * (5 / 4 * R + κ ^ 2 / (5 / 4 * R)) ≤ 2 / 25 := by
    have h1 : κ ^ 2 / (5 / 4 * R) ≤ ρ₀ := by rw [div_le_iff₀ R1]; nlinarith
    have h2 : 50 * (C₁ + 1) * ρ₀ ≤ 1 := by rw [le_div_iff₀ (by positivity)] at l7; linarith
    have h3 : C₁ * (5 / 4 * R + κ ^ 2 / (5 / 4 * R)) ≤ C₁ * (9 / 4 * ρ₀) := mul_le_mul_of_nonneg_left (by linarith) hC₁
    nlinarith
  have ho (w) (hw : w ∈ outerRing half) : (∃ x ∈ side half, ‖x - R • w‖ ≤ R / 10 ∧ T (x, F x) = (R • w, o w)) ∧
      ∀ x ∈ side half, ‖x - R • w‖ ≤ R / 10 → (T (x, F x)).1 = R • w → (T (x, F x)).2 = o w := by
    obtain ⟨e0, e1, e2, e3⟩ := d2 _ (mO w hw)
    rw [k1] at e2
    refine ⟨⟨_, by rw [Complex.real_smul]; exact side_smul R1.le e0.1, ?_, e2⟩, fun x hx hd he => ?_⟩
    · rw [smul_add, k1, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg R1.le]
      calc _ ≤ 5 / 4 * R * (2 / 25) := mul_le_mul_of_nonneg_left (e1.trans small) R1.le
        _ = _ := by ring
    · let y : ℂ := (5 / 4 * R)⁻¹ • x
      have k2 : (5 / 4 * R) • y = x := by simp only [y]; rw [smul_smul, mul_inv_cancel₀ R1.ne', one_smul]
      have hy : y ∈ side half := by simp only [y]; rw [Complex.real_smul]; exact side_smul (by positivity) hx
      have dy : ‖y - (4 / 5 : ℝ) • w‖ ≤ 1 / 10 := by
        have : (5 / 4 * R) • (y - (4 / 5 : ℝ) • w) = x - R • w := by rw [smul_sub, k2, k1]
        have n := congrArg norm this
        rw [norm_smul, Real.norm_of_nonneg R1.le] at n
        have : 5 / 4 * R * ‖y - (4 / 5 : ℝ) • w‖ ≤ R / 10 := by rw [n]; exact hd
        by_contra hc
        have := mul_lt_mul_of_pos_left (not_le.mp hc) R1
        linarith
      have := e3 y hy dy (by rw [k2, he, k1])
      rw [← this, k2] at e2
      exact congrArg Prod.snd e2
  -- the interpolation
  have R11 : R ≤ 1 := by linarith
  obtain ⟨cb, bb⟩ := hB.ring hK hR R11 (by linarith) half
  let μ := 4 * K * R ^ 2
  have hμ : 0 ≤ μ := by positivity
  have l2' : (4 * K + 1) ^ 2 * ρ₀ ≤ ρ₂ := by rw [le_div_iff₀ (by positivity)] at l2; linarith
  have R2 : R ^ 2 ≤ R := by nlinarith
  have hμ1 : μ ≤ (4 * K + 1) ^ 2 * ρ₀ := by
    calc μ ≤ 4 * K * ρ₀ := mul_le_mul_of_nonneg_left (R2.trans hRρ) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right (by nlinarith) hρ₀.le
  have hμ2 : μ ^ 2 ≤ ρ₂ * R := by
    calc μ ^ 2 = (4 * K) ^ 2 * R ^ 2 * R * R := by simp only [μ]; ring
      _ ≤ (4 * K) ^ 2 * 1 * ρ₀ * R := by gcongr; linarith
      _ ≤ (4 * K + 1) ^ 2 * ρ₀ * R := by rw [mul_one]; gcongr; linarith
      _ ≤ _ := mul_le_mul_of_nonneg_right l2' hR.le
  obtain ⟨ξ, H, c1, c2, c3, c4, c5⟩ := blend T G (pull B) a F o (fun w => χ w * (pull B (R • w) + a w) + (1 - χ w) * o w) R μ κ hT' hG bG mT' nT sB bB zB zG hR (hRρ.trans l5) hμ (hμ1.trans l2') hμ2
    hκ (hκρ.trans l5) (hκR.trans (mul_le_mul_of_nonneg_right l5 hR.le)) cb bb ca ba cF bF (fun w hw => (ho w hw).1) fun _ _ => rfl
  have cc : C₂ * κ ≤ C₂ * (2 * (4 * K) ^ 2 + 2) * κ := by
    refine mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hC₂ ?_) hκ.le
    nlinarith [sq_nonneg (4 * K)]
  have so : ContDiffOn ℝ 3 o (outerRing half) := by
    have m : ContDiffOn ℝ 3 (fun w : ℂ => (4 / 5 : ℝ) • w) (outerRing half) := (contDiff_id.const_smul (4 / 5 : ℝ)).contDiffOn
    exact (cb.mono fun w hw => ⟨hw.1, by linarith [hw.2.1], hw.2.2⟩).add (d3.comp m mO)
  refine ⟨o, ξ, H, so, ho, c1, fun p hp => ?_, c3, fun j hj p hp => (c4 j hj p hp).trans cc, fun j hj p hp => (c5 j hj p hp).trans cc⟩
  obtain ⟨b1, b2, b3, b4⟩ := c2 p hp
  refine ⟨b1, b2.trans ?_, b3, b4⟩
  rw [mul_assoc C₂]
  refine mul_le_mul_of_nonneg_left ?_ hC₂
  have k3 : (μ + κ) ^ 2 / R ≤ 2 * (4 * K) ^ 2 * R + 2 * (κ ^ 2 / R) := by
    rw [div_le_iff₀ hR]
    have e : (2 * (4 * K) ^ 2 * R + 2 * (κ ^ 2 / R)) * R = 2 * (4 * K) ^ 2 * R ^ 2 + 2 * κ ^ 2 := by field_simp
    rw [e]
    have h1 : μ ^ 2 ≤ (4 * K) ^ 2 * R ^ 2 := by
      calc μ ^ 2 = (4 * K) ^ 2 * R ^ 2 * R ^ 2 := by simp only [μ]; ring
        _ ≤ _ := mul_le_of_le_one_right (by positivity) (R2.trans R11)
    nlinarith [sq_nonneg (μ - κ)]
  have k4 : 0 ≤ κ ^ 2 / R := by positivity
  have k5 : 0 ≤ 2 * (4 * K) ^ 2 * (κ ^ 2 / R) := by positivity
  nlinarith


end Steklov.Realization.Analytic.Collar
