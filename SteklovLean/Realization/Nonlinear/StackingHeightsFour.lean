module

public import SteklovLean.Realization.Analytic.MarkBase
public import SteklovLean.Realization.Analytic.MiddleBase
public import SteklovLean.Realization.Analytic.RecentredCentre
public import SteklovLean.Realization.Analytic.RecentredEdge
public import SteklovLean.Realization.Analytic.RecentredHeight
public import SteklovLean.Realization.Analytic.StackingCentre
public import SteklovLean.Realization.Analytic.StackingCut
public import SteklovLean.Realization.Analytic.StackingGapRing
public import SteklovLean.Realization.Analytic.StackingNeumann
public import SteklovLean.Realization.Finite.InitialStackLocal
public import SteklovLean.Realization.Nonlinear.CentreHeightsFour

/-! This module is a part of a module of the full development: only the declarations needed for the main theorem are kept.
A name mentioned in a comment below and not declared in this repository belongs to the full development. -/
@[expose] public section

/-! **The stacking near its marks as a normal graph over the critical catenoid, through order four**, for lem:nonlinear in the collars. These are the lemmas behind `stacking_centre_height` of the full development
(the recentred heights, the middle graph, the gap and the sheets on rings), stated there through order three, with the same proofs. -/
noncomputable section
open Set Metric Filter Topology Function
open scoped ContDiff
open SteklovLean.Realization.Finite.AnnulusGraph hiding tube
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.BridgeTail
open SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.InitialError SteklovLean.Realization.Finite.ForceBallField
open SteklovLean.Realization.Finite.StackOuter hiding planeC
namespace Steklov.Realization.Nonlinear
open Analytic Analytic.Jets Analytic.Collar
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option autoImplicit false

local notation "V" => ℂ × ℝ
local notation "Par" => ℝ × ℝ
local notation "Pl" => ℝ × ℝ
local notation "T₀" => Real.artanh (4 / 5 : ℝ)

theorem jets_add_four {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] {f g : ℂ → G} {w : ℂ} {a b : ℝ} (cf : ContDiffAt ℝ 4 f w) (cg : ContDiffAt ℝ 4 g w)
    (bf : ∀ j ≤ 4, ‖iteratedFDeriv ℝ j f w‖ ≤ a) (bg : ∀ j ≤ 4, ‖iteratedFDeriv ℝ j g w‖ ≤ b) : ∀ j ≤ 4, ‖iteratedFDeriv ℝ j (fun w => f w + g w) w‖ ≤ a + b := fun j hj => by
  have cj : (j : WithTop ℕ∞) ≤ 4 := by exact_mod_cast hj
  have e : iteratedFDeriv ℝ j (fun w => f w + g w) w = iteratedFDeriv ℝ j f w + iteratedFDeriv ℝ j g w := iteratedFDeriv_add_apply (cf.of_le cj) (cg.of_le cj)
  rw [e]
  exact (norm_add_le _ _).trans (add_le_add (bf j hj) (bg j hj))

theorem recentre_graph_four {r₁ : ℝ} (hr₁ : 0 < r₁) : ∃ s C : ℝ, 0 < s ∧ s ≤ 1 ∧ 0 ≤ C ∧ (∀ (q : Par) (y : V), ‖q‖ < s → ‖y‖ < s → (q, y) ∈ recentreOpen ∧ recentre q y ∈ ball (0 : V) r₁) ∧
    ∀ (q : Par) (ν : ℝ) (y : ℂ → V) (w : ℂ), ‖q‖ ≤ ν → 0 < ν → ν < s → ‖y w‖ < s → ContDiffAt ℝ 4 y w → (∀ j, 1 ≤ j → j ≤ 4 → ‖iteratedFDeriv ℝ j y w‖ ≤ 1) →
      ContDiffAt ℝ 4 (fun w => recentre q (y w) - y w) w ∧ ∀ j ≤ 4, ‖iteratedFDeriv ℝ j (fun w => recentre q (y w) - y w) w‖ ≤ C * ν := by
  obtain ⟨oO, sO, zO⟩ := recentre_joint
  let F : Par × V → V := fun z => recentre z.1 z.2
  have F0 : F (0, 0) = 0 := recentre_id (by rw [map_zero]; simp [sphereChartDenom])
  have oO' : IsOpen (recentreOpen ∩ F ⁻¹' ball 0 r₁) := sO.continuousOn.isOpen_inter_preimage oO isOpen_ball
  obtain ⟨t, ht, sub⟩ := Metric.isOpen_iff.mp oO' (0, 0) ⟨zO, by change F (0, 0) ∈ ball (0 : V) r₁; rw [F0]; exact mem_ball_self hr₁⟩
  let s := min (t / 2) 1
  have hs : 0 < s := by positivity
  have st : s < t := (min_le_left _ _).trans_lt (by linarith)
  have mem (z : Par × V) (hz : z ∈ closedBall (0 : Par × V) s) : z ∈ recentreOpen ∩ F ⁻¹' ball 0 r₁ := sub (closedBall_subset_ball st hz)
  obtain ⟨D, hD, jets⟩ := compact_jets (isCompact_closedBall (0 : Par × V) s) (fun z hz => sO.contDiffAt (oO.mem_nhds (mem z hz).1)) 5
  obtain ⟨C, hC, diff⟩ := jet_difference_four (X := ℂ) (Y := Par × V) (H := V) (zero_le_one.trans hD) (le_refl (1 : ℝ))
  have pair (q : Par) (y : V) (hq : ‖q‖ < s) (hy : ‖y‖ < s) : (q, y) ∈ ball (0 : Par × V) s := mem_ball_zero_iff.mpr (max_lt hq hy)
  refine ⟨s, C, hs, min_le_right _ _, hC, fun q y hq hy => mem _ (ball_subset_closedBall (pair q y hq hy)), fun q ν y w hq hν hνs hy cy bj => ?_⟩
  have z0 : ‖(0 : Par)‖ < s := by rw [norm_zero]; exact hs
  obtain ⟨d1, d2⟩ := diff (ball 0 s) F (fun w => ((0 : Par), y w)) (fun _ => (q, (0 : V))) w ν isOpen_ball (convex_ball _ _) (ball_subset_ball (min_le_right _ _))
    (fun z hz => ((sO.contDiffAt (oO.mem_nhds (mem z (ball_subset_closedBall hz)).1)).of_le (WithTop.coe_le_coe.mpr (le_top : ((5 : ℕ) : ℕ∞) ≤ ⊤))).contDiffWithinAt)
    (fun j hj z hz => jets j hj z (ball_subset_closedBall hz)) hν (hνs.le.trans (min_le_right _ _)) (pair _ _ z0 hy) (by
      rw [Prod.mk_add_mk, zero_add, add_zero]; exact pair _ _ (hq.trans_lt hνs) hy) (contDiffAt_const.prodMk cy) contDiffAt_const
    (jets_prod_four contDiffAt_const cy (fun j h1 _ => by
      have : iteratedFDeriv ℝ j (fun _ : ℂ => (0 : Par)) w = 0 := by simp
      rw [this, norm_zero]; exact zero_le_one) bj) (fun j _ => by
      rcases Nat.eq_zero_or_pos j with rfl | h
      · rw [norm_iteratedFDeriv_zero]
        exact max_le hq (by rw [norm_zero]; exact hν.le)
      · rw [iteratedFDeriv_const_of_ne (by omega), Pi.zero_apply, norm_zero]; exact hν.le)
  have ev : (fun w => recentre q (y w) - y w) =ᶠ[𝓝 w] fun w => F ((0, y w) + (q, 0)) - F (0, y w) := by
    filter_upwards [cy.continuousAt.norm.eventually_lt continuousAt_const hy] with x hx
    have h := (mem _ (ball_subset_closedBall (pair 0 (y x) z0 hx))).1.1
    simp only [F, Prod.mk_add_mk, zero_add, add_zero]
    rw [recentre_id h]
  exact ⟨d1.congr_of_eventuallyEq ev, fun j hj => by rw [(ev.iteratedFDeriv ℝ j).eq_of_nhds]; exact d2 j hj⟩

theorem recentred_height_four {r₁ N : ℝ} (hr₁ : 0 < r₁) (hN : 0 ≤ N) :
    ∃ ρ₀ C : ℝ, 0 < ρ₀ ∧ 0 ≤ C ∧ ∀ (T G : V → V) (r₂ : ℝ), TubeInverse true T G r₁ r₂ → (∀ j ≤ 5, ∀ y ∈ tube true r₁, ‖iteratedFDerivWithin ℝ j G (tube true r₁) y‖ ≤ N) →
      ∀ (q : Par) (R μ κ ν : ℝ) (g b : ℂ → ℝ), ‖q‖ ≤ ν → 0 < ν → 0 < R → R ≤ ρ₀ → 0 ≤ μ → μ ≤ ρ₀ → μ ^ 2 ≤ ρ₀ * R → ν ≤ ρ₀ * R → 0 < κ → κ ≤ ρ₀ →
      ContDiffOn ℝ 4 g (unitRing true) → (∀ j ≤ 4, ∀ w ∈ unitRing true, ‖iteratedFDerivWithin ℝ j g (unitRing true) w‖ ≤ μ) →
      ContDiffOn ℝ 4 b (interior (unitRing true)) → (∀ j ≤ 4, ∀ w ∈ interior (unitRing true), ‖iteratedFDeriv ℝ j b w‖ ≤ μ) →
      (∀ j ≤ 4, ∀ w ∈ interior (unitRing true), ‖iteratedFDeriv ℝ j (fun w => g w - b w) w‖ ≤ κ) → (∀ w ∈ interior (unitRing true), (G (R • w, b w)).2 = 0) →
      ∃ (ξ : ℂ → ℂ) (H : ℂ → ℝ), ContinuousOn ξ (midRing true) ∧
        (∀ p ∈ midRing true, p + ξ p ∈ unitRing true ∧ (q, (R • (p + ξ p), g (p + ξ p))) ∈ recentreOpen ∧ ‖ξ p‖ ≤ C * (R + μ ^ 2 / R + ν / R) ∧
          T (R • p, H p) = recentre q (R • (p + ξ p), g (p + ξ p)) ∧ ∀ x ∈ side true, ‖x - p‖ ≤ 1 / 10 → (G (recentre q (R • x, g x))).1 = R • p → x = p + ξ p) ∧
        ContDiffOn ℝ 4 H (midRing true) ∧ ∀ j ≤ 4, ∀ p ∈ midRing true, ‖iteratedFDerivWithin ℝ j H (midRing true) p‖ ≤ C * (κ + ν) := by
  let r := min r₁ 1
  have hr : 0 < r := lt_min hr₁ one_pos
  have r1 : r ≤ 1 := min_le_right _ _
  have rr : r ≤ r₁ := min_le_left _ _
  obtain ⟨s, C₀, hs, hs1, hC₀, near, rec⟩ := recentre_graph_four hr
  obtain ⟨ρ₁, C₁, hρ₁, hC₁, size⟩ := cutShift_bound_four true 4 (by norm_num) hr hN
  obtain ⟨C₂, hC₂, diff⟩ := jet_difference_four (X := ℂ) (Y := V) (H := V) hN (le_refl (1 : ℝ))
  obtain ⟨C₃, hC₃, height⟩ := tube_ring_height_four
  let L := 1 + C₀
  let E := C₁ + C₂ * L
  have hL : 1 ≤ L := le_add_of_nonneg_right hC₀
  have hE : 0 ≤ E := by positivity
  let ρ₀ := min (min (min ρ₁ 1) (min (s / 4) (r / 4))) (min (1 / (2 * L)) (1 / (120 * (E + 1))))
  have hρ₀ : 0 < ρ₀ := by positivity
  refine ⟨ρ₀, E + C₃ * (C₂ * L), hρ₀, by positivity, ?_⟩
  intro T G r₂ hG bG q R μ κ ν g b hq hν hR hRρ hμ hμρ hμR hνR hκ hκρ sg bg sb bb bd zb
  have l := le_refl ρ₀
  simp only [ρ₀, le_min_iff] at l
  change (((ρ₀ ≤ _ ∧ ρ₀ ≤ _) ∧ ρ₀ ≤ _ ∧ ρ₀ ≤ _) ∧ ρ₀ ≤ _ ∧ ρ₀ ≤ _) at l
  obtain ⟨⟨⟨l1, l2⟩, l3, l4⟩, l5, l6⟩ := l
  have νρ : ν ≤ ρ₀ := hνR.trans (mul_le_of_le_one_right hρ₀.le (hRρ.trans l2))
  have νs : ν < s := by linarith
  have uT := tube_unique true r
  have uR := unitRing_unique true
  have hr' : tube true r ⊆ tube true r₁ := tube_mono true rr
  have eT : tube true r = tube true r₁ ∩ ball 0 r := by
    rw [tube, tube, inter_assoc, inter_eq_self_of_subset_right (ball_subset_ball rr)]
  have sG : ContDiffOn ℝ ∞ G (tube true r) := hG.smooth.mono hr'
  have bG : ∀ j ≤ 5, ∀ y ∈ tube true r, ‖iteratedFDerivWithin ℝ j G (tube true r) y‖ ≤ N := fun j hj y hy => by
    rw [eT, iteratedFDerivWithin_inter_open isOpen_ball hy.2]; exact bG j hj y (hr' hy)
  let P : V → ℂ := fun y => (G y).1
  have sP : ContDiffOn ℝ ∞ P (tube true r) := contDiff_fst.comp_contDiffOn sG
  have bP : ∀ j ≤ 4, ∀ y ∈ tube true r, ‖iteratedFDerivWithin ℝ j P (tube true r) y‖ ≤ N := fun j hj y hy => by
    have h := (ContinuousLinearMap.fst ℝ ℂ ℝ).norm_iteratedFDerivWithin_comp_left ((sG y hy).of_le (by exact_mod_cast le_top : (j : WithTop ℕ∞) ≤ ∞)) uT hy (n := j) le_rfl
    exact (h.trans (mul_le_of_le_one_left (norm_nonneg _) (ContinuousLinearMap.norm_fst_le _ _ _))).trans (bG j (by omega) y hy)
  have dP : fderivWithin ℝ P (tube true r) 0 = ContinuousLinearMap.fst ℝ ℂ ℝ := by
    rw [eT, fderivWithin_inter (isOpen_ball.mem_nhds (mem_ball_self hr))]; exact hG.deriv
  obtain ⟨mT, sc, bc⟩ := size P R μ g (contDiffOn_infty.mp sP (4)) bP (by simp [P, hG.zero]) dP hR (hRρ.trans l1) hμ (hμρ.trans l1) sg bg
  -- the surface in the chart of the base
  let Y : ℂ → V := fun w => (R • w, g w)
  let Z : ℂ → V := fun w => recentre q (Y w)
  have side_up {w : ℂ} (hw : 0 ≤ w.re) : 0 ≤ (R • w).re := by rw [Complex.smul_re, smul_eq_mul]; exact mul_nonneg hR.le hw
  have g0 (w) (hw : w ∈ unitRing true) : |g w| ≤ μ := by simpa using bg 0 (by norm_num) w hw
  have nY (w) (hw : w ∈ unitRing true) (t : ℝ) (ht : |t| ≤ μ) : ‖((R • w, t) : V)‖ < s ∧ ‖((R • w, t) : V)‖ < r := by
    have h1 : ‖R • w‖ < 2 * R := by rw [norm_smul, Real.norm_of_nonneg hR.le]; linarith [mul_lt_mul_of_pos_left hw.2.2 hR]
    exact ⟨max_lt (by change ‖R • w‖ < s; linarith) (ht.trans_lt (by linarith)), max_lt (by change ‖R • w‖ < r; linarith) (ht.trans_lt (by linarith))⟩
  have mR (w) (hw : w ∈ unitRing true) : (q, Y w) ∈ recentreOpen := (near q _ (hq.trans_lt νs) (nY w hw _ (g0 w hw)).1).1
  have mZ (w) (hw : w ∈ unitRing true) : Z w ∈ tube true r :=
    ⟨⟨(recentre_edge (mR w hw)).1 (side_up hw.1), mem_univ _⟩, (near q _ (hq.trans_lt νs) (nY w hw _ (g0 w hw)).1).2⟩
  have sY : ContDiffOn ℝ 4 Y (unitRing true) := (contDiffOn_id.const_smul R).prodMk sg
  have sZ : ContDiffOn ℝ 4 Z (unitRing true) := by
    have h : ContDiffOn ℝ 4 (fun w => (q, Y w)) (unitRing true) := contDiffOn_const.prodMk sY
    have h' : ContDiffOn ℝ 4 (fun z : Par × V => recentre z.1 z.2) recentreOpen := contDiffOn_infty.mp recentre_joint.2.1 4
    exact ContDiffOn.comp (g := fun z : Par × V => recentre z.1 z.2) (f := fun w => (q, Y w)) (t := recentreOpen) h' h mR
  -- interior points
  let O := interior (tube true r)
  have cO : Convex ℝ O := (tube_convex true r).interior
  have inO {y : V} (h0 : 0 < y.1.re) (h1 : ‖y‖ < r) : y ∈ O := by
    refine mem_interior.mpr ⟨{y : V | 0 < y.1.re} ∩ ball 0 r, fun z hz => ⟨⟨(le_of_lt hz.1 : 0 ≤ z.1.re), mem_univ _⟩, hz.2⟩, ?_, h0, mem_ball_zero_iff.mpr h1⟩
    exact (isOpen_lt continuous_const (Complex.continuous_re.comp continuous_fst)).inter isOpen_ball
  have pos {w : ℂ} (hw : w ∈ interior (unitRing true)) : 0 < w.re := by
    have h : w ∈ interior (side true) := interior_mono inter_subset_left hw
    have e : interior (side true) = {z : ℂ | 0 < z.re} := Complex.interior_setOfPred_le_re 0
    rw [e] at h; exact h
  have Rpos {w : ℂ} (hw : w ∈ interior (unitRing true)) : 0 < (R • w).re := by rw [Complex.smul_re, smul_eq_mul]; exact mul_pos hR (pos hw)
  have yO (w) (hw : w ∈ interior (unitRing true)) (t : ℝ) (ht : |t| ≤ μ) : ((R • w, t) : V) ∈ O := inO (Rpos hw) (nY w (interior_subset hw) t ht).2
  have zO (w) (hw : w ∈ interior (unitRing true)) : Z w ∈ O := inO (recentre_pos (mR w (interior_subset hw)) (Rpos hw)) (mem_ball_zero_iff.mp (mZ w (interior_subset hw)).2)
  have sGO : ContDiffOn ℝ 5 G O := (contDiffOn_infty.mp sG 5).mono interior_subset
  have bGO : ∀ j ≤ 5, ∀ y ∈ O, ‖iteratedFDeriv ℝ j G y‖ ≤ N := fun j hj y hy => by
    rw [← iteratedFDerivWithin_eq_iteratedFDeriv uT ((sG.contDiffAt (mem_interior_iff_mem_nhds.mp hy)).of_le (by exact_mod_cast le_top)) (interior_subset hy)]
    exact bG j (by omega) y (interior_subset hy)
  have cR (w : ℂ) : ContDiffAt ℝ 4 (fun w : ℂ => R • w) w := contDiffAt_id.const_smul R
  have aj (w : ℂ) (j : ℕ) (h1 : 1 ≤ j) : ‖iteratedFDeriv ℝ j (fun w : ℂ => R • w) w‖ ≤ 1 := by
    have nL : ‖R • ContinuousLinearMap.id ℝ ℂ‖ ≤ 1 := by
      rw [norm_smul, Real.norm_of_nonneg hR.le]
      exact (mul_le_mul (hRρ.trans l2) ContinuousLinearMap.norm_id_le (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
    have := affine_jets_one (R • ContinuousLinearMap.id ℝ ℂ) nL 0 w j h1
    simpa only [zero_add, _root_.smul_apply, ContinuousLinearMap.id_apply] using this
  have cg {w} (hw : w ∈ interior (unitRing true)) : ContDiffAt ℝ 4 g w := sg.contDiffAt (mem_interior_iff_mem_nhds.mp hw)
  have bg' {w} (hw : w ∈ interior (unitRing true)) (j) (hj : j ≤ 4) : ‖iteratedFDeriv ℝ j g w‖ ≤ μ := by
    rw [← iteratedFDerivWithin_eq_iteratedFDeriv uR ((cg hw).of_le (by exact_mod_cast hj)) (interior_subset hw)]
    exact bg j hj w (interior_subset hw)
  have μ1 : μ ≤ 1 := hμρ.trans l2
  have cY {w} (hw : w ∈ interior (unitRing true)) : ContDiffAt ℝ 4 Y w := (cR w).prodMk (cg hw)
  have move {w} (hw : w ∈ interior (unitRing true)) : ContDiffAt ℝ 4 (fun w => Z w - Y w) w ∧ ∀ j ≤ 4, ‖iteratedFDeriv ℝ j (fun w => Z w - Y w) w‖ ≤ C₀ * ν :=
    rec q ν Y w hq hν νs (nY w (interior_subset hw) _ (g0 w (interior_subset hw))).1 (cY hw)
      (jets_prod_four (cR w) (cg hw) (fun j h1 _ => aj w j h1) fun j _ hj => (bg' hw j hj).trans μ1)
  have Lν : L * ν ≤ 1 := by
    rw [le_div_iff₀ (by positivity)] at l5
    calc L * ν ≤ L * ρ₀ := mul_le_mul_of_nonneg_left νρ (by linarith)
      _ ≤ 1 := by linarith
  -- the base points
  let ψ : ℂ → ℂ := fun w => R⁻¹ • P (Z w) - w
  have p1 (w) (hw : w ∈ interior (unitRing true)) : ContDiffAt ℝ 4 (fun w => G (Z w) - G (Y w)) w ∧ ∀ j ≤ 4, ‖iteratedFDeriv ℝ j (fun w => G (Z w) - G (Y w)) w‖ ≤ C₂ * (L * ν) := by
    obtain ⟨m1, m2⟩ := move hw
    have ez (x : ℂ) : Y x + (Z x - Y x) = Z x := add_sub_cancel _ _
    have := diff O G Y (fun w => Z w - Y w) w (L * ν) isOpen_interior cO (fun y hy => ball_subset_ball r1 (interior_subset hy).2) sGO bGO (by positivity) Lν
      (yO w hw _ (g0 w (interior_subset hw))) (by rw [ez]; exact zO w hw) (cY hw) m1
      (jets_prod_four (cR w) (cg hw) (fun j h1 _ => aj w j h1) fun j _ hj => (bg' hw j hj).trans μ1) fun j hj => (m2 j hj).trans (mul_le_mul_of_nonneg_right (by simp only [L]; linarith) hν.le)
    simpa only [ez] using this
  let ε := E * (R + μ ^ 2 / R + ν / R)
  have t0 : 0 ≤ R + μ ^ 2 / R + ν / R := by positivity
  have hε : 0 ≤ ε := by positivity
  have hε1 : ε ≤ 1 / 40 := by
    have h1 : μ ^ 2 / R ≤ ρ₀ := (div_le_iff₀ hR).mpr hμR
    have h2 : ν / R ≤ ρ₀ := (div_le_iff₀ hR).mpr hνR
    rw [le_div_iff₀ (by positivity)] at l6
    calc ε ≤ (E + 1) * (ρ₀ + ρ₀ + ρ₀) := mul_le_mul (by linarith) (by linarith) t0 (by positivity)
      _ ≤ 1 / 40 := by linarith
  have oU : IsOpen {w : ℂ | 1 / 2 < ‖w‖ ∧ ‖w‖ < 2} := ring_open
  have sψ : ContDiffOn ℝ 4 ψ (unitRing true) := (((contDiffOn_infty.mp sP 4).comp sZ mZ).const_smul R⁻¹).sub contDiffOn_id
  have bψ : ∀ j ≤ 4, ∀ x ∈ unitRing true, ‖iteratedFDerivWithin ℝ j ψ (unitRing true) x‖ ≤ ε := by
    refine within_of_interior (n := 4) uR (side_closure true oU) sψ fun j hj w hw => ?_
    have nw := mem_interior_iff_mem_nhds.mp hw
    obtain ⟨c1, c2⟩ := p1 w hw
    have cj : (j : WithTop ℕ∞) ≤ 4 := by exact_mod_cast hj
    let L₁ : V →L[ℝ] ℂ := R⁻¹ • ContinuousLinearMap.fst ℝ ℂ ℝ
    have nL₁ : ‖L₁‖ ≤ R⁻¹ := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      exact mul_le_of_le_one_right (by positivity) (ContinuousLinearMap.norm_fst_le _ _ _)
    have cs : ContDiffAt ℝ 4 (cutShift P R g) w := sc.contDiffAt nw
    have eψ : ψ = fun w => R⁻¹ • cutShift P R g w + L₁ (G (Z w) - G (Y w)) := by
      funext w
      change R⁻¹ • P (Z w) - w = R⁻¹ • (P (R • w, g w) - R • w) + R⁻¹ • (G (Z w) - G (R • w, g w)).1
      rw [← smul_add, Prod.fst_sub]
      change _ = R⁻¹ • (P (R • w, g w) - R • w + (P (Z w) - P (R • w, g w)))
      rw [show P (R • w, g w) - R • w + (P (Z w) - P (R • w, g w)) = P (Z w) - R • w by abel, smul_sub, smul_smul, inv_mul_cancel₀ hR.ne', one_smul]
    have f1 : ‖iteratedFDeriv ℝ j (fun w => R⁻¹ • cutShift P R g w) w‖ ≤ C₁ * (R + μ ^ 2 / R) := by
      have e : iteratedFDeriv ℝ j (fun w => R⁻¹ • cutShift P R g w) w = R⁻¹ • iteratedFDeriv ℝ j (cutShift P R g) w := iteratedFDeriv_const_smul_apply (a := R⁻¹) (f := cutShift P R g) (cs.of_le cj)
      rw [e, norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ hR, ← iteratedFDerivWithin_eq_iteratedFDeriv uR (cs.of_le cj) (interior_subset hw)]
      refine (bc j hj w (interior_subset hw)).trans (le_of_eq ?_)
      field_simp
    have f2 : ‖iteratedFDeriv ℝ j (fun w => L₁ (G (Z w) - G (Y w))) w‖ ≤ C₂ * L * (ν / R) := by
      refine (L₁.norm_iteratedFDeriv_comp_left (c1.of_le cj) le_rfl).trans ?_
      calc ‖L₁‖ * _ ≤ R⁻¹ * (C₂ * (L * ν)) := mul_le_mul nL₁ (c2 j hj) (norm_nonneg _) (by positivity)
        _ = _ := by ring
    rw [eψ]
    have e : iteratedFDeriv ℝ j (fun w => R⁻¹ • cutShift P R g w + L₁ (G (Z w) - G (Y w))) w = _ :=
      iteratedFDeriv_add_apply (f := fun w => R⁻¹ • cutShift P R g w) (g := fun w => L₁ (G (Z w) - G (Y w))) ((cs.const_smul R⁻¹).of_le cj) ((L₁.contDiff.contDiffAt.comp w c1).of_le cj)
    rw [e]
    refine (norm_add_le _ _).trans ((add_le_add f1 f2).trans ?_)
    have h1 : 0 ≤ C₂ * L := by positivity
    have h2 : 0 ≤ μ ^ 2 / R := by positivity
    have h3 : 0 ≤ ν / R := by positivity
    calc C₁ * (R + μ ^ 2 / R) + C₂ * L * (ν / R) ≤ C₁ * (R + μ ^ 2 / R + ν / R) + C₂ * L * (R + μ ^ 2 / R + ν / R) :=
          add_le_add (mul_le_mul_of_nonneg_left (by linarith) hC₁) (mul_le_mul_of_nonneg_left (by linarith) h1)
      _ = ε := by simp only [ε, E]; ring
  have edψ : true = true → ∀ x ∈ unitRing true, x.re = 0 → (ψ x).re = 0 := fun _ x hx h0 => by
    have h1 : (R • x).re = 0 := by rw [Complex.smul_re, h0, smul_zero]
    have h2 : (P (Z x)).re = 0 := hG.edge rfl _ (hr' (mZ x hx)) ((recentre_edge (mR x hx)).2.1 h1)
    simp only [ψ, Complex.smul_re, Complex.sub_re, h2, h0, smul_eq_mul, mul_zero, sub_self]
  -- the heights
  let k : ℂ → ℝ := fun w => (G (Z w)).2
  have κL : κ + C₀ * ν ≤ L * (κ + ν) := by
    have := mul_nonneg hC₀ hκ.le
    simp only [L]; linarith
  have small : L * (κ + ν) ≤ 1 := by
    rw [le_div_iff₀ (by positivity)] at l5
    calc L * (κ + ν) ≤ L * (ρ₀ + ρ₀) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      _ ≤ 1 := by linarith
  have pk (w) (hw : w ∈ interior (unitRing true)) : ContDiffAt ℝ 4 k w ∧ ∀ j ≤ 4, ‖iteratedFDeriv ℝ j k w‖ ≤ C₂ * (L * (κ + ν)) := by
    have nw := isOpen_interior.mem_nhds hw
    have cb : ContDiffAt ℝ 4 b w := sb.contDiffAt nw
    have b0 : |b w| ≤ μ := by simpa using bb 0 (by norm_num) w hw
    obtain ⟨m1, m2⟩ := move hw
    let D : ℂ → V := fun w => ((0 : ℂ), g w - b w) + (Z w - Y w)
    have eD (x : ℂ) : (R • x, b x) + D x = Z x := by
      have : ((R • x, b x) : V) + ((0 : ℂ), g x - b x) = Y x := by simp [Y]
      simp only [D]; rw [← add_assoc, this, add_sub_cancel]
    have c0 : ContDiffAt ℝ 4 (fun w => ((0 : ℂ), g w - b w)) w := contDiffAt_const.prodMk ((cg hw).sub cb)
    have b1 : ∀ j ≤ 4, ‖iteratedFDeriv ℝ j (fun w => ((0 : ℂ), g w - b w)) w‖ ≤ κ := fun j hj => by
      have e : iteratedFDeriv ℝ j (fun w => ((0 : ℂ), g w - b w)) w = _ := iteratedFDeriv_prodMk (f := fun _ => (0 : ℂ)) contDiffAt_const (((cg hw).sub cb).of_le (by exact_mod_cast hj)) le_rfl
      rw [e, ContinuousMultilinearMap.opNorm_prod]
      refine max_le ?_ (bd j hj w hw)
      have z : iteratedFDeriv ℝ j (fun _ : ℂ => (0 : ℂ)) w = 0 := by simp
      rw [z, norm_zero]; exact hκ.le
    obtain ⟨d1, d2⟩ := diff O G (fun w => (R • w, b w)) D w (L * (κ + ν)) isOpen_interior cO (fun y hy => ball_subset_ball r1 (interior_subset hy).2) sGO bGO (by positivity) small
      (yO w hw _ b0) (by rw [eD]; exact zO w hw) ((cR w).prodMk cb) (c0.add m1) (jets_prod_four (cR w) cb (fun j h1 _ => aj w j h1) fun j _ hj => (bb j hj w hw).trans μ1)
      fun j hj => (jets_add_four c0 m1 b1 m2 j hj).trans κL
    simp only [eD] at d1 d2
    have ev : k =ᶠ[𝓝 w] fun w => ContinuousLinearMap.snd ℝ ℂ ℝ (G (Z w) - G (R • w, b w)) := by
      filter_upwards [nw] with y hy
      change (G (Z y)).2 = (G (Z y) - G (R • y, b y)).2
      rw [Prod.snd_sub, zb y hy, sub_zero]
    refine ⟨((ContinuousLinearMap.snd ℝ ℂ ℝ).contDiff.contDiffAt.comp w d1).congr_of_eventuallyEq ev, fun j hj => ?_⟩
    rw [(ev.iteratedFDeriv ℝ j).eq_of_nhds]
    refine ((ContinuousLinearMap.snd ℝ ℂ ℝ).norm_iteratedFDeriv_comp_left (d1.of_le (by exact_mod_cast hj)) le_rfl).trans ?_
    exact (mul_le_of_le_one_left (norm_nonneg _) (ContinuousLinearMap.norm_snd_le _ _ _)).trans (d2 j hj)
  obtain ⟨ξ, a1, a2, -, -, -, a6⟩ := height true ψ k ε (C₂ * (L * (κ + ν))) hε hε1 (by positivity) sψ bψ edψ (fun w hw => (pk w hw).1.contDiffWithinAt) fun j hj w hw => (pk w hw).2 j hj
  -- smoothness up to the edge
  have oM : IsOpen {p : ℂ | 13 / 20 < ‖p‖ ∧ ‖p‖ < 37 / 20} := (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have uM : UniqueDiffOn ℝ (midRing true) := (side_unique true).inter oM
  have cψ := sψ.differentiableOn (by norm_num)
  have mf : MapsTo (fun p => p + ξ p) (midRing true) (unitRing true) := fun p hp => (a2 p hp).1
  have sf : ContDiffOn ℝ 4 (fun p => p + ξ p) (midRing true) := inverse_smooth_within_four (Q := fun w => w + ψ w) uR uM (contDiffOn_id.add sψ) (fun x hx => by
    have h := (hasFDerivWithinAt_id (𝕜 := ℝ) x (unitRing true)).add (cψ x hx).hasFDerivWithinAt
    have e : fderivWithin ℝ (fun w => w + ψ w) (unitRing true) x = ContinuousLinearMap.id ℝ ℂ + fderivWithin ℝ ψ (unitRing true) x := h.fderivWithin (uR x hx)
    rw [e, add_sub_cancel_left, ← norm_iteratedFDerivWithin_one _ (uR x hx)]
    exact (bψ 1 (by norm_num) x hx).trans (by linarith)) (continuousOn_id.add a1) mf fun p hp => (a2 p hp).2.2.1
  have sk : ContDiffOn ℝ 4 k (unitRing true) := contDiff_snd.comp_contDiffOn ((contDiffOn_infty.mp sG 4).comp sZ mZ)
  have sH : ContDiffOn ℝ 4 (fun p => k (p + ξ p)) (midRing true) := sk.comp sf mf
  have c3 : C₃ * (C₂ * (L * (κ + ν))) ≤ (E + C₃ * (C₂ * L)) * (κ + ν) := by
    have : 0 ≤ E * (κ + ν) := by positivity
    calc C₃ * (C₂ * (L * (κ + ν))) = C₃ * (C₂ * L) * (κ + ν) := by ring
      _ ≤ _ := by rw [add_mul]; exact le_add_of_nonneg_left this
  refine ⟨ξ, fun p => k (p + ξ p), a1, fun p hp => ?_, sH, within_of_interior (n := 4) uM (side_closure true oM) sH fun j hj p hp => (a6 j hj p hp).trans c3⟩
  obtain ⟨h1, h2, h3, h4⟩ := a2 p hp
  have back {x : ℂ} (e : R⁻¹ • P (Z x) = p) : P (Z x) = R • p := by rw [← e, smul_smul, mul_inv_cancel₀ hR.ne', one_smul]
  have h5 : P (Z (p + ξ p)) = R • p := back (by simpa only [ψ, add_sub_cancel] using h3)
  refine ⟨h1, mR _ h1, h2.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) t0), ?_, fun x hx hd he => h4 x hx hd ?_⟩
  · have : (R • p, k (p + ξ p)) = G (Z (p + ξ p)) := Prod.ext h5.symm rfl
    rw [this]; exact (hG.right _ (hr' (mZ _ h1))).2
  · simp only [ψ, add_sub_cancel]
    change R⁻¹ • (G (recentre q (R • x, g x))).1 = p
    rw [he, smul_smul, inv_mul_cancel₀ hR.ne', one_smul]

theorem uniform_ball_jets_four {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup H] [NormedSpace ℝ H] {S : E → H} {K : Set E} (hK : IsCompact K)
    (hS : ∀ x ∈ K, ContDiffAt ℝ 5 S x) : ∃ r M : ℝ, 0 < r ∧ 0 ≤ M ∧ ∀ x ∈ K, ∀ y ∈ ball x r, ContDiffAt ℝ 5 S y ∧ ∀ j ≤ 5, ‖iteratedFDeriv ℝ j S y‖ ≤ M := by
  haveI : ProperSpace E := FiniteDimensional.proper ℝ E
  have oO : IsOpen {x | ContDiffAt ℝ 5 S x} := isOpen_iff_mem_nhds.mpr fun x hx => ContDiffAt.eventually hx (by simp)
  obtain ⟨r, hr, sub⟩ := hK.exists_cthickening_subset_open oO hS
  have hc : IsCompact (cthickening r K) := hK.cthickening
  have (j : ℕ) : ∃ D : ℝ, j ≤ 5 → ∀ x ∈ cthickening r K, ‖iteratedFDeriv ℝ j S x‖ ≤ D := by
    by_cases hj : j ≤ 5
    · obtain ⟨D, hD⟩ := hc.exists_bound_of_continuousOn (f := iteratedFDeriv ℝ j S) fun x hx =>
        ((ContDiffAt.iteratedFDeriv_right (m := 0) (i := j) (show ContDiffAt ℝ 5 S x from sub hx) (by rw [zero_add]; exact_mod_cast hj)).continuousAt).continuousWithinAt
      exact ⟨D, fun _ => hD⟩
    · exact ⟨0, fun h => absurd h hj⟩
  choose D hD using this
  refine ⟨r, ∑ j ∈ Finset.range 6, |D j|, hr, Finset.sum_nonneg fun _ _ => abs_nonneg _, fun x hx y hy => ?_⟩
  have m : y ∈ cthickening r K := thickening_subset_cthickening _ _ (mem_thickening_iff.mpr ⟨x, hx, hy⟩)
  refine ⟨sub m, fun j hj => ?_⟩
  have := Finset.single_le_sum (f := fun j => |D j|) (fun _ _ => abs_nonneg _) (Finset.mem_range.mpr (by omega : j < 6))
  linarith [hD j hj y m, le_abs_self (D j)]

theorem middle_base_close_four {W : Pl → Pl} {δ : ℝ} {J : Type} [Fintype J] (h : marksInverse W δ) {l u : ℝ} (hl : 0 < l) (hu : u < 2 * Real.pi) :
    ∃ r C η : ℝ, 0 < r ∧ 0 ≤ C ∧ 0 < η ∧ ∀ (b p β : ℝ) (w ψ : J → ℝ) (ε : ℝ), 0 < ε → ε ≤ η → |b| ≤ ε → |p| ≤ ε → |β| ≤ ε → (∀ j, |w j| ≤ ε) → (∀ j, ψ j ∈ Icc l u) →
      ∀ (X : Pl → Pl) (B : Pl → ℝ) (s : ℝ), s ≤ r → (∀ y ∈ ball (0 : Pl) s, ‖X y‖ < r ∧ middleSurface W (((b, p), (β, (w, ψ))), X y) = (y, B y)) →
        ContDiffOn ℝ 4 (fun y => B y - markBase W y) (ball 0 s) ∧ ∀ j ≤ 4, ∀ y ∈ ball (0 : Pl) s, ‖iteratedFDeriv ℝ j (fun y => B y - markBase W y) y‖ ≤ C * ε := by
  let S : MiddleFrame J × Pl → Pl × ℝ := middleSurface W
  let base : (J → ℝ) → MiddleFrame J × Pl := fun ψ => (((0, 0), (0, (0, ψ))), 0)
  have hK : IsCompact (base '' Set.pi univ fun _ => Icc l u) := (isCompact_univ_pi fun _ => isCompact_Icc).image (by fun_prop)
  obtain ⟨r₁, M, hr₁, hM, jets⟩ := uniform_ball_jets_four (S := S) hK (by
    rintro _ ⟨ψ, hψ, rfl⟩
    exact (middleSurface_smooth h ψ fun j => ⟨hl.trans_le (hψ j (mem_univ j)).1, (hψ j (mem_univ j)).2.trans_lt hu⟩).of_le (WithTop.coe_le_coe.mpr (le_top : ((5 : ℕ) : ℕ∞) ≤ ⊤)))
  obtain ⟨r₂, hr₂, triv⟩ := middle_trivial_ball (J := J) h
  obtain ⟨C₁, hC₁, diff⟩ := jet_difference_four (X := Pl) (Y := MiddleFrame J × Pl) (H := Pl × ℝ) hM (le_refl (1 : ℝ))
  obtain ⟨C₂, hC₂, inv⟩ := near_inverse_four (E := Pl)
  let r := min (min r₁ r₂) 1
  have hr : 0 < r := by positivity
  have rr₁ : r ≤ r₁ := (min_le_left _ _).trans (min_le_left _ _)
  have rr₂ : r ≤ r₂ := (min_le_left _ _).trans (min_le_right _ _)
  let L := 1 + C₂ * C₁
  have hL : 1 ≤ L := le_add_of_nonneg_right (by positivity)
  let η := min (r / 2) (min (1 / L) (1 / (2 * (C₁ + 1))))
  have hη : 0 < η := by positivity
  refine ⟨r, C₁ * L, η, hr, by positivity, hη, ?_⟩
  intro b p β w ψ ε hε hεη hb hp hβ hw hψ X B s hs hX
  have e1 : ε < r := by linarith [hεη.trans (min_le_left _ _)]
  have e2 : L * ε ≤ 1 := by
    have := hεη.trans ((min_le_right _ _).trans (min_le_left _ _))
    rw [le_div_iff₀ (by positivity)] at this; linarith
  have e3 : C₁ * ε ≤ 1 / 2 := by
    have := hεη.trans ((min_le_right _ _).trans (min_le_right _ _))
    rw [le_div_iff₀ (by positivity)] at this; linarith
  have r1 : r ≤ 1 := min_le_right _ _
  let v : MiddleFrame J := ((b, p), (β, (w, 0)))
  have hv : ‖v‖ ≤ ε := by
    have hw' : ‖w‖ ≤ ε := (pi_norm_le_iff_of_nonneg hε.le).mpr hw
    refine max_le (max_le hb hp) (max_le hβ (max_le hw' ?_))
    rw [norm_zero]; exact hε.le
  -- the surface translated to the origin
  let F : MiddleFrame J × Pl → Pl × ℝ := fun z => S (base ψ + z)
  have F1 (x : Pl) : F (v, x) = S (((b, p), (β, (w, ψ))), x) := by simp [F, base, v]
  have F0 (x : Pl) (hx : x ∈ ball (0 : Pl) r) : F (0, x) = (x, markBase W x) := by
    rw [← triv ψ x (ball_subset_ball rr₂ hx)]; simp [F, base, S]
  have mB {z : MiddleFrame J × Pl} (hz : z ∈ ball (0 : MiddleFrame J × Pl) r) : base ψ + z ∈ ball (base ψ) r₁ := by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left]; exact (mem_ball_zero_iff.mp hz).trans_le rr₁
  have jB := jets (base ψ) ⟨ψ, fun j _ => hψ j, rfl⟩
  have sF : ContDiffOn ℝ 5 F (ball 0 r) := fun z hz =>
    (ContDiffAt.comp (g := S) (f := fun z => base ψ + z) z (jB _ (mB hz)).1 (contDiffAt_const.add contDiffAt_id)).contDiffWithinAt
  have bF : ∀ j ≤ 5, ∀ z ∈ ball (0 : MiddleFrame J × Pl) r, ‖iteratedFDeriv ℝ j F z‖ ≤ M := fun j hj z hz => by
    rw [iteratedFDeriv_comp_add_left (𝕜 := ℝ) (f := S) j (base ψ) z]; exact (jB _ (mB hz)).2 j hj
  have mO {a : MiddleFrame J} {x : Pl} (ha : ‖a‖ < r) (hx : ‖x‖ < r) : (a, x) ∈ ball (0 : MiddleFrame J × Pl) r := mem_ball_zero_iff.mpr (max_lt ha hx)
  have n0 : ‖(0 : MiddleFrame J)‖ < r := by rw [norm_zero]; exact hr
  have jy (x : Pl) : ∀ j, 1 ≤ j → j ≤ 4 → ‖iteratedFDeriv ℝ j (fun x : Pl => ((0 : MiddleFrame J), x)) x‖ ≤ 1 := fun j h1 _ => by
    have := affine_jets_one (ContinuousLinearMap.inr ℝ (MiddleFrame J) Pl) (ContinuousLinearMap.norm_inr_le_one ℝ _ _) 0 x j h1
    simpa only [zero_add, ContinuousLinearMap.inr_apply] using this
  -- a displacement by the parameters and by a small map
  have step (κ : ℝ) (hκ : 0 < κ) (hκ1 : κ ≤ 1) (vκ : ‖v‖ ≤ κ) (ζ : Pl → Pl) (x : Pl) (hx : ‖x‖ < r) (hz : ‖x + ζ x‖ < r) (cζ : ContDiffAt ℝ 4 ζ x) (bζ : ∀ j ≤ 4, ‖iteratedFDeriv ℝ j ζ x‖ ≤ κ) :
      ContDiffAt ℝ 4 (fun x => F (v, x + ζ x) - F (0, x)) x ∧ ∀ j ≤ 4, ‖iteratedFDeriv ℝ j (fun x => F (v, x + ζ x) - F (0, x)) x‖ ≤ C₁ * κ := by
    have e (x : Pl) : ((0 : MiddleFrame J), x) + (v, ζ x) = (v, x + ζ x) := by rw [Prod.mk_add_mk, zero_add]
    have := diff (ball 0 r) F (fun x => ((0 : MiddleFrame J), x)) (fun x => (v, ζ x)) x κ isOpen_ball (convex_ball _ _) (ball_subset_ball r1) sF bF hκ hκ1 (mO n0 hx)
      (by rw [e]; exact mO (hv.trans_lt e1) hz) (contDiffAt_const.prodMk contDiffAt_id) (contDiffAt_const.prodMk cζ) (jy x) (fun j hj => by
        have e : iteratedFDeriv ℝ j (fun x => (v, ζ x)) x = _ := iteratedFDeriv_prodMk (f := fun _ => v) contDiffAt_const (cζ.of_le (by exact_mod_cast hj)) le_rfl
        rw [e, ContinuousMultilinearMap.opNorm_prod]
        refine max_le ?_ (bζ j hj)
        rcases Nat.eq_zero_or_pos j with rfl | h
        · rw [norm_iteratedFDeriv_zero]; exact vκ
        · rw [iteratedFDeriv_const_of_ne (by omega), Pi.zero_apply, norm_zero]; exact hκ.le)
    simpa only [e] using this
  -- the horizontal part
  let φ : Pl → Pl := fun x => (F (v, x) - F (0, x)).1
  have hφ (x : Pl) (hx : x ∈ ball (0 : Pl) r) : ContDiffAt ℝ 4 φ x ∧ ∀ j ≤ 4, ‖iteratedFDeriv ℝ j φ x‖ ≤ C₁ * ε := by
    have hx' := mem_ball_zero_iff.mp hx
    obtain ⟨c, d⟩ := step ε hε (e1.le.trans r1) hv (fun _ => 0) x hx' (by rw [add_zero]; exact hx') contDiffAt_const fun j _ => by
      have : iteratedFDeriv ℝ j (fun _ : Pl => (0 : Pl)) x = 0 := by simp
      rw [this, norm_zero]; exact hε.le
    simp only [add_zero] at c d
    refine ⟨(ContinuousLinearMap.fst ℝ Pl ℝ).contDiff.contDiffAt.comp x c, fun j hj => ?_⟩
    refine ((ContinuousLinearMap.fst ℝ Pl ℝ).norm_iteratedFDeriv_comp_left (c.of_le (by exact_mod_cast hj)) le_rfl).trans ?_
    exact (mul_le_of_le_one_left (norm_nonneg _) (ContinuousLinearMap.norm_fst_le _ _ _)).trans (d j hj)
  have eX (y : Pl) (hy : y ∈ ball (0 : Pl) s) : X y ∈ ball (0 : Pl) r ∧ X y + φ (X y) = y := by
    have m : X y ∈ ball (0 : Pl) r := mem_ball_zero_iff.mpr (hX y hy).1
    refine ⟨m, ?_⟩
    simp only [φ]
    rw [F1, F0 _ m, show S (((b, p), (β, (w, ψ))), X y) = (y, B y) from (hX y hy).2]
    exact add_sub_cancel _ _
  have lip (x : Pl) (hx : x ∈ ball (0 : Pl) r) (x' : Pl) (hx' : x' ∈ ball (0 : Pl) r) : ‖φ x' - φ x‖ ≤ 1 / 2 * ‖x' - x‖ :=
    (convex_ball (0 : Pl) r).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (fun z hz => (hφ z hz).1.differentiableAt (by norm_num))
      (fun z hz => by rw [← norm_iteratedFDeriv_one]; exact ((hφ z hz).2 1 (by norm_num)).trans e3) hx hx'
  have cX : ContinuousOn X (ball 0 s) := by
    refine (LipschitzOnWith.of_dist_le_mul (K := 2) fun y hy y' hy' => ?_).continuousOn
    obtain ⟨m, e⟩ := eX y hy
    obtain ⟨m', e'⟩ := eX y' hy'
    have h1 := lip _ m' _ m
    have h2 : X y - X y' = (y - y') - (φ (X y) - φ (X y')) := by
      have h4 : y - y' = (X y + φ (X y)) - (X y' + φ (X y')) := by rw [e, e']
      rw [h4]; abel
    have h3 : ‖X y - X y'‖ ≤ ‖y - y'‖ + ‖φ (X y) - φ (X y')‖ := by
      calc ‖X y - X y'‖ = ‖(y - y') - (φ (X y) - φ (X y'))‖ := congrArg _ h2
        _ ≤ _ := norm_sub_le _ _
    rw [dist_eq_norm, dist_eq_norm]
    change _ ≤ (2 : ℝ) * _
    linarith
  obtain ⟨sξ, bξ⟩ := inv (ball 0 r) (ball 0 s) φ (fun y => X y - y) (C₁ * ε) isOpen_ball isOpen_ball (by positivity) e3 (fun x hx => (hφ x hx).1.contDiffWithinAt) (fun j hj x hx => (hφ x hx).2 j hj)
    (cX.sub continuousOn_id) fun y hy => by simp only [add_sub_cancel]; exact eX y hy
  -- the heights
  have main (y : Pl) (hy : y ∈ ball (0 : Pl) s) : ContDiffAt ℝ 4 (fun y => B y - markBase W y) y ∧ ∀ j ≤ 4, ‖iteratedFDeriv ℝ j (fun y => B y - markBase W y) y‖ ≤ C₁ * (L * ε) := by
    have nb : ball (0 : Pl) s ∈ 𝓝 y := isOpen_ball.mem_nhds hy
    have c0 : 0 ≤ C₂ * C₁ * ε := by positivity
    have eL : L * ε = ε + C₂ * C₁ * ε := by simp only [L]; ring
    obtain ⟨c, d⟩ := step (L * ε) (by positivity) e2 (hv.trans (by linarith)) (fun y => X y - y) y ((mem_ball_zero_iff.mp hy).trans_le hs) (by rw [add_sub_cancel]; exact (hX y hy).1)
      (sξ.contDiffAt nb) fun j hj => (bξ j hj y hy).trans (by rw [eL, ← mul_assoc]; linarith)
    simp only [add_sub_cancel] at c d
    have ev : (fun y => B y - markBase W y) =ᶠ[𝓝 y] fun y => ContinuousLinearMap.snd ℝ Pl ℝ (F (v, X y) - F (0, y)) := by
      filter_upwards [nb] with x hx
      rw [F1, F0 x (ball_subset_ball hs hx), show S (((b, p), (β, (w, ψ))), X x) = (x, B x) from (hX x hx).2]
      rfl
    refine ⟨((ContinuousLinearMap.snd ℝ Pl ℝ).contDiff.contDiffAt.comp y c).congr_of_eventuallyEq ev, fun j hj => ?_⟩
    rw [(ev.iteratedFDeriv ℝ j).eq_of_nhds]
    refine ((ContinuousLinearMap.snd ℝ Pl ℝ).norm_iteratedFDeriv_comp_left (c.of_le (by exact_mod_cast hj)) le_rfl).trans ?_
    exact (mul_le_of_le_one_left (norm_nonneg _) (ContinuousLinearMap.norm_snd_le _ _ _)).trans (d j hj)
  exact ⟨fun y hy => (main y hy).1.contDiffWithinAt, fun j hj y hy => ((main y hy).2 j hj).trans_eq (by ring)⟩

theorem back_graph_four {r₁ B : ℝ} (hr₁ : 0 < r₁) (hB : 1 ≤ B) : ∃ s C : ℝ, 0 < s ∧ s ≤ 1 ∧ 0 ≤ C ∧ (∀ (q : Par) (y : V), ‖q‖ < s → ‖y‖ < s → (q, y) ∈ backOpen ∧ recentreBack q y ∈ ball (0 : V) r₁) ∧
    ∀ (q : Par) (ν : ℝ) (y : ℂ → V) (w : ℂ), ‖q‖ ≤ ν → 0 < ν → ν < s → ‖y w‖ < s → ContDiffAt ℝ 4 y w → (∀ j, 1 ≤ j → j ≤ 4 → ‖iteratedFDeriv ℝ j y w‖ ≤ B) →
      ContDiffAt ℝ 4 (fun w => recentreBack q (y w) - y w) w ∧ ∀ j ≤ 4, ‖iteratedFDeriv ℝ j (fun w => recentreBack q (y w) - y w) w‖ ≤ C * ν := by
  obtain ⟨oO, sO, zO⟩ := back_joint
  let F : Par × V → V := fun z => recentreBack z.1 z.2
  have F0 : F (0, 0) = 0 := back_id (by rw [map_zero]; simp [sphereChartDenom])
  have oO' : IsOpen (backOpen ∩ F ⁻¹' ball 0 r₁) := sO.continuousOn.isOpen_inter_preimage oO isOpen_ball
  obtain ⟨t, ht, sub⟩ := Metric.isOpen_iff.mp oO' (0, 0) ⟨zO, by change F (0, 0) ∈ ball (0 : V) r₁; rw [F0]; exact mem_ball_self hr₁⟩
  let s := min (t / 2) 1
  have hs : 0 < s := by positivity
  have st : s < t := (min_le_left _ _).trans_lt (by linarith)
  have mem (z : Par × V) (hz : z ∈ closedBall (0 : Par × V) s) : z ∈ backOpen ∩ F ⁻¹' ball 0 r₁ := sub (closedBall_subset_ball st hz)
  obtain ⟨D, hD, jets⟩ := compact_jets (isCompact_closedBall (0 : Par × V) s) (fun z hz => sO.contDiffAt (oO.mem_nhds (mem z hz).1)) 5
  obtain ⟨C, hC, diff⟩ := jet_difference_four (X := ℂ) (Y := Par × V) (H := V) (zero_le_one.trans hD) hB
  have pair (q : Par) (y : V) (hq : ‖q‖ < s) (hy : ‖y‖ < s) : (q, y) ∈ ball (0 : Par × V) s := mem_ball_zero_iff.mpr (max_lt hq hy)
  refine ⟨s, C, hs, min_le_right _ _, hC, fun q y hq hy => mem _ (ball_subset_closedBall (pair q y hq hy)), fun q ν y w hq hν hνs hy cy bj => ?_⟩
  have z0 : ‖(0 : Par)‖ < s := by rw [norm_zero]; exact hs
  obtain ⟨d1, d2⟩ := diff (ball 0 s) F (fun w => ((0 : Par), y w)) (fun _ => (q, (0 : V))) w ν isOpen_ball (convex_ball _ _) (ball_subset_ball (min_le_right _ _))
    (fun z hz => ((sO.contDiffAt (oO.mem_nhds (mem z (ball_subset_closedBall hz)).1)).of_le (WithTop.coe_le_coe.mpr (le_top : ((5 : ℕ) : ℕ∞) ≤ ⊤))).contDiffWithinAt)
    (fun j hj z hz => jets j hj z (ball_subset_closedBall hz)) hν (hνs.le.trans (min_le_right _ _)) (pair _ _ z0 hy) (by
      rw [Prod.mk_add_mk, zero_add, add_zero]; exact pair _ _ (hq.trans_lt hνs) hy) (contDiffAt_const.prodMk cy) contDiffAt_const
    (jets_prod_four contDiffAt_const cy (fun j h1 _ => by
      have : iteratedFDeriv ℝ j (fun _ : ℂ => (0 : Par)) w = 0 := by simp
      rw [this, norm_zero]; exact zero_le_one.trans hB) bj) (fun j _ => by
      rcases Nat.eq_zero_or_pos j with rfl | h
      · rw [norm_iteratedFDeriv_zero]
        exact max_le hq (by rw [norm_zero]; exact hν.le)
      · rw [iteratedFDeriv_const_of_ne (by omega), Pi.zero_apply, norm_zero]; exact hν.le)
  have ev : (fun w => recentreBack q (y w) - y w) =ᶠ[𝓝 w] fun w => F ((0, y w) + (q, 0)) - F (0, y w) := by
    filter_upwards [cy.continuousAt.norm.eventually_lt continuousAt_const hy] with x hx
    have h := (mem _ (ball_subset_closedBall (pair 0 (y x) z0 hx))).1.1
    simp only [F, Prod.mk_add_mk, zero_add, add_zero]
    rw [back_id h]
  exact ⟨d1.congr_of_eventuallyEq ev, fun j hj => by rw [(ev.iteratedFDeriv ℝ j).eq_of_nhds]; exact d2 j hj⟩

theorem fst_jet_four {H : ℂ → V} {w : ℂ} (h : ContDiffAt ℝ 4 H w) {a : ℝ} (b : ∀ j ≤ 4, ‖iteratedFDeriv ℝ j H w‖ ≤ a) :
    ContDiffAt ℝ 4 (fun w => (H w).1) w ∧ ∀ j ≤ 4, ‖iteratedFDeriv ℝ j (fun w => (H w).1) w‖ ≤ a := by
  refine ⟨h.fst, fun j hj => ?_⟩
  refine ((ContinuousLinearMap.fst ℝ ℂ ℝ).norm_iteratedFDeriv_comp_left (h.of_le (by exact_mod_cast hj)) le_rfl).trans ?_
  exact (mul_le_of_le_one_left (norm_nonneg _) (ContinuousLinearMap.norm_fst_le _ _ _)).trans (b j hj)

theorem snd_jet_four {H : ℂ → V} {w : ℂ} (h : ContDiffAt ℝ 4 H w) {a : ℝ} (b : ∀ j ≤ 4, ‖iteratedFDeriv ℝ j H w‖ ≤ a) :
    ContDiffAt ℝ 4 (fun w => (H w).2) w ∧ ∀ j ≤ 4, ‖iteratedFDeriv ℝ j (fun w => (H w).2) w‖ ≤ a := by
  refine ⟨h.snd, fun j hj => ?_⟩
  refine ((ContinuousLinearMap.snd ℝ ℂ ℝ).norm_iteratedFDeriv_comp_left (h.of_le (by exact_mod_cast hj)) le_rfl).trans ?_
  exact (mul_le_of_le_one_left (norm_nonneg _) (ContinuousLinearMap.norm_snd_le _ _ _)).trans (b j hj)

theorem jets_sub_four {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] {f g : ℂ → G} {w : ℂ} {a b : ℝ} (cf : ContDiffAt ℝ 4 f w) (cg : ContDiffAt ℝ 4 g w)
    (bf : ∀ j ≤ 4, ‖iteratedFDeriv ℝ j f w‖ ≤ a) (bg : ∀ j ≤ 4, ‖iteratedFDeriv ℝ j g w‖ ≤ b) : ∀ j ≤ 4, ‖iteratedFDeriv ℝ j (fun w => f w - g w) w‖ ≤ a + b := fun j hj => by
  have cj : (j : WithTop ℕ∞) ≤ 4 := by exact_mod_cast hj
  have e : iteratedFDeriv ℝ j (fun w => f w - g w) w = iteratedFDeriv ℝ j f w - iteratedFDeriv ℝ j g w := iteratedFDeriv_sub_apply (cf.of_le cj) (cg.of_le cj)
  rw [e]
  exact (norm_sub_le _ _).trans (add_le_add (bf j hj) (bg j hj))

theorem comp_jet_at_four {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z] {g : Y → Z} {f : X → Y} {x : X}
    (hg : ContDiffAt ℝ 4 g (f x)) (hf : ContDiffAt ℝ 4 f x) {j : ℕ} (hj : j ≤ 4) {C D : ℝ} (hC : ∀ i ≤ j, ‖iteratedFDeriv ℝ i g (f x)‖ ≤ C)
    (hD : ∀ i, 1 ≤ i → i ≤ j → ‖iteratedFDeriv ℝ i f x‖ ≤ D ^ i) : ‖iteratedFDeriv ℝ j (g ∘ f) x‖ ≤ j.factorial * C * D ^ j := by
  obtain ⟨t, ht, ot, xt⟩ := _root_.eventually_nhds_iff.mp (hg.eventually (by simp))
  obtain ⟨u, hu, ou, xu⟩ := _root_.eventually_nhds_iff.mp ((hf.eventually (by simp)).and (hf.continuousAt.preimage_mem_nhds (ot.mem_nhds xt)))
  have h := norm_iteratedFDerivWithin_comp_le (n := j) (N := 4) (g := g) (f := f) (fun y hy => (ht y hy).contDiffWithinAt) (fun y hy => (hu y hy).1.contDiffWithinAt) (by exact_mod_cast hj)
    ot.uniqueDiffOn ou.uniqueDiffOn (fun y hy => (hu y hy).2) xu (C := C) (D := D) (fun i hi => by rw [iteratedFDerivWithin_of_isOpen i ot xt]; exact hC i hi)
    fun i h1 hi => by rw [iteratedFDerivWithin_of_isOpen i ou xu]; exact hD i h1 hi
  rwa [iteratedFDerivWithin_of_isOpen j ou xu] at h

theorem recentred_outer_height_four {r K : ℝ} {M : ℕ → ℝ} (hr : 0 < r) (hM : ∀ n, 0 ≤ M n) (hK : 0 ≤ K) :
    ∃ ρ₀ C : ℝ, 0 < ρ₀ ∧ 0 ≤ C ∧ ∀ (T : V → V) (B f : ℂ → ℝ) (q : Par) (R κ ν : ℝ), TubeBounds true T r M → (∀ y ∈ tube true r, ‖T y‖ ≤ 2 * ‖y‖) →
      ContDiffOn ℝ ∞ B (ball 0 r) → (∀ j ≤ 5, ∀ x ∈ ball (0 : ℂ) r, ‖iteratedFDeriv ℝ j B x‖ ≤ K) →
      (∀ x : ℂ, (x, (0 : ℝ)) ∈ tube true (r / 4) → (T (x, 0)).2 = B (T (x, 0)).1) → ‖q‖ ≤ ν → 0 < ν → ν ≤ ρ₀ * R → 0 < R → R ≤ ρ₀ → 0 < κ → κ ≤ ρ₀ → κ ^ 2 ≤ ρ₀ * R →
      ContDiffOn ℝ 4 f (unitRing true) → (∀ j ≤ 4, ∀ w ∈ unitRing true, ‖iteratedFDerivWithin ℝ j f (unitRing true) w‖ ≤ κ) →
      ∃ (ξ : ℂ → ℂ) (H : ℂ → ℝ), ContinuousOn ξ (midRing true) ∧
        (∀ p ∈ midRing true, p + ξ p ∈ unitRing true ∧ ‖ξ p‖ ≤ C * (R + κ ^ 2 / R + ν / R) ∧ (q, (R • p, B (R • p) + H p)) ∈ recentreOpen ∧
          T (R • (p + ξ p), f (p + ξ p)) = recentre q (R • p, B (R • p) + H p) ∧ recentreBack q (T (R • (p + ξ p), f (p + ξ p))) = (R • p, B (R • p) + H p) ∧
          ∀ x ∈ side true, ‖x - p‖ ≤ 1 / 10 → (recentreBack q (T (R • x, f x))).1 = R • p → x = p + ξ p) ∧
        ContDiffOn ℝ 4 H (midRing true) ∧ ∀ j ≤ 4, ∀ p ∈ midRing true, ‖iteratedFDerivWithin ℝ j H (midRing true) p‖ ≤ C * (κ + ν) := by
  let s := min (r / 4) 1
  have hs : 0 < s := by positivity
  have s4 : s ≤ r / 4 := min_le_left _ _
  have s1 : s ≤ 1 := min_le_right _ _
  have sr : s ≤ r := by linarith
  have M5 := hM 5
  let D := 24 * M 5 + 1
  have hD : 1 ≤ D := le_add_of_nonneg_left (by positivity)
  obtain ⟨t, C₀, ht, ht1, hC₀, near, rec⟩ := back_graph_four hs hD
  obtain ⟨ρ₁, C₁, hρ₁, hC₁, size⟩ := cutShift_bound_four true 4 (by norm_num) hs M5
  obtain ⟨C₂, hC₂, difT⟩ := jet_difference_four (X := ℂ) (Y := V) (H := V) M5 (le_refl (1 : ℝ))
  obtain ⟨C₃, hC₃, difB⟩ := jet_difference_four (X := ℂ) (Y := ℂ) (H := ℝ) hK hD
  obtain ⟨C₄, hC₄, height⟩ := tube_ring_height_four
  let L := 1 + C₂ + C₀
  have hL : 1 ≤ L := by simp only [L]; linarith
  let E := C₁ + C₀
  have hE : 0 ≤ E := by positivity
  let ρ₀ := min (min (min ρ₁ 1) (min (s / 8) (t / 8))) (min (1 / (2 * L)) (1 / (120 * (E + 1))))
  have hρ₀ : 0 < ρ₀ := by positivity
  refine ⟨ρ₀, E + C₄ * (L + C₃ * L), hρ₀, by positivity, ?_⟩
  intro T B f q R κ ν hT nT sB bB zB hq hν hνR hR hRρ hκ hκρ hκR sf bf
  have l := le_refl ρ₀
  simp only [ρ₀, le_min_iff] at l
  change (((ρ₀ ≤ _ ∧ ρ₀ ≤ _) ∧ ρ₀ ≤ _ ∧ ρ₀ ≤ _) ∧ ρ₀ ≤ _ ∧ ρ₀ ≤ _) at l
  obtain ⟨⟨⟨l1, l2⟩, l3, l4⟩, l5, l6⟩ := l
  have νρ : ν ≤ ρ₀ := hνR.trans (mul_le_of_le_one_right hρ₀.le (hRρ.trans l2))
  have νt : ν < t := by linarith
  have hTs := hT.mono hs sr
  have uT := tube_unique true s
  have uR := unitRing_unique true
  let P : V → ℂ := fun y => (T y).1
  have sP : ContDiffOn ℝ ∞ P (tube true s) := contDiff_fst.comp_contDiffOn hTs.smooth
  have bP : ∀ j ≤ 4, ∀ y ∈ tube true s, ‖iteratedFDerivWithin ℝ j P (tube true s) y‖ ≤ M 5 := fun j hj y hy => by
    have h := (ContinuousLinearMap.fst ℝ ℂ ℝ).norm_iteratedFDerivWithin_comp_left ((hTs.smooth y hy).of_le (by exact_mod_cast le_top : (j : WithTop ℕ∞) ≤ ∞)) uT hy (n := j) le_rfl
    exact (h.trans (mul_le_of_le_one_left (norm_nonneg _) (ContinuousLinearMap.norm_fst_le _ _ _))).trans (hTs.bound 5 j (by omega) y hy)
  have m0 : (0 : V) ∈ tube true s := zero_mem_tube true hs
  have dP : fderivWithin ℝ P (tube true s) 0 = ContinuousLinearMap.fst ℝ ℂ ℝ := by
    have h : HasFDerivWithinAt T (ContinuousLinearMap.id ℝ V) (tube true s) 0 := by rw [← hTs.deriv]; exact (hTs.smooth.differentiableOn (by simp) 0 m0).hasFDerivWithinAt
    exact h.fst.fderivWithin (uT 0 m0)
  obtain ⟨mT, sc, bc⟩ := size P R κ f (contDiffOn_infty.mp sP (4)) bP (by simp only [P, hT.zero, Prod.fst_zero]) dP hR (hRρ.trans l1) hκ.le (hκρ.trans l1) sf bf
  -- the sheet in the two charts
  let A : ℂ → V := fun w => T (R • w, f w)
  let A₀ : ℂ → V := fun w => T (R • w, 0)
  let Z : ℂ → V := fun w => recentreBack q (A w)
  have f0 (w) (hw : w ∈ unitRing true) : |f w| ≤ κ := by simpa using bf 0 (by norm_num) w hw
  have nR (w) (hw : w ∈ unitRing true) (a : ℝ) (ha : |a| ≤ κ) : ‖((R • w, a) : V)‖ ≤ 2 * R + κ := by
    have h1 : ‖R • w‖ < 2 * R := by rw [norm_smul, Real.norm_of_nonneg hR.le]; linarith [mul_lt_mul_of_pos_left hw.2.2 hR]
    exact max_le (by change ‖R • w‖ ≤ _; linarith) (by change |a| ≤ _; linarith)
  have mt (w) (hw : w ∈ unitRing true) (a : ℝ) (ha : |a| ≤ κ) : ((R • w, a) : V) ∈ tube true s :=
    ⟨⟨by change 0 ≤ (R • w).re; rw [Complex.smul_re, smul_eq_mul]; exact mul_nonneg hR.le hw.1, mem_univ _⟩, mem_ball_zero_iff.mpr ((nR w hw a ha).trans_lt (by linarith))⟩
  have nA (w) (hw : w ∈ unitRing true) (a : ℝ) (ha : |a| ≤ κ) : ‖T (R • w, a)‖ < t ∧ ‖T (R • w, a)‖ < s := by
    have h1 := nT _ (tube_mono true sr (mt w hw a ha))
    have h2 := nR w hw a ha
    constructor <;> linarith
  have mB (w) (hw : w ∈ unitRing true) : (q, A w) ∈ backOpen ∧ Z w ∈ ball (0 : V) s := near q _ (hq.trans_lt νt) (nA w hw _ (f0 w hw)).1
  have sA : ContDiffOn ℝ 4 A (unitRing true) := (contDiffOn_infty.mp hTs.smooth 4).comp ((contDiffOn_id.const_smul R).prodMk sf) fun w hw => mt w hw _ (f0 w hw)
  have sZ : ContDiffOn ℝ 4 Z (unitRing true) := by
    have h : ContDiffOn ℝ 4 (fun w => (q, A w)) (unitRing true) := contDiffOn_const.prodMk sA
    have h' : ContDiffOn ℝ 4 (fun z : Par × V => recentreBack z.1 z.2) backOpen := contDiffOn_infty.mp back_joint.2.1 4
    exact ContDiffOn.comp (g := fun z : Par × V => recentreBack z.1 z.2) (f := fun w => (q, A w)) (t := backOpen) h' h fun w hw => (mB w hw).1
  -- interior points
  let O := interior (tube true s)
  have cO : Convex ℝ O := (tube_convex true s).interior
  have pos {w : ℂ} (hw : w ∈ interior (unitRing true)) : 0 < w.re := by
    have h : w ∈ interior (side true) := interior_mono inter_subset_left hw
    have e : interior (side true) = {z : ℂ | 0 < z.re} := Complex.interior_setOfPred_le_re 0
    rw [e] at h; exact h
  have yO (w) (hw : w ∈ interior (unitRing true)) (a : ℝ) (ha : |a| ≤ κ) : ((R • w, a) : V) ∈ O := by
    refine mem_interior.mpr ⟨{y : V | 0 < y.1.re} ∩ ball 0 s, fun z hz => ⟨⟨(le_of_lt hz.1 : 0 ≤ z.1.re), mem_univ _⟩, hz.2⟩, ?_, ?_, (mt w (interior_subset hw) a ha).2⟩
    · exact (isOpen_lt continuous_const (Complex.continuous_re.comp continuous_fst)).inter isOpen_ball
    · change 0 < (R • w).re; rw [Complex.smul_re, smul_eq_mul]; exact mul_pos hR (pos hw)
  have sTO : ContDiffOn ℝ 5 T O := (contDiffOn_infty.mp hTs.smooth 5).mono interior_subset
  have bTO : ∀ j ≤ 5, ∀ y ∈ O, ‖iteratedFDeriv ℝ j T y‖ ≤ M 5 := fun j hj y hy => by
    rw [← iteratedFDerivWithin_eq_iteratedFDeriv uT ((hTs.smooth.contDiffAt (mem_interior_iff_mem_nhds.mp hy)).of_le (by exact_mod_cast le_top)) (interior_subset hy)]
    exact hTs.bound 5 j (by omega) y (interior_subset hy)
  have cR (w : ℂ) : ContDiffAt ℝ 4 (fun w : ℂ => R • w) w := contDiffAt_id.const_smul R
  have aj (w : ℂ) (j : ℕ) (h1 : 1 ≤ j) : ‖iteratedFDeriv ℝ j (fun w : ℂ => R • w) w‖ ≤ 1 := by
    have nL : ‖R • ContinuousLinearMap.id ℝ ℂ‖ ≤ 1 := by
      rw [norm_smul, Real.norm_of_nonneg hR.le]
      exact (mul_le_mul (hRρ.trans l2) ContinuousLinearMap.norm_id_le (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
    have := affine_jets_one (R • ContinuousLinearMap.id ℝ ℂ) nL 0 w j h1
    simpa only [zero_add, _root_.smul_apply, ContinuousLinearMap.id_apply] using this
  have cf {w} (hw : w ∈ interior (unitRing true)) : ContDiffAt ℝ 4 f w := sf.contDiffAt (mem_interior_iff_mem_nhds.mp hw)
  have bf' {w} (hw : w ∈ interior (unitRing true)) (j) (hj : j ≤ 4) : ‖iteratedFDeriv ℝ j f w‖ ≤ κ := by
    rw [← iteratedFDerivWithin_eq_iteratedFDeriv uR ((cf hw).of_le (by exact_mod_cast hj)) (interior_subset hw)]
    exact bf j hj w (interior_subset hw)
  have κ1 : κ ≤ 1 := hκρ.trans l2
  -- the jets of the tube map along a graph
  have along (g : ℂ → ℝ) (w : ℂ) (hw : ((R • w, g w) : V) ∈ O) (cg : ContDiffAt ℝ 4 g w) (bg : ∀ j, 1 ≤ j → j ≤ 4 → ‖iteratedFDeriv ℝ j g w‖ ≤ 1) :
      ContDiffAt ℝ 4 (fun w => T (R • w, g w)) w ∧ ∀ j, 1 ≤ j → j ≤ 4 → ‖iteratedFDeriv ℝ j (fun w => T (R • w, g w)) w‖ ≤ D := by
    have ct : ContDiffAt ℝ 4 T (R • w, g w) := (sTO.contDiffAt (isOpen_interior.mem_nhds hw)).of_le (by norm_num)
    have cy : ContDiffAt ℝ 4 (fun w => ((R • w, g w) : V)) w := (cR w).prodMk cg
    have by' := jets_prod_four (cR w) cg (fun j h1 _ => aj w j h1) bg
    refine ⟨ContDiffAt.comp (g := T) (f := fun w => ((R • w, g w) : V)) w ct cy, fun j h1 hj => ?_⟩
    have h := comp_jet_at_four (g := T) (f := fun w => ((R • w, g w) : V)) (x := w) ct cy hj (C := M 5) (D := 1)
      (fun i hi => bTO i (by omega) _ hw) fun i hi1 hi => by rw [one_pow]; exact by' i hi1 (hi.trans hj)
    refine (show ‖iteratedFDeriv ℝ j (T ∘ fun w => ((R • w, g w) : V)) w‖ ≤ _ from h).trans ?_
    have hf : (j.factorial : ℝ) ≤ 24 := by exact_mod_cast (Nat.factorial_le hj).trans (by decide)
    rw [one_pow, mul_one]
    have := mul_le_mul_of_nonneg_right hf M5
    simp only [D]; linarith
  have zj (w : ℂ) (j : ℕ) : iteratedFDeriv ℝ j (fun _ : ℂ => (0 : ℝ)) w = 0 := by simp
  have moveA {w} (hw : w ∈ interior (unitRing true)) : ContDiffAt ℝ 4 (fun w => Z w - A w) w ∧ ∀ j ≤ 4, ‖iteratedFDeriv ℝ j (fun w => Z w - A w) w‖ ≤ C₀ * ν := by
    obtain ⟨c, b⟩ := along f w (yO w hw _ (f0 w (interior_subset hw))) (cf hw) fun j _ hj => (bf' hw j hj).trans κ1
    exact rec q ν A w hq hν νt (nA w (interior_subset hw) _ (f0 w (interior_subset hw))).1 c b
  have move0 {w} (hw : w ∈ interior (unitRing true)) : ContDiffAt ℝ 4 (fun w => A w - A₀ w) w ∧ ∀ j ≤ 4, ‖iteratedFDeriv ℝ j (fun w => A w - A₀ w) w‖ ≤ C₂ * κ := by
    have e (w : ℂ) : ((R • w, (0 : ℝ)) : V) + (0, f w) = (R • w, f w) := by simp
    have z0 : |(0 : ℝ)| ≤ κ := by rw [abs_zero]; exact hκ.le
    have := difT O T (fun w => (R • w, 0)) (fun w => (0, f w)) w κ isOpen_interior cO (fun y hy => ball_subset_ball s1 (interior_subset hy).2) sTO bTO hκ κ1
      (yO w hw 0 z0) (by rw [e]; exact yO w hw _ (f0 w (interior_subset hw))) ((cR w).prodMk contDiffAt_const) (contDiffAt_const.prodMk (cf hw))
      (jets_prod_four (cR w) contDiffAt_const (fun j h1 _ => aj w j h1) fun j _ _ => by rw [zj, norm_zero]; exact zero_le_one) fun j hj => by
        have e : iteratedFDeriv ℝ j (fun w => ((0 : ℂ), f w)) w = _ := iteratedFDeriv_prodMk (f := fun _ => (0 : ℂ)) contDiffAt_const ((cf hw).of_le (by exact_mod_cast hj)) le_rfl
        rw [e, ContinuousMultilinearMap.opNorm_prod]
        refine max_le ?_ (bf' hw j hj)
        have z : iteratedFDeriv ℝ j (fun _ : ℂ => (0 : ℂ)) w = 0 := by simp
        rw [z, norm_zero]; exact hκ.le
    simpa only [e] using this
  -- the base points
  let ψ : ℂ → ℂ := fun w => R⁻¹ • (Z w).1 - w
  let ε := E * (R + κ ^ 2 / R + ν / R)
  have t0 : 0 ≤ R + κ ^ 2 / R + ν / R := by positivity
  have hε : 0 ≤ ε := by positivity
  have hε1 : ε ≤ 1 / 40 := by
    have h1 : κ ^ 2 / R ≤ ρ₀ := (div_le_iff₀ hR).mpr hκR
    have h2 : ν / R ≤ ρ₀ := (div_le_iff₀ hR).mpr hνR
    rw [le_div_iff₀ (by positivity)] at l6
    calc ε ≤ (E + 1) * (ρ₀ + ρ₀ + ρ₀) := mul_le_mul (by linarith) (by linarith) t0 (by positivity)
      _ ≤ 1 / 40 := by linarith
  have sψ : ContDiffOn ℝ 4 ψ (unitRing true) := (sZ.fst.const_smul R⁻¹).sub contDiffOn_id
  have bψ : ∀ j ≤ 4, ∀ x ∈ unitRing true, ‖iteratedFDerivWithin ℝ j ψ (unitRing true) x‖ ≤ ε := by
    refine within_of_interior (n := 4) uR (side_closure true ring_open) sψ fun j hj w hw => ?_
    have nw := mem_interior_iff_mem_nhds.mp hw
    have cj : (j : WithTop ℕ∞) ≤ 4 := by exact_mod_cast hj
    have cs : ContDiffAt ℝ 4 (cutShift P R f) w := sc.contDiffAt nw
    obtain ⟨c1, c2⟩ := fst_jet_four (moveA hw).1 (moveA hw).2
    have b1 : ∀ j ≤ 4, ‖iteratedFDeriv ℝ j (cutShift P R f) w‖ ≤ C₁ * (R ^ 2 + κ ^ 2) := fun j hj => by
      rw [← iteratedFDerivWithin_eq_iteratedFDeriv uR (cs.of_le (by exact_mod_cast hj)) (interior_subset hw)]
      exact bc j hj w (interior_subset hw)
    have eψ : ψ = fun w => R⁻¹ • (cutShift P R f w + (Z w - A w).1) := by
      funext w
      change R⁻¹ • (Z w).1 - w = R⁻¹ • ((A w).1 - R • w + ((Z w).1 - (A w).1))
      rw [show (A w).1 - R • w + ((Z w).1 - (A w).1) = (Z w).1 - R • w by abel, smul_sub, smul_smul, inv_mul_cancel₀ hR.ne', one_smul]
    rw [eψ]
    have e : iteratedFDeriv ℝ j (fun w => R⁻¹ • (cutShift P R f w + (Z w - A w).1)) w = R⁻¹ • iteratedFDeriv ℝ j (fun w => cutShift P R f w + (Z w - A w).1) w :=
      iteratedFDeriv_const_smul_apply (a := R⁻¹) (f := fun w => cutShift P R f w + (Z w - A w).1) ((cs.add c1).of_le cj)
    rw [e, norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ hR]
    refine (jets_add_four cs c1 b1 c2 j hj).trans ?_
    have e2 : R * ε = E * (R ^ 2 + κ ^ 2 + ν) := by simp only [ε]; field_simp
    rw [e2]
    have h1 := mul_le_mul_of_nonneg_left (show R ^ 2 + κ ^ 2 ≤ R ^ 2 + κ ^ 2 + ν by linarith) hC₁
    have h2 := mul_le_mul_of_nonneg_left (show ν ≤ R ^ 2 + κ ^ 2 + ν by have := sq_nonneg R; have := sq_nonneg κ; linarith) hC₀
    simp only [E]; linarith
  have edψ : true = true → ∀ x ∈ unitRing true, x.re = 0 → (ψ x).re = 0 := fun _ x hx h0 => by
    have h1 : (R • x).re = 0 := by rw [Complex.smul_re, h0, smul_zero]
    have h2 : (A x).1.re = 0 := hTs.edge rfl _ (mt x hx _ (f0 x hx)) h1
    have h3 : (Z x).1.re = 0 := back_edge (mB x hx).1 h2
    simp only [ψ, Complex.smul_re, Complex.sub_re, h3, h0, smul_eq_mul, mul_zero, sub_self]
  -- the heights over the base
  let k : ℂ → ℝ := fun w => (Z w).2 - B (Z w).1
  let κ' := L * (κ + ν)
  have hκ' : 0 < κ' := by positivity
  have κ'1 : κ' ≤ 1 := by
    rw [le_div_iff₀ (by positivity)] at l5
    calc κ' ≤ L * (ρ₀ + ρ₀) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      _ ≤ 1 := by linarith
  have in1 {y : V} (h : ‖y‖ < s) : y.1 ∈ ball (0 : ℂ) s := mem_ball_zero_iff.mpr ((norm_fst_le y).trans_lt h)
  have pk (w) (hw : w ∈ interior (unitRing true)) : ContDiffAt ℝ 4 k w ∧ ∀ j ≤ 4, ‖iteratedFDeriv ℝ j k w‖ ≤ κ' + C₃ * κ' := by
    have nw := mem_interior_iff_mem_nhds.mp hw
    have hw' := interior_subset hw
    have z0 : |(0 : ℝ)| ≤ κ := by rw [abs_zero]; exact hκ.le
    let δ : ℂ → V := fun w => (A w - A₀ w) + (Z w - A w)
    have eδ (w : ℂ) : δ w = Z w - A₀ w := by simp only [δ]; abel
    have cδ : ContDiffAt ℝ 4 δ w := (move0 hw).1.add (moveA hw).1
    have bδ : ∀ j ≤ 4, ‖iteratedFDeriv ℝ j δ w‖ ≤ κ' := fun j hj => (jets_add_four (move0 hw).1 (moveA hw).1 (move0 hw).2 (moveA hw).2 j hj).trans (by
      have a1 := mul_nonneg hC₀ hκ.le
      have a2 := mul_nonneg hC₂ hν.le
      simp only [κ', L]; linarith)
    obtain ⟨c1, b1⟩ := fst_jet_four cδ bδ
    obtain ⟨c2, b2⟩ := snd_jet_four cδ bδ
    obtain ⟨c0, b0⟩ := along (fun _ => 0) w (yO w hw 0 z0) contDiffAt_const fun j _ _ => by rw [zj, norm_zero]; exact zero_le_one
    have b0' : ∀ j, 1 ≤ j → j ≤ 4 → ‖iteratedFDeriv ℝ j (fun w => (A₀ w).1) w‖ ≤ D := fun j h1 hj => by
      refine ((ContinuousLinearMap.fst ℝ ℂ ℝ).norm_iteratedFDeriv_comp_left (c0.of_le (by exact_mod_cast hj)) le_rfl).trans ?_
      exact (mul_le_of_le_one_left (norm_nonneg _) (ContinuousLinearMap.norm_fst_le _ _ _)).trans (b0 j h1 hj)
    have e1 (w : ℂ) : (A₀ w).1 + (δ w).1 = (Z w).1 := by rw [eδ, Prod.fst_sub]; exact add_sub_cancel _ _
    obtain ⟨d1, d2⟩ := difB (ball 0 s) B (fun w => (A₀ w).1) (fun w => (δ w).1) w κ' isOpen_ball (convex_ball _ _) (ball_subset_ball s1)
      ((contDiffOn_infty.mp sB 5).mono (ball_subset_ball sr)) (fun j hj x hx => bB j hj x (ball_subset_ball sr hx)) hκ' κ'1 (in1 (nA w hw' 0 z0).2)
      (by rw [e1]; exact in1 (mem_ball_zero_iff.mp (mB w hw').2)) c0.fst c1 b0' b1
    simp only [e1] at d1 d2
    have ev : k =ᶠ[𝓝 w] fun w => (δ w).2 - (B (Z w).1 - B (A₀ w).1) := by
      filter_upwards [nw] with x hx
      have h := zB (R • x) (tube_mono true s4 (mt x hx 0 z0))
      change (Z x).2 - B (Z x).1 = (δ x).2 - (B (Z x).1 - B (A₀ x).1)
      rw [eδ, Prod.snd_sub, show (A₀ x).2 = B (A₀ x).1 from h]; ring
    refine ⟨(c2.sub d1).congr_of_eventuallyEq ev, fun j hj => ?_⟩
    rw [(ev.iteratedFDeriv ℝ j).eq_of_nhds]
    exact jets_sub_four c2 d1 b2 d2 j hj
  obtain ⟨ξ, a1, a2, -, -, -, a6⟩ := height true ψ k ε (κ' + C₃ * κ') hε hε1 (by positivity) sψ bψ edψ (fun w hw => (pk w hw).1.contDiffWithinAt) fun j hj w hw => (pk w hw).2 j hj
  have oM : IsOpen {p : ℂ | 13 / 20 < ‖p‖ ∧ ‖p‖ < 37 / 20} := (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have uM : UniqueDiffOn ℝ (midRing true) := (side_unique true).inter oM
  have cψ := sψ.differentiableOn (by norm_num)
  have mf : MapsTo (fun p => p + ξ p) (midRing true) (unitRing true) := fun p hp => (a2 p hp).1
  have sξ : ContDiffOn ℝ 4 (fun p => p + ξ p) (midRing true) := inverse_smooth_within_four (Q := fun w => w + ψ w) uR uM (contDiffOn_id.add sψ) (fun x hx => by
    have h := (hasFDerivWithinAt_id (𝕜 := ℝ) x (unitRing true)).add (cψ x hx).hasFDerivWithinAt
    have e : fderivWithin ℝ (fun w => w + ψ w) (unitRing true) x = ContinuousLinearMap.id ℝ ℂ + fderivWithin ℝ ψ (unitRing true) x := h.fderivWithin (uR x hx)
    rw [e, add_sub_cancel_left, ← norm_iteratedFDerivWithin_one _ (uR x hx)]
    exact (bψ 1 (by norm_num) x hx).trans (by linarith)) (continuousOn_id.add a1) mf fun p hp => (a2 p hp).2.2.1
  have sk : ContDiffOn ℝ 4 k (unitRing true) := by
    have h : ContDiffOn ℝ 4 (fun w => B (Z w).1) (unitRing true) :=
      ContDiffOn.comp (g := B) (f := fun w => (Z w).1) (t := ball 0 r) (contDiffOn_infty.mp sB 4) sZ.fst fun w hw => ball_subset_ball sr (in1 (mem_ball_zero_iff.mp (mB w hw).2))
    exact sZ.snd.sub h
  have sH : ContDiffOn ℝ 4 (fun p => k (p + ξ p)) (midRing true) := sk.comp sξ mf
  have c3 : C₄ * (κ' + C₃ * κ') ≤ (E + C₄ * (L + C₃ * L)) * (κ + ν) := by
    have : 0 ≤ E * (κ + ν) := by positivity
    calc C₄ * (κ' + C₃ * κ') = C₄ * (L + C₃ * L) * (κ + ν) := by simp only [κ']; ring
      _ ≤ _ := by rw [add_mul]; exact le_add_of_nonneg_left this
  refine ⟨ξ, fun p => k (p + ξ p), a1, fun p hp => ?_, sH, within_of_interior (n := 4) uM (side_closure true oM) sH fun j hj p hp => (a6 j hj p hp).trans c3⟩
  obtain ⟨h1, h2, h3, h4⟩ := a2 p hp
  have h5 : (Z (p + ξ p)).1 = R • p := by
    have e : R⁻¹ • (Z (p + ξ p)).1 = p := by simpa only [ψ, add_sub_cancel] using h3
    rw [← e, smul_smul, mul_inv_cancel₀ hR.ne', one_smul, e]
  have h6 : (R • p, B (R • p) + k (p + ξ p)) = Z (p + ξ p) := by
    refine Prod.ext h5.symm ?_
    change B (R • p) + ((Z (p + ξ p)).2 - B (Z (p + ξ p)).1) = _
    rw [h5]; ring
  obtain ⟨g1, g2⟩ := recentre_back (mB _ h1).1
  refine ⟨h1, h2.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) t0), ?_, ?_, h6.symm, fun x hx hd he => h4 x hx hd ?_⟩
  · rw [h6]; exact g1
  · rw [h6]; exact g2.symm
  · simp only [ψ, add_sub_cancel]
    change R⁻¹ • (recentreBack q (T (R • x, f x))).1 = p
    rw [he, smul_smul, inv_mul_cancel₀ hR.ne', one_smul]

theorem recentred_centre_height_four {χ : ℂ → ℝ} (sχ : ContDiff ℝ ∞ χ) (χ1 : ∀ w, ‖w‖ ≤ 6 / 5 → χ w = 1) {r r₀ r₁ r₂ K N : ℝ} {M : ℕ → ℝ} (hr : 0 < r) (hr₀ : 0 < r₀) (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hM : ∀ n, 0 ≤ M n) (hN : 0 ≤ N) (hK : 0 ≤ K) :
    ∃ ρ₀ C : ℝ, 0 < ρ₀ ∧ 0 ≤ C ∧ ∀ (T G : V → V) (B : ℝ × ℝ → ℝ) (a F : ℂ → ℝ) (q : Par) (R κ ν : ℝ), TubeBounds true T r M → TubeInverse true T G r₁ r₂ →
      (∀ j ≤ 5, ∀ y ∈ tube true r₁, ‖iteratedFDerivWithin ℝ j G (tube true r₁) y‖ ≤ N) → MapsTo (fun y => (T y).1) (tube true r) (side true) → MiddleJets r₀ K B →
      (∀ x : ℂ, (x, (0 : ℝ)) ∈ tube true r → ‖(T (x, 0)).1‖ < r₀ → (T (x, 0)).2 = pull B (T (x, 0)).1) →
      ‖q‖ ≤ ν → 0 < ν → ν ≤ ρ₀ * R → 0 < R → R ≤ ρ₀ → 0 < κ → κ ≤ ρ₀ → κ ^ 2 ≤ ρ₀ * R →
      ContDiffOn ℝ 4 a (unitRing true) → (∀ j ≤ 4, ∀ w ∈ unitRing true, ‖iteratedFDerivWithin ℝ j a (unitRing true) w‖ ≤ κ) →
      ContDiffOn ℝ 4 (fun w => F ((5 / 4 * R) • w)) (unitRing true) →
      (∀ j ≤ 4, ∀ w ∈ unitRing true, ‖iteratedFDerivWithin ℝ j (fun w => F ((5 / 4 * R) • w)) (unitRing true) w‖ ≤ κ) →
      ∃ (o : ℂ → ℝ) (ξ : ℂ → ℂ) (H : ℂ → ℝ), ContDiffOn ℝ 4 o (outerRing true) ∧
        (∀ w ∈ outerRing true, (∃ x ∈ side true, ‖x - R • w‖ ≤ R / 10 ∧ (q, (R • w, o w)) ∈ recentreOpen ∧ T (x, F x) = recentre q (R • w, o w)) ∧
          ∀ x ∈ side true, ‖x - R • w‖ ≤ R / 10 → (recentreBack q (T (x, F x))).1 = R • w → (recentreBack q (T (x, F x))).2 = o w) ∧
        let g := fun w => χ w * (pull B (R • w) + a w) + (1 - χ w) * o w
        ContDiffOn ℝ 4 g (unitRing true) ∧ ContinuousOn ξ (midRing true) ∧
        (∀ p ∈ midRing true, p + ξ p ∈ unitRing true ∧ (q, (R • (p + ξ p), g (p + ξ p))) ∈ recentreOpen ∧ ‖ξ p‖ ≤ C * (R + κ ^ 2 / R + ν / R) ∧
          T (R • p, H p) = recentre q (R • (p + ξ p), g (p + ξ p)) ∧ ∀ x ∈ side true, ‖x - p‖ ≤ 1 / 10 → (G (recentre q (R • x, g x))).1 = R • p → x = p + ξ p) ∧
        ContDiffOn ℝ 4 H (midRing true) ∧ ∀ j ≤ 4, ∀ p ∈ midRing true, ‖iteratedFDerivWithin ℝ j H (midRing true) p‖ ≤ C * (κ + ν) := by
  let s := min (min r r₀) (min 1 (1 / (M 2 + 1)))
  have M2 := hM 2
  have hs : 0 < s := by positivity
  have q1 : s ≤ r := (min_le_left _ _).trans (min_le_left _ _)
  have q2 : s ≤ r₀ := (min_le_left _ _).trans (min_le_right _ _)
  have q4 : M 2 * s ≤ 1 := by
    have h : s ≤ 1 / (M 2 + 1) := (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h
    linarith
  obtain ⟨ρ₁, C₁, hρ₁, hC₁, outer⟩ := recentred_outer_height_four hs hM hK
  obtain ⟨ρ₂, C₂, hρ₂, hC₂, height⟩ := recentred_height_four hr₁ hN
  obtain ⟨ρ₃, hρ₃, ring₀⟩ := base_over_ring true hs hr₂ hM hK
  obtain ⟨C₃, hC₃, blend⟩ := blend_within_four sχ χ1
  let L := C₃ * (1 + 24 * C₁)
  have hL : 1 ≤ L := one_le_mul_of_one_le_of_one_le hC₃ (by linarith)
  let W := 32 * K ^ 2 + 8 * L ^ 2 + 4 * K + 2 * L + 1
  have hW : 1 ≤ W := by have : 0 ≤ 32 * K ^ 2 + 8 * L ^ 2 + 4 * K + 2 * L := by positivity
                        simp only [W]; linarith
  let ρ₀ := min (min (min (ρ₁ / 2) ρ₃) (min (ρ₂ / W) (1 / 2))) (min (r₀ / 4) (1 / (100 * (C₁ + 1))))
  have hρ₀ : 0 < ρ₀ := by positivity
  refine ⟨ρ₀, C₂ * W, hρ₀, by positivity, ?_⟩
  intro T G B a F q R κ ν hT hG bG mT hB base hq hν hνR hR hRρ hκ hκρ hκR ca ba cF bF
  have l := le_refl ρ₀
  simp only [ρ₀, le_min_iff] at l
  change (((ρ₀ ≤ _ ∧ ρ₀ ≤ _) ∧ ρ₀ ≤ _ ∧ ρ₀ ≤ _) ∧ ρ₀ ≤ _ ∧ ρ₀ ≤ _) at l
  obtain ⟨⟨⟨l1, l2⟩, l3, l4⟩, l5, l6⟩ := l
  have l3' : W * ρ₀ ≤ ρ₂ := by rw [le_div_iff₀ (by positivity)] at l3; linarith
  have ρW : ρ₀ ≤ W * ρ₀ := le_mul_of_one_le_left hρ₀.le hW
  have hT' := hT.mono hs q1
  have mT' : MapsTo (fun y => (T y).1) (tube true s) (side true) := fun y hy => mT (tube_mono true q1 hy)
  have nT (y) (hy : y ∈ tube true s) : ‖T y‖ ≤ 2 * ‖y‖ := by
    have h1 := tube_second hT' hs M2 hy
    have h2 : M 2 * ‖y‖ ^ 2 ≤ ‖y‖ := by
      have : M 2 * ‖y‖ ≤ 1 := (mul_le_mul_of_nonneg_left (mem_ball_zero_iff.mp hy.2).le M2).trans q4
      calc M 2 * ‖y‖ ^ 2 = M 2 * ‖y‖ * ‖y‖ := by ring
        _ ≤ 1 * ‖y‖ := mul_le_mul_of_nonneg_right this (norm_nonneg _)
        _ = _ := one_mul _
    have h3 := norm_le_norm_add_norm_sub y (T y)
    rw [norm_sub_rev] at h3
    linarith
  have zB (x : ℂ) (hx : (x, (0 : ℝ)) ∈ tube true (s / 4)) : (T (x, 0)).2 = pull B (T (x, 0)).1 := by
    have hx' : (x, (0 : ℝ)) ∈ tube true s := tube_mono true (by linarith) hx
    refine base x (tube_mono true q1 hx') ?_
    have := (norm_fst_le _).trans (nT _ hx')
    have h2 := mem_ball_zero_iff.mp hx.2
    linarith
  obtain ⟨sB, bB⟩ := hB.within q2 true
  have inB {x : ℂ} (hx : x ∈ ball (0 : ℂ) s) : ‖x‖ < r₀ := (mem_ball_zero_iff.mp hx).trans_le q2
  have zG := ring₀ T G B r₁ R hT' hG mT' nT sB bB zB hR (hRρ.trans l2)
  -- the outer sheet
  have R1 : 0 < 5 / 4 * R := by positivity
  have R54 : ρ₀ * R ≤ ρ₁ * (5 / 4 * R) := by
    calc ρ₀ * R ≤ ρ₁ * R := mul_le_mul_of_nonneg_right (by linarith) hR.le
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) hρ₁.le
  obtain ⟨ξ₁, H₁, -, d2, d3, d4⟩ := outer T (pull B) (fun w => F ((5 / 4 * R) • w)) q (5 / 4 * R) κ ν hT' nT (fun x hx => (hB.pull_at (inB hx)).contDiffWithinAt)
    (fun j hj x hx => (pull_jet B x j).trans (hB.jets j (by omega) _ (mem_ball_zero_iff.mpr ((plane_norm x).trans_lt (inB hx))))) zB hq hν (hνR.trans R54) R1 (by linarith) hκ (by linarith) (hκR.trans R54) cF bF
  have mO : MapsTo (fun w : ℂ => (4 / 5 : ℝ) • w) (outerRing true) (midRing true) := fun w hw => by
    refine ⟨by change (4 / 5 : ℝ) • w ∈ side true; rw [Complex.real_smul]; exact side_smul (by norm_num) hw.1, ?_⟩
    have n : ‖(4 / 5 : ℝ) • w‖ = 4 / 5 * ‖w‖ := by rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    have h1 := hw.2.1
    have h2 := hw.2.2
    change 13 / 20 < ‖(4 / 5 : ℝ) • w‖ ∧ ‖(4 / 5 : ℝ) • w‖ < 37 / 20
    rw [n]; constructor <;> linarith
  have k1 (w : ℂ) : (5 / 4 * R) • ((4 / 5 : ℝ) • w) = R • w := by rw [smul_smul]; congr 1; ring
  let h : ℂ → ℝ := fun w => H₁ ((4 / 5 : ℝ) • w)
  let o : ℂ → ℝ := fun w => pull B (R • w) + h w
  have oM : IsOpen {p : ℂ | 13 / 20 < ‖p‖ ∧ ‖p‖ < 37 / 20} := (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have uM : UniqueDiffOn ℝ (midRing true) := (side_unique true).inter oM
  obtain ⟨ch, bh⟩ := within_dilate_four (outerRing_unique true) uM (by norm_num : (0 : ℝ) ≤ 4 / 5) (by norm_num) (by positivity) mO d3 d4
  have small : C₁ * (5 / 4 * R + κ ^ 2 / (5 / 4 * R) + ν / (5 / 4 * R)) ≤ 2 / 25 := by
    have p0 : ρ₀ * R ≤ ρ₀ * (5 / 4 * R) := mul_le_mul_of_nonneg_left (by linarith) hρ₀.le
    have h1 : κ ^ 2 / (5 / 4 * R) ≤ ρ₀ := (div_le_iff₀ R1).mpr (hκR.trans p0)
    have h1' : ν / (5 / 4 * R) ≤ ρ₀ := (div_le_iff₀ R1).mpr (hνR.trans p0)
    have h2 : 100 * (C₁ + 1) * ρ₀ ≤ 1 := by rw [le_div_iff₀ (by positivity)] at l6; linarith
    have h3 : C₁ * (5 / 4 * R + κ ^ 2 / (5 / 4 * R) + ν / (5 / 4 * R)) ≤ C₁ * (13 / 4 * ρ₀) := mul_le_mul_of_nonneg_left (by linarith) hC₁
    linarith
  have ho (w) (hw : w ∈ outerRing true) : (∃ x ∈ side true, ‖x - R • w‖ ≤ R / 10 ∧ (q, (R • w, o w)) ∈ recentreOpen ∧ T (x, F x) = recentre q (R • w, o w)) ∧
      ∀ x ∈ side true, ‖x - R • w‖ ≤ R / 10 → (recentreBack q (T (x, F x))).1 = R • w → (recentreBack q (T (x, F x))).2 = o w := by
    obtain ⟨e0, e1, e2, e3, e4, e5⟩ := d2 _ (mO hw)
    simp only [k1] at e2 e3 e4 e5
    refine ⟨⟨_, by change (5 / 4 * R) • _ ∈ side true; rw [Complex.real_smul]; exact side_smul R1.le e0.1, ?_, e2, e3⟩, fun x hx hd he => ?_⟩
    · rw [smul_add, k1, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg R1.le]
      calc _ ≤ 5 / 4 * R * (2 / 25) := mul_le_mul_of_nonneg_left (e1.trans small) R1.le
        _ = _ := by ring
    · let y : ℂ := (5 / 4 * R)⁻¹ • x
      have k2 : (5 / 4 * R) • y = x := by simp only [y]; rw [smul_smul, mul_inv_cancel₀ R1.ne', one_smul]
      have hy : y ∈ side true := by simp only [y]; rw [Complex.real_smul]; exact side_smul (by positivity) hx
      have dy : ‖y - (4 / 5 : ℝ) • w‖ ≤ 1 / 10 := by
        have : (5 / 4 * R) • (y - (4 / 5 : ℝ) • w) = x - R • w := by rw [smul_sub, k2, k1]
        have n := congrArg norm this
        rw [norm_smul, Real.norm_of_nonneg R1.le] at n
        have : 5 / 4 * R * ‖y - (4 / 5 : ℝ) • w‖ ≤ R / 10 := by rw [n]; exact hd
        by_contra hc
        have := mul_lt_mul_of_pos_left (not_le.mp hc) R1
        linarith
      have := e5 y hy dy (by rw [k2, he])
      rw [← this, k2] at e4
      exact congrArg Prod.snd e4
  -- the interpolation
  let σ := κ + ν
  have hσ : 0 < σ := by positivity
  obtain ⟨cδ, bδ⟩ := blend true a h κ (24 * (C₁ * σ)) hκ.le (by positivity) ca ba ch bh
  have Lκ : C₃ * (κ + 24 * (C₁ * σ)) ≤ L * σ := by
    have : C₃ * κ ≤ C₃ * σ := mul_le_mul_of_nonneg_left (by simp only [σ]; linarith) (by linarith)
    simp only [L]; linarith
  let δ : ℂ → ℝ := fun w => χ w * a w + (1 - χ w) * h w
  let g : ℂ → ℝ := fun w => χ w * (pull B (R • w) + a w) + (1 - χ w) * o w
  have eg (w : ℂ) : g w = pull B (R • w) + δ w := by simp only [g, δ, o]; ring
  have R11 : R ≤ 1 := by linarith
  obtain ⟨cb, bb⟩ := middle_ring_four hB hK hR R11 (by linarith) true
  let μ := 4 * K * R ^ 2
  have hμ : 0 ≤ μ := by positivity
  have uR := unitRing_unique true
  have cg : ContDiffOn ℝ 4 g (unitRing true) := (cb.add cδ).congr fun w _ => eg w
  have bg : ∀ j ≤ 4, ∀ w ∈ unitRing true, ‖iteratedFDerivWithin ℝ j g (unitRing true) w‖ ≤ μ + L * σ := fun j hj w hw => by
    rw [iteratedFDerivWithin_congr (fun w _ => eg w) hw]
    exact within_add uR cb cδ bb (fun j hj w hw => (bδ j hj w hw).trans Lκ) j hj w hw
  have R2 : R ^ 2 ≤ R := by rw [sq]; exact mul_le_of_le_one_left hR.le R11
  have ν1 : ν ≤ ρ₀ := hνR.trans (mul_le_of_le_one_right hρ₀.le R11)
  have νν : ν ^ 2 ≤ ν := by rw [sq]; exact mul_le_of_le_one_left hν.le (by linarith)
  have K2 := sq_nonneg K
  have L2 := sq_nonneg L
  have μ2 : μ ^ 2 ≤ 16 * K ^ 2 * R ^ 2 := by
    calc μ ^ 2 = 16 * K ^ 2 * R ^ 2 * R ^ 2 := by simp only [μ]; ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) (R2.trans R11)
  have sq1 : (μ + L * σ) ^ 2 ≤ 32 * K ^ 2 * R ^ 2 + 4 * L ^ 2 * κ ^ 2 + 4 * L ^ 2 * ν := by
    have h1 : (μ + L * σ) ^ 2 ≤ 2 * μ ^ 2 + 2 * (L ^ 2 * σ ^ 2) := by linarith [sq_nonneg (μ - L * σ), mul_pow L σ 2, (by ring : (μ + L * σ) ^ 2 + (μ - L * σ) ^ 2 = 2 * μ ^ 2 + 2 * (L * σ) ^ 2)]
    have h2 : σ ^ 2 ≤ 2 * κ ^ 2 + 2 * ν := by linarith [sq_nonneg (κ - ν), (by ring : (κ + ν) ^ 2 + (κ - ν) ^ 2 = 2 * κ ^ 2 + 2 * ν ^ 2), show σ ^ 2 = (κ + ν) ^ 2 from rfl]
    have h3 := mul_le_mul_of_nonneg_left h2 L2
    linarith
  have ρR : 0 < ρ₀ * R := by positivity
  have cond1 : (μ + L * σ) ^ 2 ≤ ρ₂ * R := by
    have h1 : 32 * K ^ 2 * R ^ 2 ≤ 32 * K ^ 2 * (ρ₀ * R) := mul_le_mul_of_nonneg_left (by rw [sq]; exact mul_le_mul_of_nonneg_right hRρ hR.le) (by positivity)
    have h2 : 4 * L ^ 2 * κ ^ 2 ≤ 4 * L ^ 2 * (ρ₀ * R) := mul_le_mul_of_nonneg_left hκR (by positivity)
    have h3 : 4 * L ^ 2 * ν ≤ 4 * L ^ 2 * (ρ₀ * R) := mul_le_mul_of_nonneg_left hνR (by positivity)
    have h4 : (32 * K ^ 2 + 8 * L ^ 2) * (ρ₀ * R) ≤ W * (ρ₀ * R) := mul_le_mul_of_nonneg_right (by simp only [W]; linarith) ρR.le
    have h5 : W * ρ₀ * R ≤ ρ₂ * R := mul_le_mul_of_nonneg_right l3' hR.le
    linarith
  have t1 : L * σ ≤ 2 * L * ρ₀ := by
    have := mul_le_mul_of_nonneg_left (show σ ≤ 2 * ρ₀ by simp only [σ]; linarith) (zero_le_one.trans hL)
    linarith
  have t2 : μ ≤ 4 * K * ρ₀ := mul_le_mul_of_nonneg_left (R2.trans hRρ) (by positivity)
  have t3 : (4 * K + 2 * L) * ρ₀ ≤ W * ρ₀ := mul_le_mul_of_nonneg_right (by simp only [W]; linarith) hρ₀.le
  have cond2 : μ + L * σ ≤ ρ₂ := by linarith
  have Lσ : 0 < L * σ := by positivity
  obtain ⟨ξ, H, a1, a2, a3, a4⟩ := height T G r₂ hG bG q R (μ + L * σ) (L * σ) ν g (fun w => pull B (R • w)) hq hν hR (by linarith) (by positivity) cond2 cond1
    (hνR.trans (mul_le_mul_of_nonneg_right (by linarith) hR.le)) Lσ (by linarith) cg bg (cb.mono interior_subset)
    (fun j hj w hw => by
      have hn := mem_interior_iff_mem_nhds.mp hw
      rw [← iteratedFDerivWithin_eq_iteratedFDeriv uR ((cb.contDiffAt hn).of_le (by exact_mod_cast hj)) (interior_subset hw)]
      exact (bb j hj w (interior_subset hw)).trans (by linarith))
    (fun j hj w hw => by
      have hn := mem_interior_iff_mem_nhds.mp hw
      have ev : (fun w => g w - pull B (R • w)) = δ := funext fun w => by rw [eg w, add_sub_cancel_left]
      rw [ev, ← iteratedFDerivWithin_eq_iteratedFDeriv uR ((cδ.contDiffAt hn).of_le (by exact_mod_cast hj)) (interior_subset hw)]
      exact (bδ j hj w (interior_subset hw)).trans Lκ)
    (fun w hw => zG w (interior_subset hw))
  have so : ContDiffOn ℝ 4 o (outerRing true) := (cb.mono fun w hw => ⟨hw.1, by linarith [hw.2.1], hw.2.2⟩).add ch
  have W1 : L + 1 ≤ W := by simp only [W]; linarith [show 0 ≤ 32 * K ^ 2 + 8 * L ^ 2 + 4 * K by positivity]
  refine ⟨o, ξ, H, so, ho, cg, a1, fun p hp => ?_, a3, fun j hj p hp => (a4 j hj p hp).trans ?_⟩
  · obtain ⟨b1, b2, b3, b4, b5⟩ := a2 p hp
    refine ⟨b1, b2, b3.trans ?_, b4, b5⟩
    rw [mul_assoc C₂]
    refine mul_le_mul_of_nonneg_left ?_ hC₂
    have k4 : 0 ≤ κ ^ 2 / R := by positivity
    have k5 : 0 ≤ ν / R := by positivity
    have k6 : (μ + L * σ) ^ 2 / R ≤ 32 * K ^ 2 * R + 4 * L ^ 2 * (κ ^ 2 / R) + 4 * L ^ 2 * (ν / R) := by
      rw [div_le_iff₀ hR]
      refine sq1.trans (le_of_eq ?_)
      field_simp
    have k7 : 32 * K ^ 2 + 1 ≤ W := by simp only [W]; linarith [show 0 ≤ 8 * L ^ 2 + 4 * K + 2 * L by positivity]
    have k8 : 4 * L ^ 2 + 1 ≤ W := by simp only [W]; linarith [show 0 ≤ 32 * K ^ 2 + 4 * L ^ 2 + 4 * K + 2 * L by positivity]
    have m1 := mul_le_mul_of_nonneg_right k7 hR.le
    have m2 := mul_le_mul_of_nonneg_right k8 k4
    have m3 := mul_le_mul_of_nonneg_right k8 k5
    linarith
  · rw [mul_assoc C₂]
    refine mul_le_mul_of_nonneg_left ?_ hC₂
    calc L * σ + ν ≤ (L + 1) * σ := by simp only [σ]; linarith
      _ ≤ W * σ := mul_le_mul_of_nonneg_right W1 hσ.le

theorem stacking_height_ring_four (n : ℕ → ℕ) (m : ℕ) {d : ℝ} (hd : 0 < d) : ∃ C : ℝ, 0 < C ∧ ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ (v : (i : ℕ) → Fin (n i + 1) → Real.Angle) (q : ℝ)
    (z : StackingNormalizedHeightInput n m), 0 < q → q ≤ 1 → ‖z.2.2‖ < |Real.log τ| → stackingPhaseMetricSeparated n m v z.2.1 d → stackingPhysicalNormalizedEndData n m v q τ |Real.log τ| z →
      let β := stackingPhysicalRadialGrowth (m + 2) (fun r => q ^ (r - 1)) (stackingPhysicalHeightOffset n m v z) |Real.log τ|
      let a := stackingPhysicalAngle n m v z
      let u := stackingSheetField (m + 2) (stackingHeightSourceCount n) a (stackingPhysicalWaist n m v q τ z) β
      ∀ i, 0 < i ∧ i < m + 2 → ∀ j k, k = i ∨ k = i + 1 → ∀ s : ℝ, Real.sqrt τ / 4 ≤ s → s ≤ 8 * Real.sqrt τ →
        let θ := Real.Angle.toReal (a i j)
        RingJets true 4 (C * (τ * |Real.log τ|)) (fun w => u k (cylinderPoint T₀ (markPoint (4 / 5) θ (s • w)))) ∧
        RingJets true 4 (C * (τ * |Real.log τ|)) fun w => u k (cylinderPoint T₀ (markPoint (4 / 5) θ (s • w))) / halfLength (4 / 5) θ (s • w) := by
  obtain ⟨C₁, hC₁, bound⟩ := wall_height_bound_four
  obtain ⟨r₁, C₂, hr₁, hC₂, len⟩ := length_jets_on_four stackBox_compact stackBox_range (e := fun t => t⁻¹) fun t ht => contDiffAt_inv ℝ ht
  obtain ⟨L, hL, sizes⟩ := stack_sizes n m
  let C₀ := C₁ * (16 * L)
  have hC₀ : 0 < C₀ := by positivity
  let C₃ := 1296 * C₀
  have hC₃ : 0 < C₃ := by positivity
  refine ⟨16 * C₃ * (C₂ + 1), by positivity, ?_⟩
  filter_upwards [root_log_small (show 0 < min (min (1 / 32) (d / 40)) (r₁ / 16) by positivity), self_mem_nhdsWithin] with τ small ht
  have ht : 0 < τ := ht
  intro v q z hq hq1 hz sep data β a u i hi j k hk s s1 s2 θ
  have hρ : 0 < Real.sqrt τ := Real.sqrt_pos.mpr ht
  have sq : Real.sqrt τ * Real.sqrt τ = τ := Real.mul_self_sqrt ht.le
  obtain ⟨sm, -, lg1⟩ := small
  simp only [le_min_iff] at sm
  obtain ⟨⟨sm1, sm2⟩, sm3⟩ := sm
  have t1 : τ < 1 := by
    have : Real.sqrt τ * Real.sqrt τ ≤ 1 / 32 * Real.sqrt τ := mul_le_mul_of_nonneg_right sm1 hρ.le
    linarith
  have hs : 0 < s := by linarith
  let r := 5 * s / 24
  have hr : 0 < r := by positivity
  have r1 : r ≤ 1 := by simp only [r]; linarith
  obtain ⟨b1, b2⟩ := sizes τ ht t1 v q z hq hq1 hz data k (Finset.mem_Icc.mpr (by omega))
  change |β k| ≤ _ at b1
  let D : Set (ℝ × ℝ) := {v | 0 ≤ v.1 ∧ 3 < ‖(⟨v.1, v.2⟩ : ℂ)‖ ∧ ‖(⟨v.1, v.2⟩ : ℂ)‖ < 12}
  have pt (v : ℝ × ℝ) : (T₀ + r * v.1, θ + r * v.2) = markPoint (4 / 5) θ ((s / 6) • (⟨v.1, v.2⟩ : ℂ)) := by
    refine Prod.ext ?_ ?_
    · change T₀ + 5 * s / 24 * v.1 = T₀ + ((s / 6) • (⟨v.1, v.2⟩ : ℂ)).re / (4 / 5)
      rw [Complex.smul_re, smul_eq_mul]; ring
    · change θ + 5 * s / 24 * v.2 = θ + ((s / 6) • (⟨v.1, v.2⟩ : ℂ)).im / (4 / 5)
      rw [Complex.smul_im, smul_eq_mul]; ring
  have reg (v : ℝ × ℝ) (hv : v ∈ D) : (T₀ + r * v.1, θ + r * v.2) ∈ wallRegion (markAngle (ell := m + 2) (k := k) a) r := by
    rw [pt v]
    have n : ‖(s / 6) • (⟨v.1, v.2⟩ : ℂ)‖ = s / 6 * ‖(⟨v.1, v.2⟩ : ℂ)‖ := by rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    refine stack_ring_region sep hi hk j hs (by linarith) (by linarith) ?_ ?_ ?_
    · rw [Complex.smul_re, smul_eq_mul]; exact mul_nonneg (by positivity) hv.1
    · rw [n]; have := mul_lt_mul_of_pos_left hv.2.1 (show 0 < s / 6 by positivity); linarith
    · rw [n]; have := mul_lt_mul_of_pos_left hv.2.2 (show 0 < s / 6 by positivity); linarith
  have T5 : T₀ ≤ 2 := by
    rw [Real.artanh]
    have : Real.sqrt ((1 + 4 / 5) / (1 - 4 / 5)) = 3 := by rw [show ((1 : ℝ) + 4 / 5) / (1 - 4 / 5) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [this]
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)]
  have top (v : ℝ × ℝ) (hv : v ∈ D) : T₀ + r * v.1 ≤ 5 := by
    have h1 : v.1 ≤ 12 := ((le_abs_self _).trans (Complex.abs_re_le_norm (⟨v.1, v.2⟩ : ℂ))).trans hv.2.2.le
    have := mul_le_mul_of_nonneg_left h1 hr.le
    simp only [r] at this ⊢; linarith
  -- the radial part and the poles
  let f₁ : ℝ × ℝ → ℝ := fun x => wallField (J := Fin 0) (β k) (fun _ => 0) (fun _ => 0) (T₀ + r * x.1, θ + r * x.2)
  let f₂ : ℝ × ℝ → ℝ := fun x => wallField 0 (markAngle (ell := m + 2) (k := k) a) (markWeight (stackingPhysicalWaist n m v q τ z)) (T₀ + r * x.1, θ + r * x.2)
  obtain ⟨p1, p2⟩ := bound (J := Fin 0) (β k) (fun _ => 0) (fun _ => 0) 1 r T₀ θ 5 D one_pos le_rfl hr r1 fun x hx => ⟨⟨(reg x hx).1, fun j => j.elim0⟩, top x hx⟩
  obtain ⟨p3, p4⟩ := bound 0 (markAngle (ell := m + 2) (k := k) a) (markWeight (stackingPhysicalWaist n m v q τ z)) r r T₀ θ 5 D hr r1 hr le_rfl fun x hx => ⟨reg x hx, top x hx⟩
  have logr : 1 + |Real.log r| ≤ 9 * |Real.log τ| := by
    have e1 : Real.log r = Real.log s + Real.log (5 / 24) := by
      rw [← Real.log_mul hs.ne' (by norm_num)]; congr 1; simp only [r]; ring
    have l1 : Real.log (5 / 24) ≤ 0 := Real.log_nonpos (by norm_num) (by norm_num)
    have l2 : -4 ≤ Real.log (5 / 24 : ℝ) := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 24 / 5 by norm_num)
      rw [show (5 / 24 : ℝ) = (24 / 5)⁻¹ by norm_num, Real.log_inv]; linarith
    have l3 : Real.log s ≤ 0 := Real.log_nonpos hs.le (by linarith)
    have l4 : Real.log τ / 2 - 3 ≤ Real.log s := by
      rw [← Real.log_sqrt ht.le]
      have h1 := Real.log_le_log (by positivity) s1
      rw [Real.log_div hρ.ne' (by norm_num)] at h1
      linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num)]
    have ab := neg_abs_le (Real.log τ)
    have tn : Real.log τ ≤ 0 := Real.log_nonpos ht.le t1.le
    rw [e1, abs_of_nonpos (by linarith)]
    rw [abs_of_nonpos tn] at lg1 ⊢
    by_contra hc
    have hc := not_le.mp hc
    linarith
  have T0 : 0 ≤ τ * |Real.log τ| := by positivity
  let hh : ℝ × ℝ → ℝ := fun x => f₁ x + f₂ x
  have h1 : ContDiffOn ℝ 4 hh D := p1.add p3
  have cD (x) (hx : x ∈ D) : ContDiffAt ℝ 4 f₁ x ∧ ContDiffAt ℝ 4 f₂ x := by
    have gen {J : Type} [Fintype J] (b : ℝ) (v w : J → ℝ) {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ ≤ 1) (hx : (T₀ + r * x.1, θ + r * x.2) ∈ wallRegion v ρ) :
        ContDiffAt ℝ 4 (fun x : ℝ × ℝ => wallField b v w (T₀ + r * x.1, θ + r * x.2)) x := by
      obtain ⟨_, _, jets⟩ := wallField_jets 0
      have hf : ContDiffAt ℝ 4 (wallField b v w) (T₀ + r * x.1, θ + r * x.2) := (jets b v w h0 h1 _ hx).1.of_le (WithTop.coe_le_coe.mpr (le_top : ((4 : ℕ) : ℕ∞) ≤ ⊤))
      exact ContDiffAt.comp x (g := wallField b v w) (f := fun x : ℝ × ℝ => (T₀ + r * x.1, θ + r * x.2)) hf (by fun_prop)
    exact ⟨gen _ _ _ one_pos le_rfl ⟨(reg x hx).1, fun j => j.elim0⟩, gen _ _ _ hr r1 (reg x hx)⟩
  have h2 : ∀ k ≤ 4, ∀ x ∈ D, ‖iteratedFDeriv ℝ k hh x‖ ≤ C₀ * (τ * |Real.log τ|) := fun k' hk' x hx => by
    have cj : (k' : WithTop ℕ∞) ≤ 4 := by exact_mod_cast hk'
    have e : iteratedFDeriv ℝ k' hh x = iteratedFDeriv ℝ k' f₁ x + iteratedFDeriv ℝ k' f₂ x := iteratedFDeriv_add_apply ((cD x hx).1.of_le cj) ((cD x hx).2.of_le cj)
    have q1 := p2 k' hk' x hx
    have q2 := p4 k' hk' x hx
    simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero, Real.log_one, abs_zero, mul_one] at q1
    simp only [abs_zero, zero_mul, zero_add] at q2
    rw [e]
    refine (norm_add_le _ _).trans ((add_le_add q1 q2).trans ?_)
    have q3 : C₁ * (|β k| * (1 + 5)) ≤ C₁ * (L * (τ * |Real.log τ|) * 6) := mul_le_mul_of_nonneg_left (by linarith) hC₁.le
    have q4 : C₁ * (∑ j, |markWeight (ell := m + 2) (k := k) (stackingPhysicalWaist n m v q τ z) j|) * (1 + |Real.log r|) ≤ C₁ * (L * τ) * (9 * |Real.log τ|) :=
      mul_le_mul (mul_le_mul_of_nonneg_left b2 hC₁.le) logr (by positivity) (by positivity)
    have q5 : 0 ≤ C₁ * L * (τ * |Real.log τ|) := by positivity
    simp only [C₀]
    linarith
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
  let g : ℂ → ℝ := hh ∘ Λ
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
    calc _ ≤ C₀ * (τ * |Real.log τ|) * 1296 := mul_le_mul (h2 k hk _ (sD mw)) p6 (by positivity) (by positivity)
      _ = _ := by simp only [C₃]; ring
  have eg (w) (hw : w ∈ unitRing true) : u k (cylinderPoint T₀ (markPoint (4 / 5) θ (s • w))) = g w := by
    have h := reg _ (mΛ hw)
    have e1 := sheet_wallField a (stackingPhysicalWaist n m v q τ z) β hr h
    have e2 := pt (Λ w)
    rw [eΛ, smul_smul, div_mul_cancel₀ _ (by norm_num)] at e2
    rw [← e2, cylinderPoint_eq h.1]
    refine e1.trans ?_
    change _ = wallField _ _ _ _ + wallField _ _ _ _
    simp only [wallField, Finset.univ_eq_empty, Finset.sum_empty, add_zero, zero_mul, zero_add]
  obtain ⟨l1, l2⟩ := len (4 / 5, θ) (mem_stackBox _) s hs (by linarith) (by linarith)
  have T0' : 0 ≤ C₃ * (τ * |Real.log τ|) := by positivity
  have pr := within_mul_four (unitRing_unique true) T0' hC₂ cg l1 bg l2
  have ef : EqOn (fun w => u k (cylinderPoint T₀ (markPoint (4 / 5) θ (s • w))) / halfLength (4 / 5) θ (s • w)) (fun w => g w * (halfLength (4 / 5) θ (s • w))⁻¹) (unitRing true) :=
    fun w hw => by change _ / _ = _ * _; rw [eg w hw, div_eq_mul_inv]
  refine ⟨⟨cg.congr eg, fun k hk w hw => ?_⟩, (cg.mul l1).congr ef, fun k hk w hw => ?_⟩
  · rw [iteratedFDerivWithin_congr eg hw]
    refine (bg k hk w hw).trans (mul_le_mul_of_nonneg_right ?_ T0)
    have : 0 ≤ C₃ * C₂ := by positivity
    linarith
  · rw [iteratedFDerivWithin_congr ef hw]
    refine (pr k hk w hw).trans ?_
    calc 16 * (C₃ * (τ * |Real.log τ|)) * C₂ = 16 * C₃ * C₂ * (τ * |Real.log τ|) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) (by positivity)

theorem mark_back_four {W : Pl → Pl} {δ : ℝ} (hW : marksInverse W δ) : ∃ r D : ℝ, 0 < r ∧ 1 ≤ D ∧ r ≤ δ ∧ ∀ x : ℂ, ‖x‖ < r →
    ContDiffAt ℝ 4 (markBack W) x ∧ ContDiffAt ℝ 4 (pull (verticalFactor (markBase W))) x ∧ ContDiffAt ℝ ∞ (markBase W) (x.re, x.im) ∧
    (∀ j ≤ 4, ‖iteratedFDeriv ℝ j (markBack W) x‖ ≤ D) ∧ (∀ j ≤ 4, ‖iteratedFDeriv ℝ j (pull (verticalFactor (markBase W))) x‖ ≤ D) ∧
    (0 ≤ x.re → 0 ≤ (markBack W x).re ∧ 4 / 5 * ‖x‖ ≤ ‖markBack W x‖ ∧ ‖markBack W x‖ ≤ 5 / 4 * ‖x‖) ∧ (0 < x.re → 0 < (markBack W x).re) := by
  obtain ⟨r₁, hr₁, sm⟩ := Metric.eventually_nhds_iff_ball.mp hW.near
  obtain ⟨r₂, M, hr₂, hM, tb⟩ := tube_bounds_half stackBox_compact stackBox_range
  have TB : TubeBounds true (halfTube (4 / 5) 0) r₂ M := tb (4 / 5, 0) ⟨rfl, by constructor <;> linarith [Real.pi_pos]⟩
  have np (x : ℂ) : ‖((x.re, x.im) : Pl)‖ ≤ ‖x‖ := max_le (Complex.abs_re_le_norm x) (Complex.abs_im_le_norm x)
  let E : ℂ →L[ℝ] Pl := Complex.equivRealProdCLM
  have sY (x : ℂ) (hx : ‖x‖ < r₁) : ContDiffAt ℝ ∞ (markBack W) x ∧ ContDiffAt ℝ ∞ (pull (verticalFactor (markBase W))) x ∧ ContDiffAt ℝ ∞ (markBase W) (x.re, x.im) := by
    obtain ⟨a1, a2⟩ := sm (x.re, x.im) (mem_ball_zero_iff.mpr ((np x).trans_lt hx))
    have a3 : ContDiffAt ℝ ∞ (fun x : ℂ => W (E x)) x := ContDiffAt.comp x (g := W) (f := E) a1 E.contDiff.contDiffAt
    refine ⟨?_, ContDiffAt.comp x (g := verticalFactor (markBase W)) (f := E) (verticalFactor_smooth a2) E.contDiff.contDiffAt, a2⟩
    exact (Complex.equivRealProdCLM.symm : Pl →L[ℝ] ℂ).contDiff.contDiffAt.comp x (a3.const_smul (4 / 5 : ℝ) : ContDiffAt ℝ ∞ (fun x : ℂ => (4 / 5 : ℝ) • W (E x)) x)
  obtain ⟨D₁, hD₁, j1⟩ := compact_jets (isCompact_closedBall (0 : ℂ) (r₁ / 2)) (fun x hx => (sY x ((mem_closedBall_zero_iff.mp hx).trans_lt (by linarith))).1) 4
  obtain ⟨D₂, hD₂, j2⟩ := compact_jets (isCompact_closedBall (0 : ℂ) (r₁ / 2)) (fun x hx => (sY x ((mem_closedBall_zero_iff.mp hx).trans_lt (by linarith))).2.1) 4
  have m0 := hM 2
  have hδ := hW.pos
  refine ⟨min (min (r₁ / 2) δ) (min (r₂ / 8) (1 / (40 * (M 2 + 1)))), D₁ + D₂, by positivity, by linarith, (min_le_left _ _).trans (min_le_right _ _), fun x hx => ?_⟩
  simp only [lt_min_iff] at hx
  obtain ⟨⟨x1, x2⟩, x3, x4⟩ := hx
  obtain ⟨a1, a2, a3⟩ := sY x (by linarith)
  have m : x ∈ closedBall (0 : ℂ) (r₁ / 2) := mem_closedBall_zero_iff.mpr x1.le
  have le3 : ((4 : ℕ) : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.mpr (le_top : ((4 : ℕ) : ℕ∞) ≤ ⊤)
  obtain ⟨i1, i2, i3, i4⟩ := hW.inverse 0 (x.re, x.im) (mem_closedBall_zero_iff.mpr ((np x).trans x2.le))
  have yr : (markBack W x).re = 4 / 5 * (W (x.re, x.im)).1 := rfl
  have yi : (markBack W x).im = 4 / 5 * (W (x.re, x.im)).2 := rfl
  refine ⟨a1.of_le le3, a2.of_le le3, a3, fun j hj => (j1 j hj x m).trans (by linarith), fun j hj => (j2 j hj x m).trans (by linarith), fun x0 => ?_, fun x0 => ?_⟩
  · have y0 : 0 ≤ (markBack W x).re := by rw [yr]; exact mul_nonneg (by norm_num) (i3.mpr x0)
    let y := markBack W x
    have ny : ‖y‖ ≤ 32 / 5 * ‖x‖ := by
      have h1 := Complex.norm_le_abs_re_add_abs_im y
      have h2 : |y.re| ≤ 16 / 5 * ‖x‖ := by
        change |(markBack W x).re| ≤ _
        rw [yr, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4 / 5)]
        have : |(W (x.re, x.im)).1| ≤ _ := (norm_fst_le (W (x.re, x.im))).trans i2
        linarith [np x]
      have h3 : |y.im| ≤ 16 / 5 * ‖x‖ := by
        change |(markBack W x).im| ≤ _
        rw [yi, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4 / 5)]
        have : |(W (x.re, x.im)).2| ≤ _ := (norm_snd_le (W (x.re, x.im))).trans i2
        linarith [np x]
      linarith
    have n0 : ‖((y, 0) : ℂ × ℝ)‖ = ‖y‖ := by rw [Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _)]
    have ty := tube_second TB hr₂ m0 (y := (y, 0)) ⟨⟨y0, mem_univ _⟩, by rw [mem_ball_zero_iff, n0]; linarith [norm_nonneg x]⟩
    rw [n0] at ty
    have e : (halfTube (4 / 5) 0 (y, 0)).1 = x := by
      rw [half_base (by norm_num) (by norm_num) 0 y0]
      have : ((y.re / (4 / 5), y.im / (4 / 5)) : Pl) = W (x.re, x.im) := by
        refine Prod.ext ?_ ?_
        · change (markBack W x).re / (4 / 5) = _; rw [yr]; ring
        · change (markBack W x).im / (4 / 5) = _; rw [yi]; ring
      change (⟨(nativeBoundaryHorizontal (4 / 5) 0 (y.re / (4 / 5), y.im / (4 / 5))).1, (nativeBoundaryHorizontal (4 / 5) 0 (y.re / (4 / 5), y.im / (4 / 5))).2⟩ : ℂ) = x
      rw [this, i1]
    have d1 : ‖x - y‖ ≤ M 2 * ‖y‖ ^ 2 := by
      have := (norm_fst_le (halfTube (4 / 5) 0 (y, 0) - (y, 0))).trans ty
      rwa [Prod.fst_sub, e] at this
    have d2 : M 2 * ‖y‖ ≤ 4 / 25 := by
      rw [lt_div_iff₀ (by positivity)] at x4
      have h1 := mul_le_mul_of_nonneg_left ny m0
      have h2 : 0 ≤ ‖x‖ := norm_nonneg x
      linarith
    have d3 : ‖x - y‖ ≤ 4 / 25 * ‖y‖ := d1.trans (by rw [pow_two, ← mul_assoc]; exact mul_le_mul_of_nonneg_right d2 (norm_nonneg y))
    have d4 := norm_sub_norm_le x y
    have d5 := norm_sub_norm_le y x
    rw [norm_sub_rev] at d5
    have := norm_nonneg y
    exact ⟨y0, by change _ ≤ ‖y‖; linarith, by change ‖y‖ ≤ _; linarith⟩
  · rw [yr]; exact mul_pos (by norm_num) (i4.mpr x0)

theorem ring_change_four {Y : ℂ → ℂ} {r D : ℝ} (hD : 1 ≤ D) (hY : ∀ x : ℂ, ‖x‖ < r → ContDiffAt ℝ 4 Y x ∧ (∀ j ≤ 4, ‖iteratedFDeriv ℝ j Y x‖ ≤ D) ∧
      (0 ≤ x.re → 0 ≤ (Y x).re ∧ 4 / 5 * ‖x‖ ≤ ‖Y x‖ ∧ ‖Y x‖ ≤ 5 / 4 * ‖x‖) ∧ (0 < x.re → 0 < (Y x).re))
    {f : ℂ → ℝ} {s₀ κ : ℝ} (hs₀ : 0 < s₀) (h1 : 6 * s₀ ≤ r) (h2 : 3 * s₀ ≤ 1) (hκ : 0 ≤ κ) (hf : ∀ s, s₀ / 4 ≤ s → s ≤ 8 * s₀ → RingJets true 4 κ fun w => f (s • w))
    {σ : ℝ} (σ1 : s₀ ≤ σ) (σ2 : σ ≤ 3 * s₀) : RingJets true 4 (24 * κ * (3 * D) ^ 4) fun w => f (Y (σ • w)) := by
  have hσ : 0 < σ := hs₀.trans_le σ1
  have nσ (w : ℂ) : ‖σ • w‖ = σ * ‖w‖ := by rw [norm_smul, Real.norm_of_nonneg hσ.le]
  have small {w : ℂ} (hw : w ∈ unitRing true) : ‖σ • w‖ < r := by
    rw [nσ]; have := mul_lt_mul_of_pos_left hw.2.2 hσ; linarith
  have re (w : ℂ) : (σ • w).re = σ * w.re := by rw [Complex.smul_re, smul_eq_mul]
  -- the scale adapted to a point
  have data (w : ℂ) (hw : w ∈ unitRing true) : ∃ s, 0 < s ∧ σ / s ≤ 3 ∧ RingJets true 4 κ (fun w => f (s • w)) ∧ ‖s⁻¹ • Y (σ • w)‖ = 1 := by
    obtain ⟨-, -, a, -⟩ := hY _ (small hw)
    obtain ⟨-, b1, b2⟩ := a (by rw [re]; exact mul_nonneg hσ.le hw.1)
    rw [nσ] at b1 b2
    have c1 := mul_lt_mul_of_pos_left hw.2.1 hσ
    have c2 := mul_lt_mul_of_pos_left hw.2.2 hσ
    have p : 0 < ‖Y (σ • w)‖ := by linarith
    exact ⟨‖Y (σ • w)‖, p, by rw [div_le_iff₀ p]; linarith, hf _ (by linarith) (by linarith), by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ p.ne']⟩
  have comp (s : ℝ) (hs : 0 < s) : (fun w => f (Y (σ • w))) = (fun w => f (s • w)) ∘ fun w => s⁻¹ • Y (σ • w) := by
    funext w; simp only [Function.comp_apply]; rw [smul_inv_smul₀ hs.ne']
  have sω (s : ℝ) {w : ℂ} (hw : w ∈ unitRing true) : ContDiffAt ℝ 4 (fun w => Y (σ • w)) w ∧ ContDiffAt ℝ 4 (fun w => s⁻¹ • Y (σ • w)) w := by
    have := ContDiffAt.comp w (g := Y) (f := fun w : ℂ => σ • w) (hY _ (small hw)).1 (contDiffAt_id.const_smul σ)
    exact ⟨this, this.const_smul s⁻¹⟩
  have cf : ContDiffOn ℝ 4 (fun w => f (Y (σ • w))) (unitRing true) := fun w hw => by
    obtain ⟨s, hs, -, F, n⟩ := data w hw
    rw [comp s hs]
    have mem : s⁻¹ • Y (σ • w) ∈ unitRing true := by
      refine ⟨?_, by change (1 / 2 : ℝ) < _ ∧ _; rw [n]; norm_num⟩
      change 0 ≤ (s⁻¹ • Y (σ • w)).re
      rw [Complex.smul_re]
      exact mul_nonneg (inv_nonneg.mpr hs.le) (((hY _ (small hw)).2.2.1 (by rw [re]; exact mul_nonneg hσ.le hw.1)).1)
    have h := ContDiffWithinAt.comp_inter w (g := fun w => f (s • w)) (f := fun w => s⁻¹ • Y (σ • w)) (F.1 _ mem) ((sω s hw).2.contDiffWithinAt (s := unitRing true))
    refine h.mono_of_mem_nhdsWithin ?_
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds ((sω s hw).2.continuousAt.preimage_mem_nhds (ring_open.mem_nhds mem.2))] with x hx hx2
    refine ⟨hx, ?_, hx2⟩
    change 0 ≤ (s⁻¹ • Y (σ • x)).re
    rw [Complex.smul_re]
    exact mul_nonneg (inv_nonneg.mpr hs.le) (((hY _ (small hx)).2.2.1 (by rw [re]; exact mul_nonneg hσ.le hx.1)).1)
  refine ⟨cf, within_of_interior (unitRing_unique true) (side_closure true ring_open) cf fun j hj w hw => ?_⟩
  have hw' := interior_subset hw
  have rp : 0 < w.re := by
    have h : w ∈ interior {z : ℂ | 0 ≤ z.re} := interior_mono (fun z hz => hz.1) hw
    rwa [Complex.interior_setOfPred_le_re] at h
  obtain ⟨s, hs, q, F, n⟩ := data w hw'
  have rY : 0 < (s⁻¹ • Y (σ • w)).re := by
    rw [Complex.smul_re]; exact mul_pos (inv_pos.mpr hs) ((hY _ (small hw')).2.2.2 (by rw [re]; exact mul_pos hσ rp))
  have nb : unitRing true ∈ 𝓝 (s⁻¹ • Y (σ • w)) := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds rY, ring_open.mem_nhds (show s⁻¹ • Y (σ • w) ∈ {w : ℂ | 1 / 2 < ‖w‖ ∧ ‖w‖ < 2} by
      change (1 / 2 : ℝ) < _ ∧ _; rw [n]; norm_num)] with x h1 h2 using ⟨le_of_lt h1, h2⟩
  have cF := F.1.contDiffAt nb
  rw [comp s hs]
  have D3 : (1 : ℝ) ≤ 3 * D := by linarith
  refine (comp_jet_at_four (g := fun w => f (s • w)) (f := fun w => s⁻¹ • Y (σ • w)) cF (sω s hw').2 hj (C := κ) (D := 3 * D) (fun i hi => ?_) fun i i1 i2 => ?_).trans ?_
  · have := F.2 i (hi.trans hj) _ (mem_of_mem_nhds nb)
    rwa [iteratedFDerivWithin_eq_iteratedFDeriv (unitRing_unique true) (cF.of_le (by exact_mod_cast hi.trans hj)) (mem_of_mem_nhds nb)] at this
  · have i3 := i2.trans hj
    have e : iteratedFDeriv ℝ i (fun w => s⁻¹ • Y (σ • w)) w = s⁻¹ • iteratedFDeriv ℝ i (fun w => Y (σ • w)) w :=
      iteratedFDeriv_const_smul_apply (a := s⁻¹) (f := fun w => Y (σ • w)) ((sω s hw').1.of_le (by exact_mod_cast i3))
    rw [e, norm_smul, norm_inv, Real.norm_of_nonneg hs.le]
    have h := (dilate_jet_apply Y w hσ i).trans (mul_le_mul_of_nonneg_left ((hY _ (small hw')).2.1 i i3) (by positivity))
    have p : σ ^ i ≤ σ := pow_le_of_le_one hσ.le (by linarith) (by omega)
    calc s⁻¹ * _ ≤ s⁻¹ * (σ ^ i * D) := mul_le_mul_of_nonneg_left h (by positivity)
      _ ≤ s⁻¹ * (σ * D) := by gcongr
      _ = σ / s * D := by ring
      _ ≤ 3 * D := mul_le_mul_of_nonneg_right q (by linarith)
      _ ≤ (3 * D) ^ i := le_self_pow₀ D3 (by omega)
  · have a1 : (j.factorial : ℝ) ≤ 24 := by exact_mod_cast (Nat.factorial_le hj)
    have a2 : (3 * D) ^ j ≤ (3 * D) ^ 4 := pow_le_pow_right₀ D3 hj
    gcongr

theorem stacking_gap_ring_four {W : Pl → Pl} {δ : ℝ} (hW : marksInverse W δ) (n : ℕ → ℕ) (m : ℕ) {d : ℝ} (hd : 0 < d) : ∃ C : ℝ, 0 < C ∧ ∀ᶠ τ : ℝ in 𝓝[>] 0,
    ∀ (v : (i : ℕ) → Fin (n i + 1) → Real.Angle) (q : ℝ) (z : StackingNormalizedHeightInput n m), 0 < q → q ≤ 1 → ‖z.2.2‖ < |Real.log τ| → stackingPhaseMetricSeparated n m v z.2.1 d →
      stackingPhysicalNormalizedEndData n m v q τ |Real.log τ| z →
      let β := stackingPhysicalRadialGrowth (m + 2) (fun r => q ^ (r - 1)) (stackingPhysicalHeightOffset n m v z) |Real.log τ|
      ∀ i, 0 < i ∧ i < m + 2 → ∀ j, ∀ σ : ℝ, Real.sqrt τ ≤ σ → σ ≤ 3 * Real.sqrt τ →
        RingJets true 4 (C * (τ * |Real.log τ|)) fun w => stackGap W (m + 2) (stackingPhysicalAngle n m v z) (stackingPhysicalWaist n m v q τ z) β i j (σ • w) := by
  obtain ⟨r, D, hr, hD, hrδ, hY⟩ := mark_back_four hW
  obtain ⟨C, hC, main⟩ := stacking_height_ring_four n m hd
  let C' := 24 * C * (3 * D) ^ 4
  have hC' : 0 < C' := by positivity
  refine ⟨16 * D * C', by positivity, ?_⟩
  filter_upwards [main, root_log_small (show 0 < min (r / 6) (1 / 3) by positivity), self_mem_nhdsWithin] with τ main small ht
  have ht : 0 < τ := ht
  intro v q z hq hq1 hz sep data β i hi j σ σ1 σ2
  have hρ : 0 < Real.sqrt τ := Real.sqrt_pos.mpr ht
  obtain ⟨s1, s2⟩ := le_min_iff.mp small.1
  have hσ : 0 < σ := hρ.trans_le σ1
  have T0 : 0 ≤ τ * |Real.log τ| := by positivity
  let a := stackingPhysicalAngle n m v z
  let s := stackingPhysicalWaist n m v q τ z
  let u := stackingSheetField (m + 2) (stackingHeightSourceCount n) a s β
  let θ := Real.Angle.toReal (a i j)
  let f (k : ℕ) (y : ℂ) : ℝ := u k (cylinderPoint T₀ (markPoint (4 / 5) θ y))
  have jet (k : ℕ) (hk : k = i ∨ k = i + 1) : RingJets true 4 (C' * (τ * |Real.log τ|)) fun w => f k (markBack W (σ • w)) := by
    have := ring_change_four (Y := markBack W) hD (fun x hx => ⟨(hY x hx).1, (hY x hx).2.2.2.1, (hY x hx).2.2.2.2.2⟩) (f := f k) hρ (by linarith) (by linarith)
      (mul_nonneg hC.le T0) (fun t t1 t2 => (main v q z hq hq1 hz sep data i hi j k hk t t1 t2).1) σ1 σ2
    exact this.mono (le_of_eq (by simp only [C']; ring))
  have jet1 := jet i (.inl rfl)
  have jet2 := jet (i + 1) (.inr rfl)
  have nσ (w : ℂ) (hw : w ∈ unitRing true) : ‖σ • w‖ < r := by
    rw [norm_smul, Real.norm_of_nonneg hσ.le]; have := mul_lt_mul_of_pos_left hw.2.2 hσ; linarith
  -- the half difference
  let g : ℂ → ℝ := fun w => (1 / 2 : ℝ) • (f (i + 1) (markBack W (σ • w)) - f i (markBack W (σ • w)))
  have cg : ContDiffOn ℝ 4 g (unitRing true) := (jet2.1.sub jet1.1).const_smul _
  have bg : ∀ k ≤ 4, ∀ w ∈ unitRing true, ‖iteratedFDerivWithin ℝ k g (unitRing true) w‖ ≤ C' * (τ * |Real.log τ|) := fun k hk w hw => by
    have ck : (k : WithTop ℕ∞) ≤ 4 := by exact_mod_cast hk
    have uq := unitRing_unique true
    have c1 := (jet1.1 w hw).of_le ck
    have c2 := (jet2.1 w hw).of_le ck
    have e : iteratedFDerivWithin ℝ k g (unitRing true) w = (1 / 2 : ℝ) • (iteratedFDerivWithin ℝ k (fun w => f (i + 1) (markBack W (σ • w))) (unitRing true) w -
        iteratedFDerivWithin ℝ k (fun w => f i (markBack W (σ • w))) (unitRing true) w) := by
      rw [← iteratedFDerivWithin_sub_apply c2 c1 uq hw]
      exact iteratedFDerivWithin_const_smul_apply (a := (1 / 2 : ℝ)) (f := (fun w => f (i + 1) (markBack W (σ • w))) - fun w => f i (markBack W (σ • w))) (c2.sub c1) uq hw
    rw [e, norm_smul, Real.norm_of_nonneg (by norm_num)]
    linarith [norm_sub_le (iteratedFDerivWithin ℝ k (fun w => f (i + 1) (markBack W (σ • w))) (unitRing true) w) (iteratedFDerivWithin ℝ k (fun w => f i (markBack W (σ • w))) (unitRing true) w),
      jet1.2 k hk w hw, jet2.2 k hk w hw]
  -- the factor
  let Vf : ℂ → ℝ := fun w => pull (verticalFactor (markBase W)) (σ • w)
  have cV (w) (hw : w ∈ unitRing true) : ContDiffAt ℝ 4 Vf w :=
    ContDiffAt.comp w (g := pull (verticalFactor (markBase W))) (f := fun w : ℂ => σ • w) (hY _ (nσ w hw)).2.1 (contDiffAt_id.const_smul σ)
  have bV : ∀ k ≤ 4, ∀ w ∈ unitRing true, ‖iteratedFDerivWithin ℝ k Vf (unitRing true) w‖ ≤ D := fun k hk w hw => by
    rw [iteratedFDerivWithin_eq_iteratedFDeriv (unitRing_unique true) ((cV w hw).of_le (by exact_mod_cast hk)) hw]
    refine (dilate_jet_apply _ w hσ k).trans ?_
    exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hσ.le (by linarith))).trans ((hY _ (nσ w hw)).2.2.2.2.1 k hk)
  have ef : EqOn (fun w => stackGap W (m + 2) a s β i j (σ • w)) (fun w => Vf w * g w) (unitRing true) := fun w hw => by
    have x0 : 0 ≤ (σ • w).re := by rw [Complex.smul_re]; exact mul_nonneg hσ.le hw.1
    obtain ⟨-, -, h3, -, -, h6, -⟩ := hY _ (nσ w hw)
    have nx : ‖(((σ • w).re, (σ • w).im) : Pl)‖ ≤ δ := (max_le (Complex.abs_re_le_norm _) (Complex.abs_im_le_norm _)).trans ((nσ w hw).le.trans hrδ)
    have h := stackGap_factor hW (m + 2) a s β i j (x := ((σ • w).re, (σ • w).im)) nx x0 (h3.differentiableAt (by simp))
    refine h.trans (congrArg (verticalFactor (markBase W) ((σ • w).re, (σ • w).im) * ·) ?_)
    have w0 : 0 ≤ (W ((σ • w).re, (σ • w).im)).1 := ((hW.inverse 0 _ (mem_closedBall_zero_iff.mpr nx)).2.2.1).mpr x0
    have pt : markPoint (4 / 5) θ (markBack W (σ • w)) = (T₀ + (W ((σ • w).re, (σ • w).im)).1, θ + (W ((σ • w).re, (σ • w).im)).2) := by
      refine Prod.ext ?_ ?_
      · change T₀ + 4 / 5 * (W ((σ • w).re, (σ • w).im)).1 / (4 / 5) = T₀ + (W ((σ • w).re, (σ • w).im)).1; ring
      · change θ + 4 / 5 * (W ((σ • w).re, (σ • w).im)).2 / (4 / 5) = θ + (W ((σ • w).re, (σ • w).im)).2; ring
    have pe : collarSource (4 / 5) (a i j) ((4 / 5 : ℝ) • W ((σ • w).re, (σ • w).im)) = cylinderPoint T₀ (markPoint (4 / 5) θ (markBack W (σ • w))) := by
      rw [pt, cylinderPoint_eq (le_add_of_nonneg_right w0)]
      exact (collarSource_position (c := 4 / 5) (by norm_num) (a i j) w0).2.2
    rw [pe]
    change (u (i + 1) _ - u i _) / 2 = (1 / 2 : ℝ) * (u (i + 1) _ - u i _)
    ring
  have pr := within_mul_four (unitRing_unique true) (by linarith : 0 ≤ D) (mul_nonneg hC'.le T0) (fun w hw => (cV w hw).contDiffWithinAt) cg bV bg
  refine ⟨((show ContDiffOn ℝ 4 Vf (unitRing true) from fun w hw => (cV w hw).contDiffWithinAt).mul cg).congr ef, fun k hk w hw => ?_⟩
  rw [iteratedFDerivWithin_congr ef hw]
  exact (pr k hk w hw).trans (le_of_eq (by ring))

theorem stacking_middle_close_four {W : Pl → Pl} {δ : ℝ} (hW : marksInverse W δ) (N : ℕ → ℕ) (M : ℕ) {d : ℝ} (hd : 0 < d) :
    ∃ r C : ℝ, 0 < r ∧ 0 ≤ C ∧ ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ (w : (i : ℕ) → Fin (N i + 1) → Real.Angle) (q : ℝ) (z : StackingNormalizedHeightInput N M), 0 < q → q ≤ 1 →
      ‖z.2.2‖ < |Real.log τ| → stackingPhaseMetricSeparated N M w z.2.1 d → stackingPhysicalNormalizedEndData N M w q τ |Real.log τ| z →
      let α := stackingPhysicalRadialGrowth (M + 2) (fun r => q ^ (r - 1)) (stackingPhysicalHeightOffset N M w z) |Real.log τ|
      let a := stackingPhysicalAngle N M w z
      let s := stackingPhysicalWaist N M w q τ z
      let u := stackingSheetField (M + 2) (stackingHeightSourceCount N) a s α
      ∀ i, 0 < i ∧ i < M + 2 → ∀ j, (|stackMiddle a u i j| ≤ C * (τ * |Real.log τ|) ∧ |stackMiddleSlope a u i j| ≤ C * (τ * |Real.log τ|)) ∧
        ∀ (ψ : middlePoles (stackingHeightSourceCount N) i → ℝ) (X : Pl → Pl) (B : Pl → ℝ) (t : ℝ), (∀ l, ψ l ∈ Icc (min d 3) (2 * Real.pi - min d 3)) → t ≤ r →
          (∀ y ∈ ball (0 : Pl) t, ‖X y‖ < r ∧
            middleSurface W (((stackMiddle a u i j, stackMiddleSlope a u i j), ((α i + α (i + 1)) / 2, (middleWeight s i (M + 2), ψ))), X y) = (y, B y)) →
          ContDiffOn ℝ 4 (fun y => B y - markBase W y) (ball 0 t) ∧ ∀ k ≤ 4, ∀ y ∈ ball (0 : Pl) t, ‖iteratedFDeriv ℝ k (fun y => B y - markBase W y) y‖ ≤ C * (τ * |Real.log τ|) := by
  let d' := min d 3
  have hd' : 0 < d' := lt_min hd (by norm_num)
  let n := stackingHeightSourceCount N
  have fam (i : Fin (M + 2)) := middle_base_close_four (J := middlePoles n i.val) hW hd' (show 2 * Real.pi - d' < 2 * Real.pi by linarith)
  choose r C η hr hC hη H using fam
  let r₀ := Finset.univ.inf' Finset.univ_nonempty r
  let η₀ := Finset.univ.inf' Finset.univ_nonempty η
  have hr₀ : 0 < r₀ := (Finset.lt_inf'_iff _).mpr fun i _ => hr i
  have hη₀ : 0 < η₀ := (Finset.lt_inf'_iff _).mpr fun i _ => hη i
  obtain ⟨C₁, hC₁, off⟩ := stackFactor_log N M
  obtain ⟨C₂, hC₂, slope⟩ := stack_slope_bound N M hd
  have hN := stackSize_pos N M
  let L := C₁ + C₂ + stackSize N M * Real.exp 1 + 1
  have hP : 0 < stackSize N M * Real.exp 1 := by positivity
  have hL : 0 < L := by positivity
  have hS : 0 ≤ ∑ i, C i := Finset.sum_nonneg fun i _ => hC i
  refine ⟨r₀, (1 + ∑ i, C i) * L, hr₀, by positivity, ?_⟩
  have h : Tendsto (fun τ : ℝ => τ) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have lim : Tendsto (fun τ : ℝ => τ * |Real.log τ|) (𝓝[>] 0) (𝓝 0) := by
    have h1 := (tendsto_log_mul_rpow_nhdsGT_zero one_pos).abs
    simp only [Real.rpow_one, abs_zero] at h1
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with τ ht
    rw [abs_mul, abs_of_pos (show 0 < τ from ht), mul_comm]
  filter_upwards [off, self_mem_nhdsWithin, h.eventually_lt_const zero_lt_one, h.eventually_lt_const (Real.exp_pos (-1)), h.eventually_lt_const (by positivity : 0 < d / 3),
    lim.eventually_lt_const (show 0 < η₀ / L by positivity)] with τ off ht ht1 hτe hτd small
  have ht : 0 < τ := ht
  intro w q z hq hq1 hs sep data α a s u i hi j
  have log1 : 1 ≤ |Real.log τ| := by
    have := (Real.log_lt_log ht hτe).le
    rw [Real.log_exp] at this
    rw [le_abs']; exact Or.inl this
  let ε := L * (τ * |Real.log τ|)
  have t0 : 0 < τ * |Real.log τ| := by positivity
  have tl : τ ≤ τ * |Real.log τ| := le_mul_of_one_le_right ht.le log1
  have hε : 0 < ε := by positivity
  have hεη : ε ≤ η₀ := by rw [lt_div_iff₀ hL] at small; linarith
  have le1 {c x : ℝ} (hc : c ≤ L) (hx : x ≤ c * (τ * |Real.log τ|)) : x ≤ ε := hx.trans (mul_le_mul_of_nonneg_right hc t0.le)
  have l1 : C₁ ≤ L := by simp only [L]; linarith
  have l2 : C₂ ≤ L := by simp only [L]; linarith
  have l3 : stackSize N M * Real.exp 1 ≤ L := by simp only [L]; linarith
  obtain ⟨mass, growth⟩ := stack_physical_bounds hq hq1 ht hs (stacking_exp_neg_abs_log τ ht ht1) data
  have b1 : |stackMiddle a u i j| ≤ ε := le1 l1 ((stack_middle_bound hq hq1 ht ht1 hs sep (by linarith : 3 * τ ≤ d) data i hi j).1.trans off)
  have b2 : |stackMiddleSlope a u i j| ≤ ε := le1 l2 ((slope τ ht ht1 w q z hq hq1 hs sep data i hi j).trans (mul_le_mul_of_nonneg_left tl hC₂))
  have hpole : 0 ≤ 2 * (stackSize N M * (τ * Real.exp 1)) * stackPoleBound τ := mul_nonneg (by positivity) (stackPoleBound_nonneg τ)
  have b3 : |(α i + α (i + 1)) / 2| ≤ ε := by
    refine le1 l1 (le_trans ?_ off)
    have g1 := growth i (Finset.mem_Icc.mpr ⟨hi.1, hi.2.le⟩)
    have g2 := growth (i + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    change |α i| ≤ _ at g1
    change |α (i + 1)| ≤ _ at g2
    rw [abs_div, abs_two]
    have hg : 0 ≤ 4 * ((M + 2 : ℕ) : ℝ) * (τ * (2 * |Real.log τ|)) := by positivity
    unfold stackFactor
    linarith [abs_add_le (α i) (α (i + 1))]
  have one (k : ℕ) (hk : 0 < k ∧ k < M + 2) (l) : |s k l / 2| ≤ ε := by
    refine le1 l3 ?_
    have m1 := (Finset.single_le_sum (f := fun l => |s k l|) (fun l _ => abs_nonneg _) (Finset.mem_univ l)).trans (mass k hk)
    have m2 := mul_le_mul_of_nonneg_left tl hP.le
    rw [abs_div, abs_two]
    have := abs_nonneg (s k l)
    linarith
  have b4 : ∀ l, |middleWeight s i (M + 2) l| ≤ ε := by
    rintro (l | l)
    · simp only [middleWeight]; split_ifs with hk
      · exact one _ hk l
      · rw [abs_zero]; exact hε.le
    · simp only [middleWeight]; split_ifs with hk
      · rw [abs_neg]; exact one _ hk l
      · rw [abs_zero]; exact hε.le
  let i' : Fin (M + 2) := ⟨i, hi.2⟩
  have c1 : ε ≤ (1 + ∑ i, C i) * L * (τ * |Real.log τ|) := by
    rw [mul_assoc]; exact le_mul_of_one_le_left hε.le (by linarith)
  refine ⟨⟨b1.trans c1, b2.trans c1⟩, fun ψ X B t hψ ht hX => ?_⟩
  have rr : r₀ ≤ r i' := Finset.inf'_le _ (Finset.mem_univ i')
  obtain ⟨sB, bB⟩ := H i' _ _ _ _ ψ ε hε (hεη.trans (Finset.inf'_le _ (Finset.mem_univ i'))) b1 b2 b3 b4 hψ X B t (ht.trans rr) fun y hy => ⟨(hX y hy).1.trans_le rr, (hX y hy).2⟩
  refine ⟨sB, fun k hk y hy => (bB k hk y hy).trans ?_⟩
  have := Finset.single_le_sum (f := C) (fun i _ => hC i) (Finset.mem_univ i')
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith) hε.le

theorem linear_ring_four {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {g : F → ℝ} {O : Set F} (hO : IsOpen O) {κ : ℝ} (cg : ContDiffOn ℝ 4 g O)
    (bg : ∀ j ≤ 4, ∀ x ∈ O, ‖iteratedFDeriv ℝ j g x‖ ≤ κ) (L : ℂ →L[ℝ] F) (nL : ‖L‖ ≤ 1) (mL : ∀ w ∈ unitRing true, L w ∈ O) : RingJets true 4 κ (g ∘ L) := by
  have oP : IsOpen (L ⁻¹' O) := hO.preimage L.continuous
  have cc : ContDiffOn ℝ 4 (g ∘ L) (L ⁻¹' O) := cg.comp L.contDiff.contDiffOn fun _ h => h
  refine ⟨cc.mono mL, fun j hj w hw => ?_⟩
  have cw : ContDiffAt ℝ 4 (g ∘ L) w := cc.contDiffAt (oP.mem_nhds (mL w hw))
  rw [iteratedFDerivWithin_eq_iteratedFDeriv (unitRing_unique true) (cw.of_le (by exact_mod_cast hj)) hw, ← iteratedFDerivWithin_of_isOpen j oP (mL w hw),
    L.iteratedFDerivWithin_comp_right cg hO.uniqueDiffOn oP.uniqueDiffOn (mL w hw) (by exact_mod_cast hj), iteratedFDerivWithin_of_isOpen j hO (mL w hw)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) nL)).trans (bg j hj _ (mL w hw))

theorem stacking_centre_height_four {W : Pl → Pl} {δ : ℝ} (hW : marksInverse W δ) (N : ℕ → ℕ) (M : ℕ) {d : ℝ} (hd : 0 < d) :
    ∃ t₀ C : ℝ, 0 < t₀ ∧ 0 < C ∧ ∀ t : ℝ, 0 < t → t ≤ t₀ → ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ (w : (i : ℕ) → Fin (N i + 1) → Real.Angle) (q : ℝ) (z : StackingNormalizedHeightInput N M), 0 < q → q ≤ 1 →
      ‖z.2.2‖ < |Real.log τ| → stackingPhaseMetricSeparated N M w z.2.1 d → stackingPhysicalNormalizedEndData N M w q τ |Real.log τ| z →
      let α := stackingPhysicalRadialGrowth (M + 2) (fun r => q ^ (r - 1)) (stackingPhysicalHeightOffset N M w z) |Real.log τ|
      let a := stackingPhysicalAngle N M w z
      let s := stackingPhysicalWaist N M w q τ z
      let u := stackingSheetField (M + 2) (stackingHeightSourceCount N) a s α
      let R := 5 / 2 * Real.sqrt τ
      ∀ i, 0 < i ∧ i < M + 2 → ∀ (j) (ψ : middlePoles (stackingHeightSourceCount N) i → ℝ) (X : Pl → Pl) (B : Pl → ℝ), (∀ l, ψ l ∈ Icc (min d 3) (2 * Real.pi - min d 3)) →
        (∀ y ∈ ball (0 : Pl) t, ‖X y‖ < t₀ ∧
          middleSurface W (((stackMiddle a u i j, stackMiddleSlope a u i j), ((α i + α (i + 1)) / 2, (middleWeight s i (M + 2), ψ))), X y) = (y, B y)) → ∀ sign : ℝ, |sign| = 1 →
        let p : Pl := (stackMiddle a u i j, stackMiddleSlope a u i j)
        let θ := Real.Angle.toReal (a i j)
        let T := halfTube (4 / 5) θ
        let F := fun x : ℂ => u (stackSide i sign) (cylinderPoint T₀ (markPoint (4 / 5) θ x)) / halfLength (4 / 5) θ x
        ∃ (o : ℂ → ℝ) (ξ : ℂ → ℂ) (H : ℂ → ℝ), ContDiffOn ℝ 4 o (outerRing true) ∧
          (∀ w ∈ outerRing true, (∃ x ∈ side true, ‖x - R • w‖ ≤ R / 10 ∧ (p, (R • w, o w)) ∈ recentreOpen ∧ T (x, F x) = recentre p (R • w, o w)) ∧
            ∀ x ∈ side true, ‖x - R • w‖ ≤ R / 10 → (recentreBack p (T (x, F x))).1 = R • w → (recentreBack p (T (x, F x))).2 = o w) ∧
          let g := fun w => cutWeight w * (pull B (R • w) + sign * stackGap W (M + 2) a s α i j (R • w)) + (1 - cutWeight w) * o w
          (∀ (outer : ℝ → Pl → ℝ) (g₀ : Pl → stackCylinder), stackSheetGraph (a i j) p.1 p.2 (Real.sqrt τ) (u (stackSide i sign)) (stackBase a (M + 2) (Real.sqrt τ) (stackSide i sign)) g₀ (outer sign) →
            (∀ w ∈ outerRing true, ((R • w).re, (R • w).im) ∈ halfAnnulus (Real.sqrt τ) → outer sign ((R • w).re, (R • w).im) = o w) ∧
            ∀ w ∈ unitRing true, 2 * Real.sqrt τ ≤ ‖R • w‖ → ‖R • w‖ < 4 * Real.sqrt τ → ∀ (χ : ℝ → ℝ) (a' k c : ℝ) (B₀ : ℝ → ℝ → ℝ), uncurry B₀ = B →
              interpolant χ a' k c (Real.sqrt τ) B₀ (gapPlane (stackGap W (M + 2) a s α i j)) outer sign ((R • w).re, (R • w).im) = g w) ∧
          ContDiffOn ℝ 4 g (unitRing true) ∧ ‖p‖ ≤ C * (τ * |Real.log τ|) ∧ (∀ w ∈ unitRing true, |pull B (R • w) + sign * stackGap W (M + 2) a s α i j (R • w)| ≤ C * (τ * |Real.log τ|)) ∧
          ContinuousOn ξ (midRing true) ∧
          (∀ x ∈ midRing true, x + ξ x ∈ unitRing true ∧ (p, (R • (x + ξ x), g (x + ξ x))) ∈ recentreOpen ∧ ‖ξ x‖ ≤ C * (Real.sqrt τ * |Real.log τ|) ∧
            T (R • x, H x) = recentre p (R • (x + ξ x), g (x + ξ x)) ∧
            ∀ y ∈ side true, ‖y - x‖ ≤ 1 / 10 → ∀ h : ℝ, |h| ≤ 7 * Real.sqrt τ → T (R • x, h) = recentre p (R • y, g y) → y = x + ξ x ∧ h = H x) ∧
          ContDiffOn ℝ 4 H (midRing true) ∧ (∀ k ≤ 4, ∀ x ∈ midRing true, ‖iteratedFDerivWithin ℝ k H (midRing true) x‖ ≤ C * (τ * |Real.log τ|)) ∧
          ((∀ y ∈ ball (0 : Pl) t, ContDiffAt ℝ ∞ B y) → ∀ x ∈ midRing true, x.re = 0 → EdgeFlat H x) := by
  obtain ⟨tm, C₁, htm, hC₁, middle⟩ := stacking_middle_close_four hW N M hd
  obtain ⟨C₂, hC₂, gapring⟩ := stacking_gap_ring_four hW N M hd
  obtain ⟨C₃, hC₃, sheet⟩ := stacking_height_ring_four N M hd
  obtain ⟨r₀, K, hr₀, hK, base⟩ := mark_base_jets hW
  obtain ⟨rb, hrb, native⟩ := mark_base_tube hW
  obtain ⟨r', m, hr', hm, bT⟩ := tube_bounds_half stackBox_compact stackBox_range
  obtain ⟨r₁, r₂, G, hr₁, hr₂, inv, bG⟩ := half_tube_inverse stackBox_compact stackBox_range
  obtain ⟨Nn, hNn, bG⟩ := bG 5
  have m2 := hm 2
  let r := min (min r' rb) (1 / (m 2 + 1))
  have hr : 0 < r := by positivity
  have r3 : m 2 * r ≤ 1 := by
    have h : r ≤ 1 / (m 2 + 1) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h
    linarith
  obtain ⟨ρ₀, C₄, hρ₀, hC₄, main⟩ := recentred_centre_height_four cutWeight_smooth cutWeight_one hr hr₀ hr₁ hr₂ hm hNn hK
  obtain ⟨t₁, ht₁, plateau⟩ := stacking_plateau_neumann hW N M hd
  obtain ⟨re, De, hre, hDe, edgemap⟩ := recentred_edge_map stackBox_compact stackBox_range
  obtain ⟨δ₂, hδ₂, sheetnear⟩ := stack_sheet_near (show (0 : ℝ) < 1 / 4 by norm_num)
  let C₀ := 2 * C₁ + C₂ + C₃
  have hC₀ : 0 < C₀ := by positivity
  refine ⟨min tm t₁, C₄ * (3 + C₀) + 2 * C₄ * C₀ + (1 + 25 * K + C₀), lt_min htm ht₁, by positivity, fun t ht0 ht1 => ?_⟩
  filter_upwards [middle, gapring, sheet, cut_sizes hC₀.le hρ₀, root_log_small (show 0 < min (min (t / 6) (min (1 / 6) (r₀ / 6))) (min (r₂ / (8 + 2 * C₄)) (min (ρ₀ / C₀) (min (min (min (d / 28) (t₁ / 5)) (min (re / 13) (min (re / C₀) (min (1 / (400 * (De + 1))) (min (1 / (10 * (De + 1) * C₀)) (1 / (8 * (2 * C₄ * C₀ + 1)))))))) (min δ₂ (δ₂ / C₀))))) by positivity), self_mem_nhdsWithin,
    stack_collar_height N M one_pos, plateau] with τ middle gapring sheet sizes small ht collar plateau
  have ht : 0 < τ := ht
  intro w' q z hq hq1 hz sep data α a s u R i hi j ψ X B hψ gr sign hsg p θ T F
  let ρ := Real.sqrt τ
  have hρ : 0 < ρ := Real.sqrt_pos.mpr ht
  have ρ2 : ρ * ρ = τ := Real.mul_self_sqrt ht.le
  obtain ⟨sm, sl, lg⟩ := small
  simp only [le_min_iff] at sm sl
  obtain ⟨⟨s1, s2, s2'⟩, s3, -, ⟨⟨e1, e2⟩, e3, -, e5, -, -⟩, s5, -⟩ := sm
  have s4 := sl.2.2.1
  have s6 := sl.2.2.2.2.2
  obtain ⟨-, -, e4, -, e6, e7⟩ := sl.2.2.2.1
  change ρ ≤ _ at e1 e2 e3 e5
  change ρ * |Real.log τ| ≤ _ at e4 e6 e7
  change ρ ≤ _ at s5
  change ρ * |Real.log τ| ≤ _ at s6
  change ρ ≤ _ at s1 s2 s2' s3
  change ρ * |Real.log τ| ≤ _ at s4
  rw [le_div_iff₀ (by positivity)] at s3 s4 s6 e4 e5 e6 e7
  let κ := C₀ * (τ * |Real.log τ|)
  have T0 : 0 < τ * |Real.log τ| := by positivity
  have hκ : 0 < κ := by positivity
  obtain ⟨z1, z2, -, z4, z5, z6, z7⟩ := sizes
  change 0 < R at z1
  change R ≤ ρ₀ at z2
  change κ ≤ ρ₀ at z4
  change κ ^ 2 ≤ ρ₀ * R at z5
  change R + κ ^ 2 / R ≤ 3 * ρ at z6
  change κ ≤ ρ at z7
  have eR : R = 5 / 2 * ρ := rfl
  have κρ : κ = C₀ * (ρ * |Real.log τ|) * ρ := by simp only [κ]; rw [← ρ2]; ring
  have κR : κ ≤ ρ₀ * R := by
    rw [κρ, eR]
    have h1 : C₀ * (ρ * |Real.log τ|) * ρ ≤ ρ₀ * ρ := mul_le_mul_of_nonneg_right (by linarith) hρ.le
    have h2 : 0 ≤ ρ₀ * ρ := by positivity
    linarith
  obtain ⟨⟨p1, p2⟩, mid⟩ := middle w' q z hq hq1 hz sep data i hi j
  obtain ⟨sB, bB⟩ := mid ψ X B t hψ (ht1.trans (min_le_left _ _)) fun y hy => ⟨(gr y hy).1.trans_le (min_le_left _ _), (gr y hy).2⟩
  have cκ {c : ℝ} (hc : c ≤ C₀) : c * (τ * |Real.log τ|) ≤ κ := mul_le_mul_of_nonneg_right hc T0.le
  have hp : ‖p‖ ≤ κ := max_le (p1.trans (cκ (by simp only [C₀]; linarith))) (p2.trans (cκ (by simp only [C₀]; linarith)))
  -- the plateau minus the base
  let L : ℂ →L[ℝ] Pl := (Complex.reCLM.prod Complex.imCLM).comp (R • ContinuousLinearMap.id ℝ ℂ)
  have Lv (w : ℂ) : L w = ((R • w).re, (R • w).im) := rfl
  have nRw (w : ℂ) : ‖R • w‖ = R * ‖w‖ := by rw [norm_smul, Real.norm_of_nonneg z1.le]
  have nLv (w : ℂ) : ‖L w‖ ≤ R * ‖w‖ := by rw [Lv, ← nRw]; exact max_le (Complex.abs_re_le_norm _) (Complex.abs_im_le_norm _)
  have nL : ‖L‖ ≤ 1 := (ContinuousLinearMap.opNorm_le_bound _ z1.le nLv).trans (by rw [eR]; linarith)
  have j1 : RingJets true 4 (C₁ * (τ * |Real.log τ|)) ((fun y => B y - markBase W y) ∘ L) := linear_ring_four isOpen_ball sB bB L nL fun w hw => by
    rw [mem_ball_zero_iff]
    refine (nLv w).trans_lt ?_
    have := mul_lt_mul_of_pos_left hw.2.2 z1
    rw [eR] at this ⊢; linarith
  have j2 := (gapring w' q z hq hq1 hz sep data i hi j R (by rw [eR]; linarith) (by rw [eR]; linarith)).smul sign
  rw [hsg, one_mul] at j2
  have ja := (j1.add j2).mono (show C₁ * (τ * |Real.log τ|) + C₂ * (τ * |Real.log τ|) ≤ κ by rw [← add_mul]; exact cκ (by simp only [C₀]; linarith))
  have sd : stackSide i sign = i ∨ stackSide i sign = i + 1 := by unfold stackSide; split_ifs <;> simp
  have jF := (sheet w' q z hq hq1 hz sep data i hi j (stackSide i sign) sd (5 / 4 * R) (by rw [eR]; linarith) (by rw [eR]; linarith)).2.mono (cκ (by simp only [C₀]; linarith))
  have hθ : ((4 / 5 : ℝ), θ) ∈ stackBox := mem_stackBox _
  have iG := inv _ hθ
  have hT : TubeBounds true T r m := (bT _ hθ).mono hr ((min_le_left _ _).trans (min_le_left _ _))
  obtain ⟨o, ξ, H, so, o1, sg, c1, c2, c3, c5⟩ := main T (G (4 / 5, θ)) (markBase W) _ F p R κ κ hT iG (bG _ hθ) (tube_side hT le_rfl r3 m2) (base r₀ le_rfl)
    (fun x hx _ => native θ x hx.1.1 (((norm_fst_le _).trans_lt (mem_ball_zero_iff.mp hx.2)).trans_le ((min_le_left _ _).trans (min_le_right _ _))))
    hp hκ κR z1 z2 hκ z4 z5 ja.1 ja.2 jF.1 jF.2
  let g : ℂ → ℝ := fun w => cutWeight w * (pull B (R • w) + sign * stackGap W (M + 2) a s α i j (R • w)) + (1 - cutWeight w) * o w
  have eg (w : ℂ) : g w = cutWeight w * (pull (markBase W) (R • w) + (((fun y => B y - markBase W y) ∘ L) w + sign * stackGap W (M + 2) a s α i j (R • w))) + (1 - cutWeight w) * o w := by
    change cutWeight w * (pull B (R • w) + _) + _ = cutWeight w * (pull (markBase W) (R • w) + ((pull B (R • w) - pull (markBase W) (R • w)) + _)) + _
    ring
  have hC₅ : C₀ ≤ C₄ * (3 + C₀) + 2 * C₄ * C₀ + (1 + 25 * K + C₀) := by
    have h1 : 0 ≤ C₄ * (3 + C₀) := by positivity
    have h2 : 0 ≤ 2 * C₄ * C₀ := by positivity
    linarith
  refine ⟨o, ξ, H, so, o1, fun outer g₀ G₀ => ?_, sg.congr fun w _ => eg w, hp.trans (mul_le_mul_of_nonneg_right hC₅ T0.le), fun w hw => ?_, c1, fun x hx => ?_, c3, fun k hk x hx => ?_, fun smB x hx x0 => ?_⟩
  · -- the outer sheet and the interpolation of the construction
    have same (w : ℂ) (hw : w ∈ outerRing true) (an : ((R • w).re, (R • w).im) ∈ halfAnnulus ρ) : outer sign ((R • w).re, (R • w).im) = o w := by
      obtain ⟨x, x1, x2⟩ := sheetnear _ _ _ ρ _ _ g₀ (outer sign) G₀ hρ s5 (hp.trans (by rw [κρ]; exact mul_le_mul_of_nonneg_right (by linarith) hρ.le))
        (fun y hy => by
          have h1 := G₀.base y hy
          have := collar w' q z hq hq1 hz data (stackSide i sign) (Finset.mem_Icc.mpr (by omega)) _ h1.1 (a i j) (h1.2.trans (by linarith))
          rwa [one_mul] at this) (R • w) an
      obtain ⟨-, m2, m3⟩ := halfMark_point (c := 4 / 5) (by norm_num) (a i j) x
      have eF : F (halfMark (4 / 5) (a i j) x) = u (stackSide i sign) x / halfLength (4 / 5) θ (halfMark (4 / 5) (a i j) x) := by
        change u _ (cylinderPoint _ (markPoint (4 / 5) (Real.Angle.toReal (a i j)) _)) / _ = _
        rw [m2]
      have x2' : recentreBack p (T (halfMark (4 / 5) (a i j) x, F (halfMark (4 / 5) (a i j) x))) = (R • w, outer sign ((R • w).re, (R • w).im)) := by rw [eF]; exact x2
      have := (o1 w hw).2 _ m3 (x1.trans (by rw [eR]; linarith)) (congrArg Prod.fst x2')
      rw [x2'] at this
      exact this
    refine ⟨same, fun w hw w2 w4 χ a' k c B₀ hB₀ => ?_⟩
    subst hB₀
    change 2 * ρ ≤ _ at w2
    change _ < 4 * ρ at w4
    have side_smul : 0 ≤ (R • w).re := by rw [Complex.smul_re, smul_eq_mul]; exact mul_nonneg z1.le hw.1
    have three : interpolant χ a' k c ρ B₀ (gapPlane (stackGap W (M + 2) a s α i j)) outer sign ((R • w).re, (R • w).im) =
        articlePregluingGraphBlend (3 * ρ) (4 * ρ) (articlePregluingPlateauGraph sign (uncurry B₀) (gapPlane (stackGap W (M + 2) a s α i j))) (outer sign) ((R • w).re, (R • w).im) := by
      unfold interpolant articlePregluingThreeStageInterpolation
      refine articlePregluingGraphBlend_eq_outer hρ.le (by linarith) _ _ _ ?_
      rw [Collar.radius_sq]
      exact pow_le_pow_left₀ (by positivity) w2 2
    change interpolant χ a' k c ρ B₀ _ outer sign ((R • w).re, (R • w).im) = _
    rw [three]
    unfold articlePregluingGraphBlend
    rw [cutWeight_scale hρ]
    change cutWeight w * (pull (uncurry B₀) (R • w) + sign * stackGap W (M + 2) a s α i j (R • w)) + (1 - cutWeight w) * _ = cutWeight w * _ + (1 - cutWeight w) * o w
    rcases le_or_gt ‖w‖ (6 / 5) with h6 | h6
    · simp only [cutWeight_one w h6, sub_self, zero_mul]
    · rw [same w ⟨hw.1, by linarith, hw.2.2⟩ (by
        have e : physicalRadiusFlatDisplacement ((R • w).re, (R • w).im) = ‖R • w‖ := by rw [Complex.norm_eq_sqrt_sq_add_sq]; rfl
        refine ⟨side_smul, ?_, by rw [e]; exact w4.le⟩
        rw [e, nRw, eR]
        have := mul_lt_mul_of_pos_left h6 (show 0 < 5 / 2 * ρ by positivity)
        linarith)]
  · -- the plateau is small
    have h1 := ja.2 0 (by norm_num) w hw
    have h2 := (middle_ring_four (base r₀ le_rfl) hK z1 (by rw [eR]; linarith) (by rw [eR]; linarith) true).2 0 (by norm_num) w hw
    rw [norm_iteratedFDerivWithin_zero, Real.norm_eq_abs] at h1 h2
    have e : pull B (R • w) + sign * stackGap W (M + 2) a s α i j (R • w) =
        pull (markBase W) (R • w) + (((fun y => B y - markBase W y) ∘ L) w + sign * stackGap W (M + 2) a s α i j (R • w)) := by
      change _ = pull (markBase W) (R • w) + ((pull B (R • w) - pull (markBase W) (R • w)) + _)
      ring
    rw [e]
    refine (abs_add_le _ _).trans ((add_le_add h2 h1).trans ?_)
    have h3 : 4 * K * R ^ 2 = 25 * K * τ := by rw [eR, ← ρ2]; ring
    have h4 : 25 * K * τ ≤ 25 * K * (τ * |Real.log τ|) := mul_le_mul_of_nonneg_left (le_mul_of_one_le_right ht.le lg) (by positivity)
    rw [h3]
    refine (add_le_add h4 le_rfl).trans ?_
    simp only [κ]
    rw [← add_mul]
    refine mul_le_mul_of_nonneg_right ?_ T0.le
    have h1 : 0 ≤ C₄ * (3 + C₀) := by positivity
    have h2 : 0 ≤ 2 * C₄ * C₀ := by positivity
    linarith
  · obtain ⟨b1, b2, b3, b4, b5⟩ := c2 x hx
    have b2' : (p, (R • (x + ξ x), g (x + ξ x))) ∈ recentreOpen := by rw [eg]; exact b2
    have b4' : T (R • x, H x) = recentre p (R • (x + ξ x), g (x + ξ x)) := by rw [eg]; exact b4
    refine ⟨b1, b2', b3.trans ?_, b4', fun y y0 hy h hh he => ?_⟩
    · have h1 : κ / R ≤ C₀ * (ρ * |Real.log τ|) := by
        rw [div_le_iff₀ z1, κρ, eR]
        have : 0 ≤ C₀ * (ρ * |Real.log τ|) * ρ := by positivity
        linarith
      have h2 : ρ ≤ ρ * |Real.log τ| := le_mul_of_one_le_right hρ.le lg
      change _ ≤ _ * (ρ * |Real.log τ|)
      calc C₄ * (R + κ ^ 2 / R + κ / R) ≤ C₄ * ((3 + C₀) * (ρ * |Real.log τ|)) := mul_le_mul_of_nonneg_left (by linarith) hC₄
        _ = C₄ * (3 + C₀) * (ρ * |Real.log τ|) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (by have : 0 ≤ 2 * C₄ * C₀ := by positivity
                                                linarith) (by positivity)
    · change |h| ≤ 7 * ρ at hh
      have he : T (R • x, h) = recentre p (R • y, g y) := he
      have cρ : 0 ≤ ρ * C₄ := mul_nonneg hρ.le hC₄
      have nx : ‖R • x‖ < r₂ := by
        rw [nRw]; have := mul_lt_mul_of_pos_left hx.2.2 z1; rw [eR] at this ⊢; linarith
      have mem (σ : ℝ) (hσ : |σ| < r₂) : ((R • x, σ) : ℂ × ℝ) ∈ tube true r₂ :=
        ⟨⟨by change 0 ≤ (R • x).re; rw [Complex.smul_re, smul_eq_mul]; exact mul_nonneg z1.le hx.1, mem_univ _⟩, mem_ball_zero_iff.mpr (max_lt nx hσ)⟩
      have n1 := mem h (hh.trans_lt (by linarith))
      have n2 := mem (H x) (by
        have h0 := c5 0 (by norm_num) x hx
        rw [norm_iteratedFDerivWithin_zero] at h0
        refine h0.trans_lt ((mul_le_mul_of_nonneg_left (add_le_add z7 z7) hC₄).trans_lt ?_)
        linarith)
      have e1 : G (4 / 5, θ) (recentre p (R • y, g y)) = (R • x, h) := by rw [← he]; exact (iG.left _ n1).2.1
      have e2 : y = x + ξ x := b5 y y0 hy (by rw [eg] at e1; exact congrArg Prod.fst e1)
      refine ⟨e2, ?_⟩
      have e3 : T (R • x, h) = T (R • x, H x) := by rw [he, b4', ← e2]
      have e4 := congrArg (G (4 / 5, θ)) e3
      rw [(iG.left _ n1).2.1, (iG.left _ n2).2.1] at e4
      exact congrArg Prod.snd e4
  · refine (c5 k hk x hx).trans ?_
    calc C₄ * (κ + κ) = 2 * C₄ * C₀ * (τ * |Real.log τ|) := by simp only [κ]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by have : 0 ≤ C₄ * (3 + C₀) := by positivity
                                              linarith) T0.le
  · -- the edge condition
    obtain ⟨E, near'⟩ := edgemap _ hθ p (hp.trans_lt (by
      rw [κρ]
      have h1 : C₀ * (ρ * |Real.log τ|) * ρ ≤ re * ρ := mul_le_mul_of_nonneg_right (by linarith) hρ.le
      have h2 : re * ρ ≤ re * (1 / 6) := mul_le_mul_of_nonneg_left s2 hre.le
      linarith))
    have uM : UniqueDiffOn ℝ (midRing true) := (side_unique true).inter ((isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const))
    have small (k : ℕ) (hk : k ≤ 4) (x) (hx : x ∈ midRing true) : ‖iteratedFDerivWithin ℝ k H (midRing true) x‖ ≤ R / 8 := by
      refine (c5 k hk x hx).trans ?_
      have h1 : 2 * C₄ * C₀ * (ρ * |Real.log τ|) ≤ 1 / 8 := by
        have : 0 ≤ ρ * |Real.log τ| := by positivity
        linarith
      calc C₄ * (κ + κ) = 2 * C₄ * C₀ * (ρ * |Real.log τ|) * ρ := by rw [κρ]; ring
        _ ≤ 1 / 8 * ρ := mul_le_mul_of_nonneg_right h1 hρ.le
        _ ≤ _ := by rw [eR]; linarith
    have q0 : 0 < 5 / 4 * R := by positivity
    have re_scale (y : ℂ) : (5 / 4 * R) • ((5 / 4 * R)⁻¹ • y) = y := by rw [smul_smul, mul_inv_cancel₀ q0.ne', one_smul]
    have ringF (y : ℂ) (y0 : y ∈ side true) (y1 : 9 / 10 * R < ‖y‖) (y2 : ‖y‖ < 11 / 5 * R) : (5 / 4 * R)⁻¹ • y ∈ unitRing true := by
      refine ⟨?_, ?_, ?_⟩
      · change 0 ≤ ((5 / 4 * R)⁻¹ • y).re; rw [Complex.smul_re, smul_eq_mul]; exact mul_nonneg (by positivity) y0
      · rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_eq_div, lt_div_iff₀ q0]; linarith
      · rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_eq_div, div_lt_iff₀ q0]; linarith
    let ap : ℂ → ℝ := fun w => pull B (R • w) + sign * stackGap W (M + 2) a s α i j (R • w)
    have dap : DifferentiableOn ℝ ap (unitRing true) := by
      have h2 : DifferentiableOn ℝ (fun w : ℂ => pull B (R • w)) (unitRing true) := fun w hw => by
        have m : ContDiffAt ℝ ∞ B (L w) := smB _ (by
          rw [mem_ball_zero_iff]
          refine (nLv w).trans_lt ?_
          have := mul_lt_mul_of_pos_left hw.2.2 z1
          rw [eR] at this ⊢; linarith)
        exact (DifferentiableAt.comp w (g := B) (f := L) (m.differentiableAt (by simp)) L.differentiableAt).differentiableWithinAt
      exact h2.add (j2.1.differentiableOn (by norm_num))
    refine height_edge (T := fun y => recentreBack p (T y)) (o := o) (F := F) (a := ap) (ξ := ξ) (χ := cutWeight) E z1 (by rw [eR]; linarith) (fun y hy ny => (near' y hy).trans ?_)
      (cutWeight_smooth.differentiable (by simp)) cutWeight_even cutWeight_one cutWeight_zero dap (fun w hw w0 w8 => ?_) (so.differentiableOn (by norm_num)) (fun w hw => ?_)
      (fun y y0 y1 y2 => ?_) (fun y y0 y1 y2 => ?_) (fun x hx => ?_) (c3.differentiableOn (by norm_num)) (fun x hx => ?_) (fun x hx => ?_) hx x0
    · -- the distance to the identity
      have h1 : ‖y‖ ^ 2 ≤ (11 / 5 * R) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) ny 2
      have h2 : De * ρ ≤ 1 / 400 := by linarith
      have h3 : De * (C₀ * (ρ * |Real.log τ|)) ≤ 1 / 10 := by
        have : 0 ≤ C₀ * (ρ * |Real.log τ|) := by positivity
        linarith
      calc De * (‖y‖ ^ 2 + ‖p‖) ≤ De * ((11 / 5 * R) ^ 2 + κ) := mul_le_mul_of_nonneg_left (add_le_add h1 hp) hDe
        _ = (121 / 4 * (De * ρ) + De * (C₀ * (ρ * |Real.log τ|))) * ρ := by rw [κρ, eR]; ring
        _ ≤ R / 10 := by rw [eR]; have := mul_le_mul_of_nonneg_right (show 121 / 4 * (De * ρ) + De * (C₀ * (ρ * |Real.log τ|)) ≤ 1 / 4 by linarith) hρ.le; linarith
    · -- the plateau
      have w1 := hw.2.1
      have e : R • w = ⟨0, (R • w).im⟩ := Complex.ext (by rw [Complex.smul_re, w0, smul_zero]) rfl
      have ab : ‖R • w‖ = |(R • w).im| := by
        rw [Complex.norm_eq_sqrt_sq_add_sq, Complex.smul_re, w0, smul_zero]; simp [Real.sqrt_sq_eq_abs]
      have w4 : ‖R • w‖ < 5 * ρ := by rw [nRw, eR]; have := mul_lt_mul_of_pos_left w8 (show 0 < 5 / 2 * ρ by positivity); linarith
      have wp : 0 < ‖R • w‖ := by rw [nRw]; exact mul_pos z1 (by linarith)
      obtain ⟨n1, n2⟩ := edge_transfer (plateau w' q z hq hq1 hz sep data i hi j ψ X B t hψ (fun y hy => ⟨(gr y hy).1.trans_le (min_le_right _ _), (gr y hy).2⟩) smB sign (R • w).im
        (fun h => by rw [ab, h, abs_zero] at wp; exact lt_irrefl _ wp) (by rw [← ab]; linarith) (by rw [← ab]; linarith))
      rw [← e] at n1 n2
      exact EdgeFlat.scale z1.le ⟨_, n1.hasFDerivWithinAt, n2⟩
    · -- the outer sheet as a graph
      obtain ⟨⟨x, x1, x2, x3, x4⟩, x5⟩ := o1 w hw
      exact ⟨⟨x, x1, x2, by change recentreBack p (T (x, F x)) = _; rw [x4]; exact back_recentre x3⟩, x5⟩
    · -- the Robin condition
      have y3 : 0 < ‖y‖ := lt_trans (by positivity) y1
      have reg := stack_ring_region sep hi sd j y3 (by rw [eR] at y2; linarith) (by rw [eR] at y2; linarith) (y := y) y0.ge (by linarith) (by linarith)
      have mem : markPoint (4 / 5) θ y = (T₀, θ + y.im / (4 / 5)) := markPoint_edge (4 / 5) θ y0
      have rob := stacking_sheet_robin (ell := M + 2) (k := stackSide i sign) (φ := θ + y.im / (4 / 5)) a s α fun l hl => by
        have h1 := reg.2 l
        change _ ≤ (markPoint (4 / 5) θ y).1 - T₀ + angleChord ((-(a l.1.val.val l.2).toReal + (markPoint (4 / 5) θ y).2 : ℝ) : Real.Angle) at h1
        rw [mem, Real.Angle.coe_add, Real.Angle.coe_neg, Real.Angle.coe_toReal, hl, neg_add_cancel, sub_self, zero_add] at h1
        have h2 := angleChord_le_toReal_abs 0
        rw [Real.Angle.toReal_zero, abs_zero] at h2
        linarith
      refine quotient_flat (by norm_num) (by norm_num) θ (u := fun p => u (stackSide i sign) (cylinderPoint T₀ p)) y0 rob ?_
      have m := ringF y y0.ge y1 y2
      have d1 : DifferentiableWithinAt ℝ (fun w => F ((5 / 4 * R) • w)) (side true) ((5 / 4 * R)⁻¹ • y) :=
        (jF.1.differentiableOn (by norm_num) _ m).mono_of_mem_nhdsWithin (by rw [← unitRing_nhds m]; exact self_mem_nhdsWithin)
      have d2 := DifferentiableWithinAt.comp y (g := fun w => F ((5 / 4 * R) • w)) (f := fun y : ℂ => (5 / 4 * R)⁻¹ • y) d1
        ((differentiableWithinAt_id (𝕜 := ℝ)).const_smul (5 / 4 * R)⁻¹ : DifferentiableWithinAt ℝ (fun z : ℂ => (5 / 4 * R)⁻¹ • z) (side true) y) fun z hz => by
          change 0 ≤ ((5 / 4 * R)⁻¹ • z).re; rw [Complex.smul_re, smul_eq_mul]; exact mul_nonneg (by positivity) hz
      exact d2.congr (fun z _ => by simp only [comp_apply, re_scale]; rfl) (by simp only [comp_apply, re_scale]; rfl)
    · have := jF.2 0 (by norm_num) _ (ringF y y0 y1 y2)
      rw [norm_iteratedFDerivWithin_zero] at this
      simp only [re_scale] at this
      exact this.trans (z7.trans (by rw [eR]; linarith))
    · obtain ⟨b1, b2, -, b4, -⟩ := c2 x hx
      refine ⟨b1, ?_⟩
      change recentreBack p (T (R • x, H x)) = _
      rw [b4, back_recentre b2]
      exact Prod.ext rfl (eg (x + ξ x)).symm
    · have := small 0 (by norm_num) x hx
      rw [norm_iteratedFDerivWithin_zero] at this
      exact this.trans (by linarith)
    · have := small 1 (by norm_num) x hx
      rwa [norm_iteratedFDerivWithin_one _ (uM x hx)] at this


end Steklov.Realization.Nonlinear
