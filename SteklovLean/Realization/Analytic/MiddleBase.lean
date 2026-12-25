module

public import SteklovLean.Realization.Analytic.RingHeight
public import SteklovLean.Realization.Finite.ArticleStackingMiddleGraph

@[expose] public section

/-! **prop:operator, the middle graphs of the stacking are close to the base.** The middle graph of a half bridge is the graph over the tangent plane of the recentred frame of the
mean of two neighbouring sheets. Its offset, slope, radial coefficient and weights are `O(τ |log τ|)`. `middle_base_close`: if these parameters are at most `ε`, the middle graph
differs from the graph of the base by at most `C ε` with three derivatives. -/
noncomputable section
open Set Metric Filter Topology Function
open scoped ContDiff
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.BridgeScale
namespace Steklov.Realization.Analytic.Collar
open Jets
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option autoImplicit false

local notation "Pl" => ℝ × ℝ

/-- A map of class `C⁴` at the points of a compact set has bounded derivatives on balls of one radius around these points. -/
theorem uniform_ball_jets {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup H] [NormedSpace ℝ H] {S : E → H} {K : Set E} (hK : IsCompact K)
    (hS : ∀ x ∈ K, ContDiffAt ℝ 4 S x) : ∃ r M : ℝ, 0 < r ∧ 0 ≤ M ∧ ∀ x ∈ K, ∀ y ∈ ball x r, ContDiffAt ℝ 4 S y ∧ ∀ j ≤ 4, ‖iteratedFDeriv ℝ j S y‖ ≤ M := by
  haveI : ProperSpace E := FiniteDimensional.proper ℝ E
  have oO : IsOpen {x | ContDiffAt ℝ 4 S x} := isOpen_iff_mem_nhds.mpr fun x hx => ContDiffAt.eventually hx (by simp)
  obtain ⟨r, hr, sub⟩ := hK.exists_cthickening_subset_open oO hS
  have hc : IsCompact (cthickening r K) := hK.cthickening
  have (j : ℕ) : ∃ D : ℝ, j ≤ 4 → ∀ x ∈ cthickening r K, ‖iteratedFDeriv ℝ j S x‖ ≤ D := by
    by_cases hj : j ≤ 4
    · obtain ⟨D, hD⟩ := hc.exists_bound_of_continuousOn (f := iteratedFDeriv ℝ j S) fun x hx =>
        ((ContDiffAt.iteratedFDeriv_right (m := 0) (i := j) (show ContDiffAt ℝ 4 S x from sub hx) (by rw [zero_add]; exact_mod_cast hj)).continuousAt).continuousWithinAt
      exact ⟨D, fun _ => hD⟩
    · exact ⟨0, fun h => absurd h hj⟩
  choose D hD using this
  refine ⟨r, ∑ j ∈ Finset.range 5, |D j|, hr, Finset.sum_nonneg fun _ _ => abs_nonneg _, fun x hx y hy => ?_⟩
  have m : y ∈ cthickening r K := thickening_subset_cthickening _ _ (mem_thickening_iff.mpr ⟨x, hx, hy⟩)
  refine ⟨sub m, fun j hj => ?_⟩
  have := Finset.single_le_sum (f := fun j => |D j|) (fun _ _ => abs_nonneg _) (Finset.mem_range.mpr (by omega : j < 5))
  linarith [hD j hj y m, le_abs_self (D j)]

variable {W : Pl → Pl} {δ : ℝ} {J : Type} [Fintype J]

/-- At trivial parameters the middle surface is the base, on a ball which does not depend on the angles. -/
theorem middle_trivial_ball (h : marksInverse W δ) : ∃ r : ℝ, 0 < r ∧ ∀ (ψ : J → ℝ), ∀ x ∈ ball (0 : Pl) r, middleSurface (J := J) W (((0, 0), (0, (0, ψ))), x) = (x, markBase W x) := by
  obtain ⟨r, hr, sub⟩ := Metric.eventually_nhds_iff_ball.mp (middleSurface_trivial (J := J) h 0)
  refine ⟨r, hr, fun ψ x hx => ?_⟩
  rw [← sub x hx]
  simp only [middleSurface, middleHeight_trivial]

/-- **The middle graphs are close to the base.** -/
theorem middle_base_close (h : marksInverse W δ) {l u : ℝ} (hl : 0 < l) (hu : u < 2 * Real.pi) :
    ∃ r C η : ℝ, 0 < r ∧ 0 ≤ C ∧ 0 < η ∧ ∀ (b p β : ℝ) (w ψ : J → ℝ) (ε : ℝ), 0 < ε → ε ≤ η → |b| ≤ ε → |p| ≤ ε → |β| ≤ ε → (∀ j, |w j| ≤ ε) → (∀ j, ψ j ∈ Icc l u) →
      ∀ (X : Pl → Pl) (B : Pl → ℝ) (s : ℝ), s ≤ r → (∀ y ∈ ball (0 : Pl) s, ‖X y‖ < r ∧ middleSurface W (((b, p), (β, (w, ψ))), X y) = (y, B y)) →
        ContDiffOn ℝ 3 (fun y => B y - markBase W y) (ball 0 s) ∧ ∀ j ≤ 3, ∀ y ∈ ball (0 : Pl) s, ‖iteratedFDeriv ℝ j (fun y => B y - markBase W y) y‖ ≤ C * ε := by
  let S : MiddleFrame J × Pl → Pl × ℝ := middleSurface W
  let base : (J → ℝ) → MiddleFrame J × Pl := fun ψ => (((0, 0), (0, (0, ψ))), 0)
  have hK : IsCompact (base '' Set.pi univ fun _ => Icc l u) := (isCompact_univ_pi fun _ => isCompact_Icc).image (by fun_prop)
  obtain ⟨r₁, M, hr₁, hM, jets⟩ := uniform_ball_jets (S := S) hK (by
    rintro _ ⟨ψ, hψ, rfl⟩
    exact (middleSurface_smooth h ψ fun j => ⟨hl.trans_le (hψ j (mem_univ j)).1, (hψ j (mem_univ j)).2.trans_lt hu⟩).of_le (WithTop.coe_le_coe.mpr (le_top : ((4 : ℕ) : ℕ∞) ≤ ⊤)))
  obtain ⟨r₂, hr₂, triv⟩ := middle_trivial_ball (J := J) h
  obtain ⟨C₁, hC₁, diff⟩ := jet_difference (X := Pl) (Y := MiddleFrame J × Pl) (H := Pl × ℝ) hM (le_refl (1 : ℝ))
  obtain ⟨C₂, hC₂, inv⟩ := near_inverse (E := Pl)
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
  have sF : ContDiffOn ℝ 4 F (ball 0 r) := fun z hz =>
    (ContDiffAt.comp (g := S) (f := fun z => base ψ + z) z (jB _ (mB hz)).1 (contDiffAt_const.add contDiffAt_id)).contDiffWithinAt
  have bF : ∀ j ≤ 4, ∀ z ∈ ball (0 : MiddleFrame J × Pl) r, ‖iteratedFDeriv ℝ j F z‖ ≤ M := fun j hj z hz => by
    rw [iteratedFDeriv_comp_add_left (𝕜 := ℝ) (f := S) j (base ψ) z]; exact (jB _ (mB hz)).2 j hj
  have mO {a : MiddleFrame J} {x : Pl} (ha : ‖a‖ < r) (hx : ‖x‖ < r) : (a, x) ∈ ball (0 : MiddleFrame J × Pl) r := mem_ball_zero_iff.mpr (max_lt ha hx)
  have n0 : ‖(0 : MiddleFrame J)‖ < r := by rw [norm_zero]; exact hr
  have jy (x : Pl) : ∀ j, 1 ≤ j → j ≤ 3 → ‖iteratedFDeriv ℝ j (fun x : Pl => ((0 : MiddleFrame J), x)) x‖ ≤ 1 := fun j h1 _ => by
    have := affine_jets_one (ContinuousLinearMap.inr ℝ (MiddleFrame J) Pl) (ContinuousLinearMap.norm_inr_le_one ℝ _ _) 0 x j h1
    simpa only [zero_add, ContinuousLinearMap.inr_apply] using this
  -- a displacement by the parameters and by a small map
  have step (κ : ℝ) (hκ : 0 < κ) (hκ1 : κ ≤ 1) (vκ : ‖v‖ ≤ κ) (ζ : Pl → Pl) (x : Pl) (hx : ‖x‖ < r) (hz : ‖x + ζ x‖ < r) (cζ : ContDiffAt ℝ 3 ζ x) (bζ : ∀ j ≤ 3, ‖iteratedFDeriv ℝ j ζ x‖ ≤ κ) :
      ContDiffAt ℝ 3 (fun x => F (v, x + ζ x) - F (0, x)) x ∧ ∀ j ≤ 3, ‖iteratedFDeriv ℝ j (fun x => F (v, x + ζ x) - F (0, x)) x‖ ≤ C₁ * κ := by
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
  have hφ (x : Pl) (hx : x ∈ ball (0 : Pl) r) : ContDiffAt ℝ 3 φ x ∧ ∀ j ≤ 3, ‖iteratedFDeriv ℝ j φ x‖ ≤ C₁ * ε := by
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
  have main (y : Pl) (hy : y ∈ ball (0 : Pl) s) : ContDiffAt ℝ 3 (fun y => B y - markBase W y) y ∧ ∀ j ≤ 3, ‖iteratedFDeriv ℝ j (fun y => B y - markBase W y) y‖ ≤ C₁ * (L * ε) := by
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


end Steklov.Realization.Analytic.Collar
