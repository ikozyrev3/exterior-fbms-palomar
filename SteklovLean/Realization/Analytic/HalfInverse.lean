module

public import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
public import SteklovLean.Realization.Analytic.CutDisplacement

@[expose] public section

/-! **prop:operator, the chart map of the cuts.** An inverse function theorem on a closed half ball, and the chart map `P` of `cut_identification` from the tube
map: if `H` expresses the exact normal tube of the base, in conformal coordinates of the base and the normal parameter, in the ambient chart, then `P` is the
first component of `H⁻¹`, that is, the normal projection read in the conformal coordinate. -/
noncomputable section
open Set Metric Filter
open scoped ContDiff NNReal Topology
namespace Steklov.Realization.Analytic.Collar

local notation "V" => ℂ × ℝ

theorem tube_mono (half : Bool) {r s : ℝ} (h : r ≤ s) : tube half r ⊆ tube half s := inter_subset_inter_right _ (ball_subset_ball h)

theorem zero_mem_tube (half : Bool) {r : ℝ} (hr : 0 < r) : (0 : V) ∈ tube half r := by
  refine ⟨⟨?_, mem_univ _⟩, mem_ball_self hr⟩
  cases half
  · exact mem_univ _
  · exact le_refl (0 : ℝ)

/-- The inverse function theorem on a closed half ball with explicit radii: `H - 1` is a contraction on the tube of radius `r`. -/
theorem half_inverse_of_small {half : Bool} {r r₀ : ℝ} (hr : 0 < r) (hrr : r ≤ r₀) {H : V → V} (sH : ContDiffOn ℝ ∞ H (tube half r₀)) (H0 : H 0 = 0)
    (small : ∀ x ∈ tube half r, ‖fderivWithin ℝ H (tube half r₀) x - ContinuousLinearMap.id ℝ V‖ ≤ 1 / 2)
    (eH : half = true → ∀ y ∈ tube half r₀, y.1.re = 0 → (H y).1.re = 0) :
    ∃ G : V → V, ContDiffOn ℝ ∞ G (tube half (r / 4)) ∧ MapsTo G (tube half (r / 4)) (tube half r) ∧ (∀ y ∈ tube half (r / 4), H (G y) = y) ∧
      G 0 = 0 ∧ (∀ x ∈ tube half (r / 8), H x ∈ tube half (r / 4) ∧ G (H x) = x) ∧ (half = true → ∀ y ∈ tube half (r / 4), y.1.re = 0 → (G y).1.re = 0) ∧
      ∀ y ∈ tube half (r / 4), ∃ L : V ≃L[ℝ] V, (L : V →L[ℝ] V) = fderivWithin ℝ H (tube half r₀) (G y) ∧
        fderivWithin ℝ G (tube half (r / 4)) y = (L.symm : V →L[ℝ] V) := by
  have u₀ := tube_unique half r₀
  have rr : tube half r ⊆ tube half r₀ := tube_mono half hrr
  let ψ : V → V := fun x => H x - x
  have lip (x) (hx : x ∈ tube half r) (y) (hy : y ∈ tube half r) : ‖ψ x - ψ y‖ ≤ 1 / 2 * ‖x - y‖ :=
    (tube_convex half r).norm_image_sub_le_of_norm_hasFDerivWithin_le (𝕜 := ℝ) (f' := fun x => fderivWithin ℝ H (tube half r₀) x - ContinuousLinearMap.id ℝ V)
      (fun z hz => (((sH.differentiableOn (by simp)) z (rr hz)).hasFDerivWithinAt.mono rr).sub (hasFDerivWithinAt_id z _)) small hy hx
  have ψ0 : ψ 0 = 0 := by simp [ψ, H0]
  have low (x) (hx : x ∈ tube half r) (y) (hy : y ∈ tube half r) : ‖x - y‖ ≤ 2 * ‖H x - H y‖ := by
    have h1 := lip x hx y hy
    have h2 := norm_sub_le (H x - H y) (ψ x - ψ y)
    have : (H x - H y) - (ψ x - ψ y) = x - y := by simp only [ψ]; abel
    rw [this] at h2
    linarith
  -- the first coordinate near the edge
  have edge (x) (hx : x ∈ tube half r) (hh : half = true) : |(ψ x).1.re| ≤ 1 / 2 * x.1.re := by
    have hx0 : 0 ≤ x.1.re := by have := hx.1.1; subst hh; exact this
    let x' : V := (⟨0, x.1.im⟩, x.2)
    have n1 : ‖x - x'‖ = x.1.re := by
      have : x - x' = (((x.1.re : ℝ) : ℂ), (0 : ℝ)) := by
        refine Prod.ext (Complex.ext ?_ ?_) ?_ <;> simp [x']
      rw [this, Prod.norm_def, Complex.norm_real, norm_zero, max_eq_left (norm_nonneg _), Real.norm_of_nonneg hx0]
    have n2 : ‖x'‖ ≤ ‖x‖ := by
      refine max_le_max ?_ le_rfl
      rw [Complex.norm_def, Complex.norm_def]
      refine Real.sqrt_le_sqrt ?_
      simp only [Complex.normSq_apply, x']
      nlinarith [mul_self_nonneg x.1.re]
    have hx' : x' ∈ tube half r := by
      refine ⟨⟨?_, mem_univ _⟩, mem_ball_zero_iff.mpr (n2.trans_lt (mem_ball_zero_iff.mp hx.2))⟩
      subst hh; exact le_refl (0 : ℝ)
    have e0 : (ψ x').1.re = 0 := by
      have := eH hh x' (rr hx') rfl
      simp only [ψ, Prod.fst_sub, Complex.sub_re, this, x', sub_zero]
    have h1 := lip x hx x' hx'
    rw [n1] at h1
    have h2 : |((ψ x - ψ x').1).re| ≤ ‖ψ x - ψ x'‖ := (Complex.abs_re_le_norm _).trans (norm_fst_le _)
    rw [Prod.fst_sub, Complex.sub_re, e0, sub_zero] at h2
    exact h2.trans h1
  -- surjectivity
  let q : V → V := fun x => (clip half x.1, x.2)
  have q1 (x y : V) : ‖q x - q y‖ ≤ ‖x - y‖ := max_le_max (clip_dist half x.1 y.1) le_rfl
  have q0 : q 0 = 0 := by
    refine Prod.ext (clip_of_mem ?_) rfl
    exact (zero_mem_tube half hr).1.1
  have onto (y) (hy : y ∈ tube half (r / 4)) : ∃ x ∈ tube half r, H x = y := by
    have ny := mem_ball_zero_iff.mp hy.2
    let T : V → V := fun x => y - ψ (q x)
    have qT (x) (hx : x ∈ closedBall (0 : V) (r / 2)) : q x ∈ tube half r := by
      refine ⟨⟨clip_mem half _, mem_univ _⟩, mem_ball_zero_iff.mpr ?_⟩
      have := q1 x 0
      rw [q0, sub_zero, sub_zero] at this
      linarith [mem_closedBall_zero_iff.mp hx]
    have mT : MapsTo T (closedBall 0 (r / 2)) (closedBall 0 (r / 2)) := by
      intro x hx
      rw [mem_closedBall_zero_iff]
      have h1 := lip _ (qT x hx) 0 (zero_mem_tube half hr)
      have h2 := q1 x 0
      rw [q0, sub_zero, sub_zero] at h2
      rw [ψ0, sub_zero, sub_zero] at h1
      have := norm_sub_le y (ψ (q x))
      have := mem_closedBall_zero_iff.mp hx
      change ‖y - ψ (q x)‖ ≤ _
      linarith
    have cT : ContractingWith (1 / 2 : ℝ≥0) (mT.restrict T _ _) := by
      refine ⟨by rw [← NNReal.coe_lt_coe]; norm_num, LipschitzWith.of_dist_le_mul fun a b => ?_⟩
      rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
      change ‖(y - ψ (q a)) - (y - ψ (q b))‖ ≤ _
      rw [sub_sub_sub_cancel_left, norm_sub_rev]
      refine (lip _ (qT a a.2) _ (qT b b.2)).trans ?_
      have := q1 (a : V) b
      push_cast
      linarith
    obtain ⟨x, hx, fx, -⟩ := cT.exists_fixedPoint' isClosed_closedBall.isComplete mT (mem_closedBall_self (by positivity : 0 ≤ r / 2)) (edist_ne_top _ _)
    have fx' : y - ψ (q x) = x := fx
    have sx : x.1 ∈ side half := by
      cases half
      · exact mem_univ _
      · by_contra hc
        have hc' : x.1.re < 0 := not_le.mp hc
        have h1 := edge (q x) (qT x hx) rfl
        have h0 : (q x).1.re = 0 := max_eq_left hc'.le
        rw [h0, mul_zero] at h1
        have h2 : (ψ (q x)).1.re = 0 := abs_nonpos_iff.mp h1
        have h3 := congrArg (fun z : V => z.1.re) fx'
        simp only [Prod.fst_sub, Complex.sub_re, h2, sub_zero] at h3
        have : 0 ≤ y.1.re := hy.1.1
        linarith
    have eq : q x = x := Prod.ext (clip_of_mem sx) rfl
    have xt := qT x hx
    rw [eq] at xt fx'
    refine ⟨x, xt, ?_⟩
    have : H x = x + ψ x := by simp only [ψ]; abel
    rw [this]
    nth_rw 1 [← fx']
    abel
  choose! G mG HG using onto
  have r4 : 0 < r / 4 := by positivity
  have u₁ := tube_unique half (r / 4)
  have G0 : G 0 = 0 := by
    have z := zero_mem_tube half r4
    have := low _ (mG 0 z) 0 (zero_mem_tube half hr)
    rw [HG 0 z, H0, sub_zero, sub_zero, norm_zero, mul_zero] at this
    exact norm_le_zero_iff.mp this
  have cG : ContinuousOn G (tube half (r / 4)) := by
    refine (LipschitzOnWith.of_dist_le_mul (K := 2) fun x hx y hy => ?_).continuousOn
    have := low _ (mG x hx) _ (mG y hy)
    rw [HG x hx, HG y hy] at this
    rwa [dist_eq_norm, dist_eq_norm]
  -- the derivative of `H` is invertible
  have inv (x) (hx : x ∈ tube half r) : ∃ L : V ≃L[ℝ] V, (L : V →L[ℝ] V) = fderivWithin ℝ H (tube half r₀) x := by
    let t : V →L[ℝ] V := 1 - fderivWithin ℝ H (tube half r₀) x
    have ht : ‖t‖ < 1 := by
      have := small x hx
      rw [norm_sub_rev] at this
      exact this.trans_lt (by norm_num)
    refine ⟨ContinuousLinearEquiv.unitsEquiv ℝ V (Units.oneSub t ht), ?_⟩
    refine ContinuousLinearMap.ext fun z => ?_
    change (1 - t) z = _
    simp only [t, sub_sub_cancel]
  have dG (y) (hy : y ∈ tube half (r / 4)) : ∃ L : V ≃L[ℝ] V, (L : V →L[ℝ] V) = fderivWithin ℝ H (tube half r₀) (G y) ∧
      HasFDerivWithinAt G (L.symm : V →L[ℝ] V) (tube half (r / 4)) y := by
    obtain ⟨L, hL⟩ := inv _ (mG y hy)
    refine ⟨L, hL, HasFDerivWithinAt.of_local_left_inverse (f := H) (t := tube half r₀) ?_ ?_ hy ?_⟩
    · exact tendsto_nhdsWithin_iff.mpr ⟨cG y hy, eventually_nhdsWithin_of_forall fun z hz => rr (mG z hz)⟩
    · rw [hL]; exact ((sH.differentiableOn (by simp)) _ (rr (mG y hy))).hasFDerivWithinAt
    · exact eventually_nhdsWithin_of_forall HG
  have sG (n : ℕ) : ContDiffOn ℝ n G (tube half (r / 4)) := by
    induction n with
    | zero => exact contDiffOn_zero.mpr cG
    | succ n ih =>
      rw [Nat.cast_succ, contDiffOn_succ_iff_fderivWithin u₁]
      refine ⟨fun y hy => (dG y hy).choose_spec.2.differentiableWithinAt, fun h => by simp at h, ?_⟩
      have c1 : ContDiffOn ℝ n (fun y => fderivWithin ℝ H (tube half r₀) (G y)) (tube half (r / 4)) :=
        (sH.fderivWithin u₀ (m := n) (by exact_mod_cast le_top)).comp ih fun y hy => rr (mG y hy)
      have c2 : ContDiffOn ℝ n (fun y => ContinuousLinearMap.inverse (fderivWithin ℝ H (tube half r₀) (G y))) (tube half (r / 4)) := by
        intro y hy
        obtain ⟨L, hL⟩ := inv _ (mG y hy)
        have := contDiffAt_map_inverse (𝕜 := ℝ) (n := n) L
        rw [hL] at this
        exact this.comp_contDiffWithinAt y (c1 y hy)
      refine c2.congr fun y hy => ?_
      obtain ⟨L, hL, h1⟩ := dG y hy
      rw [h1.fderivWithin (u₁ y hy), ← hL, ContinuousLinearMap.inverse_equiv]
  refine ⟨G, contDiffOn_infty.mpr sG, mG, HG, G0, fun x hx => ?_, fun hh y hy h0 => ?_, fun y hy => ?_⟩
  · have hxr := tube_mono half (by linarith : r / 8 ≤ r) hx
    have e : H x = x + ψ x := by simp only [ψ]; abel
    have hH : H x ∈ tube half (r / 4) := by
      refine ⟨⟨?_, mem_univ _⟩, mem_ball_zero_iff.mpr ?_⟩
      · cases half
        · exact mem_univ _
        · have h1 := edge x hxr rfl
          have hx0 : 0 ≤ x.1.re := hx.1.1
          change 0 ≤ (H x).1.re
          rw [e, Prod.fst_add, Complex.add_re]
          linarith [(abs_le.mp h1).1]
      · have h1 := lip x hxr 0 (zero_mem_tube half hr)
        rw [ψ0, sub_zero, sub_zero] at h1
        rw [e]
        linarith [norm_add_le x (ψ x), mem_ball_zero_iff.mp hx.2]
    refine ⟨hH, ?_⟩
    have := low _ (mG _ hH) x hxr
    rw [HG _ hH, sub_self, norm_zero, mul_zero] at this
    exact sub_eq_zero.mp (norm_le_zero_iff.mp this)
  · have h1 := edge _ (mG y hy) hh
    have e : G y + ψ (G y) = y := by simp only [ψ, HG y hy]; abel
    have h2 := congrArg (fun z : V => z.1.re) e
    simp only [Prod.fst_add, Complex.add_re, h0] at h2
    have h3 : 0 ≤ (G y).1.re := by have := (mG y hy).1.1; subst hh; exact this
    linarith [(abs_le.mp h1).1]
  · obtain ⟨L, hL, h1⟩ := dG y hy
    exact ⟨L, hL, h1.fderivWithin (u₁ y hy)⟩


/-- The first component `P` of an inverse `G` of the tube map `H` on `tube half r₁` satisfies the hypotheses of `cut_identification`. -/
theorem chart_of_inverse {half : Bool} {r₀ r₁ r₂ : ℝ} (hr₁ : 0 < r₁) {H G : V → V} (dH : fderivWithin ℝ H (tube half r₀) 0 = ContinuousLinearMap.id ℝ V)
    (nH : half = true → ∀ y ∈ tube half r₀, y.1.re = 0 → ∃ c : ℝ, fderivWithin ℝ H (tube half r₀) y (1, 0) = c • ((1, 0) : V))
    (sG : ContDiffOn ℝ ∞ G (tube half r₁)) (mG : MapsTo G (tube half r₁) (tube half r₀)) (HG : ∀ y ∈ tube half r₁, H (G y) = y) (G0 : G 0 = 0)
    (GH : ∀ x ∈ tube half r₂, H x ∈ tube half r₁ ∧ G (H x) = x) (eG : half = true → ∀ y ∈ tube half r₁, y.1.re = 0 → (G y).1.re = 0)
    (dG : ∀ y ∈ tube half r₁, ∃ L : V ≃L[ℝ] V, (L : V →L[ℝ] V) = fderivWithin ℝ H (tube half r₀) (G y) ∧ fderivWithin ℝ G (tube half r₁) y = (L.symm : V →L[ℝ] V)) :
    ContDiffOn ℝ ∞ (fun y => (G y).1) (tube half r₁) ∧ (G 0).1 = 0 ∧ fderivWithin ℝ (fun y => (G y).1) (tube half r₁) 0 = ContinuousLinearMap.fst ℝ ℂ ℝ ∧
      (half = true → ∀ y ∈ tube half r₁, y.1.re = 0 → (G y).1.re = 0) ∧
      (half = true → ∀ y ∈ tube half r₁, y.1.re = 0 → (fderivWithin ℝ (fun y => (G y).1) (tube half r₁) y (1, 0)).im = 0) ∧
      (∀ x ∈ tube half r₂, H x ∈ tube half r₁ ∧ (G (H x)).1 = x.1) ∧ ∀ y ∈ tube half r₁, ∃ t : ℝ, ((G y).1, t) ∈ tube half r₀ ∧ H ((G y).1, t) = y := by
  have u₁ := tube_unique half r₁
  have dP (y) (hy : y ∈ tube half r₁) : fderivWithin ℝ (fun y => (G y).1) (tube half r₁) y =
      (ContinuousLinearMap.fst ℝ ℂ ℝ).comp (fderivWithin ℝ G (tube half r₁) y) :=
    ((ContinuousLinearMap.fst ℝ ℂ ℝ).hasFDerivAt.comp_hasFDerivWithinAt y ((sG.differentiableOn (by simp)) y hy).hasFDerivWithinAt).fderivWithin (u₁ y hy)
  refine ⟨contDiff_fst.comp_contDiffOn sG, by simp only [G0, Prod.fst_zero], ?_, eG, fun hh y hy h0 => ?_,
    fun x hx => ⟨(GH x hx).1, by simp only [(GH x hx).2]⟩, fun y hy => ⟨(G y).2, mG hy, HG y hy⟩⟩
  · have z := zero_mem_tube half hr₁
    obtain ⟨L, hL, h1⟩ := dG 0 z
    rw [dP 0 z, h1]
    rw [G0, dH] at hL
    refine ContinuousLinearMap.ext fun v => ?_
    have : L v = v := by
      have := congrArg (fun T : V →L[ℝ] V => T v) hL
      exact this
    have : L.symm v = v := by rw [ContinuousLinearEquiv.symm_apply_eq]; exact this.symm
    change (L.symm v).1 = v.1
    rw [this]
  · obtain ⟨L, hL, h1⟩ := dG y hy
    obtain ⟨c, hc⟩ := nH hh _ (mG hy) (eG hh y hy h0)
    have e1 : L ((1, 0) : V) = c • ((1, 0) : V) := by rw [← hc, ← hL]; rfl
    have e2 : c • L.symm ((1, 0) : V) = ((1, 0) : V) := by rw [← map_smul, ← e1, ContinuousLinearEquiv.symm_apply_apply]
    rw [dP y hy, h1]
    change (L.symm ((1, 0) : V)).1.im = 0
    have e3 := congrArg (fun z : V => z.1.im) e2
    simp only [Prod.smul_fst, Complex.smul_im, smul_eq_mul, Complex.one_im] at e3
    rcases mul_eq_zero.mp e3 with h | h
    · rw [h, zero_smul] at e2
      have := congrArg (fun z : V => z.1.re) e2
      simp at this
    · exact h


end Steklov.Realization.Analytic.Collar
