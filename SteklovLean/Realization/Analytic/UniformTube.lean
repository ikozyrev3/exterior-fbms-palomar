module

public import SteklovLean.Realization.Analytic.HalfTube

@[expose] public section

/-! **prop:operator, the chart maps at the half centres uniformly in the catenoid.** In the doubling the parameter `c` of the critical catenoid depends on `d`. The chart
maps `P` of the cuts and the constants of `cut_identification` are uniform for `(c, θ)` in a compact subset of `(0, 1) × ℝ`: the derivatives of the inverse of the tube map
are bounded by those of the tube map, and the tube map is smooth jointly in the parameters. -/
noncomputable section
open Set Metric Filter Topology
open scoped ContDiff
namespace Steklov.Realization.Analytic.Collar
set_option backward.isDefEq.respectTransparency false

local notation "V" => ℂ × ℝ

/-- Bounds for the derivatives of the inversion of linear maps near the identity. -/
theorem inverse_jets (n : ℕ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ j ≤ n, ∀ T ∈ ball (ContinuousLinearMap.id ℝ V) (3 / 4),
    ContDiffAt ℝ ∞ (ContinuousLinearMap.inverse : (V →L[ℝ] V) → V →L[ℝ] V) T ∧ ‖iteratedFDeriv ℝ j (ContinuousLinearMap.inverse : (V →L[ℝ] V) → V →L[ℝ] V) T‖ ≤ K := by
  haveI : ProperSpace (V →L[ℝ] V) := FiniteDimensional.proper ℝ _
  have inv (T : V →L[ℝ] V) (hT : T ∈ closedBall (ContinuousLinearMap.id ℝ V) (3 / 4)) : ContDiffAt ℝ ∞ (ContinuousLinearMap.inverse : (V →L[ℝ] V) → V →L[ℝ] V) T := by
    let t : V →L[ℝ] V := 1 - T
    have ht : ‖t‖ < 1 := by
      have := mem_closedBall.mp hT
      rw [dist_eq_norm, norm_sub_rev] at this
      exact this.trans_lt (by norm_num)
    have e : ((ContinuousLinearEquiv.unitsEquiv ℝ V (Units.oneSub t ht) : V ≃L[ℝ] V) : V →L[ℝ] V) = T := by
      refine ContinuousLinearMap.ext fun z => ?_
      change (1 - t) z = _
      simp only [t, sub_sub_cancel]
    have h := contDiffAt_map_inverse (𝕜 := ℝ) (n := ∞) (ContinuousLinearEquiv.unitsEquiv ℝ V (Units.oneSub t ht))
    rwa [e] at h
  have (j : ℕ) : ∃ D : ℝ, ∀ T ∈ closedBall (ContinuousLinearMap.id ℝ V) (3 / 4), ‖iteratedFDeriv ℝ j (ContinuousLinearMap.inverse : (V →L[ℝ] V) → V →L[ℝ] V) T‖ ≤ D :=
    (isCompact_closedBall _ _).exists_bound_of_continuousOn fun T hT => ((inv T hT).continuousAt_iteratedFDeriv (by exact_mod_cast le_top)).continuousWithinAt
  choose D hD using this
  refine ⟨∑ j ∈ Finset.range (n + 1), |D j|, Finset.sum_nonneg fun _ _ => abs_nonneg _, fun j hj T hT => ⟨inv T (ball_subset_closedBall hT), ?_⟩⟩
  have := Finset.single_le_sum (f := fun j => |D j|) (fun _ _ => abs_nonneg _) (Finset.mem_range.mpr (by omega : j < n + 1))
  linarith [hD j T (ball_subset_closedBall hT), le_abs_self (D j)]

/-- **Bounds for the derivatives of an inverse.** They depend only on the bounds for the derivatives of `H`. -/
theorem inverse_bound (n : ℕ) {M : ℝ} (hM : 0 ≤ M) : ∃ K : ℝ, 1 ≤ K ∧ ∀ (half : Bool) (r r₀ r₁ : ℝ) (H G : V → V), r ≤ r₀ → r ≤ 1 → ContDiffOn ℝ ∞ H (tube half r₀) →
    (∀ j ≤ n + 1, ∀ x ∈ tube half r₀, ‖iteratedFDerivWithin ℝ j H (tube half r₀) x‖ ≤ M) →
    (∀ x ∈ tube half r, ‖fderivWithin ℝ H (tube half r₀) x - ContinuousLinearMap.id ℝ V‖ ≤ 1 / 2) →
    ContDiffOn ℝ ∞ G (tube half r₁) → MapsTo G (tube half r₁) (tube half r) →
    (∀ y ∈ tube half r₁, ∃ L : V ≃L[ℝ] V, (L : V →L[ℝ] V) = fderivWithin ℝ H (tube half r₀) (G y) ∧ fderivWithin ℝ G (tube half r₁) y = (L.symm : V →L[ℝ] V)) →
    ∀ j ≤ n, ∀ y ∈ tube half r₁, ‖iteratedFDerivWithin ℝ j G (tube half r₁) y‖ ≤ K := by
  induction n with
  | zero =>
    refine ⟨1, le_rfl, fun half r r₀ r₁ H G hr h1 sH bH small sG mG dG j hj y hy => ?_⟩
    obtain rfl : j = 0 := by omega
    rw [norm_iteratedFDerivWithin_zero]
    exact (mem_ball_zero_iff.mp (mG hy).2).le.trans h1
  | succ n ih =>
    obtain ⟨K, hK, main⟩ := ih
    obtain ⟨I, hI, inv⟩ := inverse_jets n
    let K₁ := 1 + (n.factorial : ℝ) * M * K ^ n
    have hK₁ : 1 ≤ K₁ := by have : 0 ≤ (n.factorial : ℝ) * M * K ^ n := by positivity
                            simp only [K₁]; linarith
    refine ⟨K + (n.factorial : ℝ) * I * K₁ ^ n, le_add_of_le_of_nonneg hK (by positivity), ?_⟩
    intro half r r₀ r₁ H G hr h1 sH bH small sG mG dG j hj y hy
    have low := main half r r₀ r₁ H G hr h1 sH (fun j hj => bH j (by omega)) small sG mG dG
    have p0 : 0 ≤ (n.factorial : ℝ) * I * K₁ ^ n := by positivity
    rcases Nat.lt_or_ge n j with h | h
    swap
    · exact (low j h y hy).trans (by linarith)
    obtain rfl : j = n + 1 := by omega
    have u₀ := tube_unique half r₀
    have u₁ := tube_unique half r₁
    have mG' : MapsTo G (tube half r₁) (tube half r₀) := fun y hy => tube_mono half hr (mG hy)
    have s1 : ContDiffOn ℝ ∞ (fderivWithin ℝ H (tube half r₀)) (tube half r₀) := sH.fderivWithin u₀ (by simp)
    have s2 : ContDiffOn ℝ ∞ (fun y => fderivWithin ℝ H (tube half r₀) (G y)) (tube half r₁) := s1.comp sG mG'
    have m2 : MapsTo (fun y => fderivWithin ℝ H (tube half r₀) (G y)) (tube half r₁) (ball (ContinuousLinearMap.id ℝ V) (3 / 4)) := fun y hy => by
      rw [mem_ball, dist_eq_norm]; exact (small _ (mG hy)).trans_lt (by norm_num)
    have b2 (i : ℕ) (hi : i ≤ n) : ‖iteratedFDerivWithin ℝ i (fun y => fderivWithin ℝ H (tube half r₀) (G y)) (tube half r₁) y‖ ≤ (n.factorial : ℝ) * M * K ^ n := by
      have h := norm_iteratedFDerivWithin_comp_le (n := i) (N := ∞) s1 sG (by exact_mod_cast le_top) u₀ u₁ mG' hy (C := M) (D := K)
        (fun a ha => by rw [norm_iteratedFDerivWithin_fderivWithin u₀ (mG' hy)]; exact bH (a + 1) (by omega) _ (mG' hy))
        (fun a h1 ha => (low a (ha.trans hi) y hy).trans (le_self_pow₀ hK (by omega)))
      refine h.trans ?_
      have f : (i.factorial : ℝ) ≤ n.factorial := by exact_mod_cast Nat.factorial_le hi
      exact mul_le_mul (mul_le_mul_of_nonneg_right f hM) (pow_le_pow_right₀ hK hi) (by positivity) (by positivity)
    have e : EqOn (fderivWithin ℝ G (tube half r₁)) ((ContinuousLinearMap.inverse : (V →L[ℝ] V) → V →L[ℝ] V) ∘ fun y => fderivWithin ℝ H (tube half r₀) (G y)) (tube half r₁) := by
      intro y hy
      obtain ⟨L, hL, h⟩ := dG y hy
      rw [h, Function.comp_apply, ← hL, ContinuousLinearMap.inverse_equiv]
    rw [← norm_iteratedFDerivWithin_fderivWithin u₁ hy, iteratedFDerivWithin_congr e hy]
    have h := norm_iteratedFDerivWithin_comp_le (n := n) (N := ∞) (g := (ContinuousLinearMap.inverse : (V →L[ℝ] V) → V →L[ℝ] V))
      (fun T hT => ((inv 0 (Nat.zero_le _) T hT).1).contDiffWithinAt) s2 (by exact_mod_cast le_top) isOpen_ball.uniqueDiffOn u₁ m2 hy (C := I) (D := K₁)
      (fun a ha => by rw [iteratedFDerivWithin_of_isOpen a isOpen_ball (m2 hy)]; exact (inv a ha _ (m2 hy)).2)
      (fun a h1 ha => (b2 a ha).trans ((by simp only [K₁]; linarith : (n.factorial : ℝ) * M * K ^ n ≤ K₁).trans (le_self_pow₀ hK₁ (by omega))))
    exact h.trans (by linarith)

/-- The slices of a jointly smooth map are bounded with all derivatives, uniformly for the parameter in a compact set, on one ball. -/
theorem uniform_slices {Q E : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [NormedAddCommGroup E] [NormedSpace ℝ E] {F : Q × V → E} {O : Set (Q × V)} (oO : IsOpen O)
    (sF : ContDiffOn ℝ ∞ F O) {K : Set Q} (hK : IsCompact K) (KO : ∀ q ∈ K, (q, (0 : V)) ∈ O) :
    ∃ r : ℝ, 0 < r ∧ (∀ q ∈ K, ∀ y ∈ ball (0 : V) r, (q, y) ∈ O) ∧
      ∀ n : ℕ, ∃ M : ℝ, 0 ≤ M ∧ ∀ j ≤ n, ∀ q ∈ K, ∀ y ∈ ball (0 : V) r, ContDiffAt ℝ ∞ (fun y => F (q, y)) y ∧ ‖iteratedFDeriv ℝ j (fun y => F (q, y)) y‖ ≤ M := by
  obtain ⟨A, B, oA, oB, KA, zB, AB⟩ := generalized_tube_lemma hK (isCompact_singleton (x := (0 : V))) oO (by
    rintro ⟨q, y⟩ ⟨hq, hy⟩
    obtain rfl : y = 0 := hy
    exact KO q hq)
  obtain ⟨r, hr, hB⟩ := Metric.isOpen_iff.mp oB 0 (zB rfl)
  have sub (q) (hq : q ∈ K) (y : V) (hy : y ∈ ball (0 : V) r) : (q, y) ∈ O := AB ⟨KA hq, hB hy⟩
  refine ⟨r / 2, half_pos hr, fun q hq y hy => sub q hq y (ball_subset_ball (by linarith) hy), fun n => ?_⟩
  have hc : IsCompact (K ×ˢ closedBall (0 : V) (r / 2)) := hK.prod (isCompact_closedBall _ _)
  have hcO : K ×ˢ closedBall (0 : V) (r / 2) ⊆ O := fun z hz => sub z.1 hz.1 z.2 (closedBall_subset_ball (by linarith) hz.2)
  have (j : ℕ) : ∃ D : ℝ, ∀ z ∈ K ×ˢ closedBall (0 : V) (r / 2), ‖iteratedFDeriv ℝ j F z‖ ≤ D :=
    hc.exists_bound_of_continuousOn fun z hz => ((sF.contDiffAt (oO.mem_nhds (hcO hz))).continuousAt_iteratedFDeriv (by exact_mod_cast le_top)).continuousWithinAt
  choose D hD using this
  refine ⟨∑ j ∈ Finset.range (n + 1), |D j|, Finset.sum_nonneg fun _ _ => abs_nonneg _, fun j hj q hq y hy => ?_⟩
  have z : (q, y) ∈ K ×ˢ closedBall (0 : V) (r / 2) := ⟨hq, ball_subset_closedBall hy⟩
  have cF := sF.contDiffAt (oO.mem_nhds (hcO z))
  refine ⟨ContDiffAt.comp y (g := F) (f := fun y => (q, y)) cF (contDiffAt_const.prodMk contDiffAt_id), ?_⟩
  -- the slice is a translation followed by the inclusion of the second factor
  let F' : Q × V → E := fun z => F ((q, 0) + z)
  let ι : V →L[ℝ] Q × V := ContinuousLinearMap.inr ℝ Q V
  have hι : ‖ι‖ ≤ 1 := ContinuousLinearMap.norm_inr_le_one ℝ Q V
  let O' : Set (Q × V) := (fun z => (q, 0) + z) ⁻¹' O
  have oO' : IsOpen O' := oO.preimage (continuous_const.add continuous_id)
  have sF' : ContDiffOn ℝ ∞ F' O' := sF.comp (contDiff_const.add contDiff_id).contDiffOn fun z hz => hz
  have e0 (y : V) : (q, (0 : V)) + ι y = (q, y) := by simp [ι]
  have yO : ι y ∈ O' := by change (q, 0) + ι y ∈ O; rw [e0]; exact hcO z
  have oι : IsOpen (ι ⁻¹' O') := oO'.preimage ι.continuous
  have h1 := ι.iteratedFDerivWithin_comp_right (f := F') (s := O') sF' oO'.uniqueDiffOn oι.uniqueDiffOn (x := y) yO (i := j) (by exact_mod_cast le_top)
  rw [iteratedFDerivWithin_of_isOpen j oι yO, iteratedFDerivWithin_of_isOpen j oO' yO] at h1
  have e1 : F' ∘ ι = fun y => F (q, y) := by funext y; simp only [Function.comp_apply, F', e0]
  have e2 : iteratedFDeriv ℝ j F' (ι y) = iteratedFDeriv ℝ j F (q, y) := by
    have h := iteratedFDeriv_comp_add_left (𝕜 := ℝ) (f := F) j (q, (0 : V)) (ι y)
    rw [e0] at h; exact h
  rw [e1, e2] at h1
  rw [h1]
  have h2 := ContinuousMultilinearMap.norm_compContinuousLinearMap_le (iteratedFDeriv ℝ j F (q, y)) fun _ : Fin j => ι
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h2
  have h3 := Finset.single_le_sum (f := fun j => |D j|) (fun _ _ => abs_nonneg _) (Finset.mem_range.mpr (by omega : j < n + 1))
  calc _ ≤ _ := h2
    _ ≤ ‖iteratedFDeriv ℝ j F (q, y)‖ * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg _) hι) (norm_nonneg _)
    _ ≤ _ := by rw [mul_one]; linarith [hD j _ z, le_abs_self (D j)]

/-- A map close to the identity does not shrink by more than a factor two. -/
theorem tube_lower {half : Bool} {r r₀ : ℝ} (hr : 0 < r) (hrr : r ≤ r₀) {H : V → V} (sH : ContDiffOn ℝ ∞ H (tube half r₀)) (H0 : H 0 = 0)
    (small : ∀ x ∈ tube half r, ‖fderivWithin ℝ H (tube half r₀) x - ContinuousLinearMap.id ℝ V‖ ≤ 1 / 2) {x : V} (hx : x ∈ tube half r) : ‖x‖ ≤ 2 * ‖H x‖ := by
  have h := (tube_convex half r).norm_image_sub_le_of_norm_hasFDerivWithin_le (𝕜 := ℝ) (f := fun x => H x - x)
    (f' := fun x => fderivWithin ℝ H (tube half r₀) x - ContinuousLinearMap.id ℝ V)
    (fun z hz => (((sH.differentiableOn (by simp)) z (tube_mono half hrr hz)).hasFDerivWithinAt.mono (tube_mono half hrr)).sub (hasFDerivWithinAt_id z _)) small
    (zero_mem_tube half hr) hx
  simp only [H0, sub_zero] at h
  have := norm_sub_le (H x) (H x - x)
  rw [sub_sub_cancel] at this
  linarith

/-- **Uniform chart maps.** A family of tube maps, bounded with all derivatives uniformly on one half ball, has chart maps on one half ball that satisfy the hypotheses of
`cut_identification` and are bounded with all derivatives uniformly. The point `y` lies on the fibre over `P y`, at a distance `s` with `‖(P y, s)‖ ≤ 2 ‖y‖`. -/
theorem uniform_chart {Q : Type} {half : Bool} {T : Q → V → V} {K : Set Q} {r₀ : ℝ} (hr₀ : 0 < r₀)
    (facts : ∀ p ∈ K, ContDiffOn ℝ ∞ (T p) (tube half r₀) ∧ T p 0 = 0 ∧ fderivWithin ℝ (T p) (tube half r₀) 0 = ContinuousLinearMap.id ℝ V ∧
      (half = true → ∀ y ∈ tube half r₀, y.1.re = 0 → (T p y).1.re = 0) ∧
      (half = true → ∀ y ∈ tube half r₀, y.1.re = 0 → ∃ k : ℝ, fderivWithin ℝ (T p) (tube half r₀) y (1, 0) = k • ((1, 0) : V)))
    (within : ∀ n : ℕ, ∃ M : ℝ, 0 ≤ M ∧ ∀ p ∈ K, ∀ j ≤ n, ∀ y ∈ tube half r₀, ‖iteratedFDerivWithin ℝ j (T p) (tube half r₀) y‖ ≤ M) :
    ∃ (r₁ r₂ : ℝ) (P : Q → V → ℂ), 0 < r₁ ∧ 0 < r₂ ∧ (∀ p ∈ K, ContDiffOn ℝ ∞ (P p) (tube half r₁) ∧ P p 0 = 0 ∧
        fderivWithin ℝ (P p) (tube half r₁) 0 = ContinuousLinearMap.fst ℝ ℂ ℝ ∧ (half = true → ∀ y ∈ tube half r₁, y.1.re = 0 → (P p y).re = 0) ∧
        (half = true → ∀ y ∈ tube half r₁, y.1.re = 0 → (fderivWithin ℝ (P p) (tube half r₁) y (1, 0)).im = 0) ∧
        (∀ x ∈ tube half r₂, T p x ∈ tube half r₁ ∧ P p (T p x) = x.1) ∧ ∀ y ∈ tube half r₁, ∃ s : ℝ, ‖(P p y, s)‖ ≤ 2 * ‖y‖ ∧ T p (P p y, s) = y) ∧
      ∀ n : ℕ, ∃ M : ℝ, 0 ≤ M ∧ ∀ p ∈ K, ∀ j ≤ n, ∀ y ∈ tube half r₁, ‖iteratedFDerivWithin ℝ j (P p) (tube half r₁) y‖ ≤ M := by
  -- one radius on which the tube maps are close to the identity
  obtain ⟨M₂, hM₂, b₂⟩ := within 2
  let r := min (min r₀ 1) (1 / (2 * (M₂ + 1)))
  have hr : 0 < r := by positivity
  have rr : r ≤ r₀ := (min_le_left _ _).trans (min_le_left _ _)
  have r1 : r ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  have u₀ := tube_unique half r₀
  have small (p) (hp : p ∈ K) : ∀ x ∈ tube half r, ‖fderivWithin ℝ (T p) (tube half r₀) x - ContinuousLinearMap.id ℝ V‖ ≤ 1 / 2 := by
    intro x hx
    obtain ⟨f1, -, f3, -, -⟩ := facts p hp
    have hd : DifferentiableOn ℝ (fderivWithin ℝ (T p) (tube half r₀)) (tube half r₀) := (f1.fderivWithin u₀ (m := 1) (by simp)).differentiableOn (by simp)
    have h := (tube_convex half r₀).norm_image_sub_le_of_norm_fderivWithin_le hd (C := M₂) (fun y hy => by
      have h := b₂ p hp 2 le_rfl y hy
      rw [← norm_iteratedFDerivWithin_fderivWithin u₀ hy, norm_iteratedFDerivWithin_one _ (u₀ y hy)] at h
      exact h) (zero_mem_tube half hr₀) (tube_mono half rr hx)
    rw [f3, sub_zero] at h
    have nx := (mem_ball_zero_iff.mp hx.2).le.trans (min_le_right _ _)
    calc _ ≤ _ := h
      _ ≤ M₂ * (1 / (2 * (M₂ + 1))) := mul_le_mul_of_nonneg_left nx hM₂
      _ ≤ 1 / 2 := by rw [mul_one_div, div_le_iff₀ (by positivity)]; linarith
  have inv (p : Q) : ∃ G : V → V, p ∈ K → ContDiffOn ℝ ∞ G (tube half (r / 4)) ∧ MapsTo G (tube half (r / 4)) (tube half r) ∧ (∀ y ∈ tube half (r / 4), T p (G y) = y) ∧
      G 0 = 0 ∧ (∀ x ∈ tube half (r / 8), T p x ∈ tube half (r / 4) ∧ G (T p x) = x) ∧
      (half = true → ∀ y ∈ tube half (r / 4), y.1.re = 0 → (G y).1.re = 0) ∧
      ∀ y ∈ tube half (r / 4), ∃ L : V ≃L[ℝ] V, (L : V →L[ℝ] V) = fderivWithin ℝ (T p) (tube half r₀) (G y) ∧
        fderivWithin ℝ G (tube half (r / 4)) y = (L.symm : V →L[ℝ] V) := by
    by_cases hp : p ∈ K
    · obtain ⟨f1, f2, f3, f4, f5⟩ := facts p hp
      obtain ⟨G, hG⟩ := half_inverse_of_small hr rr f1 f2 (small p hp) f4
      exact ⟨G, fun _ => hG⟩
    · exact ⟨id, fun h => absurd h hp⟩
  choose G hG using inv
  refine ⟨r / 4, r / 8, fun p y => (G p y).1, by positivity, by positivity, fun p hp => ?_, fun n => ?_⟩
  · obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := hG p hp
    obtain ⟨f1, f2, f3, -, f5⟩ := facts p hp
    obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := chart_of_inverse (by positivity : 0 < r / 4) f3 f5 g1 (fun y hy => tube_mono half rr (g2 hy)) g3 g4 g5 g6 g7
    exact ⟨a1, a2, a3, a4, a5, a6, fun y hy => ⟨(G p y).2, by
      have h := tube_lower hr rr f1 f2 (small p hp) (g2 hy)
      rwa [g3 y hy] at h, g3 y hy⟩⟩
  · obtain ⟨M, hM, bM⟩ := within (n + 1)
    obtain ⟨B, hB, main⟩ := inverse_bound n hM
    refine ⟨B, by linarith, fun p hp j hj y hy => ?_⟩
    obtain ⟨g1, g2, -, -, -, -, g7⟩ := hG p hp
    have h := main half r r₀ (r / 4) _ (G p) rr r1 (facts p hp).1 (bM p hp) (small p hp) g1 g2 g7 j hj y hy
    have u₁ := tube_unique half (r / 4)
    have e := (ContinuousLinearMap.fst ℝ ℂ ℝ).iteratedFDerivWithin_comp_left (g1.contDiffWithinAt hy) u₁ hy (i := j) (by exact_mod_cast le_top)
    change ‖iteratedFDerivWithin ℝ j ((ContinuousLinearMap.fst ℝ ℂ ℝ) ∘ G p) (tube half (r / 4)) y‖ ≤ B
    rw [e]
    refine (ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _).trans ?_
    have := mul_le_mul_of_nonneg_right (ContinuousLinearMap.norm_fst_le ℝ ℂ ℝ) (norm_nonneg (iteratedFDerivWithin ℝ j (G p) (tube half (r / 4)) y))
    linarith

/-- **The chart maps at the half centres, uniformly.** For `(c, θ)` in a compact subset of `(0, 1) × ℝ` the normal projections in the marked conformal coordinates are
defined on one half ball, satisfy the hypotheses of `cut_identification`, and are bounded with all derivatives by constants independent of `(c, θ)`. -/
theorem half_chart_map_uniform {K : Set (ℝ × ℝ)} (hK : IsCompact K) (hK1 : ∀ p ∈ K, 0 < p.1 ∧ p.1 < 1) :
    ∃ (r₁ r₂ : ℝ) (P : ℝ × ℝ → V → ℂ), 0 < r₁ ∧ 0 < r₂ ∧ (∀ p ∈ K, ContDiffOn ℝ ∞ (P p) (tube true r₁) ∧ P p 0 = 0 ∧
        fderivWithin ℝ (P p) (tube true r₁) 0 = ContinuousLinearMap.fst ℝ ℂ ℝ ∧ (∀ y ∈ tube true r₁, y.1.re = 0 → (P p y).re = 0) ∧
        (∀ y ∈ tube true r₁, y.1.re = 0 → (fderivWithin ℝ (P p) (tube true r₁) y (1, 0)).im = 0) ∧
        (∀ x ∈ tube true r₂, halfTube p.1 p.2 x ∈ tube true r₁ ∧ P p (halfTube p.1 p.2 x) = x.1) ∧ ∀ y ∈ tube true r₁, ∃ s : ℝ, ‖(P p y, s)‖ ≤ 2 * ‖y‖ ∧ halfTube p.1 p.2 (P p y, s) = y) ∧
      ∀ n : ℕ, ∃ M : ℝ, 0 ≤ M ∧ ∀ p ∈ K, ∀ j ≤ n, ∀ y ∈ tube true r₁, ‖iteratedFDerivWithin ℝ j (P p) (tube true r₁) y‖ ≤ M := by
  obtain ⟨η, U, β, O, hη, oU, sβ, β0, flow, oO, cO, sO, gO⟩ := half_tube_joint
  obtain ⟨r₀, hr₀, mO, bd⟩ := uniform_slices oO sO hK fun p hp => cO p.1 p.2 (hK1 p hp).1 (hK1 p hp).2
  have facts (p) (hp : p ∈ K) := half_tube_on (hK1 p hp).1 (hK1 p hp).2 p.2 hη oU sβ β0 flow hr₀ fun y hy => gO _ (mO p hp y hy)
  have within (n : ℕ) : ∃ M : ℝ, 0 ≤ M ∧ ∀ p ∈ K, ∀ j ≤ n, ∀ y ∈ tube true r₀, ‖iteratedFDerivWithin ℝ j (halfTube p.1 p.2) (tube true r₀) y‖ ≤ M := by
    obtain ⟨M, hM, h⟩ := bd n
    refine ⟨M, hM, fun p hp j hj y hy => ?_⟩
    obtain ⟨h1, h2⟩ := h j hj p hp y hy.2
    rw [iteratedFDerivWithin_eq_iteratedFDeriv (tube_unique true r₀) (h1.of_le (by exact_mod_cast le_top)) hy]
    exact h2
  obtain ⟨r₁, r₂, P, h1, h2, h3, h4⟩ := uniform_chart (half := true) (T := fun p : ℝ × ℝ => halfTube p.1 p.2) (K := K) hr₀
    (fun p hp => by obtain ⟨f1, f2, f3, f4, f5⟩ := facts p hp; exact ⟨f1, f2, f3, fun _ => f4, fun _ => f5⟩) within
  refine ⟨r₁, r₂, P, h1, h2, fun p hp => ?_, h4⟩
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := h3 p hp
  exact ⟨a1, a2, a3, a4 rfl, a5 rfl, a6, a7⟩

/-- **The identification at the cuts of the half centres, uniformly in the catenoid.** The constants do not depend on `(c, θ)` in a compact subset of `(0, 1) × ℝ`; in the
doubling `c = √((1 - d)/2)` lies in `[1/2, 3/4]`. -/
theorem half_cut_uniform {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (hs : ∀ r, χ r ≠ 0 → 2 / 3 ≤ r ∧ r ≤ 3 / 2) (h1 : χ 1 = 1) {n : ℕ} (hn : 1 ≤ n)
    {K : Set (ℝ × ℝ)} (hK : IsCompact K) (hK1 : ∀ p ∈ K, 0 < p.1 ∧ p.1 < 1) :
    ∃ (r₂ ρ₀ C : ℝ) (P : ℝ × ℝ → V → ℂ), 0 < r₂ ∧ 0 < ρ₀ ∧ 0 ≤ C ∧ (∀ p ∈ K, (∀ x ∈ tube true r₂, P p (halfTube p.1 p.2 x) = x.1) ∧
        ∀ y ∈ tube true r₂, ∃ s : ℝ, ‖(P p y, s)‖ ≤ 2 * ‖y‖ ∧ halfTube p.1 p.2 (P p y, s) = y) ∧
      ∀ p ∈ K, ∀ (R μ : ℝ) (h : ℂ → ℝ), 0 < R → R ≤ ρ₀ → 0 ≤ μ → μ ≤ ρ₀ → μ ^ 2 ≤ ρ₀ * R →
      ContDiffOn ℝ n h (unitRing true) → (∀ j ≤ n, ∀ e ∈ unitRing true, ‖iteratedFDerivWithin ℝ j h (unitRing true) e‖ ≤ μ) →
      (∀ e : ℂ, ‖e‖ = 1 → e.re = 0 → fderivWithin ℝ h (unitRing true) e 1 = 0) →
      let Φ := collarMap χ R (cutShift (P p) R h)
      BijOn Φ (side true) (side true) ∧ (∀ e ∈ side true, ‖e‖ = 1 → Φ (R • e) = P p (R • e, h e)) ∧
      (∀ z, ¬ (2 / 3 * R ≤ ‖z‖ ∧ ‖z‖ ≤ 3 / 2 * R) → Φ z = z) ∧
      (∀ z ∈ side true, ∀ w ∈ side true, 1 / 2 * ‖z - w‖ ≤ ‖Φ z - Φ w‖ ∧ ‖Φ z - Φ w‖ ≤ 3 / 2 * ‖z - w‖) ∧
      ContDiffOn ℝ n (fun w => R⁻¹ • Φ (R • w) - w) (side true) ∧
      (∀ j ≤ n, ∀ w ∈ side true, ‖iteratedFDerivWithin ℝ j (fun w => R⁻¹ • Φ (R • w) - w) (side true) w‖ ≤ C * (R + μ ^ 2 / R)) ∧
      BijOn Φ {z | z.re = 0} {z | z.re = 0} ∧ ∀ z : ℂ, z.re = 0 → (fderivWithin ℝ Φ (side true) z 1).im = 0 := by
  obtain ⟨r₁, r₂, P, hr₁, hr₂, facts, bd⟩ := half_chart_map_uniform hK hK1
  obtain ⟨M, hM, bM⟩ := bd (n + 2)
  obtain ⟨ρ₀, C, hρ₀, hC, main⟩ := cut_identification hχ hs h1 true hn hr₁ hM
  refine ⟨min r₁ r₂, ρ₀, C, P, lt_min hr₁ hr₂, hρ₀, hC, fun p hp => ⟨fun x hx => ((facts p hp).2.2.2.2.2.1 x (tube_mono true (min_le_right _ _) hx)).2,
    fun y hy => (facts p hp).2.2.2.2.2.2 y (tube_mono true (min_le_left _ _) hy)⟩, fun p hp R μ h hR hRρ hμ hμρ hμR hh bh nh => ?_⟩
  obtain ⟨f1, f2, f3, f4, f5, -, -⟩ := facts p hp
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := main (P p) R μ h (contDiffOn_infty.mp f1 (n + 2)) (bM p hp) f2 f3 (fun _ => f4) hR hRρ hμ hμρ hμR hh bh
  exact ⟨a1, a2, a3, a4, a5, a6, (a7 rfl).1, (a7 rfl).2 f5 nh⟩


end Steklov.Realization.Analytic.Collar
