module

public import SteklovLean.Realization.Assembly.OneHeight

@[expose] public section

/-! **A sheet height is `C²` up to the edge `t = a`**, at every point outside the closed holes. The height norm controls the second derivatives in the polar coordinates of the annuli and in the coordinates of the rest of the sheet; at the points of the edge where these regions meet the two extensions fit together, because the height is `C²` inside. -/
noncomputable section
open scoped NNReal ContDiff Topology
open Set Filter Metric Function
namespace Steklov.Realization.Nonlinear
open Analytic Holder Neck Interface Jets Analytic.Collar
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.FreeBoundary
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
local instance localInstance_668446d8_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
local notation "Pl" => ℝ × ℝ


/-- A map with invertible derivative has a `C²` local inverse. -/
theorem exists_right_inverse {P : Pl → Pl} {z : Pl} (h : ContDiffAt ℝ 2 P z) (inj : Injective (fderiv ℝ P z)) : ∃ g : Pl → Pl, g (P z) = z ∧ ContDiffAt ℝ 2 g (P z) ∧ ∀ᶠ q in 𝓝 (P z), P (g q) = q := by
  let e : Pl ≃L[ℝ] Pl := (LinearEquiv.ofInjectiveEndo (fderiv ℝ P z).toLinearMap inj).toContinuousLinearEquiv
  have d : HasFDerivAt P (e : Pl →L[ℝ] Pl) z := by
    have : (e : Pl →L[ℝ] Pl) = fderiv ℝ P z := ContinuousLinearMap.ext fun v => rfl
    rw [this]; exact (h.differentiableAt (by norm_num)).hasFDerivAt
  exact ⟨h.localInverse d (by norm_num), h.localInverse_apply_image d (by norm_num), h.to_localInverse d (by norm_num), (h.hasStrictFDerivAt' d (by norm_num)).eventually_right_inverse⟩

theorem centrePolar_injective (a c : ℝ) (z : Pl) : Injective (fderiv ℝ (centrePolar a c) z) := by
  have hx : HasFDerivAt (fun z : Pl => a + Real.exp (-z.1) * Real.cos z.2) (Real.exp (-z.1) • ((-Real.sin z.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) + Real.cos z.2 • (Real.exp (-z.1) • -ContinuousLinearMap.fst ℝ ℝ ℝ)) z :=
    ((hasFDerivAt_fst.neg.exp).mul (hasFDerivAt_snd.cos)).const_add a
  have hy : HasFDerivAt (fun z : Pl => c + Real.exp (-z.1) * Real.sin z.2) (Real.exp (-z.1) • (Real.cos z.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) + Real.sin z.2 • (Real.exp (-z.1) • -ContinuousLinearMap.fst ℝ ℝ ℝ)) z :=
    ((hasFDerivAt_fst.neg.exp).mul (hasFDerivAt_snd.sin)).const_add c
  have d : HasFDerivAt (centrePolar a c) _ z := hx.prodMk hy
  rw [d.fderiv]
  refine (injective_iff_map_eq_zero _).mpr fun v hv => ?_
  have h1 := congrArg Prod.fst hv
  have h2 := congrArg Prod.snd hv
  simp at h1 h2
  have e := Real.exp_pos (-z.1)
  have t := Real.sin_sq_add_cos_sq z.2
  have k1 : Real.sin z.2 * v.2 + Real.cos z.2 * v.1 = 0 := by
    refine (mul_eq_zero.mp (?_ : Real.exp (-z.1) * _ = 0)).resolve_left e.ne'
    linarith
  have k2 : Real.cos z.2 * v.2 - Real.sin z.2 * v.1 = 0 := by
    refine (mul_eq_zero.mp (?_ : Real.exp (-z.1) * _ = 0)).resolve_left e.ne'
    linarith
  apply Prod.ext
  · change v.1 = 0
    linear_combination Real.cos z.2 * k1 - Real.sin z.2 * k2 - v.1 * t
  · change v.2 = 0
    linear_combination Real.sin z.2 * k1 + Real.cos z.2 * k2 - v.2 * t

/-- **From the polar coordinates at a centre on the edge to the half plane.** -/
theorem edge_of_polar {u : Pl → ℝ} {a c : ℝ} {z : Pl} (hz : |z.2| = Real.pi / 2) (h : ContDiffWithinAt ℝ 2 (fun x => u (centrePolar a c x)) {x | |x.2| ≤ Real.pi / 2} z) : ContDiffWithinAt ℝ 2 u {q | a ≤ q.1} (centrePolar a c z) := by
  have hp := Real.pi_pos
  obtain ⟨g, g0, sg, right⟩ := exists_right_inverse ((contDiff_centrePolar a c).contDiffAt.of_le (by norm_cast)) (centrePolar_injective a c z)
  have near : ∀ᶠ x in 𝓝 z, |x.2| < Real.pi := (isOpen_lt (by fun_prop : Continuous fun x : Pl => |x.2|) continuous_const).mem_nhds (by change |z.2| < _; rw [hz]; linarith)
  have cg : Tendsto g (𝓝 (centrePolar a c z)) (𝓝 z) := by have := sg.continuousAt.tendsto; rwa [g0] at this
  have into : ∀ᶠ q in 𝓝[{q | a ≤ q.1}] (centrePolar a c z), |(g q).2| ≤ Real.pi / 2 := by
    filter_upwards [nhdsWithin_le_nhds right, nhdsWithin_le_nhds (cg.eventually near), self_mem_nhdsWithin] with q h1 h2 (h3 : a ≤ q.1)
    rw [← h1] at h3
    have h4 : a ≤ a + Real.exp (-(g q).1) * Real.cos (g q).2 := h3
    by_contra k
    push Not at k
    have : Real.cos (g q).2 < 0 := by
      rw [← Real.cos_abs]
      exact Real.cos_neg_of_pi_div_two_lt_of_lt k (by linarith)
    nlinarith [Real.exp_pos (-(g q).1)]
  have mem : centrePolar a c z ∈ {q : Pl | a ≤ q.1} := by
    change a ≤ a + Real.exp (-z.1) * Real.cos z.2
    rw [← Real.cos_abs, hz, Real.cos_pi_div_two]; linarith
  have into' : g ⁻¹' {x : Pl | |x.2| ≤ Real.pi / 2} ∈ 𝓝[{q | a ≤ q.1}] (centrePolar a c z) := into
  refine (ContDiffWithinAt.comp_of_preimage_mem_nhdsWithin (g := fun x => u (centrePolar a c x)) _ (t := {x | |x.2| ≤ Real.pi / 2}) (by rw [g0]; exact h) sg.contDiffWithinAt into').congr_of_eventuallyEq ?_ ?_
  · filter_upwards [nhdsWithin_le_nhds right] with q hq
    exact (congrArg u hq).symm
  · exact (congrArg u right.self_of_nhds).symm

/-- A point of the edge in the polar coordinates of a centre on the edge. -/
theorem edge_polar_point {a c : ℝ} {q : Pl} (hq : q.1 = a) (h0 : 0 < holeDist a c q) : ∃ (z : Pl) (n : ℤ), |z.2| = Real.pi / 2 ∧ Real.exp (-z.1) = holeDist a c q ∧ centrePolar a (c + n * (2 * Real.pi)) z = q := by
  have hd : holeDist a c q = |wrap (q.2 - c)| := by unfold holeDist; rw [hq, sub_self]; simp [Real.sqrt_sq_eq_abs]
  obtain ⟨n, hn⟩ := wrap_same (q.2 - c)
  have ex : Real.exp (-(-Real.log (holeDist a c q))) = holeDist a c q := by rw [neg_neg, Real.exp_log h0]
  have hp := Real.pi_pos
  rcases le_total 0 (wrap (q.2 - c)) with s | s
  · refine ⟨(-Real.log (holeDist a c q), Real.pi / 2), n, abs_of_pos (by positivity), ex, Prod.ext ?_ ?_⟩
    · change a + _ * Real.cos (Real.pi / 2) = q.1
      rw [Real.cos_pi_div_two, hq]; ring
    · change c + n * (2 * Real.pi) + Real.exp (-(-Real.log (holeDist a c q))) * Real.sin (Real.pi / 2) = q.2
      rw [ex, Real.sin_pi_div_two, hd, abs_of_nonneg s]; linarith
  · refine ⟨(-Real.log (holeDist a c q), -(Real.pi / 2)), n, by rw [abs_neg]; exact abs_of_pos (by positivity), ex, Prod.ext ?_ ?_⟩
    · change a + _ * Real.cos (-(Real.pi / 2)) = q.1
      rw [Real.cos_neg, Real.cos_pi_div_two, hq]; ring
    · change c + n * (2 * Real.pi) + Real.exp (-(-Real.log (holeDist a c q))) * Real.sin (-(Real.pi / 2)) = q.2
      rw [ex, Real.sin_neg, Real.sin_pi_div_two, hd, abs_of_nonpos s]; linarith

/-- **Composition with a smooth map**: the jet of `g` on `E` gives `C²` regularity of `g ∘ P` on every convex set mapped to `E`; `E` need not be convex. -/
theorem contDiffOn_comp_patch {α : ℝ≥0} (hα : 0 < (α : ℝ)) {E D : Set Pl} {g : Pl → ℝ} {M : ℝ} (h : PatchC2Bound α E g M) {P : Pl → Pl} (sP : ContDiff ℝ 2 P) (cD : Convex ℝ D) (ne : (interior D).Nonempty) (maps : MapsTo P D E) : ContDiffOn ℝ 2 (fun z => g (P z)) D := by
  have uq : UniqueDiffOn ℝ D := uniqueDiffOn_convex cD ne
  obtain ⟨G, ⟨g0, g1, g2, g3⟩, -, hol⟩ := h
  have cP : ContinuousOn P D := sP.continuous.continuousOn
  have c (i : Fin 6) (hi : 3 ≤ i.val) : ContinuousOn (fun z => G i (P z)) D := by
    refine ContinuousOn.comp (t := E) (g := G i) (fun z hz => ?_) cP maps
    refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) (g := fun w => M * dist w z ^ (α : ℝ)) ?_ ?_)
    · filter_upwards [self_mem_nhdsWithin] with w hw
      rw [Real.dist_eq]
      exact hol i hi w hw z hz
    · have k : ContinuousAt (fun w : Pl => M * dist w z ^ (α : ℝ)) z := continuousAt_const.mul ((continuousAt_id.dist continuousAt_const).rpow_const (.inr hα.le))
      have t : Tendsto (fun w : Pl => M * dist w z ^ (α : ℝ)) (𝓝 z) (𝓝 0) := by
        have := k.tendsto
        simpa [Real.zero_rpow hα.ne'] using this
      exact t.mono_left nhdsWithin_le_nhds
  have dP (z : Pl) : HasFDerivAt P (fderiv ℝ P z) z := (sP.differentiable (by norm_num) z).hasFDerivAt
  have sP1 : ContDiffOn ℝ 1 (fderiv ℝ P) D := (sP.fderiv_right (m := 1) (by norm_num)).contDiffOn
  have comp {f a b : Pl → ℝ} (d : ∀ z ∈ E, HasFDerivWithinAt f (realCoordinateDifferential (a z) (b z)) E z) (z : Pl) (hz : z ∈ D) : HasFDerivWithinAt (fun z => f (P z)) ((realCoordinateDifferential (a (P z)) (b (P z))).comp (fderiv ℝ P z)) D z :=
    (d (P z) (maps hz)).comp z (dP z).hasFDerivWithinAt maps
  have one {f a b : Pl → ℝ} (ha : ContinuousOn (fun z => a (P z)) D) (hb : ContinuousOn (fun z => b (P z)) D) (d : ∀ z ∈ E, HasFDerivWithinAt f (realCoordinateDifferential (a z) (b z)) E z) : ContDiffOn ℝ 1 (fun z => f (P z)) D := by
    rw [show (1 : WithTop ℕ∞) = 0 + 1 by norm_num, contDiffOn_succ_iff_fderivWithin uq]
    refine ⟨fun z hz => (comp d z hz).differentiableWithinAt, by simp, contDiffOn_zero.mpr ?_⟩
    exact ((((ha.smul continuousOn_const).add (hb.smul continuousOn_const)).clm_comp sP1.continuousOn)).congr fun z hz => (comp d z hz).fderivWithin (uq z hz)
  have G0 : ContDiffOn ℝ 2 (fun z => G 0 (P z)) D := by
    rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num, contDiffOn_succ_iff_fderivWithin uq]
    refine ⟨fun z hz => (comp g1 z hz).differentiableWithinAt, by simp, ?_⟩
    exact ((((one (c 3 le_rfl) (c 4 (by decide)) g2).smul contDiffOn_const).add ((one (c 4 (by decide)) (c 5 (by decide)) g3).smul contDiffOn_const)).clm_comp sP1).congr fun z hz => (comp g1 z hz).fderivWithin (uq z hz)
  exact G0.congr fun z hz => (g0 _ (maps hz)).symm

/-- Convex boxes at an end point of the strip. -/
theorem regular_of_boxes {f : Pl → ℝ} {E : Set Pl} {A : Set ℝ} {z : Pl} (hz : |z.2| = Real.pi / 2) (cA : Convex ℝ A) (nA : ∀ r : ℝ, 0 < r → ∃ t ∈ interior A, |t - z.1| < r) (h : ∀ᶠ x in 𝓝 z, x.1 ∈ A → |x.2| ≤ Real.pi / 2 → x ∈ E)
    (hE : ∀ D ⊆ E, Convex ℝ D → (interior D).Nonempty → ContDiffOn ℝ 2 f D) (hA : z.1 ∈ A) : ContDiffWithinAt ℝ 2 f ({x | x.1 ∈ A} ∩ {x | |x.2| ≤ Real.pi / 2}) z := by
  have hp := Real.pi_pos
  obtain ⟨r, r0, hr⟩ := Metric.eventually_nhds_iff_ball.mp h
  let s := min (r / 2) 1
  have s0 : 0 < s := lt_min (by linarith) one_pos
  have sr : s < r := (min_le_left _ _).trans_lt (by linarith)
  let D : Set Pl := closedBall z s ∩ (A ×ˢ Icc (-(Real.pi / 2)) (Real.pi / 2))
  have cD : Convex ℝ D := (convex_closedBall z s).inter (cA.prod (convex_Icc _ _))
  have sub : D ⊆ E := fun x hx => hr x (closedBall_subset_ball sr hx.1) hx.2.1 (abs_le.mpr hx.2.2)
  have ne : (interior D).Nonempty := by
    obtain ⟨t, t1, t2⟩ := nA s s0
    have q : (0 : ℝ) < s / Real.pi ∧ s / Real.pi < 1 := ⟨by positivity, by rw [div_lt_one hp]; linarith [Real.pi_gt_three, min_le_right (r / 2) 1]⟩
    refine ⟨(t, z.2 * (1 - s / Real.pi)), ?_⟩
    rw [interior_inter, interior_prod_eq, interior_Icc]
    refine ⟨ball_subset_interior_closedBall ?_, t1, ?_⟩
    · rw [mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
      refine ⟨t2, ?_⟩
      change |z.2 * (1 - s / Real.pi) - z.2| < s
      rw [show z.2 * (1 - s / Real.pi) - z.2 = -(z.2 * (s / Real.pi)) by ring, abs_neg, abs_mul, hz, abs_of_pos q.1]
      have : Real.pi / 2 * (s / Real.pi) = s / 2 := by field_simp
      rw [this]; linarith
    · refine abs_lt.mp ?_
      rw [abs_mul, hz, abs_of_pos (by linarith [q.2])]
      nlinarith [q.1]
  have zD : z ∈ D := ⟨mem_closedBall_self s0.le, hA, abs_le.mp hz.le⟩
  refine (hE D sub cD ne z zD).mono_of_mem_nhdsWithin ?_
  filter_upwards [nhdsWithin_le_nhds (closedBall_mem_nhds z s0), self_mem_nhdsWithin] with x h1 h2 using ⟨h1, h2.1, abs_le.mp h2.2⟩

theorem holeDist_polar {a c : ℝ} {x : Pl} (hx : Real.exp (-x.1) < Real.pi) : holeDist a c (centrePolar a c x) = Real.exp (-x.1) := by
  have e := Real.exp_pos (-x.1)
  rw [holeDist_of_abs_lt]
  · change √((a + Real.exp (-x.1) * Real.cos x.2 - a) ^ 2 + (c + Real.exp (-x.1) * Real.sin x.2 - c) ^ 2) = _
    rw [show (a + Real.exp (-x.1) * Real.cos x.2 - a) ^ 2 + (c + Real.exp (-x.1) * Real.sin x.2 - c) ^ 2 = Real.exp (-x.1) ^ 2 by linear_combination Real.exp (-x.1) ^ 2 * Real.sin_sq_add_cos_sq x.2, Real.sqrt_sq e.le]
  · change |c + Real.exp (-x.1) * Real.sin x.2 - c| < _
    rw [add_sub_cancel_left, abs_mul, abs_of_pos e]
    nlinarith [Real.abs_sin_le_one x.2]

/-- **The height near an edge point of an annulus**, in the polar coordinates of the centre `j` of the annulus; `z` is the point. -/
theorem sheet_polar_regular {ι : Type*} {α : ℝ≥0} (hα : 0 < (α : ℝ)) {δ S M a : ℝ} {τ b Sh κ : ι → ℝ} {u : Pl → ℝ} (hb : SheetHeightBound α δ a τ b Sh κ S u M) [Finite ι] (haS : a < S)
    (inside : ∀ q : Pl, a < q.1 → (∀ j, Sh j < holeDist (τ j) (b j) q) → ContDiffAt ℝ 2 u q) (one : ∀ j, κ j ≤ 1) (sep : ∀ i j, i ≠ j → ∀ p, holeDist (τ i) (b i) p ≤ κ i → κ j < holeDist (τ j) (b j) p) (lt : ∀ j, Sh j < κ j)
    {j : ι} (hj : τ j = a) {z : Pl} (hz : |z.2| = Real.pi / 2) (h1 : Sh j < Real.exp (-z.1)) (h2 : Real.exp (-z.1) ≤ κ j) :
    ContDiffWithinAt ℝ 2 (fun x => u (centrePolar a (b j) x)) {x | |x.2| ≤ Real.pi / 2} z := by
  have hp := Real.pi_pos
  have h3 := Real.pi_gt_three
  have e0 (x : Pl) : 0 < Real.exp (-x.1) := Real.exp_pos _
  have c1 : Continuous fun x : Pl => Real.exp (-x.1) := by fun_prop
  have first {x : Pl} (hx : |x.2| ≤ Real.pi / 2) : a ≤ (centrePolar a (b j) x).1 := by
    change a ≤ a + Real.exp (-x.1) * Real.cos x.2
    linarith [mul_nonneg (e0 x).le (Real.cos_nonneg_of_mem_Icc (abs_le.mp hx))]
  have sP : ContDiff ℝ 2 (centrePolar a (b j)) := (contDiff_centrePolar a (b j)).of_le (by norm_cast)
  have cP : Continuous (centrePolar a (b j)) := sP.continuous
  have dis {x : Pl} (hx : Real.exp (-x.1) < Real.pi) : holeDist (τ j) (b j) (centrePolar a (b j) x) = Real.exp (-x.1) := by rw [hj]; exact holeDist_polar hx
  have small : ∀ᶠ x in 𝓝 z, Real.exp (-x.1) < Real.pi := c1.continuousAt.eventually (gt_mem_nhds (by linarith [one j]))
  -- the annulus side
  have ann {A : Set ℝ} (cA : Convex ℝ A) (nA : ∀ r : ℝ, 0 < r → ∃ t ∈ interior A, |t - z.1| < r) (hA : z.1 ∈ A) (le : ∀ᶠ x in 𝓝 z, x.1 ∈ A → Real.exp (-x.1) ≤ κ j) : ContDiffWithinAt ℝ 2 (fun x => u (centrePolar a (b j) x)) ({x | x.1 ∈ A} ∩ {x | |x.2| ≤ Real.pi / 2}) z := by
    refine regular_of_boxes hz cA nA (E := {x | a ≤ (centrePolar (τ j) (b j) x).1 ∧ Sh j ≤ Real.exp (-x.1) ∧ Real.exp (-x.1) ≤ κ j}) ?_ (fun D sub cD ne => ?_) hA
    · filter_upwards [le, c1.continuousAt.eventually (lt_mem_nhds h1)] with x k1 k2 k3 k4
      exact ⟨by rw [hj]; exact first k4, k2.le, k1 k3⟩
    · have := contDiffOn_of_patch hα cD ne ((hb.1 j).restrict sub)
      rwa [hj] at this
  rcases h2.lt_or_eq with h2 | h2
  · have := ann (A := univ) convex_univ (fun r hr => ⟨z.1, by simp, by simpa using hr⟩) trivial ((c1.continuousAt.eventually (gt_mem_nhds h2)).mono fun x hx _ => le_of_lt hx)
    exact this.mono fun x hx => ⟨trivial, hx⟩
  -- the point lies on the boundary of the annulus
  cases nonempty_fintype ι
  have away : ∀ᶠ x in 𝓝 z, ∀ i, i ≠ j → κ i < holeDist (τ i) (b i) (centrePolar a (b j) x) := by
    refine eventually_all.mpr fun i => ?_
    by_cases h : i = j
    · exact Eventually.of_forall fun x k => absurd h k
    · have := sep j i (Ne.symm h) (centrePolar a (b j) z) (by rw [dis (by linarith [one j])]; exact h2.le)
      filter_upwards [((continuous_holeDist _ _).comp cP).continuousAt.eventually (lt_mem_nhds this)] with x hx _ using hx
  have below : (centrePolar a (b j) z).1 < S := by
    change a + Real.exp (-z.1) * Real.cos z.2 < S
    rw [← Real.cos_abs, hz, Real.cos_pi_div_two]; linarith
  have right := ann (A := Ici z.1) (convex_Ici _) (fun r hr => ⟨z.1 + r / 2, by rw [interior_Ici]; exact (by linarith : z.1 < z.1 + r / 2), by rw [add_sub_cancel_left, abs_of_pos (by linarith)]; linarith⟩) (mem_Ici.mpr le_rfl)
    (Eventually.of_forall fun x (hx : z.1 ≤ x.1) => by rw [← h2]; exact Real.exp_le_exp.mpr (by linarith))
  have left : ContDiffWithinAt ℝ 2 (fun x => u (centrePolar a (b j) x)) ({x | x.1 ∈ Iic z.1} ∩ {x | |x.2| ≤ Real.pi / 2}) z := by
    refine regular_of_boxes hz (convex_Iic _) (fun r hr => ⟨z.1 - r / 2, by rw [interior_Iic]; exact (by linarith : z.1 - r / 2 < z.1), by rw [show z.1 - r / 2 - z.1 = -(r / 2) by ring, abs_neg, abs_of_pos (by linarith)]; linarith⟩)
      (E := {x | centrePolar a (b j) x ∈ {p : Pl | a ≤ p.1 ∧ p.1 ≤ S ∧ ∀ j, κ j ≤ holeDist (τ j) (b j) p}}) ?_ (fun D sub cD ne => contDiffOn_comp_patch hα hb.2.1 sP cD ne sub) (mem_Iic.mpr le_rfl)
    filter_upwards [away, small, (continuous_fst.comp cP).continuousAt.eventually (gt_mem_nhds below)] with x k1 k2 k3 (k4 : x.1 ≤ z.1) k5
    refine ⟨first k5, le_of_lt k3, fun i => ?_⟩
    by_cases h : i = j
    · subst h
      rw [dis k2, ← h2]
      exact Real.exp_le_exp.mpr (by linarith)
    · exact (k1 i h).le
  -- translation of the point to the line `0`
  let w : Pl → ℝ := fun x => u (centrePolar a (b j) (x + (z.1, 0)))
  have z0 : ((0, z.2) : Pl) + (z.1, 0) = z := by ext <;> simp
  have tr : ContDiff ℝ 2 fun x : Pl => x + ((z.1, 0) : Pl) := by fun_prop
  have mv {A : Set ℝ} {B : Set Pl} (h : ContDiffWithinAt ℝ 2 (fun x => u (centrePolar a (b j) x)) ({x | x.1 ∈ A} ∩ {x | |x.2| ≤ Real.pi / 2}) z) (hB : ∀ x ∈ B, x.1 + z.1 ∈ A ∧ |x.2| ≤ Real.pi / 2) : ContDiffWithinAt ℝ 2 w B (0, z.2) := by
    refine ContDiffWithinAt.comp (g := fun x => u (centrePolar a (b j) x)) (0, z.2) (t := {x : Pl | x.1 ∈ A} ∩ {x : Pl | |x.2| ≤ Real.pi / 2}) (by rw [z0]; exact h) tr.contDiffAt.contDiffWithinAt fun x hx => ⟨show x.1 + z.1 ∈ A from (hB x hx).1, ?_⟩
    change |x.2 + 0| ≤ _
    rw [add_zero]; exact (hB x hx).2
  obtain ⟨G, sG, eG⟩ := strip_extension hz.le (mv (B := cutStrip) right fun x hx => ⟨by change z.1 ≤ x.1 + z.1; linarith [show (0 : ℝ) ≤ x.1 from hx.1], hx.2⟩)
  have hl := mv (B := {x | x.1 ≤ 0} ∩ {x | |x.2| ≤ Real.pi / 2}) left fun x hx => ⟨by change x.1 + z.1 ≤ z.1; linarith [show x.1 ≤ (0 : ℝ) from hx.1], hx.2⟩
  obtain ⟨F, sF, eF⟩ : ∃ F : Pl → ℝ, ContDiffAt ℝ 2 F (0, z.2) ∧ ∀ x : Pl, |x.2| ≤ Real.pi / 2 → x.1 ≤ 0 → F x = w x := by
    have r : ContDiff ℝ 2 (fun x : Pl => ((-x.1, x.2) : Pl)) := by fun_prop
    have h : ContDiffWithinAt ℝ 2 (fun x : Pl => w (-x.1, x.2)) cutStrip (0, z.2) :=
      ContDiffWithinAt.comp (g := w) (0, z.2) (t := {x | x.1 ≤ 0} ∩ {x | |x.2| ≤ Real.pi / 2}) (by simpa using hl) r.contDiffAt.contDiffWithinAt fun x hx => ⟨by change -x.1 ≤ 0; linarith [show (0 : ℝ) ≤ x.1 from hx.1], hx.2⟩
    obtain ⟨E, cE, eE⟩ := strip_extension hz.le h
    refine ⟨fun x => E (-x.1, x.2), ContDiffAt.comp (g := E) (0, z.2) (by simpa using cE) r.contDiffAt, fun x h1 h2 => ?_⟩
    have := eE (-x.1, x.2) ⟨show (0 : ℝ) ≤ -x.1 by linarith, h1⟩
    simpa using this
  have key : ContDiffWithinAt ℝ 2 w {x | |x.2| ≤ Real.pi / 2} (0, z.2) := by
    refine contDiffWithinAt_cut_end hz.le sF sG (Eventually.of_forall fun x a1 a2 => (eF x a1 a2).symm) (Eventually.of_forall fun x a1 a2 => (eG x ⟨a2, a1⟩).symm) fun ψ hψ => ?_
    have pe : ((0, ψ) : Pl) + (z.1, 0) = (z.1, ψ) := by ext <;> simp
    have ds : holeDist (τ j) (b j) (centrePolar a (b j) (z.1, ψ)) = κ j := by rw [dis (by change Real.exp (-z.1) < _; linarith [one j])]; exact h2
    refine ContDiffAt.comp (g := u) (0, ψ) ?_ (sP.comp tr).contDiffAt
    change ContDiffAt ℝ 2 u (centrePolar a (b j) ((0, ψ) + (z.1, 0)))
    rw [pe]
    refine inside _ ?_ fun i => ?_
    · change a < a + Real.exp (-z.1) * Real.cos ψ
      linarith [mul_pos (e0 z) (Real.cos_pos_of_mem_Ioo (abs_lt.mp hψ))]
    · by_cases h : i = j
      · subst h; rw [ds]; exact lt i
      · exact (lt i).trans (sep j i (Ne.symm h) _ ds.le)
  have back : ContDiff ℝ 2 fun x : Pl => x - ((z.1, 0) : Pl) := by fun_prop
  have zz : z - ((z.1, 0) : Pl) = (0, z.2) := by ext <;> simp
  have fin := ContDiffWithinAt.comp (g := w) (f := fun x : Pl => x - ((z.1, 0) : Pl)) z (s := {x | |x.2| ≤ Real.pi / 2}) (t := {x | |x.2| ≤ Real.pi / 2}) (by rw [zz]; exact key) back.contDiffAt.contDiffWithinAt fun x hx => by
    change |x.2 - 0| ≤ _
    rw [sub_zero]; exact hx
  refine fin.congr (fun x _ => ?_) ?_ <;> simp [w]

/-- **A sheet height is `C²` up to the edge.** `far`: the annuli of the centres which are not on the edge do not reach the edge. -/
theorem sheet_edge_regular (H : SheetHeightData) (hα : 0 < (H.α : ℝ)) (u : H.Space) (haS : H.a < filledDoublingT H.T.d + 12) (one : ∀ j, H.T.κ j ≤ 1) (above : ∀ j, sheetHole H.R H.T.tF j < H.T.κ j)
    (sep : ∀ i j, i ≠ j → ∀ p, holeDist (sheetTau H.T.tF i) (mixAngle H.T.θF H.T.θH i) p ≤ H.T.κ i → H.T.κ j < holeDist (sheetTau H.T.tF j) (mixAngle H.T.θF H.T.θH j) p) (far : ∀ j, H.a + H.T.κ (.inl j) < (H.T.tF j).val)
    {q : Pl} (hq : H.a ≤ q.1) (out : ∀ j, sheetHole H.R H.T.tF j < holeDist (sheetTau H.T.tF j) (mixAngle H.T.θF H.T.θH j) q) : ContDiffWithinAt ℝ 2 (H.toFun u) {p | H.a ≤ p.1} q := by
  have inside (p : Pl) (h1 : H.a < p.1) (h2 : ∀ j, sheetHole H.R H.T.tF j < holeDist (sheetTau H.T.tF j) (mixAngle H.T.θF H.T.θH j) p) : ContDiffAt ℝ 2 (H.toFun u) p := ((H.isHeight u).regular p ⟨h1.le, h2⟩).interior h1
  rcases hq.lt_or_eq with h | h
  · exact (inside q h out).contDiffWithinAt
  have hb := H.bound_of_lt (lt_add_one ‖u‖)
  by_cases mid : ∀ j, H.T.κ j < holeDist (sheetTau H.T.tF j) (mixAngle H.T.θF H.T.θH j) q
  · -- away from the annuli
    have ev : ∀ᶠ p in 𝓝 q, p.1 < filledDoublingT H.T.d + 12 ∧ ∀ j, H.T.κ j < holeDist (sheetTau H.T.tF j) (mixAngle H.T.θF H.T.θH j) p :=
      (continuous_fst.continuousAt.eventually (gt_mem_nhds (by rw [← h]; exact haS))).and (eventually_all.mpr fun j => (continuous_holeDist _ _).continuousAt.eventually (lt_mem_nhds (mid j)))
    obtain ⟨r, r0, hr⟩ := Metric.eventually_nhds_iff_ball.mp ev
    let D : Set Pl := closedBall q (r / 2) ∩ {p | H.a ≤ p.1}
    have cD : Convex ℝ D := (convex_closedBall _ _).inter (convex_halfSpace_ge (LinearMap.isLinear (LinearMap.fst ℝ ℝ ℝ)) _)
    have ne : (interior D).Nonempty := by
      refine ⟨(q.1 + r / 4, q.2), mem_interior.mpr ⟨ball q (r / 2) ∩ {p | H.a < p.1}, fun p hp => ⟨ball_subset_closedBall hp.1, le_of_lt (show H.a < p.1 from hp.2)⟩, isOpen_ball.inter (isOpen_lt continuous_const continuous_fst), ?_, ?_⟩⟩
      · rw [mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
        refine ⟨?_, by simpa using r0⟩
        change |q.1 + r / 4 - q.1| < _
        rw [add_sub_cancel_left, abs_of_pos (by linarith)]; linarith
      · change H.a < q.1 + r / 4
        linarith
    have k := contDiffOn_of_patch hα cD ne (hb.2.1.restrict (D' := D) fun p hp => by
      have := hr p (closedBall_subset_ball (by linarith) hp.1)
      exact ⟨hp.2, this.1.le, fun j => (this.2 j).le⟩)
    refine (k q ⟨mem_closedBall_self (by linarith), hq⟩).mono_of_mem_nhdsWithin ?_
    filter_upwards [nhdsWithin_le_nhds (closedBall_mem_nhds q (show 0 < r / 2 by linarith)), self_mem_nhdsWithin] with p h1 h2 using ⟨h1, h2⟩
  · push Not at mid
    obtain ⟨j, hj⟩ := mid
    have side : sheetTau H.T.tF j = H.a := by
      rcases j with j | j
      · have k1 := abs_height_le_holeDist (sheetTau H.T.tF (.inl j : Fin H.T.γ ⊕ Fin H.T.β)) (mixAngle H.T.θF H.T.θH (.inl j)) q
        have k2 := far j
        have k3 := neg_abs_le (q.1 - sheetTau H.T.tF (.inl j : Fin H.T.γ ⊕ Fin H.T.β))
        change -|q.1 - _| ≤ q.1 - (H.T.tF j).val at k3
        exfalso
        have k4 : |q.1 - (H.T.tF j).val| ≤ _ := k1
        have k5 : -|q.1 - (H.T.tF j).val| ≤ q.1 - (H.T.tF j).val := k3
        linarith
      · rfl
    have h0 : 0 < holeDist (sheetTau H.T.tF j) (mixAngle H.T.θF H.T.θH j) q := (H.hole_pos j).trans (out j)
    rw [side] at h0
    obtain ⟨z, n, hz, ez, pz⟩ := edge_polar_point h.symm h0
    have out' := out j
    rw [side, ← ez] at out'
    rw [side, ← ez] at hj
    have k := sheet_polar_regular hα hb haS inside one sep above side hz out' hj
    have per (x : Pl) : H.toFun u (centrePolar H.a (mixAngle H.T.θF H.T.θH j + n * (2 * Real.pi)) x) = H.toFun u (centrePolar H.a (mixAngle H.T.θF H.T.θH j) x) :=
      toFun_same H u ⟨rfl, n, by change _ + _ + _ = _ + _ + _; ring⟩
    rw [← pz]
    exact edge_of_polar hz (k.congr (fun x _ => per x) (per z))


end Steklov.Realization.Nonlinear
