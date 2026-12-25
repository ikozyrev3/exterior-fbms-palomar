module

public import Mathlib
public import Mathlib.Topology.Order.Filter
public import SteklovLean.Realization.Analytic.CartesianCircleRadialC1Jet
public import SteklovLean.Realization.Analytic.NeckHalfNeumannC1
public import SteklovLean.Realization.Analytic.PatchC2Norm

@[expose] public section

/-! Traces of a `C^{2,α}` function on a strip `l ≤ z₁ ≤ b` in log-polar coordinates. If `g` has a patch bound `M` on the strip, then
`g(b, ·)` is in the value trace space with norm at most `M`, and `∂₁ g(b, ·)` is in the derivative trace space with norm at most `3 M`.
On the full strip `g` is periodic in the angle; on the half strip `|z₂| ≤ π/2` the Neumann condition on the two edges is used. -/
noncomputable section
open scoped NNReal Topology BoundedContinuousFunction
namespace Steklov.Realization.Analytic
open Holder Neck Set Filter
local instance localInstance_afc42c47_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

section interval
variable {a b : ℝ}

theorem interval_compat (hlt : a < b) {F : ℝ → ℝ} {f q : Interval a b →ᵇ ℝ} (hf : ∀ t, f t = F t.val)
    (hd : ∀ t : Interval a b, HasDerivWithinAt F (q t) (Icc a b) t.val) (x y : Interval a b) :
    f y - f x = intervalIntegralCLM hlt.le x y q := by
  change f y - f x = ∫ t in x.val..y.val, intervalExtension hlt.le q t
  rw [hf, hf]
  have hsub : uIcc x.val y.val ⊆ Icc a b := uIcc_subset_Icc x.property y.property
  have hd' (t : ℝ) (ht : t ∈ Icc a b) : HasDerivWithinAt F (intervalExtension hlt.le q t) (Icc a b) t :=
    (hd ⟨t, ht⟩).congr_deriv (intervalExtension_on_interval hlt.le q ⟨t, ht⟩).symm
  refine (intervalIntegral.integral_eq_sub_of_hasDeriv_right (fun t ht => ((hd' t (hsub ht)).continuousWithinAt).mono hsub)
    (fun t ht => ?_) ((continuous_intervalExtension hlt.le q).intervalIntegrable _ _)).symm
  have ht1 : t ∈ Ioo a b := ⟨(le_min x.property.1 y.property.1).trans_lt ht.1, ht.2.trans_le (max_le x.property.2 y.property.2)⟩
  exact ((hd' t (Ioo_subset_Icc_self ht1)).hasDerivAt (Icc_mem_nhds ht1.1 ht1.2)).hasDerivWithinAt

/-- A continuous function on the interval with a bound. -/
theorem exists_interval_function {F : ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M) (hc : ContinuousOn F (Icc a b)) (h : ∀ t ∈ Icc a b, |F t| ≤ M) :
    ∃ f : Interval a b →ᵇ ℝ, (∀ t, f t = F t.val) ∧ ‖f‖ ≤ M :=
  ⟨BoundedContinuousFunction.mkOfCompact ⟨fun t => F t.val, hc.domRestrict⟩, fun _ => rfl,
    (BoundedContinuousFunction.norm_le hM).mpr fun t => h t.val t.property⟩

theorem exists_interval_source {α : ℝ≥0} {F : ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M) (hc : ContinuousOn F (Icc a b)) (h : ∀ t ∈ Icc a b, |F t| ≤ M)
    (hh : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, |F s - F t| ≤ M * |s - t| ^ (α : ℝ)) :
    ∃ f : Source (Interval a b) α, (∀ t, values f t = F t.val) ∧ ‖f‖ ≤ M := by
  obtain ⟨f, hf, hfn⟩ := exists_interval_function hM hc h
  have h' (s t : Interval a b) : |f s - f t| ≤ M * dist s t ^ (α : ℝ) := by
    rw [hf, hf]
    exact hh s.val s.property t.val t.property
  exact ⟨ofBounded f M h', hf, (norm_ofBounded_le f hM h').trans (max_le hfn le_rfl)⟩

theorem continuousOn_of_holder {I : Set ℝ} {α : ℝ≥0} (hα : 0 < (α : ℝ)) {F : ℝ → ℝ} {M : ℝ}
    (hh : ∀ s ∈ I, ∀ t ∈ I, |F s - F t| ≤ M * |s - t| ^ (α : ℝ)) : ContinuousOn F I := by
  intro t ht
  have h1 : Tendsto (fun s : ℝ => M * |s - t| ^ (α : ℝ)) (𝓝[I] t) (𝓝 0) := by
    have h2 : Continuous fun s : ℝ => M * |s - t| ^ (α : ℝ) :=
      continuous_const.mul ((continuous_abs.comp (continuous_id.sub continuous_const)).rpow_const fun _ => Or.inr hα.le)
    have h3 := (h2.tendsto t).mono_left (nhdsWithin_le_nhds (s := I))
    simpa [Real.zero_rpow hα.ne'] using h3
  refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ h1)
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact hh s hs t ht

theorem exists_intervalC1Jet_of_bounds (hlt : a < b) {α : ℝ≥0} {F Q : ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hF : ∀ t ∈ Icc a b, HasDerivWithinAt F (Q t) (Icc a b) t) (hc : ContinuousOn Q (Icc a b))
    (h0 : ∀ t ∈ Icc a b, |F t| ≤ M) (h1 : ∀ t ∈ Icc a b, |Q t| ≤ M)
    (hh : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, |Q s - Q t| ≤ M * |s - t| ^ (α : ℝ)) :
    ∃ J : IntervalC1Jet hlt.le α, (∀ t, J.val.1 t = F t.val) ∧ (∀ t, values J.val.2 t = Q t.val) ∧ ‖J‖ ≤ M := by
  obtain ⟨f, hf, hfn⟩ := exists_interval_function hM (fun t ht => (hF t ht).continuousWithinAt) h0
  obtain ⟨q, hq, hqn⟩ := exists_interval_source hM hc h1 hh
  exact ⟨⟨(f, q), interval_compat hlt hf fun t => (hF t.val t.property).congr_deriv (hq t).symm⟩, hf, hq, max_le hfn hqn⟩

theorem exists_intervalC2Jet_of_bounds (hlt : a < b) {α : ℝ≥0} {F Q P : ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hF : ∀ t ∈ Icc a b, HasDerivWithinAt F (Q t) (Icc a b) t) (hQ : ∀ t ∈ Icc a b, HasDerivWithinAt Q (P t) (Icc a b) t)
    (hc : ContinuousOn P (Icc a b)) (h0 : ∀ t ∈ Icc a b, |F t| ≤ M) (h1 : ∀ t ∈ Icc a b, |Q t| ≤ M) (h2 : ∀ t ∈ Icc a b, |P t| ≤ M)
    (hh : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, |P s - P t| ≤ M * |s - t| ^ (α : ℝ)) :
    ∃ J : IntervalJet hlt.le α, (∀ t, J.val.1 t = F t.val) ∧ (∀ t, J.val.2.1 t = Q t.val) ∧ ‖J‖ ≤ M := by
  obtain ⟨f, hf, hfn⟩ := exists_interval_function hM (fun t ht => (hF t ht).continuousWithinAt) h0
  obtain ⟨q, hq, hqn⟩ := exists_interval_function hM (fun t ht => (hQ t ht).continuousWithinAt) h1
  obtain ⟨p, hp, hpn⟩ := exists_interval_source hM hc h2 hh
  exact ⟨⟨(f, q, p), fun x y => ⟨interval_compat hlt hf (fun t => (hF t.val t.property).congr_deriv (hq t).symm) x y,
    interval_compat hlt hq (fun t => (hQ t.val t.property).congr_deriv (hp t).symm) x y⟩⟩, hf, hq, max_le hfn (max_le hqn hpn)⟩
end interval

section circle

/-- A `C²` jet on the circle from bounds. -/
theorem exists_circleC2Jet_of_bounds {α : ℝ≥0} (hα : 0 < (α : ℝ)) {F Q P : AddCircle (2 * Real.pi) → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hF : ∀ x : ℝ, HasDerivAt (fun y : ℝ => F (y : AddCircle (2 * Real.pi))) (Q (x : AddCircle (2 * Real.pi))) x)
    (hQ : ∀ x : ℝ, HasDerivAt (fun y : ℝ => Q (y : AddCircle (2 * Real.pi))) (P (x : AddCircle (2 * Real.pi))) x)
    (h0 : ∀ θ, |F θ| ≤ M) (h1 : ∀ θ, |Q θ| ≤ M) (h2 : ∀ θ, |P θ| ≤ M) (hh : ∀ θ φ, |P θ - P φ| ≤ M * dist θ φ ^ (α : ℝ)) :
    ∃ J : CircleC2Jet α, (∀ θ, J.val.1 θ = F θ) ∧ ‖J‖ ≤ M := by
  have hcont {f g : AddCircle (2 * Real.pi) → ℝ} (hf : ∀ x : ℝ, HasDerivAt (fun y : ℝ => f (y : AddCircle (2 * Real.pi)))
      (g (x : AddCircle (2 * Real.pi))) x) (hg : ∀ θ, |g θ| ≤ M) : Continuous f :=
    (LipschitzWith.of_dist_le_mul (K := ⟨M, hM⟩) fun θ φ => circle_lipschitz_of_derivative_bound f g hf hg θ φ).continuous
  have hcP : Continuous P := (holderWith_of_real_bound P hh : HolderWith ⟨M, hM⟩ α P).continuous (by exact_mod_cast hα)
  let p : AddCircle (2 * Real.pi) →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup P hcP M h2
  let q : Source (AddCircle (2 * Real.pi)) α := ofBounded p M hh
  have hq : ‖q‖ ≤ M := (norm_ofBounded_le p hM hh).trans (max_le (BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ hM _) le_rfl)
  refine ⟨circleC2JetOfFunctions ⟨F, hcont hF h1⟩ ⟨Q, hcont hQ h2⟩ q hF hQ, fun _ => rfl, max_le ?_ (max_le ?_ hq)⟩
  · exact (ContinuousMap.norm_le _ hM).mpr h0
  · exact (ContinuousMap.norm_le _ hM).mpr h1
end circle

theorem realCoordinateDifferential_inj {p q p' q' : ℝ} (h : realCoordinateDifferential p q = realCoordinateDifferential p' q') :
    p = p' ∧ q = q' := by
  have h1 := congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ => L (1, 0)) h
  have h2 := congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ => L (0, 1)) h
  simp only [realCoordinateDifferential, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', smul_eq_mul, mul_one, mul_zero, add_zero, zero_add] at h1 h2
  exact ⟨h1, h2⟩

section slices
variable {D : Set (ℝ × ℝ)} {k : ℝ × ℝ → ℝ} {p q : ℝ}

theorem hasDerivWithinAt_angular {b x : ℝ} {I : Set ℝ} (h : HasFDerivWithinAt k (realCoordinateDifferential p q) D (b, x))
    (hI : ∀ y ∈ I, (b, y) ∈ D) : HasDerivWithinAt (fun y => k (b, y)) q I x := by
  have hl : HasDerivAt (fun y : ℝ => ((b, y) : ℝ × ℝ)) (0, 1) x := (hasDerivAt_const _ _).prodMk (hasDerivAt_id _)
  refine (h.comp_hasDerivWithinAt x hl.hasDerivWithinAt hI).congr_deriv ?_
  simp [realCoordinateDifferential]

theorem hasDerivWithinAt_radial {b x : ℝ} {I : Set ℝ} (h : HasFDerivWithinAt k (realCoordinateDifferential p q) D (b, x))
    (hI : ∀ y ∈ I, (y, x) ∈ D) : HasDerivWithinAt (fun y => k (y, x)) p I b := by
  have hl : HasDerivAt (fun y : ℝ => ((y, x) : ℝ × ℝ)) (1, 0) b := (hasDerivAt_id _).prodMk (hasDerivAt_const _ _)
  refine (h.comp_hasDerivWithinAt b hl.hasDerivWithinAt hI).congr_deriv ?_
  simp [realCoordinateDifferential]
end slices

section full
variable {l b : ℝ}

/-- The full strip. -/
def fullStrip (l b : ℝ) : Set (ℝ × ℝ) := {z | l ≤ z.1 ∧ z.1 ≤ b}

theorem uniqueDiffOn_fullStrip (h : l < b) : UniqueDiffOn ℝ (fullStrip l b) := by
  have e : fullStrip l b = Icc l b ×ˢ univ := by ext z; simp [fullStrip]
  rw [e]
  exact (uniqueDiffOn_Icc h).prod uniqueDiffOn_univ

/-- The derivatives of a periodic function on the strip are periodic. -/
theorem strip_periodic (h : l < b) {k p q : ℝ × ℝ → ℝ} (hk : ∀ z ∈ fullStrip l b, HasFDerivWithinAt k (realCoordinateDifferential (p z) (q z)) (fullStrip l b) z)
    (hp : ∀ z ∈ fullStrip l b, k (z.1, z.2 + 2 * Real.pi) = k z) {z : ℝ × ℝ} (hz : z ∈ fullStrip l b) :
    p (z.1, z.2 + 2 * Real.pi) = p z ∧ q (z.1, z.2 + 2 * Real.pi) = q z := by
  have hT : HasFDerivAt (fun z : ℝ × ℝ => (z.1, z.2 + 2 * Real.pi)) (ContinuousLinearMap.id ℝ (ℝ × ℝ)) z :=
    (hasFDerivAt_fst.prodMk (hasFDerivAt_snd.add_const _)).congr_fderiv (by ext <;> simp)
  have h1 := (hk (z.1, z.2 + 2 * Real.pi) hz).comp z hT.hasFDerivWithinAt (fun w (hw : w ∈ fullStrip l b) => hw)
  have h2 := h1.congr (fun w hw => (hp w hw).symm) (hp z hz).symm
  rw [ContinuousLinearMap.comp_id] at h2
  exact realCoordinateDifferential_inj ((uniqueDiffOn_fullStrip h z hz).eq h2 (hk z hz))

/-- **Traces at the end of a full strip.** -/
theorem exists_full_strip_traces {α : ℝ≥0} (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) ≤ 1) (h : l < b) {g : ℝ × ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hg : ∀ s φ, g (s, φ + 2 * Real.pi) = g (s, φ)) (hb : PatchC2Bound α (fullStrip l b) g M) :
    ∃ (Y : CircleC2Jet α) (W : CircleC1Jet α), (∀ x : ℝ, Y.val.1 (x : AddCircle (2 * Real.pi)) = g (b, x)) ∧
      (∀ x : ℝ, HasDerivWithinAt (fun s => g (s, x)) (values W.val.1 (x : AddCircle (2 * Real.pi))) (Icc l b) b) ∧ ‖Y‖ ≤ M ∧ ‖W‖ ≤ 3 * M := by
  obtain ⟨G, ⟨g0, g1, g2, g3⟩, hv, hh⟩ := hb
  have hmem (x : ℝ) : ((b, x) : ℝ × ℝ) ∈ fullStrip l b := ⟨h.le, le_rfl⟩
  have p0 (z : ℝ × ℝ) (hz : z ∈ fullStrip l b) : G 0 (z.1, z.2 + 2 * Real.pi) = G 0 z := by
    rw [g0 z hz, g0 (z.1, z.2 + 2 * Real.pi) hz]
    exact hg z.1 z.2
  have p12 (z : ℝ × ℝ) (hz : z ∈ fullStrip l b) := strip_periodic h g1 p0 hz
  have p34 (z : ℝ × ℝ) (hz : z ∈ fullStrip l b) := strip_periodic h g2 (fun z hz => (p12 z hz).1) hz
  have p45 (z : ℝ × ℝ) (hz : z ∈ fullStrip l b) := strip_periodic h g3 (fun z hz => (p12 z hz).2) hz
  let L (i : Fin 6) (hi : Function.Periodic (fun x => G i (b, x)) (2 * Real.pi)) : AddCircle (2 * Real.pi) → ℝ := hi.lift
  have q0 : Function.Periodic (fun x => G 0 (b, x)) (2 * Real.pi) := fun x => p0 _ (hmem x)
  have q1 : Function.Periodic (fun x => G 1 (b, x)) (2 * Real.pi) := fun x => (p12 _ (hmem x)).1
  have q2 : Function.Periodic (fun x => G 2 (b, x)) (2 * Real.pi) := fun x => (p12 _ (hmem x)).2
  have q4 : Function.Periodic (fun x => G 4 (b, x)) (2 * Real.pi) := fun x => (p34 _ (hmem x)).2
  have q5 : Function.Periodic (fun x => G 5 (b, x)) (2 * Real.pi) := fun x => (p45 _ (hmem x)).2
  have hbd (i : Fin 6) (hi) (θ : AddCircle (2 * Real.pi)) : |L i hi θ| ≤ M := by
    induction θ using QuotientAddGroup.induction_on with
    | H x => exact hv _ (hmem x) i
  have hho (i : Fin 6) (h3 : 3 ≤ i.val) (hi) (θ φ : AddCircle (2 * Real.pi)) : |L i hi θ - L i hi φ| ≤ M * dist θ φ ^ (α : ℝ) := by
    obtain ⟨r, hr, hrd⟩ := exists_circle_difference_lift θ φ
    rw [← hrd]
    subst hr
    induction θ using QuotientAddGroup.induction_on with
    | H x =>
      have e : dist ((b, x) : ℝ × ℝ) (b, x - r) = |r| := by simp [Prod.dist_eq, Real.dist_eq]
      have := hh i h3 _ (hmem x) _ (hmem (x - r))
      rw [e] at this
      exact this
  have hder {i j : Fin 6} (hi hj) {o : ℝ × ℝ → ℝ} (hk : ∀ z ∈ fullStrip l b, HasFDerivWithinAt (G i) (realCoordinateDifferential (o z) (G j z)) (fullStrip l b) z)
      (x : ℝ) : HasDerivAt (fun y : ℝ => L i hi (y : AddCircle (2 * Real.pi))) (L j hj (x : AddCircle (2 * Real.pi))) x :=
    hasDerivWithinAt_univ.mp (hasDerivWithinAt_angular (hk _ (hmem x)) fun y _ => hmem y)
  obtain ⟨Y, hY, hYn⟩ := exists_circleC2Jet_of_bounds hα hM (hder q0 q2 g1) (hder q2 q5 g3) (hbd 0 q0) (hbd 2 q2) (hbd 5 q5) (hho 5 (by decide) q5)
  obtain ⟨W, hW, -, hWn⟩ := exists_circleC1Jet_of_derivative_bounds hα hα1 (L 1 q1) (L 4 q4) hM (hder q1 q4 g2) (hbd 1 q1) (hbd 4 q4)
    (hho 4 (by decide) q4)
  refine ⟨Y, W, fun x => (hY _).trans (g0 _ (hmem x)), fun x => ?_, hYn, hWn.trans (max_le (max_le ?_ ?_) (max_le ?_ ?_))⟩ <;> try linarith
  rw [hW]
  exact (hasDerivWithinAt_radial (g1 _ (hmem x)) fun s hs => hs).congr (fun s hs => (g0 (s, x) hs).symm) (g0 _ (hmem x)).symm
end full

section half
variable {l b : ℝ}

/-- The half strip. -/
def halfStrip (l b : ℝ) : Set (ℝ × ℝ) := {z | (l ≤ z.1 ∧ z.1 ≤ b) ∧ z.2 ∈ Icc (-(Real.pi / 2)) (Real.pi / 2)}

set_option maxHeartbeats 1000000 in
/-- **Traces at the end of a half strip**, if the angular derivative vanishes on the two edges. -/
theorem exists_half_strip_traces {α : ℝ≥0} (hα : 0 < (α : ℝ)) (h : l < b) {g : ℝ × ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hb : PatchC2Bound α (halfStrip l b) g M)
    (hcorner : ∀ G, IsPatchJet (halfStrip l b) g G → ∀ s ∈ Ioc l b, ∀ ε : ℝ, ε = 1 ∨ ε = -1 → G 2 (s, ε * (Real.pi / 2)) = 0) :
    ∃ (Y : HalfNeumannC2Jet α) (W : HalfNeumannC1Jet α), (∀ x : NeckHalfAngle, Y.val.val.1 x = g (b, x.val)) ∧
      (∀ x : NeckHalfAngle, HasDerivWithinAt (fun s => g (s, x.val)) (W.val.val.1 x) (Icc l b) b) ∧ ‖Y‖ ≤ M ∧ ‖W‖ ≤ M := by
  obtain ⟨G, hG, hv, hh⟩ := hb
  have hc := hcorner G hG
  obtain ⟨g0, g1, g2, g3⟩ := hG
  have hlt : -(Real.pi / 2) < Real.pi / 2 := by linarith [Real.pi_pos]
  have hmem (x : ℝ) (hx : x ∈ Icc (-(Real.pi / 2)) (Real.pi / 2)) : ((b, x) : ℝ × ℝ) ∈ halfStrip l b := ⟨⟨h.le, le_rfl⟩, hx⟩
  have hbd (i : Fin 6) (x : ℝ) (hx : x ∈ Icc (-(Real.pi / 2)) (Real.pi / 2)) : |G i (b, x)| ≤ M := hv _ (hmem x hx) i
  have hdist (x y : ℝ) : dist ((b, x) : ℝ × ℝ) (b, y) = |x - y| := by simp [Prod.dist_eq, Real.dist_eq]
  have hho (i : Fin 6) (h3 : 3 ≤ i.val) (x : ℝ) (hx : x ∈ Icc (-(Real.pi / 2)) (Real.pi / 2)) (y : ℝ) (hy : y ∈ Icc (-(Real.pi / 2)) (Real.pi / 2)) :
      |G i (b, x) - G i (b, y)| ≤ M * |x - y| ^ (α : ℝ) := by
    have h1 := hh i h3 _ (hmem x hx) _ (hmem y hy)
    rwa [hdist] at h1
  have hder {i j : Fin 6} {o : ℝ × ℝ → ℝ} (hk : ∀ z ∈ halfStrip l b, HasFDerivWithinAt (G i) (realCoordinateDifferential (o z) (G j z)) (halfStrip l b) z)
      (x : ℝ) (hx : x ∈ Icc (-(Real.pi / 2)) (Real.pi / 2)) :
      HasDerivWithinAt (fun y : ℝ => G i (b, y)) (G j (b, x)) (Icc (-(Real.pi / 2)) (Real.pi / 2)) x :=
    hasDerivWithinAt_angular (hk _ (hmem x hx)) hmem
  obtain ⟨Y, hY, hY1, hYn⟩ := exists_intervalC2Jet_of_bounds hlt hM (hder g1) (hder g3) (continuousOn_of_holder hα (hho 5 (by decide)))
    (hbd 0) (hbd 2) (hbd 5) (hho 5 (by decide))
  obtain ⟨W, hW, hW1, hWn⟩ := exists_intervalC1Jet_of_bounds hlt hM (hder g2) (continuousOn_of_holder hα (hho 4 (by decide)))
    (hbd 1) (hbd 4) (hho 4 (by decide))
  have he (right : Bool) : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ (halfAngleEndpoint right).val = ε * (Real.pi / 2) := by
    cases right
    · exact ⟨-1, Or.inr rfl, (neg_one_mul _).symm⟩
    · exact ⟨1, Or.inl rfl, (one_mul _).symm⟩
  have hYm : Y ∈ halfNeumannC2Submodule α := (mem_halfNeumannC2Submodule_iff α Y).mpr fun right => by
    obtain ⟨ε, hε, e⟩ := he right
    rw [hY1, e]
    exact hc b ⟨h, le_rfl⟩ ε hε
  have hWm : W ∈ halfNeumannC1Submodule α := (mem_halfNeumannC1Submodule_iff α W).mpr fun right => by
    obtain ⟨ε, hε, e⟩ := he right
    rw [hW1]
    have hx := (halfAngleEndpoint right).property
    have h1 := hasDerivWithinAt_radial (I := Icc l b) (g3 _ (hmem _ hx)) fun s hs => ⟨hs, hx⟩
    have h2 : HasDerivWithinAt (fun s => G 2 (s, (halfAngleEndpoint right).val)) 0 (Icc l b) b := by
      refine (hasDerivWithinAt_const b (Icc l b) (0 : ℝ)).congr_of_eventuallyEq ?_ ?_
      · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds h)] with s hs hs'
        rw [e]
        exact hc s ⟨hs', hs.2⟩ ε hε
      · rw [e]
        exact hc b ⟨h, le_rfl⟩ ε hε
    exact (uniqueDiffOn_Icc h b ⟨h.le, le_rfl⟩).eq_deriv _ h1 h2
  refine ⟨⟨Y, hYm⟩, ⟨W, hWm⟩, fun x => (hY x).trans (g0 _ (hmem x.val x.property)), fun x => ?_, hYn, hWn⟩
  have hx := x.property
  refine HasDerivWithinAt.congr_deriv ?_ (hW x).symm
  exact (hasDerivWithinAt_radial (g1 _ (hmem _ hx)) fun s hs => ⟨hs, hx⟩).congr (fun s hs => (g0 (s, x.val) ⟨hs, hx⟩).symm)
    (g0 _ (hmem _ hx)).symm
end half


end Steklov.Realization.Analytic
