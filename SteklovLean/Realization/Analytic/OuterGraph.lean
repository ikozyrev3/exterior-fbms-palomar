module

public import SteklovLean.Realization.Analytic.FullTube
public import SteklovLean.Realization.Analytic.RingHeight

@[expose] public section

/-! **prop:operator, the outer sheet as a graph over the tangent plane.** `tube_bounds_half`, `tube_bounds_full`: uniform bounds for the tube maps themselves. `outer_graph_height`: a sheet
of height `f` over the base is, near a cut, a graph over the tangent plane whose distance from the graph of the base is bounded in `C³` by the bound for `f`. -/
noncomputable section
open Set Metric Filter Topology
open scoped ContDiff
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.AnnulusGraph
namespace Steklov.Realization.Analytic.Collar
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option autoImplicit false

local notation "V" => ℂ × ℝ

/-- The tube map near a centre, with bounds for the derivatives of all orders. -/
structure TubeBounds (half : Bool) (T : V → V) (r : ℝ) (M : ℕ → ℝ) : Prop where
  smooth : ContDiffOn ℝ ∞ T (tube half r)
  zero : T 0 = 0
  deriv : fderivWithin ℝ T (tube half r) 0 = ContinuousLinearMap.id ℝ V
  edge : half = true → ∀ y ∈ tube half r, y.1.re = 0 → (T y).1.re = 0
  bound : ∀ n, ∀ j ≤ n, ∀ y ∈ tube half r, ‖iteratedFDerivWithin ℝ j T (tube half r) y‖ ≤ M n

theorem TubeBounds.mono {half : Bool} {T : V → V} {r s : ℝ} {M : ℕ → ℝ} (h : TubeBounds half T r M) (hs : 0 < s) (hsr : s ≤ r) : TubeBounds half T s M := by
  have e1 : tube half s = tube half r ∩ ball 0 s := by
    rw [tube, tube, inter_assoc, inter_eq_self_of_subset_right (ball_subset_ball hsr)]
  have sub := tube_mono half hsr
  refine ⟨h.smooth.mono sub, h.zero, ?_, fun hh y hy => h.edge hh y (sub hy), fun n j hj y hy => ?_⟩
  · rw [e1, fderivWithin_inter (isOpen_ball.mem_nhds (mem_ball_self hs))]; exact h.deriv
  · rw [e1, iteratedFDerivWithin_inter_open isOpen_ball hy.2]; exact h.bound n j hj y (sub hy)

/-- **The tube maps at the half centres, uniformly.** -/
theorem tube_bounds_half {K : Set (ℝ × ℝ)} (hK : IsCompact K) (hK1 : ∀ p ∈ K, 0 < p.1 ∧ p.1 < 1) :
    ∃ (r : ℝ) (M : ℕ → ℝ), 0 < r ∧ (∀ n, 0 ≤ M n) ∧ ∀ p ∈ K, TubeBounds true (halfTube p.1 p.2) r M := by
  obtain ⟨η, U, β, O, hη, oU, sβ, β0, flow, oO, cO, sO, gO⟩ := half_tube_joint
  obtain ⟨r₀, hr₀, mO, bd⟩ := uniform_slices oO sO hK fun p hp => cO p.1 p.2 (hK1 p hp).1 (hK1 p hp).2
  choose M hM h using bd
  refine ⟨r₀, M, hr₀, hM, fun p hp => ?_⟩
  obtain ⟨f1, f2, f3, f4, -⟩ := half_tube_on (hK1 p hp).1 (hK1 p hp).2 p.2 hη oU sβ β0 flow hr₀ fun y hy => gO _ (mO p hp y hy)
  refine ⟨f1, f2, f3, fun _ => f4, fun n j hj y hy => ?_⟩
  obtain ⟨h1, h2⟩ := h n j hj p hp y hy.2
  rw [iteratedFDerivWithin_eq_iteratedFDeriv (tube_unique true r₀) (h1.of_le (by exact_mod_cast le_top)) hy]
  exact h2

/-- Rescaling by `l ≥ 1` keeps the bounds for a map vanishing at the centre. -/
theorem rescaled_bounds {F : V → V} {r l : ℝ} {M : ℕ → ℝ} (hl : 1 ≤ l) (hr1 : r ≤ 1) (hM : ∀ n, 0 ≤ M n) (sF : ∀ y ∈ ball (0 : V) r, ContDiffAt ℝ ∞ F y) (F0 : F 0 = 0)
    (bF : ∀ n, ∀ j ≤ n, ∀ y ∈ ball (0 : V) r, ‖iteratedFDeriv ℝ j F y‖ ≤ M n) :
    (∀ y ∈ ball (0 : V) r, ContDiffAt ℝ ∞ (fun y => l • F (l⁻¹ • y)) y) ∧
      ∀ n, ∀ j ≤ n, ∀ y ∈ ball (0 : V) r, ‖iteratedFDeriv ℝ j (fun y => l • F (l⁻¹ • y)) y‖ ≤ M (n + 1) := by
  have l0 : 0 < l := by linarith
  have li : 0 < l⁻¹ := inv_pos.mpr l0
  have l1 : l⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hl
  have shrink {y : V} (hy : y ∈ ball (0 : V) r) : l⁻¹ • y ∈ ball (0 : V) r := by
    rw [mem_ball_zero_iff] at hy ⊢
    rw [norm_smul, Real.norm_of_nonneg li.le]
    exact (mul_le_of_le_one_left (norm_nonneg _) l1).trans_lt hy
  have sd (y) (hy : y ∈ ball (0 : V) r) : ContDiffAt ℝ ∞ (fun y => F (l⁻¹ • y)) y :=
    ContDiffAt.comp y (g := F) (f := fun y : V => l⁻¹ • y) (sF _ (shrink hy)) (contDiffAt_id.const_smul _)
  refine ⟨fun y hy => (sd y hy).const_smul l, fun n j hj y hy => ?_⟩
  have yb := shrink hy
  have z0 : (0 : V) ∈ ball (0 : V) r := mem_ball_self ((norm_nonneg y).trans_lt (mem_ball_zero_iff.mp hy))
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · rw [norm_iteratedFDeriv_zero]
    have h := (convex_ball (0 : V) r).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := F) (C := M (n + 1)) (fun x hx => (sF x hx).differentiableAt (by simp))
      (fun x hx => by have h := bF (n + 1) 1 (by omega) x hx; rwa [norm_iteratedFDeriv_one] at h) z0 yb
    rw [F0, sub_zero, sub_zero, norm_smul, Real.norm_of_nonneg li.le] at h
    rw [norm_smul, Real.norm_of_nonneg l0.le]
    calc _ ≤ l * (M (n + 1) * (l⁻¹ * ‖y‖)) := mul_le_mul_of_nonneg_left h l0.le
      _ = M (n + 1) * ‖y‖ := by field_simp
      _ ≤ _ := mul_le_of_le_one_right (hM _) ((mem_ball_zero_iff.mp hy).le.trans hr1)
  · have e : iteratedFDeriv ℝ j (fun y => l • F (l⁻¹ • y)) y = l • iteratedFDeriv ℝ j (fun y => F (l⁻¹ • y)) y :=
      iteratedFDeriv_const_smul_apply (a := l) ((sd y hy).of_le (by exact_mod_cast le_top))
    rw [e, norm_smul, Real.norm_of_nonneg l0.le]
    have h := Jets.dilate_jet_apply F y li j
    have hp : l * l⁻¹ ^ j ≤ 1 := by
      obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      rw [pow_succ', ← mul_assoc, mul_inv_cancel₀ l0.ne', one_mul]
      exact pow_le_one₀ li.le l1
    calc _ ≤ l * (l⁻¹ ^ j * ‖iteratedFDeriv ℝ j F (l⁻¹ • y)‖) := mul_le_mul_of_nonneg_left h l0.le
      _ = l * l⁻¹ ^ j * ‖iteratedFDeriv ℝ j F (l⁻¹ • y)‖ := by ring
      _ ≤ 1 * M (n + 1) := mul_le_mul hp (bF (n + 1) j (by omega) _ yb) (norm_nonneg _) zero_le_one
      _ = _ := one_mul _

/-- **The tube maps at the full centres**, uniformly for `λ(t) ≥ 12`. -/
theorem tube_bounds_full : ∃ (r : ℝ) (M : ℕ → ℝ), 0 < r ∧ (∀ n, 0 ≤ M n) ∧ ∀ (c : ℝ) (hc : 0 < c) (hc1 : c < 1) (t θ : ℝ), 12 ≤ annulusRadius c t → TubeBounds false (fullTube hc hc1 t θ) r M := by
  let O : Set ((ℝ × ℝ) × V) := {z | shiftCosh z.1.1 z.2.1.re ≠ 0}
  have oO : IsOpen O := by
    refine isOpen_ne_fun ?_ continuous_const
    have h : Continuous fun z : (ℝ × ℝ) × V => z.2.1.re := Complex.continuous_re.comp (continuous_fst.comp continuous_snd)
    exact (Real.continuous_cosh.comp h).add (continuous_fst.fst.mul (Real.continuous_sinh.comp h))
  obtain ⟨r₀, hr₀, mO, bd⟩ := uniform_slices oO (F := fun z : (ℝ × ℝ) × V => fullModel z.1 z.2) (fun z hz => (fullModel_joint hz).contDiffWithinAt) unitPair_compact
    fun q _ => by change shiftCosh q.1 (0 : V).1.re ≠ 0; simp [shiftCosh]
  choose M hM h using bd
  let r := min r₀ (1 / 2)
  have hr : 0 < r := lt_min hr₀ (by norm_num)
  have r2 : r ≤ 1 / 2 := min_le_right _ _
  refine ⟨r, fun n => M (n + 1), hr, fun n => hM _, fun c hc hc1 t θ h12 => ?_⟩
  let l := annulusRadius c t
  have l1 : 1 ≤ l := by linarith
  have l0 : 0 < l := by linarith
  let q : ℝ × ℝ := (Real.tanh t, (Real.cosh t)⁻¹)
  have hq : q ∈ unitPair := hyperbolic_unitPair t
  have sub : ball (0 : V) r ⊆ ball 0 r₀ := ball_subset_ball (min_le_left _ _)
  have sF (y : V) (hy : y ∈ ball (0 : V) r) : ContDiffAt ℝ ∞ (fullModel q) y := (h 0 0 le_rfl q hq y (sub hy)).1
  obtain ⟨b1, b2⟩ := rescaled_bounds l1 (by linarith) hM sF (fullModel_zero q) fun n j hj y hy => (h n j hj q hq y (sub hy)).2
  have model : EqOn (fullTube hc hc1 t θ) (fun y => l • fullModel q (l⁻¹ • y)) (ball 0 r) := fun x hx => by
    have hx : ‖x‖ ≤ 1 / 2 := (mem_ball_zero_iff.mp hx).le.trans r2
    exact fullTube_model hc hc1 t θ (far_radius t h12 ((Complex.abs_re_le_norm _).trans ((norm_fst_le x).trans hx))) ((norm_snd_le x).trans hx)
  have ev (y) (hy : y ∈ ball (0 : V) r) : fullTube hc hc1 t θ =ᶠ[𝓝 y] fun y => l • fullModel q (l⁻¹ • y) := Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hy) model
  have z0 : (0 : V) ∈ ball (0 : V) r := mem_ball_self hr
  refine ⟨?_, ?_, ?_, fun h => absurd h (by simp), ?_⟩
  · rw [tube_false]; exact fun y hy => ((b1 y hy).congr_of_eventuallyEq (ev y hy)).contDiffWithinAt
  · exact (model z0).trans (by simp [fullModel_zero])
  · rw [tube_false, fderivWithin_of_isOpen isOpen_ball z0, (ev 0 z0).fderiv_eq]
    have d1 : HasFDerivAt (fullModel q) (ContinuousLinearMap.id ℝ V) (l⁻¹ • (0 : V)) := by
      rw [smul_zero, ← fullModel_deriv hq]; exact ((sF 0 z0).differentiableAt (by simp)).hasFDerivAt
    have d2 := (HasFDerivAt.comp (0 : V) (g := fullModel q) (f := fun y : V => l⁻¹ • y) d1 ((hasFDerivAt_id (0 : V)).const_smul l⁻¹)).const_smul l
    have d3 : HasFDerivAt (fun y : V => l • fullModel q (l⁻¹ • y)) _ 0 := d2
    rw [d3.fderiv]
    refine ContinuousLinearMap.ext fun v => ?_
    change l • l⁻¹ • v = v
    rw [smul_smul, mul_inv_cancel₀ l0.ne', one_smul]
  · intro n j hj y hy
    rw [tube_false] at hy ⊢
    rw [iteratedFDerivWithin_of_isOpen j isOpen_ball hy, ((ev y hy).iteratedFDeriv ℝ j).eq_of_nhds]
    exact b2 n j hj y hy

/-- **A sheet over the base as a graph over the tangent plane.** `f` is the height of the sheet over the base at the point `R w`, with three derivatives bounded by `κ`; `B` is the graph of
the base. For every point `R p` of the tangent plane in the ring there is exactly one nearby base point `R (p + ξ p)` whose sheet point lies over `R p`; its vertical coordinate is
`B (R p) + H p`, and `H` is bounded by `C κ` with three derivatives. -/
theorem outer_graph_height (half : Bool) {r K : ℝ} {M : ℕ → ℝ} (hr : 0 < r) (hM : ∀ n, 0 ≤ M n) (hK : 0 ≤ K) :
    ∃ ρ₀ C : ℝ, 0 < ρ₀ ∧ 0 ≤ C ∧ ∀ (T : V → V) (B f : ℂ → ℝ) (R κ : ℝ), TubeBounds half T r M → MapsTo (fun y => (T y).1) (tube half r) (side half) →
      (∀ y ∈ tube half r, ‖T y‖ ≤ 2 * ‖y‖) → ContDiffOn ℝ ∞ B (side half ∩ ball 0 r) → (∀ j ≤ 5, ∀ x ∈ side half ∩ ball 0 r, ‖iteratedFDerivWithin ℝ j B (side half ∩ ball 0 r) x‖ ≤ K) →
      (∀ x : ℂ, (x, (0 : ℝ)) ∈ tube half (r / 4) → (T (x, 0)).2 = B (T (x, 0)).1) → 0 < R → R ≤ ρ₀ → 0 < κ → κ ≤ ρ₀ → κ ^ 2 ≤ ρ₀ * R →
      ContDiffOn ℝ 3 f (unitRing half) → (∀ j ≤ 3, ∀ w ∈ unitRing half, ‖iteratedFDerivWithin ℝ j f (unitRing half) w‖ ≤ κ) →
      ∃ (ξ : ℂ → ℂ) (H : ℂ → ℝ), ContinuousOn ξ (Jets.midRing half) ∧
        (∀ p ∈ Jets.midRing half, p + ξ p ∈ unitRing half ∧ ‖ξ p‖ ≤ C * (R + κ ^ 2 / R) ∧ T (R • (p + ξ p), f (p + ξ p)) = (R • p, B (R • p) + H p) ∧
          ∀ x ∈ side half, ‖x - p‖ ≤ 1 / 10 → (T (R • x, f x)).1 = R • p → x = p + ξ p) ∧
        ContDiffOn ℝ 3 H (Jets.midRing half) ∧ (∀ j ≤ 3, ∀ p ∈ interior (Jets.midRing half), ‖iteratedFDeriv ℝ j H p‖ ≤ C * κ) ∧
        ∀ j ≤ 3, ∀ p ∈ Jets.midRing half, ‖iteratedFDerivWithin ℝ j H (Jets.midRing half) p‖ ≤ C * κ := by
  let s := min (r / 4) 1
  have hs : 0 < s := by positivity
  have s4 : s ≤ r / 4 := min_le_left _ _
  have sr : s ≤ r := by linarith
  let D := 1 + M 5
  have D1 : 1 ≤ D := le_add_of_nonneg_right (hM 5)
  let K' := M 5 + (M 5 + 120 * K * D ^ 5)
  have hK' : 0 ≤ K' := by have := hM 5; positivity
  obtain ⟨ρ₀, C, hρ₀, hC, main⟩ := Jets.tube_graph_height half hs (min_le_right _ _) hK'
  refine ⟨min (min ρ₀ 1) (r / 8), C, by positivity, hC, ?_⟩
  intro T B f R κ hT mT nT sB bB zB hR hRρ hκ hκρ hκR sf bf
  have hTs := hT.mono hs sr
  have us := tube_unique half s
  let S := side half ∩ ball (0 : ℂ) r
  have uS : UniqueDiffOn ℝ S := (side_unique half).inter isOpen_ball
  have mS : MapsTo (fun y => (T y).1) (tube half s) S := fun y hy => by
    have hy' := tube_mono half sr hy
    refine ⟨mT hy', mem_ball_zero_iff.mpr ?_⟩
    have h1 := nT y hy'
    have h2 := mem_ball_zero_iff.mp hy.2
    linarith [norm_fst_le (T y)]
  let G : V → V := fun y => ((T y).1, (T y).2 - B (T y).1)
  have s1 : ContDiffOn ℝ ∞ (fun y => (T y).1) (tube half s) := contDiff_fst.comp_contDiffOn hTs.smooth
  have s2 : ContDiffOn ℝ ∞ (fun y => (T y).2) (tube half s) := contDiff_snd.comp_contDiffOn hTs.smooth
  have s3 : ContDiffOn ℝ ∞ (fun y => B (T y).1) (tube half s) := sB.comp s1 mS
  have sG : ContDiffOn ℝ ∞ G (tube half s) := s1.prodMk (s2.sub s3)
  have b1 (j : ℕ) (hj : j ≤ 5) (y) (hy : y ∈ tube half s) : ‖iteratedFDerivWithin ℝ j (fun y => (T y).1) (tube half s) y‖ ≤ M 5 := by
    have h := (ContinuousLinearMap.fst ℝ ℂ ℝ).norm_iteratedFDerivWithin_comp_left ((hTs.smooth y hy).of_le (by exact_mod_cast le_top : (j : WithTop ℕ∞) ≤ ∞)) us hy (n := j) le_rfl
    exact (h.trans (mul_le_of_le_one_left (norm_nonneg _) (ContinuousLinearMap.norm_fst_le _ _ _))).trans (hTs.bound 5 j hj y hy)
  have b2 (j : ℕ) (hj : j ≤ 5) (y) (hy : y ∈ tube half s) : ‖iteratedFDerivWithin ℝ j (fun y => (T y).2) (tube half s) y‖ ≤ M 5 := by
    have h := (ContinuousLinearMap.snd ℝ ℂ ℝ).norm_iteratedFDerivWithin_comp_left ((hTs.smooth y hy).of_le (by exact_mod_cast le_top : (j : WithTop ℕ∞) ≤ ∞)) us hy (n := j) le_rfl
    exact (h.trans (mul_le_of_le_one_left (norm_nonneg _) (ContinuousLinearMap.norm_snd_le _ _ _))).trans (hTs.bound 5 j hj y hy)
  have b3 (j : ℕ) (hj : j ≤ 5) (y) (hy : y ∈ tube half s) : ‖iteratedFDerivWithin ℝ j (fun y => B (T y).1) (tube half s) y‖ ≤ 120 * K * D ^ 5 := by
    have h := norm_iteratedFDerivWithin_comp_le (n := j) (N := ∞) sB s1 (by exact_mod_cast le_top) uS us mS hy (C := K) (D := D) (fun a ha => bB a (ha.trans hj) _ (mS hy))
      (fun a h1 ha => ((b1 a (ha.trans hj) y hy).trans (le_add_of_nonneg_left zero_le_one)).trans (le_self_pow₀ D1 (by omega)))
    refine h.trans ?_
    have f : (j.factorial : ℝ) ≤ 120 := by exact_mod_cast (Nat.factorial_le hj).trans (by decide)
    exact mul_le_mul (mul_le_mul_of_nonneg_right f hK) (pow_le_pow_right₀ D1 hj) (by positivity) (by positivity)
  have bG (j : ℕ) (hj : j ≤ 5) (y) (hy : y ∈ tube half s) : ‖iteratedFDerivWithin ℝ j G (tube half s) y‖ ≤ K' := by
    have cj : (j : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
    have e1 : iteratedFDerivWithin ℝ j G (tube half s) y = _ := iteratedFDerivWithin_prodMk ((s1 y hy).of_le cj) (((s2.sub s3) y hy).of_le cj) us hy le_rfl
    have e2 : iteratedFDerivWithin ℝ j (fun y => (T y).2 - B (T y).1) (tube half s) y = _ := iteratedFDerivWithin_sub_apply ((s2 y hy).of_le cj) ((s3 y hy).of_le cj) us hy
    rw [e1, ContinuousMultilinearMap.opNorm_prod]
    have p0 : 0 ≤ 120 * K * D ^ 5 := by positivity
    refine max_le ((b1 j hj y hy).trans (by simp only [K']; linarith [hM 5])) ?_
    change ‖iteratedFDerivWithin ℝ j (fun y => (T y).2 - B (T y).1) (tube half s) y‖ ≤ K'
    rw [e2]
    exact (norm_sub_le _ _).trans ((add_le_add (b2 j hj y hy) (b3 j hj y hy)).trans (by simp only [K']; linarith [hM 5]))
  have m0 : (0 : V) ∈ tube half s := zero_mem_tube half hs
  have G0 : G 0 = 0 := by
    have h := zB 0 (zero_mem_tube half (by positivity))
    have h0 : T ((0 : ℂ), (0 : ℝ)) = 0 := hT.zero
    rw [h0] at h
    simp only [G, hT.zero]
    exact Prod.ext rfl (sub_eq_zero.mpr h)
  have dG : fderivWithin ℝ (fun y => (G y).1) (tube half s) 0 = ContinuousLinearMap.fst ℝ ℂ ℝ := by
    have h : HasFDerivWithinAt T (ContinuousLinearMap.id ℝ V) (tube half s) 0 := by rw [← hTs.deriv]; exact (hTs.smooth.differentiableOn (by simp) 0 m0).hasFDerivWithinAt
    exact h.fst.fderivWithin (us 0 m0)
  have m1 : min (min ρ₀ 1) (r / 8) ≤ ρ₀ := (min_le_left _ _).trans (min_le_left _ _)
  have m2 : min (min ρ₀ 1) (r / 8) ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  have z0 : ∀ w ∈ interior (unitRing half), (G (R • w, (0 : ℝ))).2 = 0 := fun w hw => by
    have h := interior_subset hw
    refine sub_eq_zero.mpr (zB (R • w) ⟨⟨by rw [Complex.real_smul]; exact side_smul hR.le h.1, mem_univ _⟩, mem_ball_zero_iff.mpr (max_lt ?_ (by simpa using hr))⟩)
    change ‖R • w‖ < r / 4
    rw [norm_smul, Real.norm_of_nonneg hR.le]
    have h2 := h.2.2
    have h3 := hRρ.trans (min_le_right _ _)
    nlinarith
  obtain ⟨ξ, H, a1, a2, -, -, a5, a6⟩ := main G R κ κ f (fun _ => 0) sG bG G0 dG (fun h y hy h0 => hTs.edge h y hy h0) hR (hRρ.trans m1) hκ.le (hκρ.trans m1)
    (hκR.trans (mul_le_mul_of_nonneg_right m1 hR.le)) hκ (hκρ.trans m2) sf bf contDiffOn_const
    (fun j _ w _ => by
      have : iteratedFDeriv ℝ j (fun _ : ℂ => (0 : ℝ)) w = 0 := by simp
      rw [this, norm_zero]; exact hκ.le)
    (fun j hj w hw => by
      have hn := mem_interior_iff_mem_nhds.mp hw
      simp only [sub_zero]
      rw [← iteratedFDerivWithin_eq_iteratedFDeriv (unitRing_unique half) ((sf.contDiffAt hn).of_le (by exact_mod_cast hj)) (interior_subset hw)]
      exact bf j hj w (interior_subset hw))
    z0
  · refine ⟨ξ, H, a1, fun p hp => ?_, a5, a6⟩
    obtain ⟨c1, -, c3, c4, c5⟩ := a2 p hp
    have e1 : (T (R • (p + ξ p), f (p + ξ p))).1 = R • p := congrArg Prod.fst c4
    have e2 : (T (R • (p + ξ p), f (p + ξ p))).2 - B (T (R • (p + ξ p), f (p + ξ p))).1 = H p := congrArg Prod.snd c4
    rw [e1] at e2
    exact ⟨c1, c3, Prod.ext e1 (by change _ = B (R • p) + H p; linarith), c5⟩


end Steklov.Realization.Analytic.Collar
