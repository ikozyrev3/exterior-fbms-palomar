module

public import SteklovLean.Realization.Analytic.HalfSheetBound
public import SteklovLean.Realization.Analytic.StackingSheetOperator

@[expose] public section

/-! **prop:operator, the heights of the sheets of the stacking near a mark.** `stacking_height_ring`: on the half ring of a mark the heights of the two adjacent sheets, also divided by
the length of the position, are bounded by `C τ |log τ|` with three derivatives up to the edge. -/
noncomputable section
open Set Metric Filter Topology Function
open scoped ContDiff
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.AnnulusGraph
open SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.StackOuter SteklovLean.Realization.Finite.InitialError
namespace Steklov.Realization.Analytic.Collar
open Jets
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option autoImplicit false

local notation "T₀" => Real.artanh (4 / 5 : ℝ)

/-- The parameters of the marks of the stacking. -/
def stackBox : Set (ℝ × ℝ) := {(4 / 5 : ℝ)} ×ˢ Icc (-Real.pi) Real.pi

theorem stackBox_compact : IsCompact stackBox := isCompact_singleton.prod isCompact_Icc

theorem stackBox_range : ∀ p ∈ stackBox, 0 < p.1 ∧ p.1 < 1 := by
  rintro ⟨c, θ⟩ ⟨hc, -⟩
  obtain rfl : c = 4 / 5 := hc
  constructor <;> norm_num

theorem mem_stackBox (φ : Real.Angle) : ((4 / 5 : ℝ), φ.toReal) ∈ stackBox := ⟨rfl, (Real.Angle.neg_pi_lt_toReal φ).le, Real.Angle.toReal_le_pi φ⟩

theorem angle_norm_toReal (φ : Real.Angle) : ‖φ‖ ≤ |φ.toReal| := by
  conv_lhs => rw [← Real.Angle.coe_toReal φ]
  exact QuotientAddGroup.norm_mk_le_norm

/-- Different marks of a sheet and its neighbours are separated. -/
theorem marks_apart {n : ℕ → ℕ} {m : ℕ} {v : (i : ℕ) → Fin (n i + 1) → Real.Angle} {z : StackingNormalizedHeightInput n m} {d : ℝ} (sep : stackingPhaseMetricSeparated n m v z.2.1 d)
    {i r : ℕ} (hi : 0 < i ∧ i < m + 2) (hr : 0 < r ∧ r < m + 2) (near : r = i ∨ r + 1 = i ∨ r = i + 1) (j : Fin (stackingHeightSourceCount n i)) (l : Fin (stackingHeightSourceCount n r))
    (ne : ¬ (⟨r, l⟩ : Σ i, Fin (stackingHeightSourceCount n i)) = ⟨i, j⟩) : d < dist (stackingPhysicalAngle n m v z i j) (stackingPhysicalAngle n m v z r l) := by
  obtain ⟨i, rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
  obtain ⟨r, rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
  rw [stackingPhysicalAngle_active n m v z ⟨i, by omega⟩ j, stackingPhysicalAngle_active n m v z ⟨r, by omega⟩ l]
  rcases near with h | h | h
  · obtain rfl : r = i := by omega
    exact sep.1 ⟨r, by omega⟩ j l fun e => ne (by rw [show j = l from e])
  · obtain rfl : i = r + 1 := by omega
    exact sep.2 ⟨r, by omega⟩ j l
  · obtain rfl : r = i + 1 := by omega
    rw [dist_comm]
    exact sep.2 ⟨i, by omega⟩ l j

/-- The half ring of a mark keeps the distance `5 s / 24` from the marks of the two adjacent sheets. -/
theorem stack_ring_region {n : ℕ → ℕ} {m : ℕ} {v : (i : ℕ) → Fin (n i + 1) → Real.Angle} {z : StackingNormalizedHeightInput n m} {d : ℝ} (sep : stackingPhaseMetricSeparated n m v z.2.1 d)
    {i k : ℕ} (hi : 0 < i ∧ i < m + 2) (hk : k = i ∨ k = i + 1) (j : Fin (stackingHeightSourceCount n i)) {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) (hsd : 5 * s ≤ d) {y : ℂ} (y0 : 0 ≤ y.re)
    (y1 : s / 2 < ‖y‖) (y2 : ‖y‖ < 2 * s) :
    markPoint (4 / 5) (stackingPhysicalAngle n m v z i j).toReal y ∈ wallRegion (markAngle (ell := m + 2) (k := k) (stackingPhysicalAngle n m v z)) (5 * s / 24) := by
  let a := stackingPhysicalAngle n m v z
  have im := Complex.abs_im_le_norm y
  refine ⟨le_add_of_nonneg_right (by positivity), ?_⟩
  rintro ⟨⟨⟨r, hr⟩, r0, rk⟩, l⟩
  change r = k - 1 ∨ r = k at rk
  change 0 < r at r0
  change _ ≤ T₀ + y.re / (4 / 5) - T₀ + angleChord ((-(a r l).toReal + ((a i j).toReal + y.im / (4 / 5)) : ℝ) : Real.Angle)
  have e : ((-(a r l).toReal + ((a i j).toReal + y.im / (4 / 5)) : ℝ) : Real.Angle) = (a i j - a r l) + ((y.im / (4 / 5) : ℝ) : Real.Angle) := by
    rw [Real.Angle.coe_add, Real.Angle.coe_neg, Real.Angle.coe_add, Real.Angle.coe_toReal, Real.Angle.coe_toReal]; abel
  rw [e, add_sub_cancel_left]
  have ab : |y.im / (4 / 5)| = 5 / 4 * |y.im| := by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4 / 5)]; ring
  by_cases h : (⟨r, l⟩ : Σ i, Fin (stackingHeightSourceCount n i)) = ⟨i, j⟩
  · obtain ⟨rfl, h2⟩ := Sigma.mk.inj h
    rw [eq_of_heq h2, sub_self, zero_add]
    have h1 := angleChord_lower_bound_toReal ((y.im / (4 / 5) : ℝ) : Real.Angle)
    have h3 : Real.Angle.toReal ((y.im / (4 / 5) : ℝ) : Real.Angle) = y.im / (4 / 5) := by
      rw [Real.Angle.toReal_coe_eq_self_iff]
      have := Real.pi_gt_three
      have h4 : |y.im / (4 / 5)| ≤ 5 / 2 := by rw [ab]; linarith
      constructor <;> linarith [(abs_le.mp h4).1, (abs_le.mp h4).2]
    rw [h3, ab] at h1
    have h5 := Complex.norm_le_abs_re_add_abs_im y
    rw [abs_of_nonneg y0] at h5
    linarith
  · have h1 := marks_apart sep hi ⟨r0, hr⟩ (by omega) j l h
    have h2 := (angle_norm_toReal (a i j - a r l + ((y.im / (4 / 5) : ℝ) : Real.Angle)))
    have h3 := angleChord_lower_bound_toReal (a i j - a r l + ((y.im / (4 / 5) : ℝ) : Real.Angle))
    have h4 : ‖((y.im / (4 / 5) : ℝ) : Real.Angle)‖ ≤ 5 / 4 * |y.im| := by rw [← ab]; exact QuotientAddGroup.norm_mk_le_norm
    have h5 : ‖a i j - a r l‖ ≤ ‖a i j - a r l + ((y.im / (4 / 5) : ℝ) : Real.Angle)‖ + ‖((y.im / (4 / 5) : ℝ) : Real.Angle)‖ := by
      calc _ = ‖a i j - a r l + ((y.im / (4 / 5) : ℝ) : Real.Angle) - ((y.im / (4 / 5) : ℝ) : Real.Angle)‖ := by rw [add_sub_cancel_right]
        _ ≤ _ := norm_sub_le _ _
    rw [dist_eq_norm] at h1
    change d < ‖a i j - a r l‖ at h1
    have : 0 ≤ y.re / (4 / 5) := by positivity
    linarith

/-- The radial growth and the total weight of a sheet of the stacking. -/
theorem stack_sizes (n : ℕ → ℕ) (m : ℕ) : ∃ L : ℝ, 0 < L ∧ ∀ (τ : ℝ), 0 < τ → τ < 1 → ∀ (v : (i : ℕ) → Fin (n i + 1) → Real.Angle) (q : ℝ) (z : StackingNormalizedHeightInput n m), 0 < q → q ≤ 1 →
    ‖z.2.2‖ < |Real.log τ| → stackingPhysicalNormalizedEndData n m v q τ |Real.log τ| z →
      let β := stackingPhysicalRadialGrowth (m + 2) (fun r => q ^ (r - 1)) (stackingPhysicalHeightOffset n m v z) |Real.log τ|
      let s := stackingPhysicalWaist n m v q τ z
      ∀ k ∈ Finset.Icc 1 (m + 2), |β k| ≤ L * (τ * |Real.log τ|) ∧ ∑ j, |markWeight (ell := m + 2) (k := k) s j| ≤ L * τ := by
  let K := ∑ k ∈ Finset.Icc 1 (m + 2), (Fintype.card (stackMarks (m + 2) (stackingHeightSourceCount n) k) : ℝ)
  have hK : 0 ≤ K := Finset.sum_nonneg fun _ _ => by positivity
  have hN := stackSize_pos n m
  refine ⟨8 * ((m + 2 : ℕ) : ℝ) + K * (stackSize n m * Real.exp 1), by positivity, ?_⟩
  intro τ ht ht1 v q z hq hq1 hz data β s k hk
  obtain ⟨mass, growth⟩ := stack_physical_bounds hq hq1 ht hz (stacking_exp_neg_abs_log τ ht ht1) data
  constructor
  · refine (growth k hk).trans ?_
    have : 0 ≤ K * (stackSize n m * Real.exp 1) * (τ * |Real.log τ|) := by positivity
    linarith
  · refine (mark_mass s (A := stackSize n m * (τ * Real.exp 1)) fun j => ?_).trans ?_
    · refine le_trans ?_ (mass j.1.val.val ⟨j.1.2.1, j.1.val.2⟩)
      exact Finset.single_le_sum (f := fun l => |s j.1.val.val l|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j.2)
    · have h : (Fintype.card (stackMarks (m + 2) (stackingHeightSourceCount n) k) : ℝ) ≤ K :=
        Finset.single_le_sum (f := fun k => (Fintype.card (stackMarks (m + 2) (stackingHeightSourceCount n) k) : ℝ)) (fun _ _ => by positivity) hk
      have h' := mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ stackSize n m * (τ * Real.exp 1))
      have : 0 ≤ 8 * ((m + 2 : ℕ) : ℝ) * τ := by positivity
      linarith

/-- **The heights of the sheets of the stacking on the half ring of a mark**, up to the edge. -/
theorem stacking_height_ring (n : ℕ → ℕ) (m : ℕ) {d : ℝ} (hd : 0 < d) : ∃ C : ℝ, 0 < C ∧ ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ (v : (i : ℕ) → Fin (n i + 1) → Real.Angle) (q : ℝ)
    (z : StackingNormalizedHeightInput n m), 0 < q → q ≤ 1 → ‖z.2.2‖ < |Real.log τ| → stackingPhaseMetricSeparated n m v z.2.1 d → stackingPhysicalNormalizedEndData n m v q τ |Real.log τ| z →
      let β := stackingPhysicalRadialGrowth (m + 2) (fun r => q ^ (r - 1)) (stackingPhysicalHeightOffset n m v z) |Real.log τ|
      let a := stackingPhysicalAngle n m v z
      let u := stackingSheetField (m + 2) (stackingHeightSourceCount n) a (stackingPhysicalWaist n m v q τ z) β
      ∀ i, 0 < i ∧ i < m + 2 → ∀ j k, k = i ∨ k = i + 1 → ∀ s : ℝ, Real.sqrt τ / 4 ≤ s → s ≤ 8 * Real.sqrt τ →
        let θ := Real.Angle.toReal (a i j)
        RingJets true 3 (C * (τ * |Real.log τ|)) (fun w => u k (cylinderPoint T₀ (markPoint (4 / 5) θ (s • w)))) ∧
        RingJets true 3 (C * (τ * |Real.log τ|)) fun w => u k (cylinderPoint T₀ (markPoint (4 / 5) θ (s • w))) / halfLength (4 / 5) θ (s • w) := by
  obtain ⟨C₁, hC₁, bound⟩ := wall_height_bound
  obtain ⟨r₁, C₂, hr₁, hC₂, len⟩ := length_jets_on stackBox_compact stackBox_range (e := fun t => t⁻¹) fun t ht => contDiffAt_inv ℝ ht
  obtain ⟨L, hL, sizes⟩ := stack_sizes n m
  let C₀ := C₁ * (16 * L)
  have hC₀ : 0 < C₀ := by positivity
  let C₃ := 216 * C₀
  have hC₃ : 0 < C₃ := by positivity
  refine ⟨8 * C₃ * (C₂ + 1), by positivity, ?_⟩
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
  have h1 : ContDiffOn ℝ 3 hh D := p1.add p3
  have cD (x) (hx : x ∈ D) : ContDiffAt ℝ 3 f₁ x ∧ ContDiffAt ℝ 3 f₂ x := by
    have gen {J : Type} [Fintype J] (b : ℝ) (v w : J → ℝ) {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ ≤ 1) (hx : (T₀ + r * x.1, θ + r * x.2) ∈ wallRegion v ρ) :
        ContDiffAt ℝ 3 (fun x : ℝ × ℝ => wallField b v w (T₀ + r * x.1, θ + r * x.2)) x := by
      obtain ⟨_, _, jets⟩ := wallField_jets 0
      have hf : ContDiffAt ℝ 3 (wallField b v w) (T₀ + r * x.1, θ + r * x.2) := (jets b v w h0 h1 _ hx).1.of_le (WithTop.coe_le_coe.mpr (le_top : ((3 : ℕ) : ℕ∞) ≤ ⊤))
      exact ContDiffAt.comp x (g := wallField b v w) (f := fun x : ℝ × ℝ => (T₀ + r * x.1, θ + r * x.2)) hf (by fun_prop)
    exact ⟨gen _ _ _ one_pos le_rfl ⟨(reg x hx).1, fun j => j.elim0⟩, gen _ _ _ hr r1 (reg x hx)⟩
  have h2 : ∀ k ≤ 3, ∀ x ∈ D, ‖iteratedFDeriv ℝ k hh x‖ ≤ C₀ * (τ * |Real.log τ|) := fun k' hk' x hx => by
    have cj : (k' : WithTop ℕ∞) ≤ 3 := by exact_mod_cast hk'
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
  have cg : ContDiffOn ℝ 3 g (unitRing true) := h1.comp Λ.contDiff.contDiffOn mΛ
  have bg : ∀ k ≤ 3, ∀ w ∈ unitRing true, ‖iteratedFDerivWithin ℝ k g (unitRing true) w‖ ≤ C₃ * (τ * |Real.log τ|) := by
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
    have p6 : ‖Λ‖ ^ k ≤ 216 := (pow_le_pow_left₀ (norm_nonneg _) nΛ k).trans ((pow_le_pow_right₀ (by norm_num) hk).trans (by norm_num))
    calc _ ≤ C₀ * (τ * |Real.log τ|) * 216 := mul_le_mul (h2 k hk _ (sD mw)) p6 (by positivity) (by positivity)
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
  have pr := within_mul (unitRing_unique true) T0' hC₂ cg l1 bg l2
  have ef : EqOn (fun w => u k (cylinderPoint T₀ (markPoint (4 / 5) θ (s • w))) / halfLength (4 / 5) θ (s • w)) (fun w => g w * (halfLength (4 / 5) θ (s • w))⁻¹) (unitRing true) :=
    fun w hw => by change _ / _ = _ * _; rw [eg w hw, div_eq_mul_inv]
  refine ⟨⟨cg.congr eg, fun k hk w hw => ?_⟩, (cg.mul l1).congr ef, fun k hk w hw => ?_⟩
  · rw [iteratedFDerivWithin_congr eg hw]
    refine (bg k hk w hw).trans (mul_le_mul_of_nonneg_right ?_ T0)
    have : 0 ≤ C₃ * C₂ := by positivity
    linarith
  · rw [iteratedFDerivWithin_congr ef hw]
    refine (pr k hk w hw).trans ?_
    calc 8 * (C₃ * (τ * |Real.log τ|)) * C₂ = 8 * C₃ * C₂ * (τ * |Real.log τ|) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) (by positivity)


end Steklov.Realization.Analytic.Collar
