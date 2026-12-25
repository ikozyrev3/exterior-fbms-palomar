module

public import SteklovLean.Realization.Analytic.SheetMiddleLaplacian
public import SteklovLean.Realization.Analytic.SheetPieceEstimates
public import SteklovLean.Realization.Analytic.SheetTraceBound

@[expose] public section

/-! **Sizes and differences of `u`, `∂_t u`, `Δu` on the whole open sheet with holes**, from the height norm `M`. At a point `p` and a scale
`r ≤ 1` not larger than the distances to the centres, `r^k |D^k u| ≤ 4 M`, and for a second point at distance `d ≤ r/16` the differences are
at most `C M (d/r)^α`; on the end both have the factor `e^{-δt}`. -/
noncomputable section
open scoped NNReal Topology ContDiff
namespace Steklov.Realization.Analytic
open Holder Neck Set Filter
local instance localInstance_231a31a0_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

variable {ι : Type*}

/-- The geometry of the holes: radii `Sh j`, annuli up to `κ j`, the end `t ≥ S`; each centre is on the boundary or away from it. -/
structure SheetPieces (a S : ℝ) (τ c Sh κ : ι → ℝ) : Prop where
  hole_pos : ∀ j, 0 < Sh j
  gap : ∀ j, 2 * Sh j ≤ κ j
  le_one : ∀ j, κ j ≤ 1
  disjoint : ∀ i j, i ≠ j → ∀ p, holeDist (τ i) (c i) p ≤ κ i → κ j < holeDist (τ j) (c j) p
  top : ∀ j, τ j + 1 < S
  side : ∀ j, τ j = a ∨ a + 1 ≤ τ j
  left : a < S

/-- The interior points of the sheet outside the closed holes. -/
def openSheet (a : ℝ) (τ c Sh : ι → ℝ) : Set (ℝ × ℝ) := {p | a < p.1 ∧ ∀ j, Sh j < holeDist (τ j) (c j) p}

/-- A height of norm at most `M` that is `C²` on the open sheet. -/
structure IsSheetHeight (α : ℝ≥0) (δ a S : ℝ) (τ c Sh κ : ι → ℝ) (u : ℝ × ℝ → ℝ) (M : ℝ) : Prop where
  regular : ∀ p ∈ openSheet a τ c Sh, ContDiffAt ℝ 2 u p
  periodic : ∀ t θ, u (t, θ + 2 * Real.pi) = u (t, θ)
  bound : SheetHeightBound α δ a τ c Sh κ S u M

theorem JetClose.half {u : ℝ × ℝ → ℝ} {r B : ℝ} {p q : ℝ × ℝ} (hB : 0 ≤ B) (h : JetClose u (r / 2) B p q) : JetClose u r (4 * B) p q := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  exact ⟨by linarith, by linarith, by rw [div_pow] at h3; linarith, by linarith, fun i hi => by have := h5 i hi; rw [div_pow] at this; linarith⟩

theorem JetClose.refl {u : ℝ × ℝ → ℝ} {r B : ℝ} (hB : 0 ≤ B) (p : ℝ × ℝ) : JetClose u r B p p := by
  constructor <;> simp [hB]

theorem holeDist_sub_le (t0 c : ℝ) (p q : ℝ × ℝ) : holeDist t0 c p - 2 * dist p q ≤ holeDist t0 c q := by
  have h := holeDist_le_add t0 c p q
  have h1 : ‖(⟨q.1 - p.1, q.2 - p.2⟩ : ℂ)‖ ≤ 2 * dist p q := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    have h2 : |p.1 - q.1| ≤ dist p q := by rw [← Real.dist_eq]; exact le_max_left _ _
    have h3 : |p.2 - q.2| ≤ dist p q := by rw [← Real.dist_eq]; exact le_max_right _ _
    dsimp only
    rw [abs_sub_comm q.1, abs_sub_comm q.2]
    linarith
  linarith

theorem dist_le_of_mem_segment {p q x y : ℝ × ℝ} (hx : x ∈ segment ℝ p q) (hy : y ∈ segment ℝ p q) : dist x y ≤ dist p q := by
  have h1 {x : ℝ × ℝ} (hx : x ∈ segment ℝ p q) : dist x p ≤ dist p q ∧ dist x q ≤ dist p q :=
    ⟨(convex_closedBall p (dist p q)).segment_subset (Metric.mem_closedBall_self dist_nonneg) (by rw [Metric.mem_closedBall, dist_comm]) hx,
      (convex_closedBall q (dist p q)).segment_subset (by rw [Metric.mem_closedBall]) (Metric.mem_closedBall_self dist_nonneg) hx⟩
  have h2 := h1 hx
  have h3 := (convex_closedBall x (dist p q)).segment_subset (by rw [Metric.mem_closedBall, dist_comm]; exact h2.1)
    (by rw [Metric.mem_closedBall, dist_comm]; exact h2.2) hy
  rw [dist_comm]
  exact h3

/-- A continuous function takes the intermediate values on a segment. -/
theorem exists_mem_segment_eq {f : ℝ × ℝ → ℝ} (hf : Continuous f) {p q : ℝ × ℝ} {v : ℝ} (h1 : f p ≤ v) (h2 : v ≤ f q) :
    ∃ x ∈ segment ℝ p q, f x = v := by
  obtain ⟨x, hx, h⟩ := (convex_segment (𝕜 := ℝ) p q).isPreconnected.intermediate_value (left_mem_segment ℝ p q) (right_mem_segment ℝ p q)
    hf.continuousOn ⟨h1, h2⟩
  exact ⟨x, hx, h⟩

section
variable {α : ℝ≥0} {δ a S : ℝ} {τ c Sh κ : ι → ℝ} {u : ℝ × ℝ → ℝ} {M : ℝ}

/-- **Log-polar coordinates at a point near the centre `i`.** -/
theorem IsSheetHeight.chart (hP : SheetPieces a S τ c Sh κ) (hu : IsSheetHeight α δ a S τ c Sh κ u M) {i : ι} {p : ℝ × ℝ}
    (hp : p ∈ openSheet a τ c Sh) (hi : holeDist (τ i) (c i) p ≤ κ i) :
    ∃ (c' : ℝ) (D : Set (ℝ × ℝ)) (z : ℝ × ℝ), Convex ℝ D ∧ UniqueDiffOn ℝ D ∧ PatchC2Bound α D (fun z => u (centrePolar (τ i) c' z)) M ∧
      z ∈ D ∧ centrePolar (τ i) c' z = p ∧ Real.exp (-z.1) = holeDist (τ i) (c i) p ∧
      ∀ p' ∈ openSheet a τ c Sh, holeDist (τ i) (c i) p' ≤ κ i → ∀ z', centrePolar (τ i) c' z' = p' → dist z z' ≤ 3 / 4 → z' ∈ D := by
  have hS := hP.hole_pos i
  have hκ1 := hP.le_one i
  have hκ : Sh i < κ i := by linarith [hP.gap i]
  have hκ0 := hS.trans hκ
  have hlt : -Real.log (κ i) < -Real.log (Sh i) := neg_lt_neg (Real.log_lt_log hS hκ)
  obtain ⟨n, hn1, hn2⟩ := exists_centre_image (τ i) (c i) p
  set c' := c i + n * (2 * Real.pi) with hc'
  have hshift (z : ℝ × ℝ) : u (centrePolar (τ i) (c i) z) = u (centrePolar (τ i) c' z) := by
    have hper : Function.Periodic (fun θ => u ((centrePolar (τ i) (c i) z).1, θ)) (2 * Real.pi) := fun θ => hu.periodic _ θ
    have h1 := hper.int_mul n (centrePolar (τ i) (c i) z).2
    have e : centrePolar (τ i) c' z = ((centrePolar (τ i) (c i) z).1, (centrePolar (τ i) (c i) z).2 + n * (2 * Real.pi)) := by
      refine Prod.ext rfl ?_
      simp only [centrePolar, hc']
      ring
    rw [e, h1]
  set w : ℝ × ℝ := (p.1 - τ i, p.2 - c') with hw
  have hd : √(w.1 ^ 2 + w.2 ^ 2) = holeDist (τ i) (c i) p := hn2.symm
  have hpos : 0 < √(w.1 ^ 2 + w.2 ^ 2) := by rw [hd]; exact hS.trans (hp.2 i)
  have hz1 : centrePolar (τ i) c' (logPolar w) = p := by
    rw [centrePolar_logPolar _ _ hpos]
    exact Prod.ext (by simp [hw]) (by simp [hw])
  have hz2 : Real.exp (-(logPolar w).1) = holeDist (τ i) (c i) p := by rw [exp_logPolar hpos, hd]
  have strip {z : ℝ × ℝ} (h1 : Sh i ≤ Real.exp (-z.1)) (h2 : Real.exp (-z.1) ≤ κ i) : -Real.log (κ i) ≤ z.1 ∧ z.1 ≤ -Real.log (Sh i) := by
    have h3 := (Real.log_le_iff_le_exp hS).mpr h1
    have h4 := (Real.le_log_iff_exp_le hκ0).mpr h2
    exact ⟨by linarith, by linarith⟩
  have hzs := strip (z := logPolar w) (by rw [hz2]; exact (hp.2 i).le) (by rw [hz2]; exact hi)
  -- a nearby point of the same branch
  have near {p' : ℝ × ℝ} (hp' : p' ∈ openSheet a τ c Sh) (hi' : holeDist (τ i) (c i) p' ≤ κ i) {z' : ℝ × ℝ}
      (hz' : centrePolar (τ i) c' z' = p') (hdz : dist (logPolar w) z' ≤ 3 / 4) : -Real.log (κ i) ≤ z'.1 ∧ z'.1 ≤ -Real.log (Sh i) := by
    have h1 : |(logPolar w).1 - z'.1| ≤ 3 / 4 := (by rw [← Real.dist_eq]; exact le_max_left _ _ : _ ≤ dist (logPolar w) z').trans hdz
    have hE := Real.exp_pos (-z'.1)
    have h2 : Real.exp (-z'.1) < 3 := by
      have h3 : Real.exp (-z'.1) ≤ Real.exp 1 * Real.exp (-(logPolar w).1) := by
        rw [← Real.exp_add]
        exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp h1).2])
      rw [hz2] at h3
      have h4 := Real.exp_one_lt_d9
      nlinarith [Real.exp_pos 1]
    have h5 : holeDist (τ i) (c i) p' = Real.exp (-z'.1) := by
      have e1 : p'.1 - τ i = Real.exp (-z'.1) * Real.cos z'.2 := by rw [← hz']; simp [centrePolar]
      have e2 : p'.2 - c' = Real.exp (-z'.1) * Real.sin z'.2 := by rw [← hz']; simp [centrePolar]
      rw [← holeDist_centre_shift (τ i) (c i) n, ← hc', holeDist_of_abs_lt, e1, e2, polar_radius hE.le]
      rw [e2, abs_mul, abs_of_pos hE]
      exact ((mul_le_of_le_one_right hE.le (Real.abs_sin_le_one _)).trans_lt h2).trans Real.pi_gt_three
    exact strip (by rw [← h5]; exact (hp'.2 i).le) (by rw [← h5]; exact hi')
  rcases hP.side i with hsd | hsd
  · -- a half centre
    have ha {z : ℝ × ℝ} (hz : 0 ≤ Real.cos z.2) : a ≤ (centrePolar (τ i) (c i) z).1 := by
      rw [← hsd]
      exact le_add_of_nonneg_right (mul_nonneg (Real.exp_pos _).le hz)
    have hsplit : halfStrip (-Real.log (κ i)) (-Real.log (Sh i)) = Icc (-Real.log (κ i)) (-Real.log (Sh i)) ×ˢ Icc (-(Real.pi / 2)) (Real.pi / 2) := by
      ext z
      simp only [halfStrip, mem_setOf_eq, mem_prod, mem_Icc]
    have harg : (logPolar w).2 ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) := by
      have h1 : 0 ≤ (⟨w.1, w.2⟩ : ℂ).re := by change 0 ≤ p.1 - τ i; rw [hsd]; linarith [hp.1]
      exact abs_le.mp (Complex.abs_arg_le_pi_div_two_iff.mpr h1)
    refine ⟨c', halfStrip (-Real.log (κ i)) (-Real.log (Sh i)), logPolar w, ?_, ?_, ?_, ⟨hzs, harg⟩, hz1, hz2, fun p' hp' hi' z' hz' hdz => ?_⟩
    · rw [hsplit]
      exact (convex_Icc _ _).prod (convex_Icc _ _)
    · rw [hsplit]
      exact (uniqueDiffOn_Icc hlt).prod (uniqueDiffOn_Icc (by linarith [Real.pi_pos]))
    · exact ((hu.bound.1 i).restrict fun z hz => ⟨ha (Real.cos_nonneg_of_mem_Icc hz.2), exp_mem_of_strip hS hκ0 hz.1.1 hz.1.2⟩).congr
        fun z _ => hshift z
    · refine ⟨near hp' hi' hz' hdz, ?_⟩
      have h1 : |(logPolar w).2 - z'.2| ≤ 3 / 4 := (by rw [← Real.dist_eq]; exact le_max_right _ _ : _ ≤ dist (logPolar w) z').trans hdz
      have h2 : 0 < Real.cos z'.2 := by
        have h3 : τ i < τ i + Real.exp (-z'.1) * Real.cos z'.2 := by
          have h4 := hp'.1
          rw [← hz', ← hsd] at h4
          exact h4
        exact (mul_pos_iff_of_pos_left (Real.exp_pos (-z'.1))).mp (by linarith)
      have h3 := abs_le.mp h1
      have hπ := Real.pi_gt_three
      constructor
      · by_contra hcon
        push Not at hcon
        have := Real.cos_nonpos_of_pi_div_two_le_of_le (x := -z'.2) (by linarith) (by linarith [harg.1])
        rw [Real.cos_neg] at this
        linarith
      · by_contra hcon
        push Not at hcon
        have := Real.cos_nonpos_of_pi_div_two_le_of_le (x := z'.2) hcon.le (by linarith [harg.2])
        linarith
  · -- a full centre
    have ha {z : ℝ × ℝ} (hz : Real.exp (-z.1) ≤ κ i) : a ≤ (centrePolar (τ i) (c i) z).1 := by
      change a ≤ τ i + Real.exp (-z.1) * Real.cos z.2
      nlinarith [Real.exp_pos (-z.1), Real.neg_one_le_cos z.2]
    have hsplit : fullStrip (-Real.log (κ i)) (-Real.log (Sh i)) = Icc (-Real.log (κ i)) (-Real.log (Sh i)) ×ˢ univ := by
      ext z
      simp [fullStrip]
    refine ⟨c', fullStrip (-Real.log (κ i)) (-Real.log (Sh i)), logPolar w, ?_, uniqueDiffOn_fullStrip hlt, ?_, hzs, hz1, hz2,
      fun p' hp' hi' z' hz' hdz => near hp' hi' hz' hdz⟩
    · rw [hsplit]
      exact (convex_Icc _ _).prod convex_univ
    · exact ((hu.bound.1 i).restrict fun z hz => by
        have h1 := exp_mem_of_strip hS hκ0 hz.1 hz.2
        exact ⟨ha h1.2, h1⟩).congr fun z _ => hshift z

/-- The scale `r` at the point `p`. -/
structure IsScaleAt (τ c : ι → ℝ) (r : ℝ) (p : ℝ × ℝ) : Prop where
  pos : 0 < r
  le_one : r ≤ 1
  le_dist : ∀ j, r ≤ holeDist (τ j) (c j) p

/-- **Sizes on `t ≤ S`.** -/
theorem IsSheetHeight.size [Finite ι] (hα : 0 < (α : ℝ)) (hP : SheetPieces a S τ c Sh κ) (hu : IsSheetHeight α δ a S τ c Sh κ u M) {p : ℝ × ℝ}
    (hp : p ∈ openSheet a τ c Sh) (hpS : p.1 ≤ S) {r : ℝ} (hr : IsScaleAt τ c r p) : |u p| ≤ M ∧
    (∀ i : Fin 6, 1 ≤ i.val → i.val ≤ 2 → r * |smoothJet u i p| ≤ 4 * M) ∧ ∀ i : Fin 6, 3 ≤ i.val → r ^ 2 * |smoothJet u i p| ≤ 4 * M := by
  have hC := hu.regular p hp
  by_cases hi : ∃ i, holeDist (τ i) (c i) p ≤ κ i
  · obtain ⟨i, hi⟩ := hi
    obtain ⟨c', D, z, -, hD, hb, hz, rfl, he, -⟩ := hu.chart hP hp hi
    obtain ⟨h0, h1, h2⟩ := annulus_size hD hb hz hC
    have hM : 0 ≤ M := (abs_nonneg _).trans h0
    have hle : r ≤ Real.exp (-z.1) := by rw [he]; exact hr.le_dist i
    exact ⟨h0, fun i hi hi' => (mul_le_mul_of_nonneg_right hle (abs_nonneg _)).trans ((h1 i hi hi').trans (by linarith)),
      fun i hi => (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr.pos.le hle 2) (abs_nonneg _)).trans (h2 i hi)⟩
  · push Not at hi
    have h0 := (middle_laplacian_holder hα (fun j => by linarith [hP.hole_pos j, hP.gap j]) hP.le_one hP.top hP.disjoint hu.bound.2.1
      ⟨hp.1.le, hpS, fun j => (hi j).le⟩ hp.1 hC).1
    have hM : 0 ≤ M := (abs_nonneg _).trans (h0 0)
    have key {k x : ℝ} (hk : k ≤ 1) (hx : |x| ≤ M) : k * |x| ≤ 4 * M := (mul_le_of_le_one_left (abs_nonneg _) hk).trans (by linarith)
    exact ⟨h0 0, fun i _ _ => key hr.le_one (h0 i), fun i _ => key (pow_le_one₀ hr.pos.le hr.le_one) (h0 i)⟩

variable [Finite ι] (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) ≤ 1) (hM : 0 ≤ M) (hP : SheetPieces a S τ c Sh κ) (hu : IsSheetHeight α δ a S τ c Sh κ u M)
include hα hα1 hM hP hu

omit [Finite ι] hα in
/-- Two points in the same annulus. -/
theorem IsSheetHeight.close_annulus {i : ι} {p p' : ℝ × ℝ} (hp : p ∈ openSheet a τ c Sh) (hp' : p' ∈ openSheet a τ c Sh)
    (hi : holeDist (τ i) (c i) p ≤ κ i) (hi' : holeDist (τ i) (c i) p' ≤ κ i) {r : ℝ} (hr : IsScaleAt τ c r p) (hd : 4 * dist p p' ≤ r) :
    JetClose u r (102 * M * (dist p p' / r) ^ (α : ℝ)) p p' := by
  obtain ⟨c', D, z, hconv, hD, hb, hz, rfl, he, hn⟩ := hu.chart hP hp hi
  have hle : r ≤ Real.exp (-z.1) := by rw [he]; exact hr.le_dist i
  refine ((annulus_jetClose hα1 hM hD hconv hb hz (hu.regular _ hp) (hu.regular _ hp') (hd.trans hle) (hn p' hp' hi')).scale hr.pos.le hle).mono ?_
  have h1 : dist (centrePolar (τ i) c' z) p' / Real.exp (-z.1) ≤ dist (centrePolar (τ i) c' z) p' / r := div_le_div_of_nonneg_left dist_nonneg hr.pos hle
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (div_nonneg dist_nonneg (Real.exp_pos _).le) h1 α.coe_nonneg) (by positivity)

/-- Two points of the middle part. -/
theorem IsSheetHeight.close_middle {p p' : ℝ × ℝ} (hp : p ∈ middlePart a S τ c κ) (hp' : p' ∈ middlePart a S τ c κ) (ha : a < p.1) (ha' : a < p'.1)
    {r : ℝ} (hr : IsScaleAt τ c r p) (hd : 8 * dist p p' ≤ r) : JetClose u r (16 * M * (dist p p' / r) ^ (α : ℝ)) p p' := by
  have hr0 := hr.pos
  have hd0 : 0 ≤ dist p p' := dist_nonneg
  have hSκ (j) : Sh j < κ j := by linarith [hP.hole_pos j, hP.gap j]
  have hop : p ∈ openSheet a τ c Sh := ⟨ha, fun j => (hSκ j).trans_le (hp.2.2 j)⟩
  have hop' : p' ∈ openSheet a τ c Sh := ⟨ha', fun j => (hSκ j).trans_le (hp'.2.2 j)⟩
  have hseg (y : ℝ × ℝ) (hy : y ∈ segment ℝ p p') : y ∈ openSheet a τ c Sh ∧ y.1 ≤ S ∧ IsScaleAt τ c (3 / 4 * r) y := by
    have h1 : dist p y ≤ dist p p' := dist_le_of_mem_segment (left_mem_segment ℝ p p') hy
    have h2 (j) := holeDist_sub_le (τ j) (c j) p y
    have h3 : a < y.1 := ((convex_Ioi a).linear_preimage (LinearMap.fst ℝ ℝ ℝ)).segment_subset (x := p) (y := p') ha ha' hy
    have h4 : y.1 ≤ S := ((convex_Iic S).linear_preimage (LinearMap.fst ℝ ℝ ℝ)).segment_subset (x := p) (y := p') hp.2.1 hp'.2.1 hy
    refine ⟨⟨h3, fun j => ?_⟩, h4, by linarith, by linarith [hr.le_one], fun j => ?_⟩
    · linarith [h2 j, hr.le_dist j, hp.2.2 j, hP.gap j, hP.hole_pos j]
    · linarith [h2 j, hr.le_dist j]
  have hs (y : ℝ × ℝ) (hy : y ∈ segment ℝ p p') := hu.size hα hP (hseg y hy).1 (hseg y hy).2.1 (hseg y hy).2.2
  have hC (y : ℝ × ℝ) (hy : y ∈ segment ℝ p p') := smoothJet_hasFDerivAt (hu.regular y (hseg y hy).1)
  have b1 (i : Fin 6) (hi : 1 ≤ i.val) (hi' : i.val ≤ 2) (y : ℝ × ℝ) (hy : y ∈ segment ℝ p p') : |smoothJet u i y| ≤ 6 * M / r := by
    rw [le_div_iff₀ hr0]
    linarith [(hs y hy).2.1 i hi hi']
  have b2 (i : Fin 6) (hi : 3 ≤ i.val) (y : ℝ × ℝ) (hy : y ∈ segment ℝ p p') : |smoothJet u i y| ≤ 8 * M / r ^ 2 := by
    rw [le_div_iff₀ (pow_pos hr0 2)]
    have := (hs y hy).2.2 i hi
    rw [mul_pow] at this
    linarith
  have hX : dist p p' / r ≤ (dist p p' / r) ^ (α : ℝ) := le_rpow_of_le_one (div_nonneg hd0 hr0.le) (by rw [div_le_one hr0]; linarith) hα1
  have hMX := mul_le_mul_of_nonneg_left hX hM
  have m20 {x : ℝ} (hx : x ≤ 16 * (M * (dist p p' / r))) : x ≤ 20 * (16 * M * (dist p p' / r) ^ (α : ℝ)) := by
    linarith [mul_nonneg hM (Real.rpow_nonneg (div_nonneg hd0 hr0.le) (α : ℝ))]
  refine ⟨?_, ?_, ?_, ?_, fun i hi => ?_⟩
  rotate_right 2
  · have h1 := jet_segment_le (i := 2) (fun y hy => (hC y hy).2.2) (b2 4 (by decide)) (b2 5 (by decide))
    refine m20 ((mul_le_mul_of_nonneg_left h1 hr0.le).trans (le_of_eq ?_))
    field_simp
    ring
  · have h1 := middle_second_holder hα (fun j => (hP.hole_pos j).trans (hSκ j)) hP.le_one hP.top hP.disjoint hu.bound.2.1 hp ha
      (hu.regular p hop) hp' ha' (hu.regular p' hop') hi
    have h2 : dist p p' ≤ dist p p' / r := le_div_self hd0 hr0 hr.le_one
    have h4 := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hd0 h2 α.coe_nonneg) hM
    exact ((mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hr0.le hr.le_one)).trans h1).trans (by
      linarith [mul_nonneg hM (Real.rpow_nonneg hd0 (α : ℝ))])
  · have h1 := jet_segment_le (i := 0) (fun y hy => (hC y hy).1) (b1 1 (by decide) (by decide)) (b1 2 (by decide) (by decide))
    refine h1.trans ?_
    have e : 2 * (6 * M / r) * dist p p' = 12 * (M * (dist p p' / r)) := by ring
    rw [e]
    nlinarith [mul_nonneg hM (div_nonneg hd0 hr0.le)]
  · have h1 := jet_segment_le (i := 1) (fun y hy => (hC y hy).2.1) (b2 3 (by decide)) (b2 4 (by decide))
    refine (mul_le_mul_of_nonneg_left h1 hr0.le).trans ?_
    have e : r * (2 * (8 * M / r ^ 2) * dist p p') = 16 * (M * (dist p p' / r)) := by field_simp; ring
    rw [e]
    linarith
  · have h1 := (middle_laplacian_holder hα (fun j => (hP.hole_pos j).trans (hSκ j)) hP.le_one hP.top hP.disjoint hu.bound.2.1 hp ha
      (hu.regular p hop)).2 p' hp' ha' (hu.regular p' hop')
    have h2 : dist p p' ≤ dist p p' / r := le_div_self hd0 hr0 hr.le_one
    have h3 := Real.rpow_le_rpow hd0 h2 α.coe_nonneg
    have h4 := mul_le_mul_of_nonneg_left h3 hM
    have h5 : r ^ 2 ≤ 1 := pow_le_one₀ hr0.le hr.le_one
    exact ((mul_le_of_le_one_left (abs_nonneg _) h5).trans h1).trans (by nlinarith [mul_nonneg hM (Real.rpow_nonneg hd0 (α : ℝ))])

omit hα [Finite ι] in
/-- Two points of the end. -/
theorem IsSheetHeight.close_end (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) {p p' : ℝ × ℝ} (hp : S ≤ p.1) (hp' : S ≤ p'.1) {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1)
    (hd : dist p p' ≤ r) : JetClose u r (Real.exp (-δ * p.1) * (24 * M) * (dist p p' / r) ^ (α : ℝ)) p p' := by
  have hd0 : 0 ≤ dist p p' := dist_nonneg
  have hop (y : ℝ × ℝ) (hy : S ≤ y.1) : y ∈ openSheet a τ c Sh := ⟨hP.left.trans_le hy, fun j => by
    have := (le_abs_self _).trans (height_le_holeDist (τ j) (c j) y)
    linarith [hP.top j, hP.le_one j, hP.gap j, hP.hole_pos j]⟩
  obtain ⟨-, -, l, w, -, hw, hbw⟩ := hu.bound
  have hE {y : ℝ × ℝ} (hy : S ≤ y.1) := end_bounds hα1 hδ hδ1 hM hw hbw hy (hu.regular y (hop y hy))
  have hseg (y : ℝ × ℝ) (hy : y ∈ segment ℝ p p') : S ≤ y.1 :=
    ((convex_Ici S).linear_preimage (LinearMap.fst ℝ ℝ ℝ)).segment_subset (x := p) (y := p') hp hp' hy
  have hEp := Real.exp_pos (-δ * p.1)
  have hC (y : ℝ × ℝ) (hy : y ∈ segment ℝ p p') := smoothJet_hasFDerivAt (hu.regular y (hop y (hseg y hy)))
  have b (i : Fin 6) (hi : 1 ≤ i.val) (y : ℝ × ℝ) (hy : y ∈ segment ℝ p p') : |smoothJet u i y| ≤ Real.exp (-δ * p.1) * (12 * M) := by
    refine ((hE (hseg y hy)).2.1 i hi).trans ?_
    have h1 : |p.1 - y.1| ≤ 1 := by
      have h2 : |p.1 - y.1| ≤ dist p y := by rw [← Real.dist_eq]; exact le_max_left _ _
      exact h2.trans ((dist_le_of_mem_segment (left_mem_segment ℝ p p') hy).trans (hd.trans hr1))
    have h2 : Real.exp (-δ * y.1) ≤ Real.exp (-δ * p.1) * 3 := by
      have h3 : Real.exp (-δ * y.1) ≤ Real.exp (-δ * p.1 + 1) := Real.exp_le_exp.mpr (by nlinarith [(abs_le.mp h1).2])
      rw [Real.exp_add] at h3
      exact h3.trans (mul_le_mul_of_nonneg_left (by linarith [Real.exp_one_lt_d9]) hEp.le)
    calc _ ≤ Real.exp (-δ * p.1) * 3 * (4 * M) := mul_le_mul_of_nonneg_right h2 (by linarith)
      _ = _ := by ring
  have h2 : dist p p' ≤ dist p p' / r := le_div_self hd0 hr0 hr1
  have h3 := Real.rpow_le_rpow hd0 h2 α.coe_nonneg
  have hle := le_rpow_of_le_one hd0 (hd.trans hr1) hα1
  set X := (dist p p' / r) ^ (α : ℝ)
  have hEM : 0 ≤ Real.exp (-δ * p.1) * M := mul_nonneg hEp.le hM
  have hkey {x : ℝ} {k : ℝ} (hk : k ≤ 1) (hx : |x| ≤ 2 * (Real.exp (-δ * p.1) * (12 * M)) * dist p p') :
      k * |x| ≤ Real.exp (-δ * p.1) * (24 * M) * X := by
    refine (mul_le_of_le_one_left (abs_nonneg _) hk).trans (hx.trans ?_)
    linarith [mul_le_mul_of_nonneg_left (hle.trans h3) hEM]
  refine ⟨?_, hkey hr1 (jet_segment_le (i := 1) (fun y hy => (hC y hy).2.1) (b 3 (by decide)) (b 4 (by decide))), ?_, ?_, fun i hi => ?_⟩
  rotate_right 2
  · refine (hkey hr1 (jet_segment_le (i := 2) (fun y hy => (hC y hy).2.2) (b 4 (by decide)) (b 5 (by decide)))).trans ?_
    linarith [mul_nonneg hEM ((Real.rpow_nonneg hd0 _).trans h3)]
  · refine (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hr0.le hr1)).trans
      ((end_second_holder hα1 hδ hδ1 hM hw hbw hp (hu.regular p (hop p hp)) hp' (hu.regular p' (hop p' hp')) (hd.trans hr1) hi).trans ?_)
    linarith [mul_le_mul_of_nonneg_left h3 hEM, mul_nonneg hEM (Real.rpow_nonneg hd0 (α : ℝ))]
  · have := hkey le_rfl (jet_segment_le (i := 0) (fun y hy => (hC y hy).1) (b 1 (by decide)) (b 2 (by decide)))
    rwa [one_mul] at this
  · refine (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hr0.le hr1)).trans (((hE hp).2.2 p' hp' (hu.regular p' (hop p' hp')) (hd.trans hr1)).trans ?_)
    linarith [mul_le_mul_of_nonneg_left h3 hEM, mul_nonneg hEM (Real.rpow_nonneg hd0 (α : ℝ))]

omit [Finite ι] hα in
/-- From a point to the middle part, along the segment to `p'`. -/
theorem IsSheetHeight.to_middle (hS : 0 ≤ S) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) {p p' : ℝ × ℝ} (hp : p ∈ openSheet a τ c Sh) (hp' : p' ∈ openSheet a τ c Sh)
    (hend : p.1 < S ∨ p'.1 < S) (hann : ∀ i, holeDist (τ i) (c i) p ≤ κ i → κ i < holeDist (τ i) (c i) p') {r : ℝ} (hr : IsScaleAt τ c r p)
    (hd : 4 * dist p p' ≤ r) : ∃ x ∈ segment ℝ p p', x ∈ middlePart a S τ c κ ∧ a < x.1 ∧ JetClose u r (102 * M * (dist p p' / r) ^ (α : ℝ)) p x := by
  have hr0 := hr.pos
  have hd0 : 0 ≤ dist p p' := dist_nonneg
  have hSκ (j) : Sh j < κ j := by linarith [hP.hole_pos j, hP.gap j]
  have hax (x : ℝ × ℝ) (hx : x ∈ segment ℝ p p') : a < x.1 :=
    ((convex_Ioi a).linear_preimage (LinearMap.fst ℝ ℝ ℝ)).segment_subset (x := p) (y := p') hp.1 hp'.1 hx
  have hdx (x : ℝ × ℝ) (hx : x ∈ segment ℝ p p') : dist p x ≤ dist p p' := dist_le_of_mem_segment (left_mem_segment ℝ p p') hx
  have hpow (x : ℝ × ℝ) (hx : x ∈ segment ℝ p p') : (dist p x / r) ^ (α : ℝ) ≤ (dist p p' / r) ^ (α : ℝ) :=
    Real.rpow_le_rpow (div_nonneg dist_nonneg hr0.le) (div_le_div_of_nonneg_right (hdx x hx) hr0.le) α.coe_nonneg
  by_cases hi : ∃ i, holeDist (τ i) (c i) p ≤ κ i
  · obtain ⟨i, hi⟩ := hi
    obtain ⟨x, hx, hxi⟩ := exists_mem_segment_eq (continuous_holeDist (τ i) (c i)) hi (hann i hi).le
    have hall (j) : κ j ≤ holeDist (τ j) (c j) x := by
      by_cases hij : i = j
      · subst hij
        exact hxi.ge
      · exact (hP.disjoint i j hij x hxi.le).le
    have hxS : x.1 ≤ S := by
      have := (le_abs_self _).trans (height_le_holeDist (τ i) (c i) x)
      linarith [hP.top i, hP.le_one i]
    exact ⟨x, hx, ⟨(hax x hx).le, hxS, hall⟩, hax x hx, (hu.close_annulus hα1 hM hP hp ⟨hax x hx, fun j => (hSκ j).trans_le (hall j)⟩ hi hxi.le hr
      (by linarith [hdx x hx])).mono (mul_le_mul_of_nonneg_left (hpow x hx) (by positivity))⟩
  · push Not at hi
    rcases le_or_gt p.1 S with hpS | hpS
    · exact ⟨p, left_mem_segment ℝ p p', ⟨hp.1.le, hpS, fun j => (hi j).le⟩, hp.1,
        JetClose.refl (mul_nonneg (by positivity) (Real.rpow_nonneg (div_nonneg hd0 hr0.le) _)) p⟩
    · have hp'S : p'.1 < S := hend.resolve_left (not_lt.mpr hpS.le)
      obtain ⟨x, hx, hxS⟩ := exists_mem_segment_eq continuous_fst hp'S.le hpS.le
      rw [segment_symm] at hx
      refine ⟨x, hx, ⟨(hax x hx).le, hxS.le, fun j => ?_⟩, hax x hx, (hu.close_end hα1 hM hP hδ hδ1 hpS.le hxS.ge hr0 hr.le_one
        (by linarith [hdx x hx])).mono ?_⟩
      · have := (le_abs_self _).trans (height_le_holeDist (τ j) (c j) x)
        linarith [hP.top j, hP.le_one j]
      · have h1 : Real.exp (-δ * p.1) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
        have h2 : Real.exp (-δ * p.1) * (24 * M) ≤ 102 * M := (mul_le_of_le_one_left (by linarith) h1).trans (by linarith)
        exact mul_le_mul h2 (hpow x hx) (Real.rpow_nonneg (div_nonneg dist_nonneg hr0.le) _) (by linarith)

/-- **Differences on the whole sheet, away from the end.** -/
theorem IsSheetHeight.close (hS : 0 ≤ S) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) {p p' : ℝ × ℝ} (hp : p ∈ openSheet a τ c Sh) (hp' : p' ∈ openSheet a τ c Sh)
    (hend : p.1 < S ∨ p'.1 < S) {r : ℝ} (hr : IsScaleAt τ c r p) (hd : 16 * dist p p' ≤ r) :
    JetClose u r (1360 * M * (dist p p' / r) ^ (α : ℝ)) p p' := by
  have hr0 := hr.pos
  have hd0 : 0 ≤ dist p p' := dist_nonneg
  have hX0 : 0 ≤ (dist p p' / r) ^ (α : ℝ) := Real.rpow_nonneg (div_nonneg hd0 hr0.le) _
  have hMX := mul_nonneg hM hX0
  by_cases hann : ∃ i, holeDist (τ i) (c i) p ≤ κ i ∧ holeDist (τ i) (c i) p' ≤ κ i
  · obtain ⟨i, h1, h2⟩ := hann
    exact (hu.close_annulus hα1 hM hP hp hp' h1 h2 hr (by linarith)).mono (by linarith)
  · push Not at hann
    have hsc (y : ℝ × ℝ) (hy : y ∈ segment ℝ p p') : IsScaleAt τ c (r / 2) y := ⟨by linarith, by linarith [hr.le_one], fun j => by
      have h1 := holeDist_sub_le (τ j) (c j) p y
      have h2 := dist_le_of_mem_segment (left_mem_segment ℝ p p') hy
      linarith [hr.le_dist j]⟩
    have hp's := right_mem_segment ℝ p p'
    obtain ⟨x, hx, hxm, hxa, h1⟩ := hu.to_middle hα1 hM hP hS hδ hδ1 hp hp' hend hann hr (by linarith)
    obtain ⟨y, hy, hym, hya, h2⟩ := hu.to_middle hα1 hM hP hS hδ hδ1 hp' hp hend.symm (fun i hi => by
      by_contra h
      exact absurd hi (not_le.mpr (hann i (not_lt.mp h)))) (hsc p' hp's) (by rw [dist_comm]; linarith)
    rw [segment_symm] at hy
    have hxy := dist_le_of_mem_segment hx hy
    have h3 := hu.close_middle hα hα1 hM hP hxm hym hxa hya (hsc x hx) (by linarith)
    have hpow {e : ℝ} (he0 : 0 ≤ e) (he : e ≤ dist p p') : (e / (r / 2)) ^ (α : ℝ) ≤ 2 * (dist p p' / r) ^ (α : ℝ) := by
      have h4 : e / (r / 2) ≤ 2 * (dist p p' / r) := by
        rw [div_div_eq_mul_div, mul_comm e 2, mul_div_assoc]
        exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right he hr0.le) zero_le_two
      refine (Real.rpow_le_rpow (by positivity) h4 α.coe_nonneg).trans ?_
      rw [Real.mul_rpow zero_le_two (div_nonneg hd0 hr0.le)]
      refine mul_le_mul_of_nonneg_right ?_ hX0
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hα1
    have hr2 : 0 ≤ r / 2 := by linarith
    have h4 := ((h1.scale hr2 (by linarith)).trans hr2 h3).trans hr2 h2.symm
    have q1 := mul_le_mul_of_nonneg_left (hpow dist_nonneg hxy) hM
    have q2 := mul_le_mul_of_nonneg_left (hpow (e := dist p' p) dist_nonneg (dist_comm p' p).le) hM
    exact (h4.mono (B' := 340 * M * (dist p p' / r) ^ (α : ℝ)) (by linarith)).half (by linarith) |>.mono (by linarith)
end


end Steklov.Realization.Analytic
