module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.MeasureTheory.Measure.Complex
public import SteklovLean.Realization.Analytic.FilledPhysicalEndCylinderMap
public import SteklovLean.Realization.Analytic.FilledReflectedDriftBound
public import SteklovLean.Realization.Analytic.Holder.SourceScaledHomogeneity

@[expose] public section

/-! For lem:lift: the strip bound for `r²` times the source of the correction, around the half centre
that carries the data. A strip of width `1/2` in `x = -log r` lies in one annulus `s ≤ |z| ≤ 2s`, where the
residual is known to be `O(R / s²)` in the norm scaled by `s`; points at distance `≥ 1/2` are handled by the
supremum. -/

noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set
local instance localInstance_a0825b70_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

theorem norm_source_le_of_real_bounds {X : Type*} [MetricSpace X] {α : ℝ≥0} (f : Source X α) {K : ℝ}
    (hK : 0 ≤ K) (h0 : ∀ x, |values f x| ≤ K)
    (h1 : ∀ x y, |values f x - values f y| ≤ K * dist x y ^ (α : ℝ)) : ‖f‖ ≤ K := by
  have hh : HolderWith ⟨K, hK⟩ α (values f) := holderWith_of_real_bound (values f) h1
  rw [norm_source_eq_max_nnHolderNorm]
  exact max_le ((BoundedContinuousFunction.norm_le hK).mpr h0) (by exact_mod_cast hh.nnholderNorm_le)

/-- Bounds on all strips of width `1/2` give a bound on a long strip, with a factor `4`. -/
theorem norm_restriction_strip_le_short {a : ℝ} {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1)
    (G : FilledCylinderSource a α) {L R K : ℝ} (hK : 0 ≤ K)
    (h : ∀ l, a ≤ l → ‖sourceRestriction (filledRadialStrip a l (l + 1 / 2)) G‖ ≤ K) :
    ‖sourceRestriction (filledRadialStrip a L R) G‖ ≤ 4 * K := by
  have hv (p : FilledCylinder a) : |values G p| ≤ K := by
    have hp : p ∈ filledRadialStrip a p.1.val (p.1.val + 1 / 2) := ⟨le_rfl, by linarith⟩
    exact (abs_values_le_norm (sourceRestriction _ G) ⟨p, hp⟩).trans (h _ p.1.property)
  have hd (p q : FilledCylinder a) (hpq : p.1.val ≤ q.1.val) :
      |values G p - values G q| ≤ 4 * K * dist p q ^ (α : ℝ) := by
    by_cases hc : q.1.val ≤ p.1.val + 1 / 2
    · have hb := values_holder_bound
        (sourceRestriction (filledRadialStrip a p.1.val (p.1.val + 1 / 2)) G)
        ⟨p, le_rfl, by linarith⟩ ⟨q, hpq, hc⟩
      have hb' : |values G p - values G q| ≤
          ‖sourceRestriction (filledRadialStrip a p.1.val (p.1.val + 1 / 2)) G‖ *
            dist p q ^ (α : ℝ) := hb
      have hn : 0 ≤ dist p q ^ (α : ℝ) := by positivity
      nlinarith [mul_le_mul_of_nonneg_right (h _ p.1.property) hn, mul_nonneg hK hn]
    · have h1 : 1 / 2 ≤ dist p q := by
        have : |p.1.val - q.1.val| ≤ dist p q := by
          rw [Prod.dist_eq, Subtype.dist_eq, Real.dist_eq]; exact le_max_left _ _
        rw [abs_sub_comm, abs_of_nonneg (by linarith)] at this
        linarith [not_le.mp hc]
      have h2 : (1 : ℝ) / 2 ≤ dist p q ^ (α : ℝ) := by
        calc (1 : ℝ) / 2 = (1 / 2 : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ ≤ (1 / 2 : ℝ) ^ (α : ℝ) :=
            Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hα1
          _ ≤ _ := Real.rpow_le_rpow (by norm_num) h1 α.coe_nonneg
      have h3 := abs_sub (values G p) (values G q)
      nlinarith [hv p, hv q, mul_le_mul_of_nonneg_left h2 hK]
  refine norm_source_le_of_real_bounds _ (by positivity) (fun p => ?_) (fun p q => ?_)
  · exact (hv p.val).trans (by linarith)
  · change |values G p.val - values G q.val| ≤ 4 * K * dist p.val q.val ^ (α : ℝ)
    rcases le_total p.val.1.val q.val.1.val with hpq | hpq
    · exact hd _ _ hpq
    · rw [abs_sub_comm, dist_comm]; exact hd _ _ hpq

/-- The bounds for the residual at every scale `s ≤ 1`, below and above the cut radius. -/
theorem residual_scale_bounds {α : ℝ≥0} {R M : ℝ} (hR : 0 < R) (q : Source ℂ α) (S : Set ℂ)
    (hglob : R ^ 2 * sourceScaledHolderNorm R q ≤ M)
    (hann : ∀ s : Icc R 1, sourceScaledHolderNorm s.val (s.val ^ 2 • sourceRestriction
      {z : ℂ | z ∈ S ∧ s.val ≤ ‖z‖ ∧ ‖z‖ ≤ 2 * s.val} q) ≤ M)
    {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) {z w : ℂ} (hz : z ∈ S) (hz1 : s ≤ ‖z‖) (hz2 : ‖z‖ ≤ 2 * s)
    (hw : w ∈ S) (hw1 : s ≤ ‖w‖) (hw2 : ‖w‖ ≤ 2 * s) :
    s ^ 2 * |values q z| ≤ M ∧
      s ^ 2 * (s ^ (α : ℝ) * |values q z - values q w|) ≤ M * dist z w ^ (α : ℝ) := by
  have key {t : ℝ} (ht : 0 < t) {X : Type} [MetricSpace X] (f : Source X α) (x y : X) :
      |values f x| ≤ sourceScaledHolderNorm t f ∧
        t ^ (α : ℝ) * |values f x - values f y| ≤ sourceScaledHolderNorm t f * dist x y ^ (α : ℝ) := by
    refine ⟨abs_values_le_sourceScaledHolderNorm ht.le f x, ?_⟩
    have h1 : |values f x - values f y| ≤ ‖quotient f‖ * dist x y ^ (α : ℝ) := by
      by_cases hxy : x = y
      · subst hxy
        rw [sub_self, abs_zero]
        positivity
      · have hd : 0 < dist x y ^ (α : ℝ) := Real.rpow_pos_of_pos (dist_pos.mpr hxy) _
        have hq := (quotient f).norm_coe_le_norm ⟨(x, y), hxy⟩
        rw [quotient_eq, Real.norm_eq_abs, abs_div, abs_of_pos hd, div_le_iff₀ hd] at hq
        exact hq
    have h2 : t ^ (α : ℝ) * ‖quotient f‖ ≤ sourceScaledHolderNorm t f := by
      rw [sourceScaledHolderNorm_eq]
      exact le_add_of_nonneg_left (norm_nonneg _)
    have hd : 0 ≤ dist x y ^ (α : ℝ) := by positivity
    calc t ^ (α : ℝ) * |values f x - values f y|
        ≤ t ^ (α : ℝ) * (‖quotient f‖ * dist x y ^ (α : ℝ)) := by gcongr
      _ = t ^ (α : ℝ) * ‖quotient f‖ * dist x y ^ (α : ℝ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h2 hd
  rcases le_total R s with hRs | hsR
  · have hb := hann ⟨s, hRs, hs1⟩
    obtain ⟨k1, k2⟩ := key hs (s ^ 2 • sourceRestriction
      {z : ℂ | z ∈ S ∧ s ≤ ‖z‖ ∧ ‖z‖ ≤ 2 * s} q) ⟨z, hz, hz1, hz2⟩ ⟨w, hw, hw1, hw2⟩
    change |s ^ 2 * values q z| ≤ _ at k1
    change s ^ (α : ℝ) * |s ^ 2 * values q z - s ^ 2 * values q w| ≤ _ * dist z w ^ (α : ℝ) at k2
    rw [abs_mul, abs_of_nonneg (sq_nonneg s)] at k1
    rw [← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg s)] at k2
    refine ⟨k1.trans hb, ?_⟩
    calc _ = s ^ (α : ℝ) * (s ^ 2 * |values q z - values q w|) := by ring
      _ ≤ _ := k2
      _ ≤ _ := mul_le_mul_of_nonneg_right hb (by positivity)
  · obtain ⟨k1, k2⟩ := key hR q z w
    have hsq : s ^ 2 ≤ R ^ 2 := by gcongr
    have hsα : s ^ (α : ℝ) ≤ R ^ (α : ℝ) := Real.rpow_le_rpow hs.le hsR α.coe_nonneg
    constructor
    · calc s ^ 2 * |values q z| ≤ R ^ 2 * sourceScaledHolderNorm R q := by gcongr
        _ ≤ M := hglob
    · calc s ^ 2 * (s ^ (α : ℝ) * |values q z - values q w|)
          ≤ R ^ 2 * (R ^ (α : ℝ) * |values q z - values q w|) := by gcongr
        _ ≤ R ^ 2 * (sourceScaledHolderNorm R q * dist z w ^ (α : ℝ)) := by gcongr
        _ = R ^ 2 * sourceScaledHolderNorm R q * dist z w ^ (α : ℝ) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hglob (by positivity)

/-- The physical point `k (|r cos φ|, r sin φ)`. -/
def foldedPhysicalPoint (k r φ : ℝ) : ℂ := ⟨k * |r * Real.cos φ|, k * (r * Real.sin φ)⟩

theorem norm_foldedPhysicalPoint {k r : ℝ} (hk : 0 ≤ k) (hr : 0 ≤ r) (φ : ℝ) :
    ‖foldedPhysicalPoint k r φ‖ = k * r := by
  have h : ‖foldedPhysicalPoint k r φ‖ ^ 2 = (k * r) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    change k * |r * Real.cos φ| * (k * |r * Real.cos φ|) + k * (r * Real.sin φ) * (k * (r * Real.sin φ)) = _
    linear_combination k ^ 2 * abs_mul_abs_self (r * Real.cos φ) + k ^ 2 * r ^ 2 * Real.sin_sq_add_cos_sq φ
  exact (pow_left_inj₀ (norm_nonneg _) (by positivity) (by norm_num)).mp h

/-- `e^{-x} c` for `x ≥ l`: differences are at most `e^{-l}` times the distance. -/
theorem exp_strip_difference {l x y D : ℝ} (hx : l ≤ x) (hy : l ≤ y) (hD : |x - y| ≤ D) :
    |Real.exp (-x) - Real.exp (-y)| ≤ Real.exp (-l) * D := by
  have hone {u v : ℝ} (hu : l ≤ u) (huv : u ≤ v) :
      |Real.exp (-u) - Real.exp (-v)| ≤ Real.exp (-l) * |u - v| := by
    have e0 : Real.exp (-u) ≤ Real.exp (-l) := Real.exp_le_exp.mpr (by linarith)
    have e1 : Real.exp (-v) = Real.exp (-u) * Real.exp (u - v) := by rw [← Real.exp_add]; ring_nf
    have e2 := Real.add_one_le_exp (u - v)
    have e3 : Real.exp (-v) ≤ Real.exp (-u) := Real.exp_le_exp.mpr (by linarith)
    rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith), e1]
    have e4 := Real.exp_pos (-u)
    nlinarith [mul_le_mul_of_nonneg_left e2 e4.le,
      mul_le_mul_of_nonneg_right e0 (by linarith : (0 : ℝ) ≤ v - u)]
  rcases le_total x y with hle | hle
  · exact (hone hx hle).trans (mul_le_mul_of_nonneg_left hD (Real.exp_pos _).le)
  · rw [abs_sub_comm]
    rw [abs_sub_comm] at hD
    exact (hone hy hle).trans (mul_le_mul_of_nonneg_left hD (Real.exp_pos _).le)

theorem exp_mul_strip_difference {l x y D c c' : ℝ} (hx : l ≤ x) (hy : l ≤ y) (hD : |x - y| ≤ D)
    (hc : |c| ≤ 1) (hcc : |c - c'| ≤ D) :
    |Real.exp (-x) * c - Real.exp (-y) * c'| ≤ 2 * Real.exp (-l) * D := by
  have hD0 : 0 ≤ D := (abs_nonneg _).trans hD
  have e : Real.exp (-x) * c - Real.exp (-y) * c' =
      (Real.exp (-x) - Real.exp (-y)) * c + Real.exp (-y) * (c - c') := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos (-y))]
  have h1 : |Real.exp (-x) - Real.exp (-y)| * |c| ≤ Real.exp (-l) * D * 1 :=
    mul_le_mul (exp_strip_difference hx hy hD) hc (abs_nonneg _) (by positivity)
  have h2 : Real.exp (-y) * |c - c'| ≤ Real.exp (-l) * D :=
    mul_le_mul (Real.exp_le_exp.mpr (by linarith)) hcc (abs_nonneg _) (Real.exp_pos _).le
  linarith

theorem dist_foldedPhysicalPoint_le {k l x y D φ χ : ℝ} (hk : 0 ≤ k) (hx : l ≤ x) (hy : l ≤ y)
    (hD : |x - y| ≤ D) (hφ : |φ - χ| ≤ D) :
    dist (foldedPhysicalPoint k (Real.exp (-x)) φ) (foldedPhysicalPoint k (Real.exp (-y)) χ) ≤
      4 * k * Real.exp (-l) * D := by
  have hcos := exp_mul_strip_difference hx hy hD (Real.abs_cos_le_one φ)
    ((Real.abs_cos_sub_cos_le φ χ).trans hφ)
  have hsin := exp_mul_strip_difference hx hy hD (Real.abs_sin_le_one φ)
    ((Real.abs_sin_sub_sin_le φ χ).trans hφ)
  have habs := (abs_abs_sub_abs_le_abs_sub (Real.exp (-x) * Real.cos φ)
    (Real.exp (-y) * Real.cos χ)).trans hcos
  have hm {u v B : ℝ} (h : |u - v| ≤ B) : |k * u - k * v| ≤ k * B := by
    rw [← mul_sub, abs_mul, abs_of_nonneg hk]
    exact mul_le_mul_of_nonneg_left h hk
  rw [dist_eq_norm]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [Complex.sub_re, Complex.sub_im]
  exact (add_le_add (hm habs) (hm hsin)).trans_eq (by ring)

section
variable {d : ℝ} {α : ℝ≥0} (hd0 : FilledRange d) (hd : d ≤ 1 / 2) (t0 : Ici (filledDoublingA d))
  (hcentre : t0.val = filledDoublingA d) (θ0 : ℝ)

include hd0 hd hcentre in
theorem foldedPhysicalPoint_mem (r φ : ℝ) :
    foldedPhysicalPoint (filledDoublingScale d t0.val) r φ ∈
      filledDoublingComplexEndDomain d (filledDoublingScale d t0.val) (t0.val, θ0) := by
  have hk := filledDoublingScale_pos hd0 hd t0.property
  rw [mem_filledDoublingComplexEndDomain_iff hk]
  change filledDoublingScale d t0.val * (filledDoublingA d - t0.val) ≤
    filledDoublingScale d t0.val * |r * Real.cos φ|
  rw [hcentre, sub_self, mul_zero]
  exact mul_nonneg (hcentre ▸ hk.le) (abs_nonneg _)

include hd0 hd hcentre in
/-- The source of the correction in log-polar coordinates around its own half centre. -/
theorem centrePull_periodized_real (q : Source ℂ α) (hzero : ∀ z : ℂ, 2 ≤ ‖z‖ → values q z = 0)
    (g : FilledCylinderSource (filledDoublingA d) α)
    (hg : ∀ p, values g p = filledDoublingScale d p.1.val ^ 2 * filledPhysicalPeriodizedForcing t0 θ0 q p)
    {a : ℝ} (ha : 0 ≤ a) (hk1 : filledDoublingScale d t0.val ≤ 1) (x : Ici a) (φ : ℝ) :
    values (centrePull (filledDoublingA d) (filledDoublingA d) θ0 ha g)
        (x, (φ : AddCircle (2 * Real.pi))) =
      filledDoublingScale d (filledDoublingA d + |Real.exp (-x.val) * Real.cos φ|) ^ 2 *
        values q (foldedPhysicalPoint (filledDoublingScale d t0.val) (Real.exp (-x.val)) φ) := by
  set k := filledDoublingScale d t0.val with hk
  have hk0 : 0 < k := filledDoublingScale_pos hd0 hd t0.property
  have hx : a ≤ x.val := x.property
  have hr1 : Real.exp (-x.val) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  let z : filledDoublingComplexEndDomain d k (t0.val, θ0) :=
    ⟨foldedPhysicalPoint k (Real.exp (-x.val)) φ, foldedPhysicalPoint_mem hd0 hd t0 hcentre θ0 _ φ⟩
  have hz : ‖z.val‖ ≤ 1 := by
    change ‖foldedPhysicalPoint k (Real.exp (-x.val)) φ‖ ≤ 1
    rw [norm_foldedPhysicalPoint hk0.le (Real.exp_pos _).le]
    exact mul_le_one₀ hk1 (Real.exp_pos _).le hr1
  have hmap : centreFoldMap (filledDoublingA d) (filledDoublingA d) θ0 ha
      (x, (φ : AddCircle (2 * Real.pi))) = filledDoublingPhysicalEndCylinderMap d k (t0.val, θ0) z := by
    change filledCylinderFold (filledDoublingA d) (filledDoublingA d + (logPolarMap ha _).val.1,
      ((θ0 + (logPolarMap ha _).val.2 : ℝ) : AddCircle (2 * Real.pi))) = _
    rw [logPolarMap_real]
    refine Prod.ext (Subtype.ext ?_) ?_
    · change filledDoublingA d + |filledDoublingA d + Real.exp (-x.val) * Real.cos φ - filledDoublingA d| =
        t0.val + k * |Real.exp (-x.val) * Real.cos φ| / k
      rw [hcentre, add_sub_cancel_left, mul_div_cancel_left₀ _ hk0.ne']
    · change ((θ0 + Real.exp (-x.val) * Real.sin φ : ℝ) : AddCircle (2 * Real.pi)) =
        ((θ0 + k * (Real.exp (-x.val) * Real.sin φ) / k : ℝ) : AddCircle (2 * Real.pi))
      rw [mul_div_cancel_left₀ _ hk0.ne']
  rw [centrePull_values, hg, hmap,
    filledPhysicalPeriodizedForcing_pullback_inner hd0 hd t0 θ0 q (fun w _ hw => hzero w hw) z hz]
  congr 3
  change t0.val + k * |Real.exp (-x.val) * Real.cos φ| / k = _
  rw [hcentre, mul_div_cancel_left₀ _ hk0.ne']

include hd0 hd in
theorem filledDoublingScale_near {u v : ℝ} (hu : 0 ≤ u) (hu1 : u ≤ 1) (hv : 0 ≤ v) (hv1 : v ≤ 1) :
    0 ≤ filledDoublingScale d (filledDoublingA d + u) ∧
    filledDoublingScale d (filledDoublingA d + u) ≤ 3 ∧
    |filledDoublingScale d (filledDoublingA d + u) - filledDoublingScale d (filledDoublingA d + v)| ≤
      3 * |u - v| := by
  set A := filledDoublingA d with hA
  have hA0 : 0 ≤ A := filledDoublingA_nonneg hd
  set w := filledDoublingC d * Real.sqrt (1 - filledDoublingC d ^ 2) with hw
  have hw0 : 0 ≤ w := mul_nonneg (filledDoublingC_pos hd).le (Real.sqrt_nonneg _)
  have hwA : w * Real.cosh A ≤ 1 := by
    have h := filledDoublingScale_boundary hd0 hd
    change w * Real.cosh A = _ at h
    rw [h]
    exact (filledDoublingC_upper hd0).trans (by norm_num)
  have he : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_three]
  have hcosh {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) : w * Real.cosh (A + y) ≤ 3 := by
    have h1 : Real.cosh (A + y) ≤ Real.exp y * Real.cosh A := by
      rw [Real.cosh_add, ← Real.cosh_add_sinh y]
      have h2 : Real.sinh A ≤ Real.cosh A := (Real.sinh_lt_cosh A).le
      have h3 : 0 ≤ Real.sinh y := Real.sinh_nonneg_iff.mpr hy0
      nlinarith [mul_le_mul_of_nonneg_right h2 h3]
    have h4 : Real.exp y ≤ 3 := (Real.exp_le_exp.mpr hy1).trans he
    have h5 : 0 ≤ w * Real.cosh A := mul_nonneg hw0 (Real.cosh_pos A).le
    calc w * Real.cosh (A + y) ≤ w * (Real.exp y * Real.cosh A) := by gcongr
      _ = Real.exp y * (w * Real.cosh A) := by ring
      _ ≤ 3 * 1 := mul_le_mul h4 hwA h5 (by norm_num)
      _ = 3 := by norm_num
  refine ⟨mul_nonneg hw0 (Real.cosh_pos _).le, hcosh hu hu1, ?_⟩
  have hm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun y => w * Real.cosh (A + y)) (f' := fun y => w * Real.sinh (A + y)) (C := 3)
    (s := Icc (0 : ℝ) 1)
    (fun y _ => by
      have h := ((Real.hasDerivAt_cosh (A + y)).comp y ((hasDerivAt_id y).const_add A)).const_mul w
      simpa only [Function.comp_def, mul_one, id_eq] using! h.hasDerivWithinAt)
    (fun y hy => by
      have h0 : 0 ≤ Real.sinh (A + y) := Real.sinh_nonneg_iff.mpr (by linarith [hy.1])
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hw0 h0)]
      exact (mul_le_mul_of_nonneg_left (Real.sinh_lt_cosh _).le hw0).trans (hcosh hy.1 hy.2))
    (convex_Icc 0 1) ⟨hv, hv1⟩ ⟨hu, hu1⟩
  exact hm

include hd0 hd in
/-- The multiplier `r k(t)` on a strip. -/
theorem stripMultiplier_bounds {l x y D φ χ : ℝ} (hl : 0 ≤ l) (hx : l ≤ x) (hy : l ≤ y)
    (hD : |x - y| ≤ D) (hφ : |φ - χ| ≤ D) :
    let w := fun x φ => Real.exp (-x) *
      filledDoublingScale d (filledDoublingA d + |Real.exp (-x) * Real.cos φ|)
    0 ≤ w x φ ∧ w x φ ≤ 3 * Real.exp (-l) ∧ |w x φ - w y χ| ≤ 9 * Real.exp (-l) * D := by
  intro w
  set ρ := Real.exp (-l) with hρ
  have hρ0 : 0 < ρ := Real.exp_pos _
  have hρ1 : ρ ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hD0 : 0 ≤ D := (abs_nonneg _).trans hD
  have hxr : Real.exp (-x) ≤ ρ := Real.exp_le_exp.mpr (by linarith)
  have hyr : Real.exp (-y) ≤ ρ := Real.exp_le_exp.mpr (by linarith)
  have hu {z : ℝ} (hz : Real.exp (-z) ≤ ρ) (φ : ℝ) : |Real.exp (-z) * Real.cos φ| ≤ 1 := by
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_one₀ (hz.trans hρ1) (abs_nonneg _) (Real.abs_cos_le_one φ)
  obtain ⟨k0, k3, kd⟩ := filledDoublingScale_near hd0 hd (abs_nonneg _) (hu hxr φ) (abs_nonneg _) (hu hyr χ)
  have hcos := (abs_abs_sub_abs_le_abs_sub (Real.exp (-x) * Real.cos φ)
    (Real.exp (-y) * Real.cos χ)).trans (exp_mul_strip_difference hx hy hD (Real.abs_cos_le_one φ)
      ((Real.abs_cos_sub_cos_le φ χ).trans hφ))
  have hexp := exp_strip_difference hx hy hD
  set κ := filledDoublingScale d (filledDoublingA d + |Real.exp (-x) * Real.cos φ|) with hκ
  set κ' := filledDoublingScale d (filledDoublingA d + |Real.exp (-y) * Real.cos χ|) with hκ'
  have hκd : |κ - κ'| ≤ 6 * D := by
    have h1 : ρ * D ≤ D := mul_le_of_le_one_left hD0 hρ1
    linarith
  refine ⟨mul_nonneg (Real.exp_pos _).le k0, ?_, ?_⟩
  · exact (mul_le_mul hxr k3 k0 hρ0.le).trans_eq (by ring)
  · change |Real.exp (-x) * κ - Real.exp (-y) * κ'| ≤ _
    have e : Real.exp (-x) * κ - Real.exp (-y) * κ' =
        (Real.exp (-x) - Real.exp (-y)) * κ + Real.exp (-y) * (κ - κ') := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos (-y)), abs_of_nonneg k0]
    have h1 : |Real.exp (-x) - Real.exp (-y)| * κ ≤ ρ * D * 3 :=
      mul_le_mul hexp k3 k0 (by positivity)
    have h2 : Real.exp (-y) * |κ - κ'| ≤ ρ * (6 * D) :=
      mul_le_mul hyr hκd (abs_nonneg _) hρ0.le
    linarith

/-- The product estimate on a strip, in scaled form. -/
theorem strip_product_difference {w w' u u' ρ s M D : ℝ} (hα1 : (α : ℝ) ≤ 1) (hD : 0 ≤ D)
    (hρ : 0 ≤ ρ) (hρs : ρ ^ 2 ≤ 16 * s ^ 2) (w0 : 0 ≤ w) (w1 : w ≤ 3 * ρ) (w0' : 0 ≤ w')
    (w1' : w' ≤ 3 * ρ) (hwd : |w - w'| ≤ 9 * ρ * D) (hu : s ^ 2 * |u| ≤ M)
    (hud : s ^ 2 * |u - u'| ≤ 8 * M * D ^ (α : ℝ)) :
    |w ^ 2 * u - w' ^ 2 * u'| ≤ 2016 * M * D ^ (α : ℝ) := by
  have hsq {v : ℝ} (h0 : 0 ≤ v) (h1 : v ≤ 3 * ρ) : v ^ 2 ≤ 144 * s ^ 2 := by
    have := pow_le_pow_left₀ h0 h1 2
    nlinarith
  have hρd : |w ^ 2 - w' ^ 2| ≤ 864 * s ^ 2 * D ^ (α : ℝ) := by
    rcases le_total D 1 with hD1 | hD1
    · have h1 : D ≤ D ^ (α : ℝ) := by
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge' hD hD1 α.coe_nonneg hα1
      have e : w ^ 2 - w' ^ 2 = (w - w') * (w + w') := by ring
      rw [e, abs_mul, abs_of_nonneg (by linarith : 0 ≤ w + w')]
      calc |w - w'| * (w + w') ≤ 9 * ρ * D * (6 * ρ) :=
            mul_le_mul hwd (by linarith) (by linarith) (by positivity)
        _ = 54 * D * ρ ^ 2 := by ring
        _ ≤ 54 * D * (16 * s ^ 2) := by gcongr
        _ = 864 * s ^ 2 * D := by ring
        _ ≤ _ := by gcongr
    · have h1 : 1 ≤ D ^ (α : ℝ) := Real.one_le_rpow hD1 α.coe_nonneg
      have h4 : |w ^ 2 - w' ^ 2| ≤ 144 * s ^ 2 :=
        abs_le.mpr ⟨by linarith [sq_nonneg w, hsq w0' w1'], by linarith [sq_nonneg w', hsq w0 w1]⟩
      nlinarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg s), sq_nonneg s]
  have e : w ^ 2 * u - w' ^ 2 * u' = (w ^ 2 - w' ^ 2) * u + w' ^ 2 * (u - u') := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg w')]
  have t1 : |w ^ 2 - w' ^ 2| * |u| ≤ 864 * M * D ^ (α : ℝ) := by
    calc _ ≤ 864 * s ^ 2 * D ^ (α : ℝ) * |u| := mul_le_mul_of_nonneg_right hρd (abs_nonneg _)
      _ = 864 * D ^ (α : ℝ) * (s ^ 2 * |u|) := by ring
      _ ≤ 864 * D ^ (α : ℝ) * M := by gcongr
      _ = _ := by ring
  have t2 : w' ^ 2 * |u - u'| ≤ 1152 * M * D ^ (α : ℝ) := by
    calc _ ≤ 144 * s ^ 2 * |u - u'| := mul_le_mul_of_nonneg_right (hsq w0' w1') (abs_nonneg _)
      _ = 144 * (s ^ 2 * |u - u'|) := by ring
      _ ≤ 144 * (8 * M * D ^ (α : ℝ)) := by gcongr
      _ = _ := by ring
  linarith

include hd0 hd hcentre in
/-- **The strip bound for the source of the correction**, around the half centre carrying the data: `M` is
of order `R ‖f‖`, with no negative power of `R`. -/
theorem periodizedSource_strip_bound (hα1 : (α : ℝ) ≤ 1) {R M : ℝ} (hR : 0 < R)
    (q : Source ℂ α) (hzero : ∀ z : ℂ, 2 ≤ ‖z‖ → values q z = 0)
    (hglob : R ^ 2 * sourceScaledHolderNorm R q ≤ M)
    (hann : ∀ s : Icc R 1, sourceScaledHolderNorm s.val (s.val ^ 2 • sourceRestriction
      {z : ℂ | z ∈ filledDoublingComplexEndDomain d (filledDoublingScale d t0.val) (t0.val, θ0) ∧
        s.val ≤ ‖z‖ ∧ ‖z‖ ≤ 2 * s.val} q) ≤ M)
    (g : FilledCylinderSource (filledDoublingA d) α)
    (hg : ∀ p, values g p = filledDoublingScale d p.1.val ^ 2 * filledPhysicalPeriodizedForcing t0 θ0 q p)
    {a : ℝ} (ha : 0 ≤ a) (L L' : ℝ) :
    ‖sourceRestriction (filledRadialStrip a L L') (sourceProduct (logPolarSquare ha hα1)
      (centrePull (filledDoublingA d) (filledDoublingA d) θ0 ha g))‖ ≤ 8064 * M := by
  set k := filledDoublingScale d t0.val with hk
  have hkC : k = filledDoublingC d := by rw [hk, hcentre]; exact filledDoublingScale_boundary hd0 hd
  have hk2 : 1 / 2 ≤ k := hkC ▸ filledDoublingC_lower hd
  have hk1 : k ≤ 1 := hkC ▸ (filledDoublingC_upper hd0).trans (by norm_num)
  have hk0 : 0 < k := by linarith
  have hM : 0 ≤ M := by
    refine le_trans ?_ hglob
    rw [sourceScaledHolderNorm_eq]
    positivity
  set G := sourceProduct (logPolarSquare ha hα1)
    (centrePull (filledDoublingA d) (filledDoublingA d) θ0 ha g) with hGdef
  refine (norm_restriction_strip_le_short hα1 G (K := 2016 * M) (by positivity) ?_).trans_eq (by ring)
  intro l hl
  set ρ := Real.exp (-l) with hρ
  have hρ0 : 0 < ρ := Real.exp_pos _
  have hρ1 : ρ ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  set s := k * ρ / 2 with hs
  have hs0 : 0 < s := by positivity
  have hs1 : s ≤ 1 := by nlinarith
  have hρs : ρ ≤ 4 * s := by rw [hs]; nlinarith
  have hρs2 : ρ ^ 2 ≤ 16 * s ^ 2 := by nlinarith
  let κ : ℝ → ℝ → ℝ := fun x φ => filledDoublingScale d (filledDoublingA d + |Real.exp (-x) * Real.cos φ|)
  let Q : ℝ → ℝ → ℝ := fun x φ => values q (foldedPhysicalPoint k (Real.exp (-x)) φ)
  have hG (x : Ici a) (φ : ℝ) : values G (x, (φ : AddCircle (2 * Real.pi))) =
      (Real.exp (-x.val) * κ x.val φ) ^ 2 * Q x.val φ := by
    change values (logPolarSquare ha hα1) _ * values (centrePull _ _ θ0 ha g) _ = _
    rw [logPolarSquare_real, centrePull_periodized_real hd0 hd t0 hcentre θ0 q hzero g hg ha hk1]
    ring
  have hr {x : ℝ} (h1 : l ≤ x) (h2 : x ≤ l + 1 / 2) : Real.exp (-x) ≤ ρ ∧ ρ / 2 ≤ Real.exp (-x) := by
    refine ⟨Real.exp_le_exp.mpr (by linarith), ?_⟩
    have h3 : Real.exp (-x) = ρ * Real.exp (l - x) := by rw [hρ, ← Real.exp_add]; ring_nf
    have h4 := Real.add_one_le_exp (l - x)
    rw [h3]
    nlinarith
  have hl0 : 0 ≤ l := ha.trans hl
  have hw2 {x : ℝ} (h1 : l ≤ x) (φ : ℝ) : (Real.exp (-x) * κ x φ) ^ 2 ≤ 144 * s ^ 2 := by
    obtain ⟨w0, w1, -⟩ := stripMultiplier_bounds hd0 hd hl0 h1 h1
      (D := 0) (φ := φ) (χ := φ) (by simp) (by simp)
    have := pow_le_pow_left₀ w0 w1 2
    calc _ ≤ (3 * ρ) ^ 2 := this
      _ = 9 * ρ ^ 2 := by ring
      _ ≤ _ := by linarith
  have hzn {x : ℝ} (h1 : l ≤ x) (h2 : x ≤ l + 1 / 2) (φ : ℝ) :
      s ≤ ‖foldedPhysicalPoint k (Real.exp (-x)) φ‖ ∧ ‖foldedPhysicalPoint k (Real.exp (-x)) φ‖ ≤ 2 * s := by
    obtain ⟨r1, r2⟩ := hr h1 h2
    rw [norm_foldedPhysicalPoint hk0.le (Real.exp_pos _).le, hs]
    constructor <;> nlinarith
  have hres {x y : ℝ} (h1 : l ≤ x) (h2 : x ≤ l + 1 / 2) (h3 : l ≤ y) (h4 : y ≤ l + 1 / 2) (φ χ : ℝ) :=
    residual_scale_bounds hR q
      (filledDoublingComplexEndDomain d (filledDoublingScale d t0.val) (t0.val, θ0)) hglob hann hs0 hs1
      (foldedPhysicalPoint_mem hd0 hd t0 hcentre θ0 (Real.exp (-x)) φ) (hzn h1 h2 φ).1 (hzn h1 h2 φ).2
      (foldedPhysicalPoint_mem hd0 hd t0 hcentre θ0 (Real.exp (-y)) χ) (hzn h3 h4 χ).1 (hzn h3 h4 χ).2
  refine norm_source_le_of_real_bounds _ (by positivity) ?_ ?_
  · rintro ⟨⟨x, ψ⟩, hp⟩
    obtain ⟨φ, rfl⟩ := QuotientAddGroup.mk_surjective ψ
    change |values G (x, (φ : AddCircle (2 * Real.pi)))| ≤ _
    have hb := (hres hp.1 hp.2 hp.1 hp.2 φ φ).1
    rw [hG, abs_mul, abs_of_nonneg (sq_nonneg _)]
    calc _ ≤ 144 * s ^ 2 * |Q x.val φ| :=
          mul_le_mul_of_nonneg_right (hw2 hp.1 φ) (abs_nonneg _)
      _ = 144 * (s ^ 2 * |Q x.val φ|) := by ring
      _ ≤ 144 * M := by gcongr
      _ ≤ _ := by linarith
  · rintro ⟨⟨x, ψ⟩, hp⟩ ⟨⟨y, χ⟩, hq⟩
    obtain ⟨φ, rfl⟩ := QuotientAddGroup.mk_surjective ψ
    obtain ⟨h, hh, hhd⟩ := exists_circle_difference_lift (φ : AddCircle (2 * Real.pi)) χ
    rw [← AddCircle.coe_sub] at hh
    subst hh
    set φ' := φ - h with hφ'
    change |values G (x, (φ : AddCircle (2 * Real.pi))) - values G (y, (φ' : AddCircle (2 * Real.pi)))| ≤
      2016 * M * dist ((x, (φ : AddCircle (2 * Real.pi))) : FilledCylinder a)
        (y, (φ' : AddCircle (2 * Real.pi))) ^ (α : ℝ)
    set D := dist ((x, (φ : AddCircle (2 * Real.pi))) : FilledCylinder a)
      (y, (φ' : AddCircle (2 * Real.pi))) with hD
    have hD0 : 0 ≤ D := dist_nonneg
    have hxy : |x.val - y.val| ≤ D := by
      rw [hD, Prod.dist_eq, Subtype.dist_eq, Real.dist_eq]; exact le_max_left _ _
    have hhD : |φ - φ'| ≤ D := by
      rw [show φ - φ' = h by rw [hφ']; ring, hhd, hD, Prod.dist_eq]; exact le_max_right _ _
    have hzd : dist (foldedPhysicalPoint k (Real.exp (-x.val)) φ)
        (foldedPhysicalPoint k (Real.exp (-y.val)) φ') ≤ 8 * s * D :=
      (dist_foldedPhysicalPoint_le hk0.le hp.1 hq.1 hxy hhD).trans_eq (by rw [hs]; ring)
    obtain ⟨b1, b2⟩ := hres hp.1 hp.2 hq.1 hq.2 φ φ'
    have hDα : 0 ≤ D ^ (α : ℝ) := by positivity
    have hQ : s ^ 2 * |Q x.val φ - Q y.val φ'| ≤ 8 * M * D ^ (α : ℝ) := by
      have e1 : dist (foldedPhysicalPoint k (Real.exp (-x.val)) φ)
          (foldedPhysicalPoint k (Real.exp (-y.val)) φ') ^ (α : ℝ) ≤
          8 * s ^ (α : ℝ) * D ^ (α : ℝ) := by
        refine (Real.rpow_le_rpow dist_nonneg hzd α.coe_nonneg).trans ?_
        rw [Real.mul_rpow (by positivity) hD0, Real.mul_rpow (by norm_num) hs0.le]
        have e2 : (8 : ℝ) ^ (α : ℝ) ≤ 8 := by
          simpa only [Real.rpow_one] using
            Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 8) hα1
        gcongr
      have hsα : 0 < s ^ (α : ℝ) := Real.rpow_pos_of_pos hs0 _
      refine le_of_mul_le_mul_left ?_ hsα
      calc s ^ (α : ℝ) * (s ^ 2 * |Q x.val φ - Q y.val φ'|)
          = s ^ 2 * (s ^ (α : ℝ) * |Q x.val φ - Q y.val φ'|) := by ring
        _ ≤ M * dist (foldedPhysicalPoint k (Real.exp (-x.val)) φ)
              (foldedPhysicalPoint k (Real.exp (-y.val)) φ') ^ (α : ℝ) := b2
        _ ≤ M * (8 * s ^ (α : ℝ) * D ^ (α : ℝ)) := by gcongr
        _ = _ := by ring
    obtain ⟨w0, w1, wd⟩ := stripMultiplier_bounds hd0 hd hl0 hp.1 hq.1 hxy hhD
    obtain ⟨w0', w1', -⟩ := stripMultiplier_bounds hd0 hd hl0 hq.1 hq.1
      (D := 0) (φ := φ') (χ := φ') (by simp) (by simp)
    rw [hG, hG]
    exact strip_product_difference hα1 hD0 hρ0.le hρs2 w0 w1 w0' w1' wd b1 hQ

end


end Steklov.Realization.Analytic
