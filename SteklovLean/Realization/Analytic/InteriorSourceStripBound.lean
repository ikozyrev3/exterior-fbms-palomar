module

public import SteklovLean.Realization.Analytic.FilledSourceStripBound

@[expose] public section

/-! For lem:lift, full centres: the strip bound for `r²` times the source of the correction, around an interior centre
`(t₀, θ₀)`. The conformal scale `k` at `t₀` may be large. All estimates are in the variable `r = k e^{-x}`, on
`x ≥ a` with `k e^{-a} ≤ 1` and `e^{-a} ≤ t₀ - A`, so the disk does not reach the boundary `t = A`. The constant is
the same as at a half centre and does not depend on `k`. -/

noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set
local instance localInstance_afa81a25_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- The physical point `k r e^{iφ}`. -/
def polarPhysicalPoint (k r φ : ℝ) : ℂ := ⟨k * (r * Real.cos φ), k * (r * Real.sin φ)⟩

theorem norm_polarPhysicalPoint {k r : ℝ} (hk : 0 ≤ k) (hr : 0 ≤ r) (φ : ℝ) :
    ‖polarPhysicalPoint k r φ‖ = k * r := by
  have h : ‖polarPhysicalPoint k r φ‖ ^ 2 = (k * r) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    change k * (r * Real.cos φ) * (k * (r * Real.cos φ)) + k * (r * Real.sin φ) * (k * (r * Real.sin φ)) = _
    linear_combination k ^ 2 * r ^ 2 * Real.sin_sq_add_cos_sq φ
  exact (pow_left_inj₀ (norm_nonneg _) (by positivity) (by norm_num)).mp h

theorem dist_polarPhysicalPoint_le {k l x y D φ χ : ℝ} (hk : 0 ≤ k) (hx : l ≤ x) (hy : l ≤ y)
    (hD : |x - y| ≤ D) (hφ : |φ - χ| ≤ D) :
    dist (polarPhysicalPoint k (Real.exp (-x)) φ) (polarPhysicalPoint k (Real.exp (-y)) χ) ≤
      4 * k * Real.exp (-l) * D := by
  have hcos := exp_mul_strip_difference hx hy hD (Real.abs_cos_le_one φ)
    ((Real.abs_cos_sub_cos_le φ χ).trans hφ)
  have hsin := exp_mul_strip_difference hx hy hD (Real.abs_sin_le_one φ)
    ((Real.abs_sin_sub_sin_le φ χ).trans hφ)
  have hm {u v B : ℝ} (h : |u - v| ≤ B) : |k * u - k * v| ≤ k * B := by
    rw [← mul_sub, abs_mul, abs_of_nonneg hk]
    exact mul_le_mul_of_nonneg_left h hk
  rw [dist_eq_norm]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [Complex.sub_re, Complex.sub_im]
  exact (add_le_add (hm hcos) (hm hsin)).trans_eq (by ring)

section
variable {d : ℝ} {α : ℝ≥0} (hd0 : FilledRange d) (hd : d ≤ 1 / 2)

include hd0 hd in
/-- The scale changes by at most the factor three at distance `≤ 1`, and is Lipschitz with constant `3k`. -/
theorem filledDoublingScale_near_centre (c : ℝ) {u v : ℝ} (hu : |u| ≤ 1) (hv : |v| ≤ 1) :
    0 ≤ filledDoublingScale d (c + u) ∧ filledDoublingScale d (c + u) ≤ 3 * filledDoublingScale d c ∧
      |filledDoublingScale d (c + u) - filledDoublingScale d (c + v)| ≤ 3 * filledDoublingScale d c * |u - v| := by
  set w := filledDoublingWaist d with hw
  have hw0 : 0 < w := filledDoublingWaist_pos hd0 hd
  have hcosh {y : ℝ} (hy : |y| ≤ 1) : w * Real.cosh (c + y) ≤ 3 * (w * Real.cosh c) := by
    have h1 : Real.cosh (c + y) ≤ 3 * Real.cosh c := by
      have e1 : Real.exp (c + y) ≤ 3 * Real.exp c := by
        rw [Real.exp_add]
        have : Real.exp y ≤ 3 := (Real.exp_le_exp.mpr (abs_le.mp hy).2).trans Real.exp_one_lt_three.le
        nlinarith [Real.exp_pos c]
      have e2 : Real.exp (-(c + y)) ≤ 3 * Real.exp (-c) := by
        rw [neg_add, Real.exp_add]
        have : Real.exp (-y) ≤ 3 :=
          (Real.exp_le_exp.mpr (by linarith [(abs_le.mp hy).1])).trans Real.exp_one_lt_three.le
        nlinarith [Real.exp_pos (-c)]
      rw [Real.cosh_eq, Real.cosh_eq]; linarith
    calc _ ≤ w * (3 * Real.cosh c) := mul_le_mul_of_nonneg_left h1 hw0.le
      _ = _ := by ring
  refine ⟨mul_nonneg hw0.le (Real.cosh_pos _).le, hcosh hu, ?_⟩
  have hm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun y => w * Real.cosh (c + y)) (f' := fun y => w * Real.sinh (c + y)) (C := 3 * (w * Real.cosh c))
    (s := Icc (-1 : ℝ) 1)
    (fun y _ => by
      have h := ((Real.hasDerivAt_cosh (c + y)).comp y ((hasDerivAt_id y).const_add c)).const_mul w
      simpa only [Function.comp_def, mul_one, id_eq] using! h.hasDerivWithinAt)
    (fun y hy => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos hw0]
      have h1 : |Real.sinh (c + y)| ≤ Real.cosh (c + y) := by
        rw [Real.abs_sinh, ← Real.cosh_abs (c + y)]; exact (Real.sinh_lt_cosh _).le
      exact (mul_le_mul_of_nonneg_left h1 hw0.le).trans (hcosh (abs_le.mpr hy)))
    (convex_Icc (-1) 1) (abs_le.mp hv) (abs_le.mp hu)
  exact hm

include hd0 hd in
/-- The multiplier `e^{-x} k(t)` on a strip, in units of the scale at the centre. -/
theorem interiorMultiplier_bounds (c : ℝ) {l x y D φ χ : ℝ} (hl : 0 ≤ l) (hx : l ≤ x) (hy : l ≤ y)
    (hD : |x - y| ≤ D) (hφ : |φ - χ| ≤ D) :
    let w := fun x φ => Real.exp (-x) * filledDoublingScale d (c + Real.exp (-x) * Real.cos φ)
    let ρ := filledDoublingScale d c * Real.exp (-l)
    0 ≤ w x φ ∧ w x φ ≤ 3 * ρ ∧ |w x φ - w y χ| ≤ 9 * ρ * D := by
  intro w ρ
  have hk : 0 ≤ filledDoublingScale d c := mul_nonneg (filledDoublingWaist_pos hd0 hd).le (Real.cosh_pos _).le
  set k := filledDoublingScale d c with hkdef
  have hρ0 : 0 < Real.exp (-l) := Real.exp_pos _
  have hρ1 : Real.exp (-l) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hD0 : 0 ≤ D := (abs_nonneg _).trans hD
  have hxr : Real.exp (-x) ≤ Real.exp (-l) := Real.exp_le_exp.mpr (by linarith)
  have hyr : Real.exp (-y) ≤ Real.exp (-l) := Real.exp_le_exp.mpr (by linarith)
  have hu {z : ℝ} (hz : Real.exp (-z) ≤ Real.exp (-l)) (φ : ℝ) : |Real.exp (-z) * Real.cos φ| ≤ 1 := by
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_one₀ (hz.trans hρ1) (abs_nonneg _) (Real.abs_cos_le_one φ)
  obtain ⟨k0, k3, kd⟩ := filledDoublingScale_near_centre hd0 hd c (hu hxr φ) (hu hyr χ)
  have hcos := exp_mul_strip_difference hx hy hD (Real.abs_cos_le_one φ) ((Real.abs_cos_sub_cos_le φ χ).trans hφ)
  have hexp := exp_strip_difference hx hy hD
  set κ := filledDoublingScale d (c + Real.exp (-x) * Real.cos φ) with hκ
  set κ' := filledDoublingScale d (c + Real.exp (-y) * Real.cos χ) with hκ'
  have hκd : |κ - κ'| ≤ 6 * k * D := by
    have h1 : 2 * Real.exp (-l) * D ≤ 2 * D := by nlinarith
    refine kd.trans ((mul_le_mul_of_nonneg_left (hcos.trans h1) (by positivity)).trans_eq (by ring))
  refine ⟨mul_nonneg (Real.exp_pos _).le k0, ?_, ?_⟩
  · exact (mul_le_mul hxr k3 k0 hρ0.le).trans_eq (by ring)
  · change |Real.exp (-x) * κ - Real.exp (-y) * κ'| ≤ 9 * (k * Real.exp (-l)) * D
    have e : Real.exp (-x) * κ - Real.exp (-y) * κ' =
        (Real.exp (-x) - Real.exp (-y)) * κ + Real.exp (-y) * (κ - κ') := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos (-y)), abs_of_nonneg k0]
    have h1 : |Real.exp (-x) - Real.exp (-y)| * κ ≤ Real.exp (-l) * D * (3 * k) :=
      mul_le_mul hexp k3 k0 (by positivity)
    have h2 : Real.exp (-y) * |κ - κ'| ≤ Real.exp (-l) * (6 * k * D) := mul_le_mul hyr hκd (abs_nonneg _) hρ0.le
    linarith

variable (t0 : Ici (filledDoublingA d)) (θ0 : ℝ)

include hd0 hd in
theorem polarPhysicalPoint_mem {r : ℝ} (hr : 0 ≤ r) (hin : r ≤ t0.val - filledDoublingA d) (φ : ℝ) :
    polarPhysicalPoint (filledDoublingScale d t0.val) r φ ∈
      filledDoublingComplexEndDomain d (filledDoublingScale d t0.val) (t0.val, θ0) := by
  have hk := filledDoublingScale_pos hd0 hd t0.property
  rw [mem_filledDoublingComplexEndDomain_iff hk]
  change filledDoublingScale d t0.val * (filledDoublingA d - t0.val) ≤
    filledDoublingScale d t0.val * (r * Real.cos φ)
  refine mul_le_mul_of_nonneg_left ?_ hk.le
  nlinarith [Real.neg_one_le_cos φ]

include hd0 hd in
/-- The source of the correction in log-polar coordinates around its own interior centre. -/
theorem centrePull_periodized_interior (q : Source ℂ α) (hzero : ∀ z : ℂ, 2 ≤ ‖z‖ → values q z = 0)
    (g : FilledCylinderSource (filledDoublingA d) α)
    (hg : ∀ p, values g p = filledDoublingScale d p.1.val ^ 2 * filledPhysicalPeriodizedForcing t0 θ0 q p)
    {a : ℝ} (ha : 0 ≤ a) (hka : filledDoublingScale d t0.val * Real.exp (-a) ≤ 1)
    (hin : Real.exp (-a) ≤ t0.val - filledDoublingA d) (x : Ici a) (φ : ℝ) :
    values (centrePull (filledDoublingA d) t0.val θ0 ha g) (x, (φ : AddCircle (2 * Real.pi))) =
      filledDoublingScale d (t0.val + Real.exp (-x.val) * Real.cos φ) ^ 2 *
        values q (polarPhysicalPoint (filledDoublingScale d t0.val) (Real.exp (-x.val)) φ) := by
  set k := filledDoublingScale d t0.val with hk
  have hk0 : 0 < k := filledDoublingScale_pos hd0 hd t0.property
  have hx : a ≤ x.val := x.property
  have hr0 := Real.exp_pos (-x.val)
  have hra : Real.exp (-x.val) ≤ Real.exp (-a) := Real.exp_le_exp.mpr (by linarith)
  let z : filledDoublingComplexEndDomain d k (t0.val, θ0) :=
    ⟨polarPhysicalPoint k (Real.exp (-x.val)) φ, polarPhysicalPoint_mem hd0 hd t0 θ0 hr0.le (hra.trans hin) φ⟩
  have hz : ‖z.val‖ ≤ 1 := by
    change ‖polarPhysicalPoint k (Real.exp (-x.val)) φ‖ ≤ 1
    rw [norm_polarPhysicalPoint hk0.le hr0.le]
    exact (mul_le_mul_of_nonneg_left hra hk0.le).trans hka
  have hmap : centreFoldMap (filledDoublingA d) t0.val θ0 ha
      (x, (φ : AddCircle (2 * Real.pi))) = filledDoublingPhysicalEndCylinderMap d k (t0.val, θ0) z := by
    change filledCylinderFold (filledDoublingA d) (t0.val + (logPolarMap ha _).val.1,
      ((θ0 + (logPolarMap ha _).val.2 : ℝ) : AddCircle (2 * Real.pi))) = _
    rw [logPolarMap_real]
    refine Prod.ext (Subtype.ext ?_) ?_
    · change filledDoublingA d + |t0.val + Real.exp (-x.val) * Real.cos φ - filledDoublingA d| =
        t0.val + k * (Real.exp (-x.val) * Real.cos φ) / k
      rw [mul_div_cancel_left₀ _ hk0.ne', abs_of_nonneg (by nlinarith [Real.neg_one_le_cos φ])]
      ring
    · change ((θ0 + Real.exp (-x.val) * Real.sin φ : ℝ) : AddCircle (2 * Real.pi)) =
        ((θ0 + k * (Real.exp (-x.val) * Real.sin φ) / k : ℝ) : AddCircle (2 * Real.pi))
      rw [mul_div_cancel_left₀ _ hk0.ne']
  rw [centrePull_values, hg, hmap,
    filledPhysicalPeriodizedForcing_pullback_inner hd0 hd t0 θ0 q (fun w _ hw => hzero w hw) z hz]
  congr 3
  change t0.val + k * (Real.exp (-x.val) * Real.cos φ) / k = _
  rw [mul_div_cancel_left₀ _ hk0.ne']

include hd0 hd in
/-- **The strip bound for the source of the correction around an interior centre carrying the data.** -/
theorem periodizedSource_interior_strip_bound (hα1 : (α : ℝ) ≤ 1) {R M : ℝ} (hR : 0 < R)
    (q : Source ℂ α) (hzero : ∀ z : ℂ, 2 ≤ ‖z‖ → values q z = 0)
    (hglob : R ^ 2 * sourceScaledHolderNorm R q ≤ M)
    (hann : ∀ s : Icc R 1, sourceScaledHolderNorm s.val (s.val ^ 2 • sourceRestriction
      {z : ℂ | z ∈ filledDoublingComplexEndDomain d (filledDoublingScale d t0.val) (t0.val, θ0) ∧
        s.val ≤ ‖z‖ ∧ ‖z‖ ≤ 2 * s.val} q) ≤ M)
    (g : FilledCylinderSource (filledDoublingA d) α)
    (hg : ∀ p, values g p = filledDoublingScale d p.1.val ^ 2 * filledPhysicalPeriodizedForcing t0 θ0 q p)
    {a : ℝ} (ha : 0 ≤ a) (hka : filledDoublingScale d t0.val * Real.exp (-a) ≤ 1)
    (hin : Real.exp (-a) ≤ t0.val - filledDoublingA d) (L L' : ℝ) :
    ‖sourceRestriction (filledRadialStrip a L L') (sourceProduct (logPolarSquare ha hα1)
      (centrePull (filledDoublingA d) t0.val θ0 ha g))‖ ≤ 8064 * M := by
  set k := filledDoublingScale d t0.val with hk
  have hk0 : 0 < k := filledDoublingScale_pos hd0 hd t0.property
  have hM : 0 ≤ M := by
    refine le_trans ?_ hglob
    rw [sourceScaledHolderNorm_eq]
    positivity
  set G := sourceProduct (logPolarSquare ha hα1) (centrePull (filledDoublingA d) t0.val θ0 ha g) with hGdef
  refine (norm_restriction_strip_le_short hα1 G (K := 2016 * M) (by positivity) ?_).trans_eq (by ring)
  intro l hl
  set ρ := k * Real.exp (-l) with hρ
  have hel : 0 < Real.exp (-l) := Real.exp_pos _
  have hρ0 : 0 < ρ := by positivity
  have hρ1 : ρ ≤ 1 := (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hk0.le).trans hka
  set s := ρ / 2 with hs
  have hs0 : 0 < s := by positivity
  have hs1 : s ≤ 1 := by linarith
  have hρs2 : ρ ^ 2 ≤ 16 * s ^ 2 := by rw [hs]; nlinarith
  let κ : ℝ → ℝ → ℝ := fun x φ => filledDoublingScale d (t0.val + Real.exp (-x) * Real.cos φ)
  let Q : ℝ → ℝ → ℝ := fun x φ => values q (polarPhysicalPoint k (Real.exp (-x)) φ)
  have hG (x : Ici a) (φ : ℝ) : values G (x, (φ : AddCircle (2 * Real.pi))) =
      (Real.exp (-x.val) * κ x.val φ) ^ 2 * Q x.val φ := by
    change values (logPolarSquare ha hα1) _ * values (centrePull _ _ θ0 ha g) _ = _
    rw [logPolarSquare_real, centrePull_periodized_interior hd0 hd t0 θ0 q hzero g hg ha hka hin]
    ring
  have hr {x : ℝ} (h1 : l ≤ x) (h2 : x ≤ l + 1 / 2) :
      k * Real.exp (-x) ≤ ρ ∧ ρ / 2 ≤ k * Real.exp (-x) := by
    refine ⟨mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hk0.le, ?_⟩
    have h3 : k * Real.exp (-x) = ρ * Real.exp (l - x) := by
      rw [hρ, mul_assoc, ← Real.exp_add]; ring_nf
    have h4 := Real.add_one_le_exp (l - x)
    rw [h3]
    nlinarith
  have hl0 : 0 ≤ l := ha.trans hl
  have hw2 {x : ℝ} (h1 : l ≤ x) (φ : ℝ) : (Real.exp (-x) * κ x φ) ^ 2 ≤ 144 * s ^ 2 := by
    obtain ⟨w0, w1, -⟩ := interiorMultiplier_bounds hd0 hd t0.val hl0 h1 h1
      (D := 0) (φ := φ) (χ := φ) (by simp) (by simp)
    have := pow_le_pow_left₀ w0 w1 2
    calc _ ≤ (3 * ρ) ^ 2 := this
      _ = 9 * ρ ^ 2 := by ring
      _ ≤ _ := by linarith
  have hzn {x : ℝ} (h1 : l ≤ x) (h2 : x ≤ l + 1 / 2) (φ : ℝ) :
      s ≤ ‖polarPhysicalPoint k (Real.exp (-x)) φ‖ ∧ ‖polarPhysicalPoint k (Real.exp (-x)) φ‖ ≤ 2 * s := by
    obtain ⟨r1, r2⟩ := hr h1 h2
    rw [norm_polarPhysicalPoint hk0.le (Real.exp_pos _).le, hs]
    exact ⟨r2, by linarith⟩
  have hmem {x : ℝ} (h1 : l ≤ x) (φ : ℝ) := polarPhysicalPoint_mem hd0 hd t0 θ0 (Real.exp_pos (-x)).le
    ((Real.exp_le_exp.mpr (by linarith)).trans hin) φ
  have hres {x y : ℝ} (h1 : l ≤ x) (h2 : x ≤ l + 1 / 2) (h3 : l ≤ y) (h4 : y ≤ l + 1 / 2) (φ χ : ℝ) :=
    residual_scale_bounds hR q
      (filledDoublingComplexEndDomain d (filledDoublingScale d t0.val) (t0.val, θ0)) hglob hann hs0 hs1
      (hmem h1 φ) (hzn h1 h2 φ).1 (hzn h1 h2 φ).2 (hmem h3 χ) (hzn h3 h4 χ).1 (hzn h3 h4 χ).2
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
    have hzd : dist (polarPhysicalPoint k (Real.exp (-x.val)) φ)
        (polarPhysicalPoint k (Real.exp (-y.val)) φ') ≤ 8 * s * D :=
      (dist_polarPhysicalPoint_le hk0.le hp.1 hq.1 hxy hhD).trans_eq (by rw [hs, hρ]; ring)
    obtain ⟨b1, b2⟩ := hres hp.1 hp.2 hq.1 hq.2 φ φ'
    have hQ : s ^ 2 * |Q x.val φ - Q y.val φ'| ≤ 8 * M * D ^ (α : ℝ) := by
      have e1 : dist (polarPhysicalPoint k (Real.exp (-x.val)) φ)
          (polarPhysicalPoint k (Real.exp (-y.val)) φ') ^ (α : ℝ) ≤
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
        _ ≤ M * dist (polarPhysicalPoint k (Real.exp (-x.val)) φ)
              (polarPhysicalPoint k (Real.exp (-y.val)) φ') ^ (α : ℝ) := b2
        _ ≤ M * (8 * s ^ (α : ℝ) * D ^ (α : ℝ)) := by gcongr
        _ = _ := by ring
    obtain ⟨w0, w1, wd⟩ := interiorMultiplier_bounds hd0 hd t0.val hl0 hp.1 hq.1 hxy hhD
    obtain ⟨w0', w1', -⟩ := interiorMultiplier_bounds hd0 hd t0.val hl0 hq.1 hq.1
      (D := 0) (φ := φ') (χ := φ') (by simp) (by simp)
    rw [hG, hG]
    exact strip_product_difference hα1 hD0 hρ0.le hρs2 w0 w1 w0' w1' wd b1 hQ

end


end Steklov.Realization.Analytic
