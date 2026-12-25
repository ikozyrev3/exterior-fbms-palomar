module

public import SteklovLean.Realization.Analytic.ArticleDoublingCentreGeometry
public import SteklovLean.Realization.Analytic.FilledPhysicalCutConormal
public import SteklovLean.Realization.Analytic.FilledShiftedCutCircleGeometry
public import SteklovLean.Realization.Analytic.Interface.ExactDoublingFullCentreAngles

@[expose] public section

/-! The exact-doubling full-centre angles inherit a uniform positive gap from
their regular-polygon limit. This is the angular part of the source/receiver
separation needed by the all-cut lift. -/

open Filter Topology

noncomputable section
namespace Steklov.Realization.Analytic

open Steklov.Realization.Analytic.Interface
local instance localInstance_bf8d096c_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- The article waist asymptotic gives an explicit exponential upper bound
for the exact zero-force waist, with the logarithmic error absorbed into half
of the leading coupling term. -/
theorem exact_doubling_waist_scale_eventually_le_exp
    {ι : Type*} (data : ExactDoublingCentreOffsets ι) :
    ∀ᶠ d : ℝ in 𝓝[>] (0 : ℝ),
      data.waistScale d ≤ Real.exp (-((data.coupling / 2) * d⁻¹)) := by
  have hscaled : Tendsto (fun d : ℝ => data.C * (d * Real.log (1 / d)))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [mul_zero] using tendsto_article_d_log_inv_d_zero.const_mul data.C
  have hsmall : ∀ᶠ d : ℝ in 𝓝[>] (0 : ℝ),
      data.C * (d * Real.log (1 / d)) < data.coupling / 2 :=
    (tendsto_order.mp hscaled).2 (data.coupling / 2) (half_pos data.coupling_pos)
  filter_upwards [data.waistScale_pos, data.waistScale_log_bound, hsmall,
      self_mem_nhdsWithin] with d hτpos hτbound hsmall hd0
  change 0 < d at hd0
  have hClog : data.C * Real.log (1 / d) < data.coupling / (2 * d) := by
    have hmul := mul_lt_mul_of_pos_right hsmall (one_div_pos.mpr hd0)
    have hleft : data.C * (d * Real.log (1 / d)) * (1 / d) =
        data.C * Real.log (1 / d) := by
      field_simp [hd0.ne']
    have hright : data.coupling / 2 * (1 / d) = data.coupling / (2 * d) := by
      field_simp [hd0.ne']
    rw [hleft, hright] at hmul
    exact hmul
  have hup := (abs_le.mp hτbound).2
  have hratio : data.coupling / d = 2 * (data.coupling / (2 * d)) := by
    field_simp [hd0.ne']
  rw [hratio] at hup
  have hlog : Real.log (data.waistScale d) < -(data.coupling / (2 * d)) := by
    have hsum := lt_of_le_of_lt hup hClog
    linarith
  have hexponent : -(data.coupling / (2 * d)) = -((data.coupling / 2) * d⁻¹) := by
    field_simp [hd0.ne']
  rw [← Real.exp_log hτpos]
  exact (Real.exp_lt_exp.mpr (hexponent ▸ hlog)).le

/-- The article cut radius tends to zero, not just to a fixed small bound. -/
theorem exact_doubling_cut_radius_eventually_lt
    {ι : Type*} (data : ExactDoublingCentreOffsets ι) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ d : ℝ in 𝓝[>] (0 : ℝ), 2 * articleDoublingCutRadius data d < ε := by
  have hcoef : 0 < data.coupling / 2 := half_pos data.coupling_pos
  have hscale : Tendsto (fun d : ℝ => (data.coupling / 2) * d⁻¹)
      (𝓝[>] (0 : ℝ)) atTop :=
    tendsto_inv_nhdsGT_zero.const_mul_atTop hcoef
  have hexp : Tendsto (fun d : ℝ => Real.exp (-((data.coupling / 2) * d⁻¹)))
      (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp hscale
  have hexpsmall : ∀ᶠ d : ℝ in 𝓝[>] (0 : ℝ),
      Real.exp (-((data.coupling / 2) * d⁻¹)) < (ε / 5) ^ 2 :=
    (tendsto_order.mp hexp).2 ((ε / 5) ^ 2) (sq_pos_of_pos (by positivity))
  filter_upwards [exact_doubling_waist_scale_eventually_le_exp data,
      data.waistScale_pos, hexpsmall] with d hτbound hτpos hexpsmall
  have hτ : data.waistScale d < (ε / 5) ^ 2 := hτbound.trans_lt hexpsmall
  have hsqrt : Real.sqrt (data.waistScale d) < ε / 5 := by
    by_contra hnot
    have hge : ε / 5 ≤ Real.sqrt (data.waistScale d) := le_of_not_gt hnot
    have hsquare := Real.sq_sqrt hτpos.le
    nlinarith [Real.sqrt_nonneg (data.waistScale d)]
  dsimp [articleDoublingCutRadius]
  nlinarith


/-- Ordered pairs of distinct vertices in the regular polygon. -/
def articleRegularPolygonDistinctPairs (γ : ℕ) : Finset (Fin γ × Fin γ) :=
  (Finset.univ.product Finset.univ).filter (fun p => p.1 ≠ p.2)

/-- A finite regular polygon has a positive minimum angular separation. -/
theorem article_regular_polygon_has_uniform_angle_gap {γ : ℕ} (hγ : 0 < γ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ i j : Fin γ, i ≠ j →
      δ ≤ dist (articleRegularPolygonAngle γ i) (articleRegularPolygonAngle γ j) := by
  classical
  let pairs := articleRegularPolygonDistinctPairs γ
  by_cases hpairs : pairs.Nonempty
  · obtain ⟨q, hq, hmin⟩ := Finset.exists_min_image pairs
      (fun p => dist (articleRegularPolygonAngle γ p.1) (articleRegularPolygonAngle γ p.2))
      hpairs
    rcases Finset.mem_filter.mp hq with ⟨_, hqneq⟩
    let δ := dist (articleRegularPolygonAngle γ q.1) (articleRegularPolygonAngle γ q.2)
    have hδ : 0 < δ := by
      apply dist_pos.mpr
      intro heq
      exact hqneq ((articleRegularPolygonAngle_injective hγ) heq)
    refine ⟨δ, hδ, ?_⟩
    intro i j hij
    have hp : (i, j) ∈ pairs := by
      apply Finset.mem_filter.mpr
      constructor
      · exact Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩
      · exact hij
    have h := hmin (i, j) hp
    simpa only [δ] using h
  · refine ⟨1, by norm_num, ?_⟩
    intro i j hij
    have hp : (i, j) ∈ pairs := by
      apply Finset.mem_filter.mpr
      constructor
      · exact Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩
      · exact hij
    exact (hpairs ⟨(i, j), hp⟩).elim

/-- Convergence of the exact full-centre angles to their regular polygon
implies a fixed positive angular gap, uniformly over the finite family. The
interface contains only the article's angle convergence; this separation is
derived here. -/
theorem exact_doubling_full_centres_eventually_uniformly_angle_separated
    {γ : ℕ} (data : ExactDoublingFullCentreAngles γ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ d : ℝ in 𝓝[>] (0 : ℝ),
      ∀ i j : Fin γ, i ≠ j → δ ≤ dist (data.angle d i) (data.angle d j) := by
  classical
  obtain ⟨gap, hgap, hgap_le⟩ :=
    article_regular_polygon_has_uniform_angle_gap data.gamma_pos
  let δ := gap / 2
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hpair (i j : Fin γ) (hij : i ≠ j) :
      ∀ᶠ d : ℝ in 𝓝[>] (0 : ℝ), δ < dist (data.angle d i) (data.angle d j) := by
    have hdist := (data.angle_tendsto i).dist (data.angle_tendsto j)
    have hlim : δ < dist (articleRegularPolygonAngle γ i)
        (articleRegularPolygonAngle γ j) := by
      dsimp [δ]
      linarith [hgap_le i j hij]
    exact (tendsto_order.mp hdist).1 δ hlim
  let allPairs : Finset (Fin γ × Fin γ) := Finset.univ.product Finset.univ
  have hall : ∀ᶠ d : ℝ in 𝓝[>] (0 : ℝ),
      ∀ q ∈ allPairs, q.1 = q.2 ∨
        δ < dist (data.angle d q.1) (data.angle d q.2) := by
    apply (Finset.eventually_all allPairs).2
    intro q hq
    by_cases hqeq : q.1 = q.2
    · exact Filter.Eventually.of_forall (fun _ => Or.inl hqeq)
    · exact (hpair q.1 q.2 hqeq).mono (fun _ h => Or.inr h)
  refine ⟨δ, hδ, hall.mono ?_⟩
  intro d hd i j hij
  have h := hd (i, j) (by
    dsimp [allPairs]
    exact Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩)
  rcases h with hEq | hDist
  · exact (hij hEq).elim
  · exact le_of_lt hDist


/-! A polynomial lower bound on the actual full-centre scale is needed by the
finite trace adapter, whose source support has fixed radius two. -/

theorem filled_doubling_full_centre_scale_polynomial_lower
    {d x : ℝ} (hd0 : 0 < d) (hd : d ≤ 1 / 2)
    (hx : -1 ≤ x) :
    (3 / (20 * Real.exp 1)) * (1 / d) ^ 10 ≤
      filledDoublingScale d (filledDoublingT d + x) := by
  let t := filledDoublingT d + x
  have hA : 0 ≤ filledDoublingA d := filledDoublingA_nonneg hd
  have hClo : 1 / 2 ≤ filledDoublingC d := filledDoublingC_lower hd
  have hCup : filledDoublingC d ≤ 4 / 5 := filledDoublingC_upper hd0.le
  have hsqrt : 3 / 5 ≤ Real.sqrt (1 - (filledDoublingC d) ^ 2) := by
    apply Real.le_sqrt_of_sq_le
    nlinarith [hCup]
  have hcoef : 3 / 10 ≤ filledDoublingC d *
      Real.sqrt (1 - (filledDoublingC d) ^ 2) := by
    nlinarith [hClo, hsqrt]
  have hcosh : Real.exp t / 2 ≤ Real.cosh t := by
    rw [Real.cosh_eq]
    have hpos : 0 ≤ Real.exp (-t) := (Real.exp_pos _).le
    nlinarith
  have hscaleBase : (3 / 20) * Real.exp t ≤ filledDoublingScale d t := by
    calc
      (3 / 20) * Real.exp t = (3 / 10) * (Real.exp t / 2) := by ring
      _ ≤ (filledDoublingC d * Real.sqrt (1 - (filledDoublingC d) ^ 2)) *
          (Real.exp t / 2) :=
        mul_le_mul_of_nonneg_right hcoef (by positivity)
      _ ≤ (filledDoublingC d * Real.sqrt (1 - (filledDoublingC d) ^ 2)) *
          Real.cosh t :=
        mul_le_mul_of_nonneg_left hcosh (by positivity)
      _ = filledDoublingScale d t := by
        unfold filledDoublingScale
        ring
  have htlog : 10 * Real.log (1 / d) - 1 ≤ t := by
    dsimp [t, filledDoublingT]
    linarith [hA, hx]
  have hexp10 : Real.exp (10 * Real.log (1 / d)) = (1 / d) ^ 10 := by
    rw [show 10 * Real.log (1 / d) = (10 : ℕ) * Real.log (1 / d) by norm_num,
      Real.exp_nat_mul, Real.exp_log (one_div_pos.mpr hd0)]
  have hexpLower : Real.exp (10 * Real.log (1 / d) - 1) =
      (1 / d) ^ 10 / Real.exp 1 := by
    rw [Real.exp_sub, hexp10]
  calc
    (3 / (20 * Real.exp 1)) * (1 / d) ^ 10 =
        (3 / 20) * Real.exp (10 * Real.log (1 / d) - 1) := by
      rw [hexpLower]
      field_simp
    _ ≤ (3 / 20) * Real.exp t := by
      exact mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr htlog) (by norm_num)
    _ ≤ filledDoublingScale d t := hscaleBase

/-- The scale-normalized separation condition used by the finite correction
trace adapter holds between distinct full centres, for every receiving circle
whose radius is no larger than the article cut radius. -/
theorem exact_doubling_full_centres_eventually_correction_support_separated
    {γ : ℕ} (offsets : ExactDoublingCentreOffsets (Fin γ))
    (angles : ExactDoublingFullCentreAngles γ) :
    ∀ᶠ d : ℝ in 𝓝[>] (0 : ℝ), ∀ i j : Fin γ, i ≠ j →
      ∀ S : ℝ, 0 ≤ S → S ≤ articleDoublingCutRadius offsets d →
        2 +
          (filledDoublingScale d (filledDoublingT d + offsets.shift d i) /
            filledDoublingScale d (filledDoublingT d + offsets.shift d j)) * S <
        filledDoublingScale d (filledDoublingT d + offsets.shift d i) *
          dist (filledDoublingT d + offsets.shift d j, angles.angle d j)
            (filledDoublingT d + offsets.shift d i, angles.angle d i) := by
  classical
  obtain ⟨gap, hgap, hangles⟩ :=
    exact_doubling_full_centres_eventually_uniformly_angle_separated angles
  let Kratio : ℝ := 1 + 2 * Real.exp 2
  have hKpos : 0 < Kratio := by dsimp [Kratio]; positivity
  have hKge : 1 ≤ Kratio := by
    dsimp [Kratio]
    linarith [Real.exp_pos (2 : ℝ)]
  have hInvK : 0 < 1 / Kratio := one_div_pos.mpr hKpos
  have hRsmall := exact_doubling_cut_radius_eventually_lt offsets
    (ε := 1 / Kratio) hInvK
  have hlocal := exact_doubling_centres_eventually_unit_bounded offsets
  have hinv : Tendsto (fun d : ℝ => 1 / d) (𝓝[>] (0 : ℝ)) atTop := by
    simpa only [one_div] using tendsto_inv_nhdsGT_zero
  have hpow : Tendsto (fun d : ℝ => (1 / d) ^ 10)
      (𝓝[>] (0 : ℝ)) atTop :=
    (Filter.tendsto_pow_atTop (by norm_num : 10 ≠ 0)).comp hinv
  let Cscale : ℝ := 3 / (20 * Real.exp 1)
  have hCscale : 0 < Cscale := by dsimp [Cscale]; positivity
  have hscaleLarge : ∀ᶠ d : ℝ in 𝓝[>] (0 : ℝ),
      4 / gap < Cscale * (1 / d) ^ 10 := by
    have hpowLarge := hpow.eventually_gt_atTop ((4 / gap) / Cscale)
    filter_upwards [hpowLarge] with d hd
    have hmul := mul_lt_mul_of_pos_right hd hCscale
    have heq : ((4 / gap) / Cscale) * Cscale = 4 / gap := by
      field_simp [Cscale, hCscale.ne']
    rw [heq] at hmul
    simpa [Cscale, mul_comm] using hmul
  have hdhalf : ∀ᶠ d : ℝ in 𝓝[>] (0 : ℝ), d ≤ 1 / 2 :=
    (eventually_le_nhds (by norm_num : (0 : ℝ) < 1 / 2)).filter_mono nhdsWithin_le_nhds
  filter_upwards [hangles, hRsmall, hlocal, hscaleLarge, hdhalf,
      self_mem_nhdsWithin] with d hangles hRsmall hlocal hscaleLarge hdhalf hd0
  change 0 < d at hd0
  have hRnonneg : 0 ≤ articleDoublingCutRadius offsets d := by
    dsimp [articleDoublingCutRadius]
    positivity
  have hRlt : articleDoublingCutRadius offsets d < 1 / Kratio := by
    have h := hRsmall
    dsimp [Kratio] at h ⊢
    nlinarith [hRnonneg, hInvK]
  intro i j hij S hS hSR
  let ti := filledDoublingT d + offsets.shift d i
  let tj := filledDoublingT d + offsets.shift d j
  let ki := filledDoublingScale d ti
  let kj := filledDoublingScale d tj
  have hi := hlocal i
  have hj := hlocal j
  have hti : filledDoublingA d ≤ ti := by
    have h := filled_doubling_full_centre_height_lower_of_local_shift
      hd0 hdhalf (abs_le.mp hi).1
    linarith
  have htj : filledDoublingA d ≤ tj := by
    have h := filled_doubling_full_centre_height_lower_of_local_shift
      hd0 hdhalf (abs_le.mp hj).1
    linarith
  have hkiPos : 0 < ki := filledDoublingScale_pos hd0.le hdhalf hti
  have hkjPos : 0 < kj := filledDoublingScale_pos hd0.le hdhalf htj
  have hkiLarge : 4 / gap < ki := by
    have hpoly := filled_doubling_full_centre_scale_polynomial_lower
      (d := d) (x := offsets.shift d i) hd0 hdhalf (abs_le.mp hi).1
    have hkiPoly : Cscale * (1 / d) ^ 10 ≤ ki := by
      unfold ki
      simpa [Cscale, ti, filledDoublingT] using hpoly
    exact hscaleLarge.trans_le hkiPoly
  have htime : |ti - tj| ≤ 2 := by
    have hdiff : ti - tj = offsets.shift d i - offsets.shift d j := by
      dsimp [ti, tj]
      ring
    rw [hdiff]
    calc
      |offsets.shift d i - offsets.shift d j|
          ≤ |offsets.shift d i| + |offsets.shift d j| := abs_sub _ _
      _ ≤ 2 := by nlinarith [abs_le.mp hi, abs_le.mp hj]
  have hratioVar := filledDoubling_scale_ratio_variation hd0.le hdhalf htime
  have hratio : ki / kj ≤ Kratio := by
    have hvar : |ki / kj - 1| ≤ 2 * Real.exp 2 := by
      calc
        |ki / kj - 1| ≤ Real.exp 2 * |ti - tj| := by
          simpa only [ki, kj] using hratioVar
        _ ≤ 2 * Real.exp 2 := by
          nlinarith [htime, abs_nonneg (ti - tj), Real.exp_pos (2 : ℝ)]
    dsimp [Kratio]
    have := le_abs_self (ki / kj - 1)
    linarith
  have hratioNonneg : 0 ≤ ki / kj := div_nonneg hkiPos.le hkjPos.le
  have hratioS : (ki / kj) * S < 1 := by
    have hmul : (ki / kj) * S ≤ Kratio * articleDoublingCutRadius offsets d := by
      calc
        _ ≤ Kratio * S := mul_le_mul_of_nonneg_right hratio hS
        _ ≤ Kratio * articleDoublingCutRadius offsets d :=
          mul_le_mul_of_nonneg_left hSR hKpos.le
    have hlt := mul_lt_mul_of_pos_left hRlt hKpos
    have hcancel : Kratio * (1 / Kratio) = 1 := by field_simp [hKpos.ne']
    rw [hcancel] at hlt
    exact hmul.trans_lt hlt
  have hangle : gap ≤ dist (angles.angle d i) (angles.angle d j) :=
    hangles i j hij
  have hpair : gap ≤ dist (tj, angles.angle d j) (ti, angles.angle d i) := by
    rw [Prod.dist_eq]
    have hangle' : gap ≤ dist (angles.angle d j) (angles.angle d i) := by
      simpa only [dist_comm] using hangle
    exact hangle'.trans (le_max_right _ _)
  have hlarge : 4 < ki * dist (tj, angles.angle d j) (ti, angles.angle d i) := by
    calc
      4 = (4 / gap) * gap := by field_simp [hgap.ne']
      _ < ki * gap := mul_lt_mul_of_pos_right hkiLarge hgap
      _ ≤ ki * dist (tj, angles.angle d j) (ti, angles.angle d i) :=
        mul_le_mul_of_nonneg_left hpair hkiPos.le
  change 2 + (ki / kj) * S < ki * dist (tj, angles.angle d j) (ti, angles.angle d i)
  linarith

end Steklov.Realization.Analytic
