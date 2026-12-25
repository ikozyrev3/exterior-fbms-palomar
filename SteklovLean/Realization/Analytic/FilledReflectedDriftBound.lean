module

public import SteklovLean.Realization.Analytic.FilledReflectedDiskJet
import all SteklovLean.Realization.Analytic.FilledReflectedDiskJet

@[expose] public section

/-! For lem:lift: the equation of a Neumann height in log-polar coordinates around a centre. If
`J_tt + J_θθ + β J_t + V J = g`, the flat Laplacian of the reflected height is `r² g` up to terms bounded
by the gradient and the function. The coefficient of the drift jumps across the seam `t = t₀`, but
`J_t = 0` there, so the product keeps its Hölder norm up to a factor `2`. -/

noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set
local instance localInstance_e9613b20_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- A sign change across a set where the source vanishes costs a factor `2` on a strip. -/
theorem norm_restriction_signChange_le {a : ℝ} {α : ℝ≥0} {L R : ℝ} (g G : FilledCylinderSource a α)
    (h : FilledCylinder a → ℝ) (hc : Continuous h) (hz : ∀ p, h p = 0 → values g p = 0)
    (hG : ∀ p, values G p = if 0 ≤ h p then values g p else -values g p) :
    ‖sourceRestriction (filledRadialStrip a L R) G‖ ≤
      2 * ‖sourceRestriction (filledRadialStrip a L R) g‖ := by
  set S := filledRadialStrip a L R with hS
  set N := ‖sourceRestriction S g‖ with hN
  have hN0 : 0 ≤ N := norm_nonneg _
  have habs (p : FilledCylinder a) : |values G p| = |values g p| := by
    rw [hG]; split_ifs <;> simp
  have hgv (p : S) : |values g p.val| ≤ N := abs_values_le_norm (sourceRestriction S g) p
  have hgh (p q : S) : |values g p.val - values g q.val| ≤ N * dist p.val q.val ^ (α : ℝ) :=
    values_holder_bound (sourceRestriction S g) p q
  have hcross (p q : S) (hp : 0 ≤ h p.val) (hq : h q.val < 0) :
      |values g p.val| + |values g q.val| ≤ 2 * N * dist p.val q.val ^ (α : ℝ) := by
    obtain ⟨η, hη, hηd⟩ := exists_circle_difference_lift p.val.2 q.val.2
    have ht0 (τ : unitInterval) : a ≤ (1 - τ.val) * p.val.1.val + τ.val * q.val.1.val := by
      have h1 : a ≤ p.val.1.val := p.val.1.property
      have h2 : a ≤ q.val.1.val := q.val.1.property
      nlinarith [τ.property.1, τ.property.2]
    let γ : unitInterval → FilledCylinder a := fun τ =>
      (⟨(1 - τ.val) * p.val.1.val + τ.val * q.val.1.val, ht0 τ⟩,
        p.val.2 - ((τ.val * η : ℝ) : AddCircle (2 * Real.pi)))
    have hγ : Continuous γ := by
      refine Continuous.prodMk (Continuous.subtype_mk (by fun_prop) _) ?_
      exact continuous_const.sub ((AddCircle.continuous_mk' _).comp (by fun_prop))
    have hγ0 : γ 0 = p.val := by
      refine Prod.ext (Subtype.ext ?_) ?_ <;> simp [γ]
    have hγ1 : γ 1 = q.val := by
      refine Prod.ext (Subtype.ext ?_) ?_
      · simp [γ]
      · simpa [γ] using hη
    obtain ⟨τ, -, hτ⟩ : (0 : ℝ) ∈ (h ∘ γ) '' univ := by
      have hi := (isPreconnected_univ (α := unitInterval)).intermediate_value (mem_univ 1)
        (mem_univ 0) (hc.comp hγ).continuousOn
      exact hi ⟨by simp only [Function.comp_apply, hγ1]; exact hq.le,
        by simp only [Function.comp_apply, hγ0]; exact hp⟩
    have hmS : γ τ ∈ S := by
      have h1 := p.property
      have h2 := q.property
      constructor
      · change L ≤ (1 - τ.val) * p.val.1.val + τ.val * q.val.1.val
        nlinarith [τ.property.1, τ.property.2, h1.1, h2.1]
      · change (1 - τ.val) * p.val.1.val + τ.val * q.val.1.val ≤ R
        nlinarith [τ.property.1, τ.property.2, h1.2, h2.2]
    have hm0 : values g (γ τ) = 0 := hz _ hτ
    have hd1 : |p.val.1.val - q.val.1.val| ≤ dist p.val q.val := by
      rw [Prod.dist_eq, Subtype.dist_eq, Real.dist_eq]; exact le_max_left _ _
    have hd2 : |η| ≤ dist p.val q.val := by
      rw [hηd, Prod.dist_eq]; exact le_max_right _ _
    have hτ0 := τ.property.1
    have hτ1 := τ.property.2
    have hdp : dist p.val (γ τ) ≤ dist p.val q.val := by
      rw [Prod.dist_eq (x := p.val) (y := γ τ)]
      refine max_le ?_ ?_
      · rw [Subtype.dist_eq, Real.dist_eq]
        change |p.val.1.val - ((1 - τ.val) * p.val.1.val + τ.val * q.val.1.val)| ≤ _
        rw [show p.val.1.val - ((1 - τ.val) * p.val.1.val + τ.val * q.val.1.val) =
          τ.val * (p.val.1.val - q.val.1.val) by ring, abs_mul, abs_of_nonneg hτ0]
        exact (mul_le_of_le_one_left (abs_nonneg _) hτ1).trans hd1
      · rw [dist_eq_norm]
        change ‖p.val.2 - (p.val.2 - ((τ.val * η : ℝ) : AddCircle (2 * Real.pi)))‖ ≤ _
        rw [sub_sub_cancel]
        refine (QuotientAddGroup.norm_mk_le_norm (m := τ.val * η)).trans ?_
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hτ0]
        exact (mul_le_of_le_one_left (abs_nonneg _) hτ1).trans hd2
    have hdq : dist q.val (γ τ) ≤ dist p.val q.val := by
      rw [Prod.dist_eq (x := q.val) (y := γ τ)]
      refine max_le ?_ ?_
      · rw [Subtype.dist_eq, Real.dist_eq]
        change |q.val.1.val - ((1 - τ.val) * p.val.1.val + τ.val * q.val.1.val)| ≤ _
        rw [show q.val.1.val - ((1 - τ.val) * p.val.1.val + τ.val * q.val.1.val) =
          -((1 - τ.val) * (p.val.1.val - q.val.1.val)) by ring, abs_neg, abs_mul,
          abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - τ.val)]
        exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith)).trans hd1
      · rw [dist_eq_norm, ← hη]
        change ‖p.val.2 - (η : AddCircle (2 * Real.pi)) -
          (p.val.2 - ((τ.val * η : ℝ) : AddCircle (2 * Real.pi)))‖ ≤ _
        rw [sub_sub_sub_cancel_left, ← AddCircle.coe_sub]
        refine (QuotientAddGroup.norm_mk_le_norm (m := τ.val * η - η)).trans ?_
        rw [Real.norm_eq_abs, show τ.val * η - η = -((1 - τ.val) * η) by ring, abs_neg, abs_mul,
          abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - τ.val)]
        exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith)).trans hd2
    have e1 := hgh p ⟨γ τ, hmS⟩
    have e2 := hgh q ⟨γ τ, hmS⟩
    simp only [hm0, sub_zero] at e1 e2
    have f1 := Real.rpow_le_rpow dist_nonneg hdp α.coe_nonneg
    have f2 := Real.rpow_le_rpow dist_nonneg hdq α.coe_nonneg
    have g1 := e1.trans (mul_le_mul_of_nonneg_left f1 hN0)
    have g2 := e2.trans (mul_le_mul_of_nonneg_left f2 hN0)
    linarith
  have hC : 0 ≤ 2 * N := by positivity
  have hh : HolderWith ⟨2 * N, hC⟩ α (values (sourceRestriction S G)) := by
    apply holderWith_of_real_bound
    intro p q
    change |values G p.val - values G q.val| ≤ 2 * N * dist p.val q.val ^ (α : ℝ)
    have hdn : 0 ≤ dist p.val q.val ^ (α : ℝ) := by positivity
    have hsame := hgh p q
    have hle : N * dist p.val q.val ^ (α : ℝ) ≤ 2 * N * dist p.val q.val ^ (α : ℝ) := by
      nlinarith [mul_nonneg hN0 hdn]
    rw [hG, hG]
    split_ifs with h1 h2 h2
    · exact hsame.trans hle
    · have := hcross p q h1 (not_le.mp h2)
      rw [sub_neg_eq_add]
      exact (abs_add_le _ _).trans this
    · have := hcross q p h2 (not_le.mp h1)
      rw [dist_comm q.val p.val] at this
      calc |-values g p.val - values g q.val| = |values g q.val + values g p.val| := by
            rw [← abs_neg]; congr 1; ring
        _ ≤ _ := (abs_add_le _ _).trans this
    · rw [neg_sub_neg, abs_sub_comm]
      exact hsame.trans hle
  rw [norm_source_eq_max_nnHolderNorm]
  refine max_le ?_ ?_
  · refine (BoundedContinuousFunction.norm_le hC).mpr fun p => ?_
    change |values G p.val| ≤ _
    rw [habs]
    linarith [hgv p]
  · exact_mod_cast hh.nnholderNorm_le

section
variable {b a : ℝ} {α : ℝ≥0}

/-- Log-polar coordinates around `(s, θ)`, folded into the sheet `t ≥ b`:
`(x, φ) ↦ (b + |s + e^{-x} cos φ - b|, θ + e^{-x} sin φ)`. -/
def centreFoldMap (b s θ : ℝ) {a : ℝ} (ha : 0 ≤ a) : C(FilledCylinder a, FilledCylinder b) :=
  (filledCylinderFold b).comp ((filledReflectedPlaneMap θ).comp ((diskShift a s).comp (logPolarMap ha)))

theorem centreFoldMap_lipschitz (b s θ : ℝ) (ha : 0 ≤ a) : LipschitzWith 6 (centreFoldMap b s θ ha) := by
  have h := (filledCylinderFold_lipschitz b).comp ((filledReflectedPlaneMap_lipschitz θ).comp
    ((diskShift_lipschitz a s).comp (logPolarMap_lipschitz ha)))
  exact h.weaken (by norm_num)

/-- A source on the sheet in log-polar coordinates around `(s, θ)`. -/
def centrePull (b s θ : ℝ) (ha : 0 ≤ a) (g : FilledCylinderSource b α) : FilledCylinderSource a α :=
  lipschitzSourcePullback (centreFoldMap b s θ ha) (centreFoldMap_lipschitz b s θ ha) g

theorem centrePull_values (s θ : ℝ) (ha : 0 ≤ a) (g : FilledCylinderSource b α) (p : FilledCylinder a) :
    values (centrePull b s θ ha g) p = values g (centreFoldMap b s θ ha p) := rfl

theorem norm_centrePull_le (hα1 : (α : ℝ) ≤ 1) (s θ : ℝ) (ha : 0 ≤ a) (g : FilledCylinderSource b α) :
    ‖centrePull b s θ ha g‖ ≤ 6 * ‖g‖ := by
  refine (norm_lipschitzSourcePullback_le _ _ g).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg g))
  refine max_le (by norm_num) ?_
  calc ((6 : ℝ≥0) : ℝ) ^ (α : ℝ) ≤ ((6 : ℝ≥0) : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hα1
    _ = 6 := by norm_num

/-- `r²` as a source. -/
def logPolarSquare (ha : 0 ≤ a) (hα1 : (α : ℝ) ≤ 1) : FilledCylinderSource a α :=
  sourceProduct (logPolarX ha hα1) (logPolarX ha hα1) + sourceProduct (logPolarY ha hα1) (logPolarY ha hα1)

theorem logPolarSquare_real (ha : 0 ≤ a) (hα1 : (α : ℝ) ≤ 1) (x : Ici a) (φ : ℝ) :
    values (logPolarSquare ha hα1) (x, (φ : AddCircle (2 * Real.pi))) = Real.exp (-x.val) ^ 2 := by
  change values (logPolarX ha hα1) _ * values (logPolarX ha hα1) _ +
    values (logPolarY ha hα1) _ * values (logPolarY ha hα1) _ = _
  rw [logPolarX_real, logPolarY_real]
  linear_combination Real.exp (-x.val) ^ 2 * Real.sin_sq_add_cos_sq φ

theorem norm_logPolarX_le (ha : 0 ≤ a) (hα1 : (α : ℝ) ≤ 1) :
    ‖logPolarX ha hα1‖ ≤ 6 ∧ ‖logPolarY ha hα1‖ ≤ 6 := by
  have hr : ‖logPolarRadiusSource ha hα1‖ ≤ 2 :=
    (norm_boundedLipschitzHolderSource_le _ _ 1 1 zero_le_one _ zero_le_one _).trans (by norm_num)
  exact ⟨(norm_filledFirstAngularProductSource_le hα1 false _).trans (by linarith),
    (norm_filledFirstAngularProductSource_le hα1 true _).trans (by linarith)⟩

theorem norm_logPolarSquare_le (ha : 0 ≤ a) (hα1 : (α : ℝ) ≤ 1) : ‖logPolarSquare ha hα1‖ ≤ 144 := by
  obtain ⟨hx, hy⟩ := norm_logPolarX_le ha hα1
  have h (f : FilledCylinderSource a α) (hf : ‖f‖ ≤ 6) : ‖sourceProduct f f‖ ≤ 72 := by
    have := norm_sourceProduct_le f f
    nlinarith [norm_nonneg f]
  exact (norm_add_le _ _).trans (by linarith [h _ hx, h _ hy])

theorem norm_sourceRestriction_product_le (D : Set (FilledCylinder a)) (f g : FilledCylinderSource a α) :
    ‖sourceRestriction D (sourceProduct f g)‖ ≤ 2 * ‖f‖ * ‖sourceRestriction D g‖ := by
  have he : sourceRestriction D (sourceProduct f g) =
      sourceProduct (sourceRestriction D f) (sourceRestriction D g) := source_ext fun _ => rfl
  rw [he]
  refine (norm_sourceProduct_le _ _).trans ?_
  have hf : ‖sourceRestriction D f‖ ≤ ‖f‖ := norm_nonexpandingSourcePullback_le _ _ _
  gcongr

variable (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) ≤ 1) (J : FilledC2HolderJet b α)
  (hB : ∀ θ, filledJetRobinValue 0 J θ = 0) (s θ : ℝ) (ha : 0 ≤ a)

/-- `r² J_t`, folded into the sheet, is bounded on each strip by the log-polar gradient. -/
theorem norm_centrePull_drift_le (L R : ℝ) :
    let U := (reflectedDiskJet hα J hB s θ a).jet ha hα1
    ‖sourceRestriction (filledRadialStrip a L R)
        (sourceProduct (logPolarSquare ha hα1) (centrePull b s θ ha (J.val 1)))‖ ≤
      24 * (‖sourceRestriction (filledRadialStrip a L R) (U.val 1)‖ +
        ‖sourceRestriction (filledRadialStrip a L R) (U.val 2)‖) := by
  intro U
  set S := filledRadialStrip a L R
  set X := logPolarX ha hα1 with hX
  set Y := logPolarY ha hα1 with hY
  let g : FilledCylinderSource a α := -(sourceProduct X (U.val 1) + sourceProduct Y (U.val 2))
  let w := reflectedDiskJet hα J hB s θ a
  have hg (x : Ici a) (φ : ℝ) : values g (x, (φ : AddCircle (2 * Real.pi))) =
      Real.exp (-x.val) ^ 2 *
        w.f 1 (Real.exp (-x.val) * Real.cos φ, Real.exp (-x.val) * Real.sin φ) := by
    have hc := w.coordinates_real ha hα1 x φ
    change -(values X _ * values (w.coordinates ha hα1 1) _ +
      values Y _ * values (w.coordinates ha hα1 2) _) = _
    rw [hc.2.1, hc.2.2.1, hX, hY, logPolarX_real, logPolarY_real]
    linear_combination Real.exp (-x.val) ^ 2 *
      w.f 1 (Real.exp (-x.val) * Real.cos φ, Real.exp (-x.val) * Real.sin φ) * Real.sin_sq_add_cos_sq φ
  let h : FilledCylinder a → ℝ := fun p => s + values X p - b
  have hh : Continuous h := (continuous_const.add (values X).continuous).sub continuous_const
  have hw (x : Ici a) (φ : ℝ) : w.f 1 (Real.exp (-x.val) * Real.cos φ, Real.exp (-x.val) * Real.sin φ) =
      if 0 ≤ h (x, (φ : AddCircle (2 * Real.pi))) then
        values (J.val 1) (centreFoldMap b s θ ha (x, (φ : AddCircle (2 * Real.pi))))
      else -values (J.val 1) (centreFoldMap b s θ ha (x, (φ : AddCircle (2 * Real.pi)))) := by
    have hm : centreFoldMap b s θ ha (x, (φ : AddCircle (2 * Real.pi))) =
        filledCylinderFold b (s + Real.exp (-x.val) * Real.cos φ,
          ((θ + Real.exp (-x.val) * Real.sin φ : ℝ) : AddCircle (2 * Real.pi))) := by
      change filledCylinderFold b (s + (logPolarMap ha _).val.1,
        ((θ + (logPolarMap ha _).val.2 : ℝ) : AddCircle (2 * Real.pi))) = _
      rw [logPolarMap_real]
    have hiff : 0 ≤ h (x, (φ : AddCircle (2 * Real.pi))) ↔ b ≤ s + Real.exp (-x.val) * Real.cos φ := by
      change 0 ≤ s + values X _ - b ↔ _
      rw [hX, logPolarX_real, sub_nonneg]
    simp only [hiff, hm]
    rfl
  have hzero : ∀ p, h p = 0 → values g p = 0 := by
    rintro ⟨x, ψ⟩ hp
    obtain ⟨φ, rfl⟩ := QuotientAddGroup.mk_surjective ψ
    have hp' : s + values X (x, (φ : AddCircle (2 * Real.pi))) - b = 0 := hp
    rw [hX, logPolarX_real] at hp'
    refine (hg x φ).trans ?_
    have h0 : w.f 1 (Real.exp (-x.val) * Real.cos φ, Real.exp (-x.val) * Real.sin φ) =
        filledOddReflectedValue (J.val 1) (s + Real.exp (-x.val) * Real.cos φ,
          ((θ + Real.exp (-x.val) * Real.sin φ : ℝ) : AddCircle (2 * Real.pi))) := rfl
    have hfold : (filledCylinderFold b (s + Real.exp (-x.val) * Real.cos φ,
        ((θ + Real.exp (-x.val) * Real.sin φ : ℝ) : AddCircle (2 * Real.pi)))) =
        ((⟨b, le_refl b⟩ : Ici b),
          ((θ + Real.exp (-x.val) * Real.sin φ : ℝ) : AddCircle (2 * Real.pi))) := by
      refine Prod.ext (Subtype.ext ?_) rfl
      change b + |s + Real.exp (-x.val) * Real.cos φ - b| = b
      rw [hp', abs_zero, add_zero]
    have h1 : values (J.val 1) ((⟨b, le_refl b⟩ : Ici b),
        ((θ + Real.exp (-x.val) * Real.sin φ : ℝ) : AddCircle (2 * Real.pi))) = 0 :=
      filledNeumann_boundary_radial_zero J hB _
    rw [h0, filledOddReflectedValue, hfold, h1, neg_zero, ite_self, mul_zero]
  have hG : ∀ p, values (sourceProduct (logPolarSquare ha hα1) (centrePull b s θ ha (J.val 1))) p =
      if 0 ≤ h p then values g p else -values g p := by
    rintro ⟨x, ψ⟩
    obtain ⟨φ, rfl⟩ := QuotientAddGroup.mk_surjective ψ
    change values (logPolarSquare ha hα1) (x, (φ : AddCircle (2 * Real.pi))) *
      values (J.val 1) (centreFoldMap b s θ ha (x, (φ : AddCircle (2 * Real.pi)))) =
        if 0 ≤ h (x, (φ : AddCircle (2 * Real.pi))) then values g (x, (φ : AddCircle (2 * Real.pi)))
        else -values g (x, (φ : AddCircle (2 * Real.pi)))
    rw [logPolarSquare_real, hg, hw]
    split_ifs <;> ring
  refine (norm_restriction_signChange_le g _ h hh hzero hG).trans ?_
  obtain ⟨hx, hy⟩ := norm_logPolarX_le (a := a) ha hα1
  have e : sourceRestriction S g = -(sourceRestriction S (sourceProduct X (U.val 1)) +
      sourceRestriction S (sourceProduct Y (U.val 2))) := source_ext fun _ => rfl
  rw [e, norm_neg]
  have h1 := norm_sourceRestriction_product_le S X (U.val 1)
  have h2 := norm_sourceRestriction_product_le S Y (U.val 2)
  have h3 := norm_add_le (sourceRestriction S (sourceProduct X (U.val 1)))
    (sourceRestriction S (sourceProduct Y (U.val 2)))
  have n1 := norm_nonneg (sourceRestriction S (U.val 1))
  have n2 := norm_nonneg (sourceRestriction S (U.val 2))
  nlinarith [mul_le_mul_of_nonneg_right hx n1, mul_le_mul_of_nonneg_right hy n2]

/-- The equation in log-polar coordinates. -/
theorem reflectedDisk_flatSource (β V g : FilledCylinderSource b α)
    (he : ∀ p, values (J.val 3) p + values (J.val 5) p + values β p * values (J.val 1) p +
      values V p * values (J.val 0) p = values g p) :
    let U := (reflectedDiskJet hα J hB s θ a).jet ha hα1
    filledJetFlatSource U = sourceProduct (logPolarSquare ha hα1) (centrePull b s θ ha g) -
      sourceProduct (centrePull b s θ ha β)
        (sourceProduct (logPolarSquare ha hα1) (centrePull b s θ ha (J.val 1))) -
      sourceProduct (sourceProduct (logPolarSquare ha hα1) (centrePull b s θ ha V)) (U.val 0) := by
  intro U
  apply source_ext
  rintro ⟨x, ψ⟩
  obtain ⟨φ, rfl⟩ := QuotientAddGroup.mk_surjective ψ
  let w := reflectedDiskJet hα J hB s θ a
  let P : FilledCylinder a := (x, (φ : AddCircle (2 * Real.pi)))
  have hm : centreFoldMap b s θ ha P =
      filledCylinderFold b (s + Real.exp (-x.val) * Real.cos φ,
        ((θ + Real.exp (-x.val) * Real.sin φ : ℝ) : AddCircle (2 * Real.pi))) := by
    change filledCylinderFold b (s + (logPolarMap ha _).val.1,
      ((θ + (logPolarMap ha _).val.2 : ℝ) : AddCircle (2 * Real.pi))) = _
    rw [logPolarMap_real]
  have hflat := w.jet_flatSource_real ha hα1 x φ
  have h3 : w.f 3 (Real.exp (-x.val) * Real.cos φ, Real.exp (-x.val) * Real.sin φ) =
      values (J.val 3) (centreFoldMap b s θ ha P) := by rw [hm]; rfl
  have h5 : w.f 5 (Real.exp (-x.val) * Real.cos φ, Real.exp (-x.val) * Real.sin φ) =
      values (J.val 5) (centreFoldMap b s θ ha P) := by rw [hm]; rfl
  have h0 : values (U.val 0) P = values (J.val 0) (centreFoldMap b s θ ha P) := by
    rw [hm]
    exact (w.coordinates_real ha hα1 x φ).1
  rw [h3, h5] at hflat
  refine hflat.trans ?_
  change _ = values (logPolarSquare ha hα1) P * values g (centreFoldMap b s θ ha P) -
    values β (centreFoldMap b s θ ha P) *
      (values (logPolarSquare ha hα1) P * values (J.val 1) (centreFoldMap b s θ ha P)) -
    values (logPolarSquare ha hα1) P * values V (centreFoldMap b s θ ha P) * values (U.val 0) P
  rw [h0, show values (logPolarSquare ha hα1) P = Real.exp (-x.val) ^ 2 from logPolarSquare_real ha hα1 x φ]
  linear_combination Real.exp (-x.val) ^ 2 * he (centreFoldMap b s θ ha P)

end


end Steklov.Realization.Analytic
