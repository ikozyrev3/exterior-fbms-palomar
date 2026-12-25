module

public import SteklovLean.Realization.Analytic.FilledCylinderInversePair
public import SteklovLean.Realization.Analytic.FilledCylinderProfileHolder
public import SteklovLean.Realization.Analytic.FilledStripRestrictionNorm

@[expose] public section

/-! For lem:lift: the weighted estimate on the end. A solution on the filled sheet
which is homogeneous for `t ≥ t₁` is controlled on `t ≥ t₁ + 2`, with its limit and in the weighted
`C^{2,α}` norm, by its value and radial derivative on the strip `[t₁, t₁ + 3]`. The proof cuts the solution off and applies
the inverse on the filled sheet to the commutator, which lives in `[t₁ + 1, t₁ + 2]`. -/

noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set
local instance localInstance_2dfe17ea_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

variable {a : ℝ} {α : ℝ≥0}

/-- A compactly supported radial profile with three derivatives is a jet on the sheet. -/
theorem exists_compact_radial_jet (hα1 : (α : ℝ) ≤ 1) (v : Fin 4 → ℝ → ℝ)
    (hd : ∀ (n : Fin 3) (t : ℝ), HasDerivAt (v n.castSucc) (v n.succ t) t)
    (hc : Continuous (v 3)) (hs : ∀ n, HasCompactSupport (v n)) :
    ∃ Ψ : FilledC2HolderJet a α, ∀ p,
      values (Ψ.val 0) p = v 0 p.1.val ∧ values (Ψ.val 1) p = v 1 p.1.val ∧ values (Ψ.val 2) p = 0 ∧
      values (Ψ.val 3) p = v 2 p.1.val ∧ values (Ψ.val 4) p = 0 ∧ values (Ψ.val 5) p = 0 := by
  have hcont (n : Fin 4) : Continuous (v n) := by
    fin_cases n
    · exact continuous_iff_continuousAt.mpr fun t => (hd 0 t).continuousAt
    · exact continuous_iff_continuousAt.mpr fun t => (hd 1 t).continuousAt
    · exact continuous_iff_continuousAt.mpr fun t => (hd 2 t).continuousAt
    · exact hc
  have hb (n : Fin 4) : ∃ B, ∀ t, |v n t| ≤ B := (hs n).exists_bound_of_continuous (hcont n)
  choose B hB using hb
  have hB0 (n : Fin 4) : 0 ≤ B n := (abs_nonneg _).trans (hB n 0)
  have hder (n : Fin 3) (t : ℝ) : HasDerivAt (v n.castSucc) (deriv (v n.castSucc) t) t := by
    rw [(hd n t).deriv]; exact hd n t
  let P (n : Fin 3) : FilledCylinderSource a α :=
    filledCylinderProfileSource (M := B n.castSucc) (L := B n.succ) hα1 (v n.castSucc) (hder n)
      (fun t _ => hB _ t) (hB0 _) (fun t _ => by rw [(hd n t).deriv]; exact hB _ t)
  refine ⟨filledCylinderRadialC2Jet (P 0) (P 1) (P 2) (v 0) (v 1) (v 2) (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) (fun t _ => (hd 0 t).hasDerivWithinAt) (fun t _ => (hd 1 t).hasDerivWithinAt),
    fun p => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

/-- The exponential weight, frozen beyond `T`. -/
def frozenExpSource (hα1 : (α : ℝ) ≤ 1) {δ T : ℝ} (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    FilledCylinderSource a α :=
  boundedLipschitzHolderSource hα1
    ⟨fun p => Real.exp (δ * min p.1.val T), by fun_prop⟩ (Real.exp (δ * T)) (Real.exp (δ * T))
    (fun p => by
      change |Real.exp (δ * min p.1.val T)| ≤ _
      rw [abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (min_le_right _ _) hδ))
    (Real.exp_pos _).le (fun p q => by
      change |Real.exp (δ * min p.1.val T) - Real.exp (δ * min q.1.val T)| ≤ _
      have hm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := fun y => Real.exp (δ * y)) (f' := fun y => Real.exp (δ * y) * δ) (C := Real.exp (δ * T))
        (s := Iic T)
        (fun y _ => by
          have h := ((hasDerivAt_id y).const_mul δ).exp
          simpa only [id_eq, mul_one] using h.hasDerivWithinAt)
        (fun y hy => by
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le hδ)]
          exact (mul_le_of_le_one_right (Real.exp_pos _).le hδ1).trans
            (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hy hδ)))
        (convex_Iic T) (min_le_right q.1.val T) (min_le_right p.1.val T)
      refine hm.trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
      rw [Real.norm_eq_abs]
      refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
      rw [sub_self, abs_zero, max_eq_left (abs_nonneg _), Prod.dist_eq, Subtype.dist_eq, Real.dist_eq]
      exact le_max_left _ _)

theorem norm_frozenExpSource_le (hα1 : (α : ℝ) ≤ 1) {δ T : ℝ} (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    ‖(frozenExpSource (T := T) hα1 hδ hδ1 : FilledCylinderSource a α)‖ ≤ 2 * Real.exp (δ * T) := by
  refine (norm_boundedLipschitzHolderSource_le hα1 _ _ _ (Real.exp_pos (δ * T)).le _
    (Real.exp_pos (δ * T)).le _).trans ?_
  exact max_le le_rfl (by linarith [Real.exp_pos (δ * T)])

/-- The interval cutoff of unit width vanishes at distance more than two from the interval. -/
theorem intervalCutoff_zero_right {l r t : ℝ} (hlr : l ≤ r) (n : ℕ) (ht : r + 2 < t) :
    filledIntervalCutoffField 1 l r n t = 0 := by
  rw [filledIntervalCutoffField_right hlr n (by linarith), filledScaledCutoffField,
    filledRadialCutoffDerivative_zero_outside (by rw [one_mul, abs_of_pos (by linarith)]; linarith), mul_zero]

theorem intervalCutoff_zero_left {l r t : ℝ} (n : ℕ) (ht : t < l - 2) :
    filledIntervalCutoffField 1 l r n t = 0 := by
  rw [filledIntervalCutoffField_left n (by linarith), filledScaledCutoffField,
    filledRadialCutoffDerivative_zero_outside (by rw [one_mul, abs_of_neg (by linarith)]; linarith), mul_zero]


/-- The jet of `e^{δt} ψ(t)`, `ψ` the unit cutoff of `[a, r]`. -/
theorem exists_weighted_cutoff_jet (hα1 : (α : ℝ) ≤ 1) (δ : ℝ) {r : ℝ} (hr : a ≤ r) :
    ∃ Ψ : FilledC2HolderJet a α, ∀ p,
      let ψ := fun n => filledIntervalCutoffField 1 a r n p.1.val
      let e := Real.exp (δ * p.1.val)
      values (Ψ.val 0) p = e * ψ 0 ∧ values (Ψ.val 1) p = e * (δ * ψ 0 + ψ 1) ∧ values (Ψ.val 2) p = 0 ∧
      values (Ψ.val 3) p = e * (δ ^ 2 * ψ 0 + 2 * δ * ψ 1 + ψ 2) ∧ values (Ψ.val 4) p = 0 ∧
      values (Ψ.val 5) p = 0 := by
  let ψ := filledIntervalCutoffField 1 a r
  have hψ (n : ℕ) (t : ℝ) : HasDerivAt (ψ n) (ψ (n + 1) t) t := filledIntervalCutoffField_hasDerivAt 1 hr n t
  have he (t : ℝ) : HasDerivAt (fun t => Real.exp (δ * t)) (Real.exp (δ * t) * δ) t := by
    simpa only [id_eq, mul_one] using ((hasDerivAt_id t).const_mul δ).exp
  have hz (n : ℕ) {t : ℝ} (ht : t ∉ Icc (a - 2) (r + 2)) : ψ n t = 0 := by
    rw [mem_Icc, not_and_or, not_le, not_le] at ht
    exact ht.elim (intervalCutoff_zero_left n) (intervalCutoff_zero_right hr n)
  have hcψ (n : ℕ) : Continuous (ψ n) := filledIntervalCutoffField_continuous 1 hr n
  let v : Fin 4 → ℝ → ℝ := ![fun t => Real.exp (δ * t) * ψ 0 t,
    fun t => Real.exp (δ * t) * (δ * ψ 0 t + ψ 1 t),
    fun t => Real.exp (δ * t) * (δ ^ 2 * ψ 0 t + 2 * δ * ψ 1 t + ψ 2 t),
    fun t => Real.exp (δ * t) * (δ ^ 3 * ψ 0 t + 3 * δ ^ 2 * ψ 1 t + 3 * δ * ψ 2 t + ψ 3 t)]
  refine exists_compact_radial_jet hα1 v (fun n t => ?_) ?_ (fun n => ?_)
  · fin_cases n
    · exact ((he t).mul (hψ 0 t)).congr_deriv (by
        change _ = Real.exp (δ * t) * (δ * ψ 0 t + ψ 1 t); ring)
    · exact ((he t).mul (((hψ 0 t).const_mul δ).add (hψ 1 t))).congr_deriv (by
        simp only [Pi.add_apply]
        change _ = Real.exp (δ * t) * (δ ^ 2 * ψ 0 t + 2 * δ * ψ 1 t + ψ 2 t); ring)
    · exact ((he t).mul ((((hψ 0 t).const_mul (δ ^ 2)).add ((hψ 1 t).const_mul (2 * δ))).add
        (hψ 2 t))).congr_deriv (by
        simp only [Pi.add_apply]
        change _ = Real.exp (δ * t) * (δ ^ 3 * ψ 0 t + 3 * δ ^ 2 * ψ 1 t + 3 * δ * ψ 2 t + ψ 3 t); ring)
  · change Continuous fun t => Real.exp (δ * t) * (δ ^ 3 * ψ 0 t + 3 * δ ^ 2 * ψ 1 t + 3 * δ * ψ 2 t + ψ 3 t)
    have h0 := hcψ 0
    have h1 := hcψ 1
    have h2 := hcψ 2
    have h3 := hcψ 3
    fun_prop
  · refine HasCompactSupport.intro (isCompact_Icc (a := a - 2) (b := r + 2)) fun t ht => ?_
    fin_cases n
    · change Real.exp (δ * t) * ψ 0 t = 0
      rw [hz 0 ht, mul_zero]
    · change Real.exp (δ * t) * (δ * ψ 0 t + ψ 1 t) = 0
      rw [hz 0 ht, hz 1 ht]; ring
    · change Real.exp (δ * t) * (δ ^ 2 * ψ 0 t + 2 * δ * ψ 1 t + ψ 2 t) = 0
      rw [hz 0 ht, hz 1 ht, hz 2 ht]; ring
    · change Real.exp (δ * t) * (δ ^ 3 * ψ 0 t + 3 * δ ^ 2 * ψ 1 t + 3 * δ * ψ 2 t + ψ 3 t) = 0
      rw [hz 0 ht, hz 1 ht, hz 2 ht, hz 3 ht]; ring

/-- Constant of the end estimate; it depends only on `α` and `δ`. -/
def endCutoffConstant (α : ℝ≥0) (δ : ℝ) : ℝ :=
  filledCylinderCompleteC2Constant α δ * (4 * Real.exp (2 * δ) *
    (4 * max (2 * filledIntervalCutoffBound 1 1) (filledIntervalCutoffBound 1 2) +
      2 * max (2 * filledIntervalCutoffBound 1 2) (filledIntervalCutoffBound 1 3)))

theorem endCutoffConstant_nonneg (α : ℝ≥0) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) : 0 ≤ endCutoffConstant α δ :=
  mul_nonneg (filledCylinderCompleteC2Constant_nonneg α hδ hδ1) (mul_nonneg (by positivity) (add_nonneg
    (mul_nonneg (by norm_num) ((filledIntervalCutoffBound_nonneg 1 2).trans (le_max_right _ _)))
    (mul_nonneg (by norm_num) ((filledIntervalCutoffBound_nonneg 1 3).trans (le_max_right _ _)))))

/-- **The end estimate.** If `J = C + e^{-δt} U` solves the Jacobi equation for `t > t₁`, then its limit `C`
and the weighted `C^{2,α}` norm of `U` on `t > t₁ + 2` are bounded by `J` and `J_t` on `[t₁, t₁ + 3]`. No
condition is imposed on `J` for `t ≤ t₁`. -/
theorem filledEnd_cutoff_estimate {c d δ : ℝ} (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) (hc : 1 / 2 ≤ c)
    (hc1 : c ≤ 4 / 5) (hd : d ≤ 1 / 2) (hd0 : d ≠ 0) (ha : 0 ≤ a) (hδ : 0 < δ) (hδ1 : δ < 1)
    (hw : zeroField a = c) (hcritical : d = 1 - 2 * c ^ 2) (C : ℝ) (U : FilledC2HolderJet a α)
    {t₁ N : ℝ} (ht₁ : a ≤ t₁) (heq : ∀ p : FilledCylinder a, t₁ < p.1.val → filledWeightedEndJacobi δ C U p = 0)
    (h0 : ‖sourceRestriction (filledRadialStrip a t₁ (t₁ + 3))
      ((filledCylinderEndC2Jet hα1.le ha hδ.le hδ1.le C U).val 0)‖ ≤ N)
    (h1 : ‖sourceRestriction (filledRadialStrip a t₁ (t₁ + 3))
      ((filledCylinderEndC2Jet hα1.le ha hδ.le hδ1.le C U).val 1)‖ ≤ N) :
    |C| ≤ endCutoffConstant α δ * (1 + |d|⁻¹) * (Real.exp (δ * t₁) * N) ∧
    ∀ i, ‖sourceRestriction {p : FilledCylinder a | t₁ + 2 < p.1.val} (U.val i)‖ ≤
      endCutoffConstant α δ * (1 + |d|⁻¹) * (Real.exp (δ * t₁) * N) := by
  set W := filledCylinderEndC2Jet hα1.le ha hδ.le hδ1.le C U with hW
  set D := filledRadialStrip a t₁ (t₁ + 3) with hD
  have hN : 0 ≤ N := (norm_nonneg _).trans h0
  obtain ⟨Ψ, hΨ⟩ := exists_weighted_cutoff_jet (α := α) hα1.le δ ht₁
  let χ : FilledC2HolderJet a α := filledIntervalCutoffJet hα1.le zero_le_one ht₁
  let ψ : ℕ → FilledCylinderSource a α := fun n => filledIntervalCutoffSource hα1.le zero_le_one ht₁ n
  let V : FilledC2HolderJet a α := U - C • Ψ - filledC2JetProduct χ U
  let I : FilledCylinderSource a α := -((2 : ℝ) • sourceProduct (ψ 1) (W.val 1)) - sourceProduct (ψ 2) (W.val 0)
  let E : FilledCylinderSource a α := frozenExpSource (T := t₁ + 2) hα1.le hδ.le hδ1.le
  let G : FilledCylinderSource a α := sourceProduct E I
  have hzero (n : ℕ) {p : FilledCylinder a} (hp : t₁ + 2 < p.1.val) :
      filledIntervalCutoffField 1 a t₁ n p.1.val = 0 := intervalCutoff_zero_right ht₁ n hp
  -- coordinates of the cut solution
  have v0 (p : FilledCylinder a) : values (V.val 0) p = values (U.val 0) p - C * values (Ψ.val 0) p -
      filledIntervalCutoffField 1 a t₁ 0 p.1.val * values (U.val 0) p := rfl
  have v1 (p : FilledCylinder a) : values (V.val 1) p = values (U.val 1) p - C * values (Ψ.val 1) p -
      (filledIntervalCutoffField 1 a t₁ 1 p.1.val * values (U.val 0) p +
        filledIntervalCutoffField 1 a t₁ 0 p.1.val * values (U.val 1) p) := rfl
  have v2 (p : FilledCylinder a) : values (V.val 2) p = values (U.val 2) p - C * values (Ψ.val 2) p -
      (0 * values (U.val 0) p + filledIntervalCutoffField 1 a t₁ 0 p.1.val * values (U.val 2) p) := rfl
  have v3 (p : FilledCylinder a) : values (V.val 3) p = values (U.val 3) p - C * values (Ψ.val 3) p -
      (filledIntervalCutoffField 1 a t₁ 2 p.1.val * values (U.val 0) p +
        2 * (filledIntervalCutoffField 1 a t₁ 1 p.1.val * values (U.val 1) p) +
        filledIntervalCutoffField 1 a t₁ 0 p.1.val * values (U.val 3) p) := rfl
  have v4 (p : FilledCylinder a) : values (V.val 4) p = values (U.val 4) p - C * values (Ψ.val 4) p -
      (0 * values (U.val 0) p + filledIntervalCutoffField 1 a t₁ 1 p.1.val * values (U.val 2) p +
        0 * values (U.val 1) p + filledIntervalCutoffField 1 a t₁ 0 p.1.val * values (U.val 4) p) := rfl
  have v5 (p : FilledCylinder a) : values (V.val 5) p = values (U.val 5) p - C * values (Ψ.val 5) p -
      (0 * values (U.val 0) p + 2 * (0 * values (U.val 2) p) +
        filledIntervalCutoffField 1 a t₁ 0 p.1.val * values (U.val 5) p) := rfl
  have hee (t : ℝ) : Real.exp (-δ * t) * Real.exp (δ * t) = 1 := by
    rw [← Real.exp_add, show -δ * t + δ * t = 0 by ring, Real.exp_zero]
  -- the commutator
  have hjac (p : FilledCylinder a) : filledWeightedEndJacobi δ C V p =
      (1 - filledIntervalCutoffField 1 a t₁ 0 p.1.val) * filledWeightedEndJacobi δ C U p + values I p := by
    have hI : values I p = -(2 * (filledIntervalCutoffField 1 a t₁ 1 p.1.val * values (W.val 1) p)) -
        filledIntervalCutoffField 1 a t₁ 2 p.1.val * values (W.val 0) p := rfl
    obtain ⟨e0, e1, -, e3, -, e5⟩ := hΨ p
    rw [hI, hW, filledCylinderEndC2Jet_radial, filledCylinderEndC2Jet_value]
    unfold filledWeightedEndJacobi filledWeightedEndValue
    rw [v0, v1, v3, v5, e0, e1, e3, e5]
    have h := hee p.1.val
    set x := Real.exp (-δ * p.1.val)
    set y := Real.exp (δ * p.1.val)
    linear_combination (-(C * filledIntervalCutoffField 1 a t₁ 2 p.1.val) -
      2 * neckPotential p.1.val * C * filledIntervalCutoffField 1 a t₁ 0 p.1.val) * h
  have hG (p : FilledCylinder a) : Real.exp (-δ * p.1.val) * values G p = values I p := by
    have hg : values G p = Real.exp (δ * min p.1.val (t₁ + 2)) * values I p := rfl
    rw [hg]
    rcases le_or_gt p.1.val (t₁ + 2) with hp | hp
    · rw [min_eq_left hp, ← mul_assoc, hee, one_mul]
    · have hI : values I p = -(2 * (filledIntervalCutoffField 1 a t₁ 1 p.1.val * values (W.val 1) p)) -
          filledIntervalCutoffField 1 a t₁ 2 p.1.val * values (W.val 0) p := rfl
      rw [hI, hzero 1 hp, hzero 2 hp]; ring
  have hVeq (p : FilledCylinder a) (hp : a < p.1.val) :
      filledWeightedEndJacobi δ C V p = Real.exp (-δ * p.1.val) * values G p := by
    rw [hG, hjac]
    rcases le_or_gt p.1.val t₁ with h | h
    · rw [filledIntervalCutoffField_inside 0 hp.le h, if_pos rfl]; ring
    · rw [heq p h]; ring
  have hVrobin (θ : AddCircle (2 * Real.pi)) : filledWeightedEndRobin c δ C V θ = 0 := by
    unfold filledWeightedEndRobin
    obtain ⟨e0, e1, -⟩ := hΨ ((⟨a, (show a ≤ a from le_rfl)⟩ : Ici a), θ)
    have c0 : filledIntervalCutoffField 1 a t₁ 0 a = 1 := filledIntervalCutoffField_inside 0 le_rfl ht₁
    have c1 : filledIntervalCutoffField 1 a t₁ 1 a = 0 := filledIntervalCutoffField_inside 1 le_rfl ht₁
    rw [v0, v1, e0, e1]
    simp only [c0, c1]
    linear_combination (c * C) * hee a
  have hspec := filledCylinderInversePair_spec hα hα1 hc hc1 hd hd0 ha hδ hδ1 hw hcritical G
  have hbound := hspec.2.2.2.1
  rw [← hspec.2.2.2.2.2 C V hVeq hVrobin] at hbound
  -- the size of the commutator
  have hout (n : ℕ) (hn : n ≠ 0) (p : FilledCylinder a) (hp : p ∉ D) : values (ψ n) p = 0 := by
    change filledIntervalCutoffField 1 a t₁ n p.1.val = 0
    rcases lt_or_ge p.1.val t₁ with h | h
    · rw [filledIntervalCutoffField_inside n p.1.property h.le, if_neg hn]
    · refine hzero n ?_
      by_contra hc
      exact hp ⟨h, by linarith [not_lt.mp hc]⟩
  set c1 := max (2 * filledIntervalCutoffBound 1 1) (filledIntervalCutoffBound 1 2) with hc1'
  set c2 := max (2 * filledIntervalCutoffBound 1 2) (filledIntervalCutoffBound 1 3) with hc2'
  have b1 : ‖ψ 1‖ ≤ c1 := norm_filledIntervalCutoffSource_le hα1.le zero_le_one ht₁ 1
  have b2 : ‖ψ 2‖ ≤ c2 := norm_filledIntervalCutoffSource_le hα1.le zero_le_one ht₁ 2
  have c10 : 0 ≤ c1 := (norm_nonneg _).trans b1
  have c20 : 0 ≤ c2 := (norm_nonneg _).trans b2
  have p1 : ‖sourceProduct (ψ 1) (W.val 1)‖ ≤ 2 * c1 * N :=
    (norm_sourceProduct_le_restriction hα hα1.le D _ _ (hout 1 one_ne_zero)).trans (by gcongr)
  have p2 : ‖sourceProduct (ψ 2) (W.val 0)‖ ≤ 2 * c2 * N :=
    (norm_sourceProduct_le_restriction hα hα1.le D _ _ (hout 2 two_ne_zero)).trans (by gcongr)
  have hI : ‖I‖ ≤ (4 * c1 + 2 * c2) * N := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hGn : ‖G‖ ≤ 4 * Real.exp (2 * δ) * (4 * c1 + 2 * c2) * (Real.exp (δ * t₁) * N) := by
    have hE : ‖E‖ ≤ 2 * Real.exp (δ * (t₁ + 2)) := norm_frozenExpSource_le hα1.le hδ.le hδ1.le
    have he : Real.exp (δ * (t₁ + 2)) = Real.exp (2 * δ) * Real.exp (δ * t₁) := by
      rw [← Real.exp_add]; congr 1; ring
    calc ‖G‖ ≤ 2 * ‖E‖ * ‖I‖ := norm_sourceProduct_le _ _
      _ ≤ 2 * (2 * Real.exp (δ * (t₁ + 2))) * ((4 * c1 + 2 * c2) * N) := by gcongr
      _ = _ := by rw [he]; ring
  have hK : 0 ≤ filledCylinderCompleteC2Constant α δ * (1 + |d|⁻¹) :=
    mul_nonneg (filledCylinderCompleteC2Constant_nonneg α hδ hδ1) (by positivity)
  have hfin : |C| + ‖V‖ ≤ endCutoffConstant α δ * (1 + |d|⁻¹) * (Real.exp (δ * t₁) * N) := by
    refine hbound.trans ((mul_le_mul_of_nonneg_left hGn hK).trans_eq ?_)
    unfold endCutoffConstant
    ring
  refine ⟨(le_add_of_nonneg_right (norm_nonneg V)).trans hfin, fun i => ?_⟩
  have hsame : sourceRestriction {p : FilledCylinder a | t₁ + 2 < p.1.val} (U.val i) =
      sourceRestriction {p : FilledCylinder a | t₁ + 2 < p.1.val} (V.val i) := by
    refine source_ext fun p => ?_
    change values (U.val i) p.val = values (V.val i) p.val
    obtain ⟨e0, e1, e2, e3, e4, e5⟩ := hΨ p.val
    beta_reduce at e0 e1 e3
    have z (n : ℕ) := hzero n p.property
    fin_cases i
    · change values (U.val 0) p.val = values (V.val 0) p.val
      rw [v0, e0, z 0]; ring
    · change values (U.val 1) p.val = values (V.val 1) p.val
      rw [v1, e1, z 0, z 1]; ring
    · change values (U.val 2) p.val = values (V.val 2) p.val
      rw [v2, e2, z 0]; ring
    · change values (U.val 3) p.val = values (V.val 3) p.val
      rw [v3, e3, z 0, z 1, z 2]; ring
    · change values (U.val 4) p.val = values (V.val 4) p.val
      rw [v4, e4, z 0, z 1]; ring
    · change values (U.val 5) p.val = values (V.val 5) p.val
      rw [v5, e5, z 0]; ring
  rw [hsame]
  exact (norm_nonexpandingSourcePullback_le _ _ _).trans ((norm_le_pi_norm V.val i).trans
    ((le_add_of_nonneg_left (abs_nonneg C)).trans hfin))


end Steklov.Realization.Analytic
