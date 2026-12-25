module

public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import SteklovLean.Realization.Finite.BoundaryPoleBound
public import SteklovLean.Realization.Finite.StackingFields

@[expose] public section

noncomputable section
open Filter
open scoped Topology BigOperators
namespace SteklovLean.Realization.Finite
set_option backward.isDefEq.respectTransparency false

/-- A point on the ORIGINAL native cylinder, agreeing with height t on the end. -/
def stackingEndPoint (c t : ℝ) (theta : Real.Angle) :
    FraserSargentProperEmbedding.HalfCylinder (Real.artanh c) :=
  (⟨max t (Real.artanh c),by change Real.artanh c ≤ max t (Real.artanh c); exact le_max_right _ _⟩,theta)

/-- Original boundary pole fields have zero linear growth at the actual end. -/
theorem stackingBoundaryPole_end_div_tendsto_zero {c : ℝ} (hc : 0 < c) (hc1 : c < 1)
    (pole theta : Real.Angle) :
    Tendsto (fun t : ℝ => boundaryCylinderPoleFieldExtension c pole (stackingEndPoint c t theta)/t)
      atTop (𝓝 0) := by
  obtain ⟨C,hC⟩ := boundaryCylinderPoleField_bounded hc hc1 pole
  have hb : ∀ᶠ t : ℝ in atTop,
      |boundaryCylinderPoleFieldExtension c pole (stackingEndPoint c t theta)| ≤ C := by
    filter_upwards [eventually_ge_atTop (Real.artanh c+1)] with t ht
    have hmax : max t (Real.artanh c) = t := max_eq_left (by linarith)
    have hne : stackingEndPoint c t theta ≠ boundaryCylinderPoint c pole := by
      intro he
      have hh := congrArg (fun q : FraserSargentProperEmbedding.HalfCylinder (Real.artanh c) => (q.1 : ℝ)) he
      change max t (Real.artanh c) = Real.artanh c at hh
      rw [hmax] at hh
      linarith
    rw [boundaryCylinderPoleFieldExtension,dite_eq_right hne]
    exact hC ⟨stackingEndPoint c t theta,hne⟩ (by change _ ≤ max t _; rw [hmax]; exact ht)
  exact tendsto_bdd_div_atTop_nhds_zero
    (hb.mono (fun t h => (abs_le.mp h).1)) (hb.mono (fun t h => (abs_le.mp h).2)) tendsto_id

/-- Every finite original interface field has zero linear end growth. -/
theorem stackingInterfaceField_end_div_tendsto_zero (ell : ℕ) (n : ℕ → ℕ)
    (angle : (i : ℕ) → Fin (n i) → Real.Angle) (waist : (i : ℕ) → Fin (n i) → ℝ)
    (i : ℕ) (theta : Real.Angle) :
    Tendsto (fun t : ℝ => stackingInterfaceField ell n angle waist i (stackingEndPoint (4/5) t theta)/t)
      atTop (𝓝 0) := by
  unfold stackingInterfaceField
  split_ifs
  · have hh := tendsto_finsetSum Finset.univ (fun j _ =>
      (stackingBoundaryPole_end_div_tendsto_zero (by norm_num : (0:ℝ)<4/5)
        (by norm_num : (4/5:ℝ)<1) (angle i j) theta).const_mul (waist i j))
    simpa only [Finset.sum_const_zero,mul_zero,Finset.sum_div,mul_div_assoc] using hh
  · simp only [zero_div]
    exact tendsto_const_nhds

/-- The original hyperbolic radial profile converges to one on the end. -/
theorem stacking_radialW_tendsto_one : Tendsto radialW atTop (𝓝 1) := by
  have he : Tendsto (fun t : ℝ => Real.exp ((-2)*t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num : (-2:ℝ)<0))
  have h1 : Tendsto (fun _ : ℝ => (1:ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  have hh := (h1.sub he).div (h1.add he)
    (by norm_num : (1:ℝ)+0 ≠ 0)
  have hid (t : ℝ) : radialW t = (1-Real.exp ((-2)*t))/(1+Real.exp ((-2)*t)) := by
    have hx : Real.exp ((-2)*t) = Real.exp (-t)/Real.exp t := by
      rw [← Real.exp_sub]
      congr 1
      ring
    rw [hx]
    unfold radialW
    rw [Real.tanh_eq]
    field_simp [Real.exp_ne_zero]
  change Tendsto (fun t : ℝ => (1-Real.exp ((-2)*t))/(1+Real.exp ((-2)*t))) atTop (𝓝 ((1-0)/(1+0))) at hh
  simpa only [← hid,sub_zero,add_zero,div_one] using hh

/-- Exact linear coefficient of the ORIGINAL radial Jacobi field. -/
theorem stacking_upsilon_div_tendsto (c : ℝ) :
    Tendsto (fun t : ℝ => upsilon c t/t) atTop (𝓝 (-criticality c)) := by
  have hc (a : ℝ) : Tendsto (fun t : ℝ => a/t) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv,mul_zero] using tendsto_inv_atTop_zero.const_mul a
  have hcrit : Tendsto (fun _ : ℝ => criticality c) atTop (𝓝 (criticality c)) := tendsto_const_nhds
  have h1 : Tendsto (fun _ : ℝ => (1:ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  have hh := (hc (criticality c)).add
    (((hc (2*c)).sub ((hcrit.mul (h1.sub (hc (Real.artanh c)))))).mul
      stacking_radialW_tendsto_one)
  have heq : (fun t : ℝ => criticality c/t +
      (2*c/t-criticality c*(1-Real.artanh c/t))*radialW t) =ᶠ[atTop]
      (fun t : ℝ => upsilon c t/t) := by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    unfold upsilon
    field_simp
  simpa only [zero_sub,sub_zero,mul_one,zero_add] using hh.congr' heq

theorem stacking_upsilon_native_end_div_tendsto (c : ℝ) (theta : Real.Angle) :
    Tendsto (fun t : ℝ => upsilon c (stackingEndPoint c t theta).1/t)
      atTop (𝓝 (-criticality c)) := by
  apply (stacking_upsilon_div_tendsto c).congr'
  filter_upwards [eventually_ge_atTop (Real.artanh c)] with t ht
  simp only [stackingEndPoint,max_eq_left ht]

/-- Actual sheet fields have the radial coefficient claimed at their native end. -/
theorem stackingSheetField_end_div_tendsto (ell : ℕ) (n : ℕ → ℕ)
    (angle : (i : ℕ) → Fin (n i) → Real.Angle) (waist : (i : ℕ) → Fin (n i) → ℝ)
    (alpha : ℕ → ℝ) (k : ℕ) (theta : Real.Angle) :
    Tendsto (fun t : ℝ => stackingSheetField ell n angle waist alpha k (stackingEndPoint (4/5) t theta)/t)
      atTop (𝓝 (alpha k * (-criticality (4/5)))) := by
  have hh := (((stacking_upsilon_native_end_div_tendsto (4/5) theta).const_mul (alpha k)).add
    (stackingInterfaceField_end_div_tendsto_zero ell n angle waist (k-1) theta)).sub
    (stackingInterfaceField_end_div_tendsto_zero ell n angle waist k theta)
  simpa only [stackingSheetField,add_div,sub_div,mul_div_assoc,add_zero,sub_zero] using hh

/-- Exact source outgoing growth difference, proved for the ORIGINAL sheet fields. -/
theorem stackingSheetDifference_end_div_tendsto (ell : ℕ) (n : ℕ → ℕ)
    (angle : (i : ℕ) → Fin (n i) → Real.Angle) (waist : (i : ℕ) → Fin (n i) → ℝ)
    (alpha : ℕ → ℝ) (i : ℕ) (theta : Real.Angle) :
    Tendsto (fun t : ℝ =>
      (stackingSheetField ell n angle waist alpha (i+1) (stackingEndPoint (4/5) t theta) -
        stackingSheetField ell n angle waist alpha i (stackingEndPoint (4/5) t theta))/t)
      atTop (𝓝 ((14/25:ℝ)*stackingHalfGapHeight alpha i)) := by
  have hh := (stackingSheetField_end_div_tendsto ell n angle waist alpha (i+1) theta).sub
    (stackingSheetField_end_div_tendsto ell n angle waist alpha i theta)
  have he : alpha (i+1)*(-criticality (4/5))-alpha i*(-criticality (4/5)) =
      (14/25:ℝ)*stackingHalfGapHeight alpha i := by
    unfold criticality stackingHalfGapHeight
    ring
  rw [he] at hh
  simpa only [sub_div] using hh


end SteklovLean.Realization.Finite
