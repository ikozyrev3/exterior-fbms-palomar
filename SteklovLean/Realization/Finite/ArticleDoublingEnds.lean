module

public import SteklovLean.Realization.Finite.ArticleStackingEnds
public import SteklovLean.Realization.Finite.BoundaryAngularMean
public import SteklovLean.Realization.Finite.NativeFiniteFieldContinuity
public import SteklovLean.Realization.Finite.PoleNeighborhoodBound

@[expose] public section

/-! Uniform angular growth of the physical doubling field on the end. -/
noncomputable section
open Set Filter Topology
set_option autoImplicit false
namespace SteklovLean.Realization.Finite.BridgeScale
open FraserSargentProperEmbedding (HalfCylinder)
open CompactComplementEnds

variable {c : ℝ} (hc : 0 < c) (hc1 : c < 1) (hd : criticality c ≠ 0)
    {I J : Type} [Fintype I] [Fintype J]

include hc hc1 hd in
theorem interior_uniform_growth (p : InteriorCylinderPole c) :
    Tendsto (fun q => interiorCylinderPoleFieldExtension c p q / (q.1 : ℝ))
      (cylinderInfinity c) (𝓝 (radialW p.1.1)) := by
  let t := fun q : HalfCylinder (Real.artanh c) => (q.1 : ℝ)
  let s := t p.val
  have ht : Tendsto t (cylinderInfinity c) atTop := tendsto_comap
  have hU : IsOpen {q | t q < s+1} :=
    isOpen_lt (continuous_subtype_val.comp continuous_fst) continuous_const
  obtain ⟨C,hC⟩ := interiorCylinderPoleField_nonzero_modes_bounded_outside_neighborhood
    hc hc1 p hU (show s < s+1 by linarith)
  let m := fun x => radialW x - radialW s + (x-s)*radialW x*radialW s
  let R := fun q => interiorCylinderPoleFieldExtension c p q - m (t q)
  have hb : ∀ᶠ q in cylinderInfinity c, |R q| ≤ C := by
    filter_upwards [ht.eventually (eventually_ge_atTop (s+1))] with q hq
    have ne : q ≠ p.val := by
      rintro rfl
      change s+1 ≤ s at hq
      linarith
    have H := hC ⟨q,ne⟩ (not_lt.mpr hq)
    have E : robinGreenCoefficient c 0 q.1 p.val.1 -
        radialW p.val.1 * upsilon c q.1 / criticality c = m (t q) :=
      greenZeroKernel_subtracted_right hd (show s ≤ t q by linarith)
    unfold R interiorCylinderPoleFieldExtension
    rw [dite_eq_right ne,← E]
    exact H
  have hr := tendsto_bdd_div_atTop_nhds_zero (hb.mono (fun _ h => (abs_le.mp h).1))
    (hb.mono (fun _ h => (abs_le.mp h).2)) ht
  have hm : Tendsto (fun q => m (t q) / t q) (cylinderInfinity c) (𝓝 (radialW s)) :=
    (interiorPoleMeanExpression_linear_slope s).comp ht
  simpa only [R,sub_div,sub_add_cancel,zero_add,t,s] using hr.add hm

def doublingSlope (τ d : ℝ) (A : FiniteDoublingData c I J) :=
  τ * (A.background / d * (-criticality c) +
    ∑ i, A.fullWeight i * radialW (A.fullPole i).val.1)

include hc hc1 hd in
theorem doubling_uniform_growth (τ d : ℝ) (A : FiniteDoublingData c I J) :
    Tendsto (fun q => finiteDoublingField τ d A q / (q.1 : ℝ))
      (cylinderInfinity c) (𝓝 (doublingSlope τ d A)) := by
  have ht : Tendsto (fun q : HalfCylinder (Real.artanh c) => (q.1 : ℝ))
      (cylinderInfinity c) atTop := tendsto_comap
  have h0 := ((stacking_upsilon_div_tendsto c).comp ht).const_mul (A.background / d)
  have hb := tendsto_finsetSum Finset.univ (fun j _ =>
    (pole_uniform_growth hc hc1 (A.boundaryAngle j)).const_mul (A.boundaryWeight j))
  have hi := tendsto_finsetSum Finset.univ (fun i _ =>
    (interior_uniform_growth hc hc1 hd (A.fullPole i)).const_mul (A.fullWeight i))
  simpa only [finiteDoublingField,normalizedFiniteDoublingField,doublingSlope,
    Function.comp_apply,mul_div_assoc,add_div,Finset.sum_div,mul_zero,Finset.sum_const_zero,
    add_zero] using ((h0.add hb).add hi).const_mul τ

include hc hc1 in
theorem doubling_continuous_tail (τ d : ℝ) (A : FiniteDoublingData c I J) :
    ∀ᶠ q in cylinderInfinity c, ContinuousAt (finiteDoublingField τ d A) q := by
  have ht : Tendsto (fun q : HalfCylinder (Real.artanh c) => (q.1 : ℝ))
      (cylinderInfinity c) atTop := tendsto_comap
  have H (p : HalfCylinder (Real.artanh c)) : ∀ᶠ q in cylinderInfinity c, q ≠ p := by
    filter_upwards [ht.eventually (eventually_gt_atTop (p.1 : ℝ))] with q hq
    rintro rfl
    exact lt_irrefl _ hq
  filter_upwards [eventually_all.mpr (fun i => H (A.fullPole i).val),
    eventually_all.mpr (fun j => H (boundaryCylinderPoint c (A.boundaryAngle j)))] with q hi hj
  have h := articleNativeFiniteField_continuousAt hc hc1 A.fullPole A.boundaryAngle A.fullWeight
    A.boundaryWeight (A.background / d) q hi hj
  have E : normalizedFiniteDoublingField d A = articleNativeFiniteField A.fullPole
      A.boundaryAngle A.fullWeight A.boundaryWeight (A.background / d) := by
    funext x
    unfold normalizedFiniteDoublingField articleNativeFiniteField
    ring
  unfold finiteDoublingField
  rw [E]
  exact h.const_mul _

def doublingTails (τ d : ℝ) (A : FiniteDoublingData c I J) {T : ℝ}
    (hT : Real.artanh c ≤ T) (i : Fin 2) :=
  auxiliaryTail hT ((fun q => if i = 0 then -finiteDoublingField τ d A q else
    finiteDoublingField τ d A q) ∘ tubeBase hT)

include hc hc1 hd in
theorem doubling_ends (τ d : ℝ) (A : FiniteDoublingData c I J)
    (hpos : 0 < doublingSlope τ d A) :
    ∀ᶠ T : ℝ in atTop, ∀ hT : Real.artanh c ≤ T, ∀ C : Set ExteriorAmbient, IsCompact C →
      Nat.card (SourceEnd ↥(sheetUnion (doublingTails τ d A hT) C)) = 2 := by
  let L := doublingSlope τ d A
  let f := fun (i : Fin 2) q => if i = 0 then -finiteDoublingField τ d A q else
    finiteDoublingField τ d A q
  refine auxiliaryEnds_of_slopes hc hc1 f (fun i => if i = 0 then -L else L) ?_ ?_ ?_
  · apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    fin_cases i
    simpa [L] using neg_lt_self hpos
  · intro i
    have H := doubling_uniform_growth hc hc1 hd τ d A
    by_cases e : i = 0
    · simpa [f,e,neg_div,L] using H.neg
    · simpa [f,e,L] using H
  · intro i
    filter_upwards [doubling_continuous_tail hc hc1 τ d A] with q hq
    by_cases e : i = 0
    · simp only [f,e,ite_true]
      exact hq.neg
    · simpa [f,e] using hq


variable (γ b : ℕ) [NeZero γ] [NeZero b]

def outgoingRatio (d : ℝ) (y : FiniteDoublingCoordinates (ZMod γ) (ZMod b)) :=
  (∑ i, doublingFullWeight y i * radialW (realizationCriticalHeight d + doublingOffset y i)) -
    doublingBackground y

theorem criticalHeight_atTop : Tendsto realizationCriticalHeight (𝓝[>] 0) atTop := by
  apply tendsto_atTop.2
  intro M
  filter_upwards [Real.tendsto_log_nhdsGT_zero.eventually_le_atBot (-M / 10)] with d h
  unfold realizationCriticalHeight
  rw [one_div,Real.log_inv]
  linarith [Real.artanh_nonneg (show 0 ≤ realizationCriticalParameter d from Real.sqrt_nonneg _)]

theorem outgoingRatio_limit {X : Type} {l : Filter X} {d : X → ℝ}
    {y : X → FiniteDoublingCoordinates (ZMod γ) (ZMod b)}
    (h : Tendsto d l (𝓝[>] 0)) (hy : Tendsto y l (𝓝 (regularPolygonDoublingCoordinates γ b))) :
    Tendsto (fun x => outgoingRatio γ b (d x) (y x)) l (𝓝 (((γ:ℝ)+1)/2)) := by
  have hterm (i : ZMod γ) : Tendsto (fun x => doublingFullWeight (y x) i *
      radialW (realizationCriticalHeight (d x) + doublingOffset (y x) i)) l (𝓝 1) := by
    have hw : Tendsto (fun x => doublingFullWeight (y x) i) l (𝓝 1) :=
      (show Continuous (fun z : FiniteDoublingCoordinates (ZMod γ) (ZMod b) => z.2.2.1 i) by fun_prop).continuousAt.tendsto.comp hy
    have hx : Tendsto (fun x => doublingOffset (y x) i) l (𝓝 0) :=
      (show Continuous (fun z : FiniteDoublingCoordinates (ZMod γ) (ZMod b) => z.2.2.2.2.1 i) by fun_prop).continuousAt.tendsto.comp hy
    have ht : Tendsto (fun x => realizationCriticalHeight (d x) + doublingOffset (y x) i) l atTop := by
      apply tendsto_atTop.2
      intro M
      filter_upwards [(criticalHeight_atTop.comp h).eventually (eventually_ge_atTop (M+1)),
        hx.eventually (lt_mem_nhds (show (-1:ℝ) < 0 by norm_num))] with x h1 h2
      change M+1 ≤ realizationCriticalHeight (d x) at h1
      change -1 < doublingOffset (y x) i at h2
      linarith
    simpa only [mul_one,Function.comp_def] using hw.mul (stacking_radialW_tendsto_one.comp ht)
  have hb : Tendsto (fun x => doublingBackground (y x)) l (𝓝 (((γ:ℝ)-1)/2)) :=
    (show Continuous (fun z : FiniteDoublingCoordinates (ZMod γ) (ZMod b) => z.2.1) by fun_prop).continuousAt.tendsto.comp hy
  have H := (tendsto_finsetSum Finset.univ (fun i _ => hterm i)).sub hb
  have E : (∑ _ : ZMod γ, (1:ℝ)) - ((γ:ℝ)-1)/2 = ((γ:ℝ)+1)/2 := by
    simp [ZMod.card]
    ring
  rw [E] at H
  exact H

theorem doublingSlope_critical {d : ℝ} (z : AdmissibleCriticalDoublingCoordinates γ b d)
    (τ : ℝ) :
    doublingSlope τ d (criticalFiniteDoublingData d z.val z.property.2.2) =
      τ * outgoingRatio γ b d z.val := by
  have h0 := z.property.1.1
  have h1 : d ≤ 1 := by linarith [z.property.1.2]
  unfold doublingSlope outgoingRatio
  rw [realizationCriticalParameter_criticality h1]
  simp only [criticalFiniteDoublingData]
  field_simp
  ring


end SteklovLean.Realization.Finite.BridgeScale
