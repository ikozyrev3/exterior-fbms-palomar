module

public import SteklovLean.Realization.Finite.ArticleOuterSheetGeometry
public import SteklovLean.Realization.Finite.NativeFiniteFieldContinuity

@[expose] public section

/-! Relative control of the literal pole fields on the entire physical
half cylinder, including the noncompact part beyond the height window. -/
noncomputable section
open Set Filter Topology
set_option autoImplicit false
namespace SteklovLean.Realization.Finite.BridgeScale
open FraserSargentProperEmbedding (HalfCylinder)

def modeConstant : ℝ := Real.log 4 + |Real.log 2| +
  (7 + ∑' k : ℕ, 70 / ((k + 2 : ℕ) : ℝ) ^ 2)

theorem modeConstant_nonneg : 0 ≤ modeConstant := by
  unfold modeConstant
  have : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  positivity

variable {c ε : ℝ} (hc : 1/2 ≤ c) (hc1 : c < 1) (hn : 1/4 ≤ neckScale c)
    (he : 0 < ε) (he1 : ε ≤ 1)
    (q : HalfCylinder (Real.artanh c))

include hc hc1 hn in
theorem upsilon_relative {t : ℝ} (ht : Real.artanh c ≤ t) (hu : t ≤ q.1) :
    |upsilon c t| ≤ 11 * ‖annulusCylinderPosition c q‖ := by
  have h0 : 0 < c := by linarith
  have hX := annulusCylinderPosition_exterior h0 hc1 q
  have hr := tube_radius_le c q 0
  rw [articleEndNormalTubeMap_eq_position_add_normal,zero_smul,add_zero,
    articleEndNormalTubeRadius,zero_div,sub_zero,annulusRadius] at hr
  have ht' : (q.1 : ℝ) ≤ 2*Real.cosh q.1 := by
    rw [Real.cosh_eq]
    linarith [Real.add_one_le_exp (q.1 : ℝ),Real.exp_pos (-(q.1 : ℝ))]
  have hd : |criticality c| ≤ 1 := by
    rw [abs_le,criticality]
    constructor <;> nlinarith
  have hl := Real.artanh_nonneg h0.le
  unfold upsilon
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul]
  have H := abs_sub (2*c) (criticality c * (t - Real.artanh c))
  rw [abs_mul (criticality c),abs_of_nonneg (sub_nonneg.mpr ht),abs_of_pos (by positivity : 0 < 2*c)] at H
  linarith [mul_le_mul_of_nonneg_left (radialW_abs_le_one t)
    (abs_nonneg (2*c - criticality c*(t - Real.artanh c))),
    mul_le_mul_of_nonneg_right hd (sub_nonneg.mpr ht),
    mul_le_mul_of_nonneg_right hn (Real.cosh_pos q.1).le]

include hc hc1 he he1 in
theorem boundary_relative (φ : AddCircle (2 * Real.pi))
    (hs : ε ≤ cylinderPoleChordSeparation (boundaryCylinderPoint c φ) q) :
    |boundaryCylinderPoleFieldExtension c φ q| ≤
      1 / |2 * criticality c| + |Real.log ε| + modeConstant := by
  have h0 : 0 < c := by linarith
  have ne : q ≠ boundaryCylinderPoint c φ :=
    mt (cylinderPoleChordSeparation_eq_zero_iff _ _).mpr (he.trans_le hs).ne'
  have H := greenAngleNonzeroSum_away_log_uniform_bound_of_half_le hc hc1
    le_rfl he he1 q.1 (q.2 - φ) q.1.property hs
  unfold boundaryCylinderPoleFieldExtension
  rw [dite_eq_right ne]
  rw [boundaryCylinderPoleField,
    (boundaryCylinderPoleField_modes_hasSum h0 hc1 φ ⟨q,ne⟩).tsum_eq]
  refine (abs_sub _ _).trans ?_
  rw [abs_div,abs_mul (-1/2 : ℝ),abs_of_neg (by norm_num : (-1/2:ℝ) < 0)]
  unfold modeConstant
  linarith [div_le_div_of_nonneg_right (radialW_abs_le_one q.1) (abs_nonneg (2*criticality c))]

include hc hc1 hn he he1 in
theorem interior_relative (p : InteriorCylinderPole c)
    (hs : ε ≤ cylinderPoleChordSeparation p.val q) :
    |interiorCylinderPoleFieldExtension c p q| ≤
      (22 / |criticality c| + 2*(|Real.log ε| + modeConstant)) *
        ‖annulusCylinderPosition c q‖ := by
  have h0 : 0 < c := by linarith
  have ne : q ≠ p.val :=
    mt (cylinderPoleChordSeparation_eq_zero_iff _ _).mpr (he.trans_le hs).ne'
  have H := interiorCylinderPoleField_nonzero_modes_away_log_uniform_bound_of_half_le
    hc hc1 p he he1 ⟨q,ne⟩ hs
  let X := ‖annulusCylinderPosition c q‖
  have hX : 1 ≤ X := annulusCylinderPosition_exterior h0 hc1 q
  have ha := upsilon_relative hc hc1 hn q (le_min q.1.property p.val.1.property)
    (min_le_left _ _)
  have hb := upsilon_relative hc hc1 hn q q.1.property le_rfl
  have hz : |robinGreenCoefficient c 0 q.1 p.val.1 -
      radialW p.val.1 * upsilon c q.1 / criticality c| ≤ 22 / |criticality c| * X := by
    change |greenZeroKernel c q.1 p.val.1 - _| ≤ _
    unfold greenZeroKernel
    refine (abs_sub _ _).trans ?_
    rw [abs_div,abs_div,abs_mul,abs_mul,← add_div,div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ (abs_nonneg _)
    unfold X
    linarith [mul_le_mul_of_nonneg_left (radialW_abs_le_one (max (q.1 : ℝ) p.val.1))
        (abs_nonneg (upsilon c (min (q.1 : ℝ) p.val.1))),
      mul_le_mul_of_nonneg_right (radialW_abs_le_one p.val.1) (abs_nonneg (upsilon c q.1))]
  unfold interiorCylinderPoleFieldExtension
  rw [dite_eq_right ne]
  have hmul := le_mul_of_one_le_right
    (add_nonneg (abs_nonneg (Real.log ε)) modeConstant_nonneg) hX
  have hl := abs_sub_abs_le_abs_sub (interiorCylinderPoleField c p ⟨q,ne⟩)
    (robinGreenCoefficient c 0 q.1 p.val.1 - radialW p.val.1 * upsilon c q.1 / criticality c)
  unfold modeConstant X at *
  linarith

variable {I J : Type*}

def poleSeparated (A : FiniteDoublingData c I J) (δ : ℝ)
    (x : HalfCylinder (Real.artanh c)) : Prop :=
  (∀ i, δ ≤ cylinderPoleChordSeparation (A.fullPole i).val x) ∧
  (∀ j, δ ≤ cylinderPoleChordSeparation (boundaryCylinderPoint c (A.boundaryAngle j)) x)

theorem weighted_abs_bound [Fintype I] (w f : I → ℝ) {L B : ℝ}
    (hw : ∑ i, |w i| ≤ L) (hb : 0 ≤ B) (hf : ∀ i, |f i| ≤ B) :
    |∑ i, w i * f i| ≤ L * B := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    (le_trans ?_ (mul_le_mul_of_nonneg_right hw hb))
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hf i) (abs_nonneg _)

include hc hc1 hn he he1 in
theorem doubling_relative [Fintype I] [Fintype J] (τ : ℝ) {d L : ℝ}
    (hd : 0 < d) (hcrit : criticality c = d)
    (A : FiniteDoublingData c I J) (hg : |A.background| ≤ L)
    (hb : ∑ j, |A.boundaryWeight j| ≤ L) (hf : ∑ i, |A.fullWeight i| ≤ L)
    (hs : poleSeparated A ε q) :
    |finiteDoublingField τ d A q| ≤
      |τ| * (L * (34/d + 3*(|Real.log ε| + modeConstant))) *
        ‖annulusCylinderPosition c q‖ := by
  have h0 : 0 < c := by linarith
  let X := ‖annulusCylinderPosition c q‖
  have hX : 1 ≤ X := annulusCylinderPosition_exterior h0 hc1 q
  have hx : 0 ≤ X := by linarith
  have hm := modeConstant_nonneg
  have Hf := weighted_abs_bound A.fullWeight
    (fun i => interiorCylinderPoleFieldExtension c (A.fullPole i) q)
    hf (B := (22/d + 2*(|Real.log ε| + modeConstant))*X) (by positivity) fun i => by
      simpa only [hcrit,abs_of_pos hd] using
        interior_relative hc hc1 hn he he1 q (A.fullPole i) (hs.1 i)
  have Hb := weighted_abs_bound A.boundaryWeight
    (fun j => boundaryCylinderPoleFieldExtension c (A.boundaryAngle j) q)
    hb (B := (1/d + |Real.log ε| + modeConstant)*X) (by positivity) fun j => by
      apply le_trans _ (le_mul_of_one_le_right (by positivity) hX)
      have H := boundary_relative hc hc1 he he1 q (A.boundaryAngle j) (hs.2 j)
      rw [hcrit,abs_of_pos (by positivity : 0 < 2*d)] at H
      exact H.trans (add_le_add_left (add_le_add_left
        (one_div_le_one_div_of_le hd (by linarith : d ≤ 2*d)) _) _)
  have Hg : |A.background / d * upsilon c q.1| ≤ L / d * (11 * X) := by
    rw [abs_mul,abs_div,abs_of_pos hd]
    exact mul_le_mul (div_le_div_of_nonneg_right hg hd.le)
      (upsilon_relative hc hc1 hn q q.1.property le_rfl) (abs_nonneg _)
      (div_nonneg ((abs_nonneg _).trans hg) hd.le)
  rw [finiteDoublingField,abs_mul,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  unfold normalizedFiniteDoublingField
  refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans
    (add_le_add Hg Hb)) Hf).trans ?_)
  unfold X
  exact le_of_eq (by ring)

theorem doubling_outer_proper :
    ∃ η : ℝ, 0 < η ∧ ∀ {c d ε τ L : ℝ}, 1/2 ≤ c → c < 1 → 1/4 ≤ neckScale c →
      0 < d → criticality c = d → 0 < ε → ε ≤ 1 →
      |τ| * (L * (34/d + 3*(|Real.log ε| + modeConstant))) ≤ η →
      ∀ {I J : Type} [Fintype I] [Fintype J] (A : FiniteDoublingData c I J),
      |A.background| ≤ L → (∑ j, |A.boundaryWeight j|) ≤ L →
      (∑ i, |A.fullWeight i|) ≤ L →
      ∀ (i : Fin 2) (D : Set (HalfCylinder (Real.artanh c))), IsClosed D →
      (∀ x ∈ D, poleSeparated A ε x) →
      let f := outerSheet c (doublingSheets τ d A i)
      ContinuousOn f D ∧ IsProperMap (D.domRestrict f) ∧ IsClosed (f '' D) ∧
      ∀ x ∈ D, ∀ y, AnnulusGraph.ExpEndpoint (annulusCylinderPosition c x)
        (articleAnnulusCylinderNormal c x) (doublingSheets τ d A i x) y ↔ f x = y := by
  obtain ⟨η,hη,H⟩ := outerSheet_proper
  refine ⟨η,hη,?_⟩
  intro c d ε τ L hc hc1 hn hd hk he he1 hsmall I J _ _ A hg hb hf i D hD hs
  have h0 : 0 < c := by linarith
  apply H h0 hc1 D _ hD
  · intro x hx
    have ne (p : HalfCylinder (Real.artanh c)) (hp : ε ≤ cylinderPoleChordSeparation p x) :
        x ≠ p := mt (cylinderPoleChordSeparation_eq_zero_iff _ _).mpr (he.trans_le hp).ne'
    have h := articleNativeFiniteField_continuousAt h0 hc1 A.fullPole A.boundaryAngle A.fullWeight
      A.boundaryWeight (A.background / d) x (fun j => ne _ ((hs x hx).1 j))
      (fun j => ne _ ((hs x hx).2 j))
    have hc' : ContinuousAt (finiteDoublingField τ d A) x := by
      have E : normalizedFiniteDoublingField d A = articleNativeFiniteField A.fullPole
          A.boundaryAngle A.fullWeight A.boundaryWeight (A.background / d) := by
        funext y
        unfold normalizedFiniteDoublingField articleNativeFiniteField
        ring
      unfold finiteDoublingField
      rw [E]
      exact h.const_mul _
    by_cases hi : i = 0
    · have E : doublingSheets τ d A i = -finiteDoublingField τ d A := by funext y; simp [doublingSheets,hi]
      rw [E]
      exact hc'.neg.continuousWithinAt
    · have E : doublingSheets τ d A i = finiteDoublingField τ d A := by funext y; simp [doublingSheets,hi]
      rw [E]
      exact hc'.continuousWithinAt
  · intro x hx
    have h := (doubling_relative hc hc1 hn he he1 x τ hd hk A hg hb hf (hs x hx)).trans
      (mul_le_mul_of_nonneg_right hsmall (norm_nonneg _))
    unfold doublingSheets
    split <;> simpa using h

end SteklovLean.Realization.Finite.BridgeScale
