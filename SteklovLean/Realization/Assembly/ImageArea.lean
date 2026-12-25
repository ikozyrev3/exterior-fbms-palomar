module

public import SteklovLean.Realization.Assembly.CurvaturePoint

@[expose] public section

/-! # The Hausdorff measure of an immersed piece

Near a point the two-dimensional Hausdorff measure of the image of an immersion is at most a universal multiple of its area. -/

noncomputable section
set_option autoImplicit false
open Set Topology Filter Metric Function MeasureTheory
open scoped ContDiff RealInnerProductSpace ENNReal NNReal
namespace SteklovLean.Realization.Assembly
open SteklovLean.Realization.Finite

local notation "E3" => ExteriorAmbient
local notation "Plane" => ℝ × ℝ

/-- An injective linear map of the plane is an orthonormal frame after a linear change of the plane. -/
theorem exists_frame_factor {A : Plane →L[ℝ] E3} (inj : Injective A) : ∃ (I : Plane →L[ℝ] E3) (T : Plane →L[ℝ] Plane),
    A = I.comp T ∧ (∀ v, ‖I v‖ ≤ 2*‖v‖) ∧ T.det ≠ 0 ∧ |T.det| = areaRoot A := by
  let a := A (1,0)
  let b := A (0,1)
  have a0 : a ≠ 0 := fun h => by
    have := inj (h.trans (map_zero A).symm)
    simp at this
  have na : 0 < ‖a‖ := norm_pos_iff.mpr a0
  let k : ℝ := ⟪a,b⟫/‖a‖^2
  let w := b-k • a
  have w0 : w ≠ 0 := fun h => by
    have e : A ((-k,1) : Plane) = w := by
      rw [show ((-k,1) : Plane) = (0,1)-k • (1,0) by ext <;> simp,map_sub,map_smul]
    have := inj ((e.trans h).trans (map_zero A).symm)
    simp at this
  have nw : 0 < ‖w‖ := norm_pos_iff.mpr w0
  let p := ‖a‖⁻¹ • a
  let q := ‖w‖⁻¹ • w
  let I : Plane →L[ℝ] E3 := (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight p+(ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight q
  let T : Plane →L[ℝ] Plane := ((‖a‖ • ContinuousLinearMap.fst ℝ ℝ ℝ+(k*‖a‖) • ContinuousLinearMap.snd ℝ ℝ ℝ)).prod
    (‖w‖ • ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hI (v : Plane) : I v = v.1 • p+v.2 • q := rfl
  have hT (v : Plane) : T v = (‖a‖*v.1+k*‖a‖*v.2,‖w‖*v.2) := rfl
  have np : ‖p‖ = 1 := by rw [norm_smul,norm_inv,norm_norm,inv_mul_cancel₀ na.ne']
  have nq : ‖q‖ = 1 := by rw [norm_smul,norm_inv,norm_norm,inv_mul_cancel₀ nw.ne']
  have aw : ⟪a,w⟫ = 0 := by
    change ⟪a,b-k • a⟫ = 0
    rw [inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,div_mul_cancel₀ _ (pow_pos na 2).ne',sub_self]
  have pq : ⟪p,q⟫ = 0 := by rw [real_inner_smul_left,real_inner_smul_right,aw,mul_zero,mul_zero]
  have eA : A = I.comp T := by
    refine ContinuousLinearMap.ext fun v => ?_
    have e₁ : A v = v.1 • a+v.2 • b := by
      conv_lhs => rw [show v = v.1 • ((1,0) : Plane)+v.2 • ((0,1) : Plane) by ext <;> simp]
      rw [map_add,map_smul,map_smul]
    have e₂ : ‖a‖ • p = a := by rw [smul_smul,mul_inv_cancel₀ na.ne',one_smul]
    have e₃ : ‖w‖ • q = b-k • a := by rw [smul_smul,mul_inv_cancel₀ nw.ne',one_smul]
    change A v = I (T v)
    rw [hI,hT,e₁]
    change _ = (‖a‖*v.1+k*‖a‖*v.2) • p+(‖w‖*v.2) • q
    have r₁ : (‖a‖*v.1+k*‖a‖*v.2) • p = (v.1+k*v.2) • a := by
      rw [← e₂,smul_smul (v.1+k*v.2),e₂]
      congr 1
      ring
    have r₂ : (‖w‖*v.2) • q = v.2 • (b-k • a) := by rw [← e₃,mul_comm,mul_smul]
    rw [r₁,r₂]
    module
  have det : T.det = ‖a‖*‖w‖ := by
    rw [plane_det,hT,hT]
    simp
  have rI : areaRoot I = 1 := by
    unfold areaRoot
    have h₁ : I (1,0) = p := by rw [hI]; simp
    have h₂ : I (0,1) = q := by rw [hI]; simp
    rw [h₁,h₂,pq,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,np,nq]
    norm_num
  refine ⟨I,T,eA,fun v => ?_,by rw [det]; positivity,?_⟩
  · rw [hI]
    refine (norm_add_le _ _).trans ?_
    have n₁ : ‖v.1 • p‖ = ‖v.1‖ := (norm_smul v.1 p).trans (by rw [np,mul_one])
    have n₂ : ‖v.2 • q‖ = ‖v.2‖ := (norm_smul v.2 q).trans (by rw [nq,mul_one])
    rw [n₁,n₂]
    linarith [norm_fst_le v,norm_snd_le v]
  · conv_rhs => rw [eA,areaRoot_comp,rI,mul_one]

theorem areaRoot_pos {A : Plane →L[ℝ] E3} (inj : Injective A) : 0 < areaRoot A := by
  obtain ⟨-,T,-,-,h₁,h₂⟩ := exists_frame_factor inj
  rw [← h₂]
  exact abs_pos.mpr h₁

theorem areaRoot_continuous : Continuous (areaRoot : (Plane →L[ℝ] E3) → ℝ) := by
  have c (v : Plane) : Continuous fun A : Plane →L[ℝ] E3 => A v := (ContinuousLinearMap.apply ℝ E3 v).continuous
  unfold areaRoot
  exact Real.continuous_sqrt.comp ((((c _).inner (c _)).mul ((c _).inner (c _))).sub (((c _).inner (c _)).pow 2))

/-- **The Hausdorff measure of a small immersed piece** is at most `18` times its area. -/
theorem image_hausdorff {Φ : Plane → E3} {y : Plane} (h : ContDiffAt ℝ 2 Φ y) (inj : Injective (fderiv ℝ Φ y)) :
    ∃ U ∈ 𝓝 y, ∀ B ⊆ U, NullMeasurableSet B → μH[2] (Φ '' B) ≤ 18*∫⁻ z in B, ENNReal.ofReal (areaRoot (fderiv ℝ Φ z)) := by
  obtain ⟨I,T,eA,nI,d0,det⟩ := exists_frame_factor inj
  have a0 := areaRoot_pos inj
  let L : Plane ≃L[ℝ] Plane := T.toContinuousLinearEquivOfDetNeZero d0
  have hL (v : Plane) : L v = T v := rfl
  let g : Plane → E3 := Φ ∘ L.symm
  have dg : HasStrictFDerivAt g I (L y) := by
    have k : HasStrictFDerivAt Φ (fderiv ℝ Φ y) (L.symm (L y)) := by
      rw [L.symm_apply_apply]
      exact h.hasStrictFDerivAt (by norm_num)
    have e := k.comp (L y) L.symm.hasStrictFDerivAt
    refine e.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
    change fderiv ℝ Φ y (L.symm v) = I v
    rw [eA]
    change I (L (L.symm v)) = I v
    rw [L.apply_symm_apply]
  have lt : ‖I‖₊ < 3 := by
    have : ‖I‖ ≤ 2 := I.opNorm_le_bound (by norm_num) nI
    rw [← NNReal.coe_lt_coe,coe_nnnorm]
    exact this.trans_lt (by norm_num)
  obtain ⟨s,hs,lip⟩ := dg.exists_lipschitzOnWith_of_nnnorm_lt 3 lt
  have cr : ∀ᶠ z in 𝓝 y, areaRoot (fderiv ℝ Φ y)/2 < areaRoot (fderiv ℝ Φ z) := by
    have c : ContinuousAt (fun z => areaRoot (fderiv ℝ Φ z)) y :=
      areaRoot_continuous.continuousAt.comp (h.fderiv_right (m := 1) (by norm_num)).continuousAt
    exact c.eventually_const_lt (half_lt_self a0)
  refine ⟨_,inter_mem (L.continuous.continuousAt.preimage_mem_nhds hs) cr,fun B hB mB => ?_⟩
  have im : Φ '' B = g '' (L '' B) := by
    rw [image_image]
    exact image_congr fun z _ => by change Φ z = Φ (L.symm (L z)); rw [L.symm_apply_apply]
  have h₁ : μH[2] (Φ '' B) ≤ (9:ℝ≥0∞)*volume (L '' B) := by
    rw [im,← hausdorffMeasure_prod_real]
    have k := (lip.mono (image_subset_iff.mpr fun z hz => (hB hz).1)).hausdorffMeasure_image_le (d := 2) (by norm_num)
    refine k.trans (le_of_eq ?_)
    congr 1
    norm_num
  have h₂ : volume (L '' B) = ENNReal.ofReal (areaRoot (fderiv ℝ Φ y))*volume B := by
    rw [← det]
    exact Measure.addHaar_image_continuousLinearMap volume T B
  have h₃ : ENNReal.ofReal (areaRoot (fderiv ℝ Φ y))*volume B ≤ 2*∫⁻ z in B, ENNReal.ofReal (areaRoot (fderiv ℝ Φ z)) := by
    rw [← setLIntegral_const,← lintegral_const_mul' _ _ (by norm_num)]
    refine lintegral_mono_ae ((ae_restrict_iff'₀ mB).mpr (Eventually.of_forall fun z hz => ?_))
    have two : 2*ENNReal.ofReal (areaRoot (fderiv ℝ Φ z)) = ENNReal.ofReal (2*areaRoot (fderiv ℝ Φ z)) := by
      rw [ENNReal.ofReal_mul (by norm_num),ENNReal.ofReal_ofNat]
    rw [two]
    have : areaRoot (fderiv ℝ Φ y)/2 < areaRoot (fderiv ℝ Φ z) := (hB hz).2
    exact ENNReal.ofReal_le_ofReal (by linarith)
  calc μH[2] (Φ '' B) ≤ 9*(2*∫⁻ z in B, ENNReal.ofReal (areaRoot (fderiv ℝ Φ z))) := by
        refine h₁.trans ?_
        rw [h₂]
        gcongr
    _ = _ := by rw [← mul_assoc]; norm_num


end SteklovLean.Realization.Assembly
