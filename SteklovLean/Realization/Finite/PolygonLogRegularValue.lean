module

public import Mathlib.RingTheory.RootsOfUnity.Lemmas
public import SteklovLean.Realization.Finite.BoundaryRegularDiagonalNative
public import SteklovLean.Realization.Finite.GenusZeroForces
public import SteklovLean.Realization.Finite.PolygonFourierSelection

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology BigOperators
namespace SteklovLean.Realization.Finite
set_option backward.isDefEq.respectTransparency false

/-- The ORIGINAL source vertex at zero is the unit complex number. -/
theorem regularPolygonVertex_zero (n : ℕ) [NeZero n] : regularPolygonVertex n 0 = 1 := by
  simp only [regularPolygonVertex,regularPolygonPhase,ZMod.val_zero,Nat.cast_zero,mul_zero,
    zero_div,Complex.ofReal_zero,zero_mul,Complex.exp_zero]

/-- No original nonzero cyclic vertex coincides with the vertex at one. -/
theorem regularPolygonVertex_ne_one (n : ℕ) [NeZero n] {j : ZMod n} (hj : j ≠ 0) :
    regularPolygonVertex n j ≠ 1 := by
  intro he
  apply hj
  apply regularPolygonComplex_injective n
  change regularPolygonVertex n j = regularPolygonVertex n 0
  rw [he,regularPolygonVertex_zero]

/-- The exact product of ORIGINAL nontrivial vertex differences is n. The
single excluded factor is assigned the multiplicative identity only here. -/
theorem regularPolygonVertex_difference_product (n : ℕ) [NeZero n] :
    (∏ j : ZMod n, if j=0 then (1:ℂ) else 1-regularPolygonVertex n j) = (n:ℂ) := by
  classical
  simp_rw [regularPolygonVertex_eq_primitive_power]
  cases n with
  | zero => exact False.elim (NeZero.ne 0 rfl)
  | succ m =>
    let z := Complex.exp (2*Real.pi*Complex.I/((m+1:ℕ):ℂ))
    have hz : IsPrimitiveRoot z (m+1) := Complex.isPrimitiveRoot_exp (m+1) (by omega)
    change (∏ j : Fin (m+1), if j=0 then (1:ℂ) else 1-z^j.val) = ((m+1:ℕ):ℂ)
    rw [Fin.prod_univ_succ]
    simp only [ite_true,Fin.succ_ne_zero,ite_false,one_mul,Fin.val_succ]
    rw [Fin.prod_univ_eq_prod_range (fun k : ℕ => 1-z^(k+1)) m]
    simpa only [Nat.cast_add,Nat.cast_one] using hz.prod_one_sub_pow_eq_order

/-- Exact logarithmic product identity for ALL nontrivial original vertices,
including n=1. Every logarithm argument is proved nonzero. -/
theorem regularPolygonVertex_log_difference_sum (n : ℕ) [NeZero n] :
    (∑ j : ZMod n, if j=0 then (0:ℝ) else Real.log ‖1-regularPolygonVertex n j‖) = Real.log (n:ℝ) := by
  classical
  let g : ZMod n → ℝ := fun j => if j=0 then 1 else ‖1-regularPolygonVertex n j‖
  have hg : ∀ j ∈ (Finset.univ : Finset (ZMod n)), g j ≠ 0 := by
    intro j hj
    by_cases h : j=0
    · change (if j=0 then (1:ℝ) else ‖1-regularPolygonVertex n j‖) ≠ 0
      rw [ite_eq_left h]
      norm_num
    · simp only [g,ite_eq_right h]
      exact norm_ne_zero_iff.mpr (sub_ne_zero.mpr (Ne.symm (regularPolygonVertex_ne_one n h)))
  have hp := congrArg (fun z : ℂ => ‖z‖) (regularPolygonVertex_difference_product n)
  have hprod : (∏ j : ZMod n, g j) = (n:ℝ) := by
    simpa only [g,norm_prod,apply_ite,norm_one,Complex.norm_natCast] using hp
  have hh := congrArg Real.log hprod
  rw [Real.log_prod hg] at hh
  simpa only [g,apply_ite,Real.log_one] using hh

/-- Actual exponential phases respect the ORIGINAL native angular quotient. -/
theorem complex_exp_phase_eq_of_coe_eq (theta psi : ℝ)
    (h : (theta : Real.Angle)=(psi : Real.Angle)) :
    Complex.exp ((theta:ℂ)*Complex.I) = Complex.exp ((psi:ℂ)*Complex.I) := by
  apply Complex.ext
  · rw [Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_re]
    simpa only [Real.Angle.cos_coe] using congrArg Real.Angle.cos h
  · rw [Complex.exp_ofReal_mul_I_im,Complex.exp_ofReal_mul_I_im]
    simpa only [Real.Angle.sin_coe] using congrArg Real.Angle.sin h

/-- The exact logarithmic regular value of the polygon at EVERY source
centre is log n, in the ORIGINAL real phase differences and logarithmic kernel. -/
theorem regularPolygon_log_kernel_sum (n : ℕ) [NeZero n] (i : ZMod n) :
    (∑ j : ZMod n, if j=i then (0:ℝ) else
      dampedLogKernel 0 (regularPolygonPhase n i-regularPolygonPhase n j)) = Real.log (n:ℝ) := by
  classical
  let e : ZMod n ≃ ZMod n := Function.Involutive.toPerm (fun j => i-j) (by intro j; dsimp; abel)
  let g : ZMod n → ℝ := fun k => if k=0 then 0 else Real.log ‖1-regularPolygonVertex n k‖
  have he (j : ZMod n) : e j=0 ↔ j=i := by
    change i-j=0 ↔ j=i
    exact sub_eq_zero.trans eq_comm
  have hf (j : ZMod n) : g (e j) = if j=i then (0:ℝ) else
      dampedLogKernel 0 (regularPolygonPhase n i-regularPolygonPhase n j) := by
    by_cases h : j=i
    · simp only [g,ite_eq_left h,ite_eq_left ((he j).mpr h)]
    · simp only [g,ite_eq_right h,ite_eq_right ((he j).not.mpr h)]
      have ha : ((regularPolygonPhase n i-regularPolygonPhase n j : ℝ) : Real.Angle) =
          (regularPolygonPhase n (e j) : Real.Angle) := by
        have hp (k : ZMod n) : (regularPolygonPhase n k : Real.Angle) = regularPolygonCircleHom n k :=
          regularPolygonPhase_coe n k
        rw [Real.Angle.coe_sub,hp i,hp j,hp (e j)]
        exact (map_sub (regularPolygonCircleHom n) i j).symm
      have hexp := complex_exp_phase_eq_of_coe_eq _ _ ha
      simp only [dampedLogKernel,neg_zero,Real.exp_zero,Complex.ofReal_one,one_mul,regularPolygonVertex]
      rw [hexp]
  have hs := e.sum_comp g
  simp only [hf] at hs
  exact hs.trans (regularPolygonVertex_log_difference_sum n)

/-- Exact off-diagonal decomposition of the ORIGINAL article kernel into
its zero mode, native logarithm and genuine regular Fourier correction. -/
theorem boundaryArticleKernel_log_regular_decomposition {c theta : ℝ}
    (hc : 0<c) (hc1 : c<1) (hn : (theta : Real.Angle) ≠ 0) :
    boundaryArticleKernel c theta = c/(2*criticality c)+dampedLogKernel 0 theta+
      (1/2:ℝ)*(boundaryKernelRegularCorrection (c-Real.sqrt (1-c^2)) theta+
        boundaryKernelRegularCorrection (c+Real.sqrt (1-c^2)) theta) := by
  obtain ⟨r,hr,ha⟩ := angle_exists_positive_representative (theta : Real.Angle) hn
  have hp : Complex.exp ((theta:ℂ)*Complex.I) ≠ 1 := by
    have he := complex_exp_phase_eq_of_coe_eq r theta ha
    intro hh
    exact (boundary_phase_ne_one hr.1 hr.2) (he.trans hh)
  obtain ⟨hm,hplus⟩ := boundaryShiftKernel_indices hc hc1
  have h1 := boundaryShiftKernel_sub_zero_eq_regular hm hp
  have h2 := boundaryShiftKernel_sub_zero_eq_regular hplus hp
  rw [boundaryShiftKernel_zero hp] at h1 h2
  unfold boundaryArticleKernel dampedLogKernel
  simp only [neg_zero,Real.exp_zero,Complex.ofReal_one,one_mul]
  linarith

/-- Exact native other-pole VALUE, in the original real phase difference. -/
theorem boundaryOtherSource_value_real_difference {c : ℝ} (hc : 0<c) (hc1 : c<1)
    (v w : ℝ) (hne : (w : Real.Angle) ≠ (v : Real.Angle)) :
    boundaryCylinderPoleFieldExtension c (v : Real.Angle)
      (boundaryCylinderPoint c (w : Real.Angle)) = boundaryArticleKernel c (w-v) := by
  obtain ⟨theta,ht,ha⟩ := angle_exists_positive_representative
    ((w : Real.Angle)-(v : Real.Angle)) (sub_ne_zero.mpr hne)
  have hw : (w : Real.Angle) = (v : Real.Angle)+(theta : Real.Angle) := by rw [ha]; abel
  rw [hw]
  exact (boundaryCylinderPoleFieldExtension_positive_chart hc hc1 ht
    (v : AddCircle (2*Real.pi))).trans (boundaryArticleKernel_eq_of_coe_eq c theta (w-v)
      (by simpa only [Real.Angle.coe_sub] using ha))

/-- The EXACT regular value of the ORIGINAL polygon boundary-pole sum at
EVERY centre: b*c/(2*d)+log b+E_b(c). The own native regular part and all
other native fields are used, never a finite assigned value of a singularity. -/
theorem regularPolygon_boundaryPole_regularized_sum (n : ℕ) [NeZero n]
    {c : ℝ} (hc : 0<c) (hc1 : c<1) (i : ZMod n) :
    (∑ j : ZMod n, if j=i then
      boundaryCylinderPoleRegularPart c (regularPolygonPhase n i : Real.Angle)
        (boundaryCylinderPoint c (regularPolygonPhase n i : Real.Angle)) else
      boundaryCylinderPoleFieldExtension c (regularPolygonPhase n j : Real.Angle)
        (boundaryCylinderPoint c (regularPolygonPhase n i : Real.Angle))) =
      (n:ℝ)*c/(2*criticality c)+Real.log (n:ℝ)+genusZeroCorrection n c := by
  classical
  let R : ZMod n → ℝ := fun j => (1/2:ℝ)*
    (boundaryKernelRegularCorrection (c-Real.sqrt (1-c^2)) (regularPolygonPhase n i-regularPolygonPhase n j)+
      boundaryKernelRegularCorrection (c+Real.sqrt (1-c^2)) (regularPolygonPhase n i-regularPolygonPhase n j))
  have hR : (∑ j : ZMod n, R j) = genusZeroCorrection n c :=
    regularPolygon_article_regular_correction_sum n hc hc1 i
  have he (j : ZMod n) : (if j=i then
      boundaryCylinderPoleRegularPart c (regularPolygonPhase n i : Real.Angle)
        (boundaryCylinderPoint c (regularPolygonPhase n i : Real.Angle)) else
      boundaryCylinderPoleFieldExtension c (regularPolygonPhase n j : Real.Angle)
        (boundaryCylinderPoint c (regularPolygonPhase n i : Real.Angle))) =
      c/(2*criticality c)+(if j=i then 0 else dampedLogKernel 0
        (regularPolygonPhase n i-regularPolygonPhase n j))+R j := by
    by_cases h : j=i
    · subst j
      simp only [ite_true,R,sub_self,add_zero]
      rw [boundaryCylinderPoleRegularPart_self_eq hc hc1,boundaryArticleRegularDiagonal_eq hc hc1]
    · have hne : (regularPolygonPhase n i : Real.Angle) ≠ (regularPolygonPhase n j : Real.Angle) :=
        fun hh => h (regularPolygonPhase_injective n hh).symm
      simp only [ite_eq_right h]
      rw [boundaryOtherSource_value_real_difference hc hc1 _ _ hne]
      exact boundaryArticleKernel_log_regular_decomposition hc hc1
        (by rw [Real.Angle.coe_sub]; exact sub_ne_zero.mpr hne)
  simp_rw [he]
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,regularPolygon_log_kernel_sum,
    hR,Finset.sum_const,Finset.card_univ,ZMod.card,nsmul_eq_mul]
  ring

/-- Exact native regular value of the literal genus-zero source data. -/
theorem genusZeroNativeData_boundary_regular_value (b : ℕ) [NeZero b] {d : ℝ}
    (hd : d ∈ Ioo (0:ℝ) (1/2)) (j : ZMod b) :
    finiteDoublingBoundaryRegularPart d (genusZeroNativeData b d) j
      (boundaryCylinderPoint (realizationCriticalParameter d) (regularPolygonPhase b j : Real.Angle)) =
      genusZeroBackground b d/d+(b:ℝ)*realizationCriticalParameter d/(2*d)+
        Real.log (b:ℝ)+genusZeroCorrection b (realizationCriticalParameter d) := by
  classical
  let c := realizationCriticalParameter d
  have hc : c ∈ Ioo (0:ℝ) 1 := realizationCriticalParameter_mem_Ioo ⟨hd.1,by linarith [hd.2]⟩
  let q := boundaryCylinderPoint c (regularPolygonPhase b j : Real.Angle)
  let S := boundaryCylinderPoleRegularPart c (regularPolygonPhase b j : Real.Angle) q
  let f : ZMod b → ℝ := fun k => if k=j then S else
    boundaryCylinderPoleFieldExtension c (regularPolygonPhase b k : Real.Angle) q
  have he : (∑ k ∈ Finset.univ.erase j, boundaryCylinderPoleFieldExtension c
      (regularPolygonPhase b k : Real.Angle) q)+S = ∑ k : ZMod b, f k := by
    have hh := Finset.sum_erase_add Finset.univ f (Finset.mem_univ j)
    have hsum : (∑ k ∈ Finset.univ.erase j, f k) =
        ∑ k ∈ Finset.univ.erase j, boundaryCylinderPoleFieldExtension c
          (regularPolygonPhase b k : Real.Angle) q := by
      apply Finset.sum_congr rfl
      intro k hk
      exact ite_eq_right (Finset.ne_of_mem_erase hk)
    rw [hsum] at hh
    simpa only [f,ite_true] using hh
  have hpoly : (∑ k : ZMod b, f k) = (b:ℝ)*c/(2*d)+Real.log (b:ℝ)+genusZeroCorrection b c := by
    have hh := regularPolygon_boundaryPole_regularized_sum b hc.1 hc.2 j
    rw [realizationCriticalParameter_criticality (by linarith [hd.2] : d≤1)] at hh
    exact hh
  rw [finiteDoublingBoundaryRegularPart_expansion]
  simp only [genusZeroNativeData,Finset.univ_eq_empty,Finset.sum_empty,one_mul,add_zero,
    boundaryCylinderPoint]
  have hu : upsilon (realizationCriticalParameter d) (Real.artanh (realizationCriticalParameter d)) = 1 :=
    upsilon_boundary hc.1 hc.2
  rw [hu,mul_one]
  change genusZeroBackground b d/d+
    (∑ k ∈ Finset.univ.erase j, boundaryCylinderPoleFieldExtension c
      (regularPolygonPhase b k : Real.Angle) q)+S = _
  rw [add_assoc,he,hpoly]
  ring

/-- ALL original genus-zero height equations hold EXACTLY at the literal
source waist. No regular-value identity is a hypothesis. -/
theorem genusZeroNativeData_boundary_height_zero (b : ℕ) [NeZero b] {d : ℝ}
    (hd : d ∈ Ioo (0:ℝ) (1/2)) (j : ZMod b) :
    finiteDoublingBoundaryHeightResidual (-genusZeroGamma b) d (genusZeroNativeData b d) j = 0 := by
  have hc := realizationCriticalParameter_mem_Ioo (show d ∈ Ioo (0:ℝ) 1 from ⟨hd.1,by linarith [hd.2]⟩)
  unfold finiteDoublingBoundaryHeightResidual
  change d*finiteDoublingBoundaryRegularPart d (genusZeroNativeData b d) j
    (boundaryCylinderPoint (realizationCriticalParameter d) (regularPolygonPhase b j : Real.Angle))+
    (-genusZeroGamma b)*1-d*1*Real.log (2*realizationCriticalParameter d/1) = 0
  rw [genusZeroNativeData_boundary_regular_value b hd j]
  unfold genusZeroBackground
  rw [genusZeroMeanBoundaryValue_scaled_identity b hd.1.ne' hc.1]
  simp only [mul_one,div_one]
  field_simp [hd.1.ne']
  ring


end SteklovLean.Realization.Finite


