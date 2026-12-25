module

public import SteklovLean.Realization.Finite.BoundarySharpResolvent

@[expose] public section

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite.BoundaryCollar
set_option backward.isDefEq.respectTransparency false

theorem inverse_moment {δ : ℝ} (hd : 0 < δ) :
    IntervalIntegrable (fun r => (δ+1-r)⁻¹) volume 0 1 ∧
    (∫ r : ℝ in 0..1, (δ+1-r)⁻¹) = Real.log (δ+1) - Real.log δ := by
  have hp (r : ℝ) (hr : r ∈ uIcc (0:ℝ) 1) : 0 < δ+1-r := by
    rw [uIcc_of_le zero_le_one] at hr
    linarith [hr.2]
  have hi : IntervalIntegrable (fun r => (δ+1-r)⁻¹) volume 0 1 :=
    ((continuousOn_const.sub continuousOn_id).inv₀ (fun r hr => (hp r hr).ne')).intervalIntegrable
  refine ⟨hi,?_⟩
  have hh (r : ℝ) (hr : r ∈ uIcc (0:ℝ) 1) :
      HasDerivAt (fun x => -Real.log (δ+1-x)) (δ+1-r)⁻¹ r := by
    simpa [neg_div,one_div,Pi.neg_def] using (((hasDerivAt_id' r).const_sub (δ+1)).log (hp r hr).ne').neg
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hh hi]
  simp
  ring

theorem average_sharp {a δ M : ℝ} (ha : -1/2 ≤ a) (hd : 0 < δ) (hd1 : δ ≤ 1)
    (hm : 0 ≤ M) (f : R) (hf : ∀ r : Icc (0:ℝ) 1, ‖f r‖ ≤ M/(δ+1-r.val)) :
    ‖average a f‖ ≤ (3+|Real.log δ|)*M := by
  obtain ⟨hi,he⟩ := boundaryKernel_radial_moment (show -1 < a by linarith)
  obtain ⟨hj,hj'⟩ := inverse_moment hd
  have hsum : (∫ r : ℝ in 0..1, (r^a + (δ+1-r)⁻¹)*M) ≤ (3+|Real.log δ|)*M := by
    rw [intervalIntegral.integral_mul_const,intervalIntegral.integral_add hi hj,he,hj']
    apply mul_le_mul_of_nonneg_right _ hm
    have h : 1/(a+1) ≤ 2 := (div_le_iff₀ (by linarith : 0 < a+1)).mpr (by linarith)
    linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < δ+1),neg_le_abs (Real.log δ)]
  apply le_trans _ hsum
  apply intervalIntegral.norm_integral_le_of_norm_le zero_le_one _ ((hi.add hj).mul_const M)
  apply ae_of_all
  intro r hr
  have hp := Real.rpow_nonneg hr.1.le a
  have hq : 0 < δ+1-r := by linarith [hr.2]
  rw [norm_mul,norm_neg,Real.norm_eq_abs,abs_of_nonneg hp]
  have hmem : r ∈ Icc (0:ℝ) 1 := ⟨hr.1.le,hr.2⟩
  rw [projIcc_of_mem zero_le_one hmem]
  apply (mul_le_mul_of_nonneg_left (hf ⟨r,hmem⟩) hp).trans
  change r^a * (M/(δ+1-r)) ≤ (r^a+(δ+1-r)⁻¹)*M
  rw [show r^a * (M/(δ+1-r)) = (r^a/(δ+1-r))*M by ring]
  apply mul_le_mul_of_nonneg_right _ hm
  rw [div_le_iff₀ hq,add_mul,inv_mul_cancel₀ hq.ne']
  have hh := Real.rpow_le_one hr.1.le hr.2 (show 0 ≤ a+1 by linarith)
  rw [Real.rpow_add_one hr.1.ne'] at hh
  nlinarith [mul_nonneg hp hd.le]

theorem sharp_kernel (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ a : ℝ, -1/2 ≤ a → ∀ x θ δ : ℝ, 0 ≤ x →
      θ ∈ Icc 0 (2*Real.pi) → 0 < δ → δ ≤ 1 →
      δ ≤ x + angleChord (θ : Real.Angle) →
      ‖iteratedFDeriv ℝ n (fun p : ℝ × ℝ => kernel a p.1 p.2) (Real.exp (-x),θ)‖ ≤
        (3+|Real.log δ|)*C/δ^n := by
  obtain ⟨C,hC,h⟩ := scaled_radial_jet n
  refine ⟨C,hC,?_⟩
  intro a ha x θ δ hx hθ hd hd1 hsep
  let z := (Real.exp (-x),θ)
  have hu := unit_of_gap (z := z) (by positivity : 0 < δ^2/16) (chord_gap hx hd hd1 hsep)
  have ha' : -1 < a := by linarith
  rw [((kernel_germ ha' hu).iteratedFDeriv ℝ n).eq_of_nhds,
    (integrate ha').iteratedFDeriv_comp_left (smooth hu) (by simp)]
  apply ContinuousMultilinearMap.opNorm_le_bound (by positivity)
  intro v
  let W := ∏ i, ‖v i‖
  have hw : 0 ≤ W := by unfold W; positivity
  rw [show (3+|Real.log δ|)*C/δ^n * (∏ i, ‖v i‖) = (3+|Real.log δ|)*(C/δ^n*W) by
    unfold W; ring]
  apply average_sharp ha hd hd1 (by positivity) ((iteratedFDeriv ℝ n resolvent z) v)
  intro r
  let L : R →L[ℝ] ℝ := ContinuousMap.evalCLM ℝ r
  have he : L ∘ resolvent =ᶠ[𝓝 z]
      (fun p : ℝ × ℝ => p.1 * boundaryRadialResolvent (p.1*r) p.2) := by
    filter_upwards [(Units.isOpen.preimage denom_smooth.continuous).mem_nhds hu] with p hp
    exact resolvent_apply (z := p) hp r
  have hh := h x θ δ hx hθ hd hd1 hsep r
  rw [← (he.iteratedFDeriv ℝ n).eq_of_nhds,
    L.iteratedFDeriv_comp_left (smooth hu) (by simp)] at hh
  have hl : ‖L.compContinuousMultilinearMap (iteratedFDeriv ℝ n resolvent z)‖ ≤ C/(δ+1-r.val)/δ^n :=
    (le_div_iff₀ (pow_pos hd n)).mpr (by rw [mul_comm]; exact hh)
  exact (ContinuousMultilinearMap.le_opNorm
    (L.compContinuousMultilinearMap (iteratedFDeriv ℝ n resolvent z)) v).trans
    ((mul_le_mul_of_nonneg_right hl hw).trans_eq (by ring))


