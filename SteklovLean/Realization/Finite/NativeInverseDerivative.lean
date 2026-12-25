module

public import SteklovLean.Realization.Finite.NativeResidualSmoothFamily
public import SteklovLean.Realization.Finite.NativeResidualUniformJets
public import SteklovLean.Realization.Finite.OperatorInverseUniformJets

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology ContDiff NNReal
namespace SteklovLean.Realization.Finite
set_option backward.isDefEq.respectTransparency false

/-- Differentiating a genuine local right inverse at an invertible forward
 derivative gives exactly the inverse operator. -/
theorem fderiv_rightInverse_eq_operator_inverse
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {g : F → E}
    (q : F) (e : E ≃L[ℝ] F)
    (hf : HasFDerivAt f e.toContinuousLinearMap (g q))
    (hg : DifferentiableAt ℝ g q) (hright : ∀ᶠ y in 𝓝 q, f (g y) = y) :
    fderiv ℝ g q = ContinuousLinearMap.inverse (fderiv ℝ f (g q)) := by
  have hcomp : e.toContinuousLinearMap.comp (fderiv ℝ g q) = ContinuousLinearMap.id ℝ F := by
    have hh := hf.comp q hg.hasFDerivAt
    have heq : (f ∘ g) =ᶠ[𝓝 q] id := hright
    exact (hh.congr_of_eventuallyEq heq.symm).unique (hasFDerivAt_id q)
  rw [hf.fderiv, ContinuousLinearMap.inverse_equiv]
  ext v
  apply e.injective
  have hv := congrArg (fun L : F →L[ℝ] F => L v) hcomp
  simpa only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply,
    ContinuousLinearEquiv.coe_coe,ContinuousLinearEquiv.apply_symm_apply] using hv

/-- The inverse-operator norm bound yields the required coercive forward
bound from an actual differentiable right inverse. -/
theorem forward_derivative_lower_bound_of_rightInverse
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {g : F → E}
    (q : F) (e : E ≃L[ℝ] F)
    (hf : HasFDerivAt f e.toContinuousLinearMap (g q))
    (hg : DifferentiableAt ℝ g q) (hright : ∀ᶠ y in 𝓝 q, f (g y) = y)
    (B : ℝ) (hB : ‖fderiv ℝ g q‖ ≤ B) :
    ∀ v : E, ‖v‖ ≤ B * ‖fderiv ℝ f (g q) v‖ := by
  have hi := fderiv_rightInverse_eq_operator_inverse q e hf hg hright
  rw [hf.fderiv,ContinuousLinearMap.inverse_equiv] at hi
  intro v
  have hh := (e.symm : F →L[ℝ] E).le_opNorm (e v)
  simp only [ContinuousLinearEquiv.coe_coe,ContinuousLinearEquiv.symm_apply_apply] at hh
  rw [hf.fderiv]
  exact hh.trans (mul_le_mul_of_nonneg_right (hi ▸ hB) (norm_nonneg _))

/-- The SAME actual native inverse has an exact local right-inverse identity,
genuine smoothness, a uniform first derivative bound and source-size control
on one fixed target ball. These properties hold simultaneously. -/
theorem polygonDoublingNativeInverse_uniform_fderiv_rightInverse
    (gamma b : ℕ) [NeZero gamma] [NeZero b] :
    ∃ r delta B C : ℝ, 0 < r ∧ 0 < delta ∧ 0 < B ∧ 0 < C ∧
      ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ q : IndependentDoublingResiduals gamma b, ‖q‖ < delta →
        ContDiffAt ℝ ∞ (polygonDoublingNativeInverse gamma b r d) q ∧
        ‖fderiv ℝ (polygonDoublingNativeInverse gamma b r d) q‖ ≤ B ∧
        ‖polygonDoublingNativeInverse gamma b r d q‖ ≤ B * ‖q‖ + C * (d * Real.log (1/d)) ∧
        (∀ᶠ y in 𝓝 q, polygonDoublingNativeResidualChart gamma b d
          (polygonDoublingNativeInverse gamma b r d y) = y) ∧
        ∃ z : AdmissibleCriticalDoublingCoordinates gamma b d,
          z.1 = polygonDoublingInputChart gamma b (polygonDoublingNativeInverse gamma b r d q) ∧
          criticalDoublingResidualMap d z = q := by
  obtain ⟨r,delta,B,C,hr,hdelta,hB,hC,hfamily⟩ :=
    polygonDoublingNativeInverse_uniform_smooth_family gamma b
  refine ⟨r,delta,B,C,hr,hdelta,hB,hC,?_⟩
  filter_upwards [hfamily] with d hd
  have hlip : LipschitzOnWith ⟨B,hB.le⟩ (polygonDoublingNativeInverse gamma b r d)
      (Metric.ball 0 delta) := by
    rw [lipschitzOnWith_iff_norm_sub_le]
    intro q hq y hy
    exact hd.2 q (by simpa only [Metric.mem_ball,dist_zero_right] using hq)
      y (by simpa only [Metric.mem_ball,dist_zero_right] using hy)
  intro q hq
  have hmem : q ∈ Metric.ball (0 : IndependentDoublingResiduals gamma b) delta := by
    simpa only [Metric.mem_ball,dist_zero_right] using hq
  have hnhds := Metric.isOpen_ball.mem_nhds hmem
  refine ⟨(hd.1 q hq).1,norm_fderiv_le_of_lipschitzOn ℝ hnhds hlip,(hd.1 q hq).2.1,?_,(hd.1 q hq).2.2⟩
  filter_upwards [hnhds] with y hy
  have hy' : ‖y‖ < delta := by simpa only [Metric.mem_ball,dist_zero_right] using hy
  obtain ⟨z,hz,hm⟩ := (hd.1 y hy').2.2
  exact (polygonDoublingNativeResidualChart_eq_native _ z hz).trans hm

/-- On ONE fixed target ball, the actual native inverse differentiates to
operator inversion, with common coercive forward bounds. ALL operator
inversion jets at these actual forward derivatives are uniformly bounded. -/
theorem polygonDoublingNativeInverse_operator_inverse_uniform_jets
    (gamma b : ℕ) [NeZero gamma] [NeZero b] :
    ∃ r delta B C : ℝ, 0 < r ∧ 0 < delta ∧ 0 < B ∧ 0 < C ∧
      (∀ᶠ d : ℝ in 𝓝[>] 0, ∀ q : IndependentDoublingResiduals gamma b, ‖q‖ < delta →
        ContDiffAt ℝ ∞ (polygonDoublingNativeInverse gamma b r d) q ∧
        ‖fderiv ℝ (polygonDoublingNativeInverse gamma b r d) q‖ ≤ B ∧
        ‖polygonDoublingNativeInverse gamma b r d q‖ ≤ B * ‖q‖ + C * (d * Real.log (1/d)) ∧
        fderiv ℝ (polygonDoublingNativeInverse gamma b r d) q =
          ContinuousLinearMap.inverse (fderiv ℝ (polygonDoublingNativeResidualChart gamma b d)
            (polygonDoublingNativeInverse gamma b r d q)) ∧
        (∀ v, ‖v‖ ≤ B * ‖fderiv ℝ (polygonDoublingNativeResidualChart gamma b d)
          (polygonDoublingNativeInverse gamma b r d q) v‖) ∧
        ∃ z : AdmissibleCriticalDoublingCoordinates gamma b d,
          z.1 = polygonDoublingInputChart gamma b (polygonDoublingNativeInverse gamma b r d q) ∧
          criticalDoublingResidualMap d z = q ∧
          ContDiffAt ℝ ∞ (polygonDoublingNativeResidualChart gamma b d)
            (polygonDoublingNativeInverse gamma b r d q)) ∧
      ∀ n : ℕ, ∃ A : ℝ, 0 < A ∧ ∀ᶠ d : ℝ in 𝓝[>] 0,
        ∀ q : IndependentDoublingResiduals gamma b, ‖q‖ < delta →
          ‖iteratedFDeriv ℝ n
            (ContinuousLinearMap.inverse :
              (DoublingInputVariations gamma b →L[ℝ] IndependentDoublingResiduals gamma b) →
              (IndependentDoublingResiduals gamma b →L[ℝ] DoublingInputVariations gamma b))
            (fderiv ℝ (polygonDoublingNativeResidualChart gamma b d)
              (polygonDoublingNativeInverse gamma b r d q))‖ ≤ A ∧
          ‖iteratedFDeriv ℝ n (polygonDoublingNativeResidualChart gamma b d)
            (polygonDoublingNativeInverse gamma b r d q)‖ ≤ A := by
  obtain ⟨r,delta0,B,C,hr,hdelta0,hB,hC,hfam⟩ :=
    polygonDoublingNativeInverse_uniform_fderiv_rightInverse gamma b
  obtain ⟨R,hR,hde⟩ := polygonDoublingNativeResidualChart_fixed_ball_derivative_equiv gamma b
  obtain ⟨S,hS,hcarrier,hjets⟩ := polygonDoublingNativeResidualChart_fixed_ball_uniform_jets gamma b
  let T := min R S
  have hT : 0 < T := lt_min hR hS
  let delta := min delta0 (T/(2*B))
  have hdelta : 0 < delta := lt_min hdelta0 (by positivity)
  have herr : ∀ᶠ d : ℝ in 𝓝[>] 0, C*(d*Real.log (1/d)) < T/2 := by
    have ht := realizationCriticalErrorScale_tendsto_zero.const_mul C
    have ht' : Tendsto (fun d : ℝ => C*(d*Real.log (1/d))) (𝓝[>] 0) (𝓝 0) := by
      simpa only [mul_zero] using ht
    exact ht'.eventually_lt_const (by positivity : (0:ℝ)<T/2)
  have hdata : ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ q : IndependentDoublingResiduals gamma b, ‖q‖ < delta →
      ContDiffAt ℝ ∞ (polygonDoublingNativeInverse gamma b r d) q ∧
      ‖fderiv ℝ (polygonDoublingNativeInverse gamma b r d) q‖ ≤ B ∧
      ‖polygonDoublingNativeInverse gamma b r d q‖ ≤ B * ‖q‖ + C * (d * Real.log (1/d)) ∧
      (∀ᶠ y in 𝓝 q, polygonDoublingNativeResidualChart gamma b d
        (polygonDoublingNativeInverse gamma b r d y) = y) ∧
      ‖polygonDoublingNativeInverse gamma b r d q‖ ≤ T ∧
      ∃ z : AdmissibleCriticalDoublingCoordinates gamma b d,
        z.1 = polygonDoublingInputChart gamma b (polygonDoublingNativeInverse gamma b r d q) ∧
        criticalDoublingResidualMap d z = q := by
    filter_upwards [hfam,herr] with d hd he
    intro q hq
    have hq0 : ‖q‖ < delta0 := hq.trans_le (min_le_left _ _)
    have hqT : B * ‖q‖ < T/2 := by
      have hh := (lt_div_iff₀ (by positivity : 0 < 2*B)).mp
        (hq.trans_le (min_le_right delta0 (T/(2*B))))
      nlinarith
    have hs := hd q hq0
    refine ⟨hs.1,hs.2.1,hs.2.2.1,hs.2.2.2.1,?_,hs.2.2.2.2⟩
    linarith [hs.2.2.1]
  have hbase : ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ q : IndependentDoublingResiduals gamma b, ‖q‖ < delta →
      ContDiffAt ℝ ∞ (polygonDoublingNativeInverse gamma b r d) q ∧
      ‖fderiv ℝ (polygonDoublingNativeInverse gamma b r d) q‖ ≤ B ∧
      ‖polygonDoublingNativeInverse gamma b r d q‖ ≤ B * ‖q‖ + C * (d * Real.log (1/d)) ∧
      fderiv ℝ (polygonDoublingNativeInverse gamma b r d) q =
        ContinuousLinearMap.inverse (fderiv ℝ (polygonDoublingNativeResidualChart gamma b d)
          (polygonDoublingNativeInverse gamma b r d q)) ∧
      (∀ v, ‖v‖ ≤ B * ‖fderiv ℝ (polygonDoublingNativeResidualChart gamma b d)
        (polygonDoublingNativeInverse gamma b r d q) v‖) ∧
      ∃ z : AdmissibleCriticalDoublingCoordinates gamma b d,
        z.1 = polygonDoublingInputChart gamma b (polygonDoublingNativeInverse gamma b r d q) ∧
        criticalDoublingResidualMap d z = q ∧
          ContDiffAt ℝ ∞ (polygonDoublingNativeResidualChart gamma b d)
            (polygonDoublingNativeInverse gamma b r d q) := by
    filter_upwards [hdata,hde] with d hd he
    intro q hq
    have hs := hd q hq
    obtain ⟨hfs,e,he⟩ := he _ (hs.2.2.2.2.1.trans (min_le_left R S))
    have hg := hs.1.differentiableAt (by simp)
    obtain ⟨z,hz,hm⟩ := hs.2.2.2.2.2
    exact ⟨hs.1,hs.2.1,hs.2.2.1,
      fderiv_rightInverse_eq_operator_inverse q e he hg hs.2.2.2.1,
      forward_derivative_lower_bound_of_rightInverse q e he hg hs.2.2.2.1 B hs.2.1,
      z,hz,hm,hfs⟩
  refine ⟨r,delta,B,C,hr,hdelta,hB,hC,hbase,?_⟩
  obtain ⟨M,hM,hforward⟩ := hjets 1
  intro n
  obtain ⟨A,hA,hbound⟩ := operator_inverse_uniform_jets_of_bounds
    (doublingInputOutput_finrank_eq gamma b) M B n
  obtain ⟨N,hN,hnforward⟩ := hjets n
  refine ⟨max A N,lt_of_lt_of_le hA (le_max_left A N),?_⟩
  filter_upwards [hbase,hdata,hforward,hnforward] with d hb hd hf hn
  intro q hq
  have hsmall := (hd q hq).2.2.2.2.1.trans (min_le_right R S)
  refine ⟨?_,(hn _ hsmall).trans (le_max_right A N)⟩
  apply le_trans _ (le_max_left A N)
  apply hbound
  · have hh := hf _ hsmall
    simpa only [norm_iteratedFDeriv_one] using hh
  · exact (hb q hq).2.2.2.2.1

end SteklovLean.Realization.Finite


