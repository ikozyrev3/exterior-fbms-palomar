module

public import SteklovLean.Realization.Finite.BoundaryCosinePowerHigher

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000

/-- A joint gradient with two scalar components controls every higher jet. -/
theorem native_gradient_two_component_jet_bound {F R A : ℝ × ℝ → ℝ} {q : ℝ × ℝ}
    (hR : ContDiffAt ℝ ∞ R q) (hA : ContDiffAt ℝ ∞ A q)
    (he : fderiv ℝ F =ᶠ[𝓝 q] fun x =>
      R x • ContinuousLinearMap.fst ℝ ℝ ℝ + A x • ContinuousLinearMap.snd ℝ ℝ ℝ)
    (n : ℕ) :
    ‖iteratedFDeriv ℝ (n+1) F q‖ ≤
      ‖iteratedFDeriv ℝ n R q‖ + ‖iteratedFDeriv ℝ n A q‖ := by
  rw [← norm_iteratedFDeriv_fderiv,(he.iteratedFDeriv ℝ n).eq_of_nhds,
    fun_iteratedFDeriv_add_apply (f := fun x => R x • ContinuousLinearMap.fst ℝ ℝ ℝ)
      (g := fun x => A x • ContinuousLinearMap.snd ℝ ℝ ℝ)
      ((hR.smul contDiffAt_const).of_le (by simp))
      ((hA.smul contDiffAt_const).of_le (by simp))]
  have hsmul {f : ℝ × ℝ → ℝ} (hf : ContDiffAt ℝ ∞ f q)
      (v : (ℝ × ℝ) →L[ℝ] ℝ) (hv : ‖v‖ ≤ 1) :
      ‖iteratedFDeriv ℝ n (fun x => f x • v) q‖ ≤ ‖iteratedFDeriv ℝ n f q‖ := by
    have hh := ((ContinuousLinearMap.id ℝ ℝ).smulRight v).norm_iteratedFDeriv_comp_left hf
      (show (n : ℕ∞ω) ≤ ∞ by simp)
    have hn : ‖(ContinuousLinearMap.id ℝ ℝ).smulRight v‖ ≤ 1 := by
      simpa only [ContinuousLinearMap.norm_smulRight_apply,ContinuousLinearMap.norm_id,one_mul] using hv
    exact hh.trans (mul_le_of_le_one_left (norm_nonneg _) hn)
  exact (norm_add_le _ _).trans (add_le_add
    (hsmul hR _ (ContinuousLinearMap.norm_fst_le ..))
    (hsmul hA _ (ContinuousLinearMap.norm_snd_le ..)))

/-- The actual cosine and sine power series satisfy the same quantitative
joint-jet recurrence on the open native half-plane. -/
theorem boundaryDampedPowerSeries_joint_jet_recurrence {p : ℕ} (hp : 2 ≤ p)
    {q : ℝ × ℝ} (hq : 0 < q.1) (n : ℕ) :
    ‖iteratedFDeriv ℝ (n+1) (fun x : ℝ × ℝ => boundaryDampedCosinePowerSeries (p+1) x.1 x.2) q‖ ≤
      ‖iteratedFDeriv ℝ n (fun x : ℝ × ℝ => boundaryDampedCosinePowerSeries p x.1 x.2) q‖ +
      ‖iteratedFDeriv ℝ n (fun x : ℝ × ℝ => boundaryDampedSinePowerSeries p x.1 x.2) q‖ ∧
    ‖iteratedFDeriv ℝ (n+1) (fun x : ℝ × ℝ => boundaryDampedSinePowerSeries (p+1) x.1 x.2) q‖ ≤
      ‖iteratedFDeriv ℝ n (fun x : ℝ × ℝ => boundaryDampedCosinePowerSeries p x.1 x.2) q‖ +
      ‖iteratedFDeriv ℝ n (fun x : ℝ × ℝ => boundaryDampedSinePowerSeries p x.1 x.2) q‖ := by
  let C : ℝ × ℝ → ℝ := fun x => boundaryDampedCosinePowerSeries p x.1 x.2
  let A : ℝ × ℝ → ℝ := fun x => boundaryDampedSinePowerSeries p x.1 x.2
  have hopen : IsOpen {x : ℝ × ℝ | 0 < x.1} := isOpen_lt continuous_const continuous_fst
  have hsub : {x : ℝ × ℝ | 0 < x.1} ⊆
      {x : ℝ × ℝ | 0 ≤ x.1} ∩ dampedComplexPhase ⁻¹' Complex.slitPlane := by
    intro x hx
    change 0 < x.1 at hx
    exact ⟨hx.le,dampedComplexPhase_mem_slitPlane hx⟩
  have hC : ContDiffAt ℝ ∞ C q :=
    ((boundaryDampedPowerSeries_closed_contDiffOn hp).1.mono hsub).contDiffAt (hopen.mem_nhds hq)
  have hA : ContDiffAt ℝ ∞ A q :=
    ((boundaryDampedPowerSeries_closed_contDiffOn hp).2.mono hsub).contDiffAt (hopen.mem_nhds hq)
  have heC : fderiv ℝ (fun x : ℝ × ℝ => boundaryDampedCosinePowerSeries (p+1) x.1 x.2) =ᶠ[𝓝 q]
      fun x => (-C x) • ContinuousLinearMap.fst ℝ ℝ ℝ + A x • ContinuousLinearMap.snd ℝ ℝ ℝ := by
    filter_upwards [hopen.mem_nhds hq] with x hx
    exact (boundaryDampedCosinePowerSeries_joint_hasFDerivAt hp hx).fderiv
  have heA : fderiv ℝ (fun x : ℝ × ℝ => boundaryDampedSinePowerSeries (p+1) x.1 x.2) =ᶠ[𝓝 q]
      fun x => (-A x) • ContinuousLinearMap.fst ℝ ℝ ℝ + (-C x) • ContinuousLinearMap.snd ℝ ℝ ℝ := by
    filter_upwards [hopen.mem_nhds hq] with x hx
    convert (boundaryDampedSinePowerSeries_joint_hasFDerivAt hp hx).fderiv using 1; module
  have hc := native_gradient_two_component_jet_bound hC.neg hA heC n
  have ha := native_gradient_two_component_jet_bound hA.neg hC.neg heA n
  change _ ≤ ‖iteratedFDeriv ℝ n (-C) q‖ + _ at hc
  change _ ≤ ‖iteratedFDeriv ℝ n (-A) q‖ + ‖iteratedFDeriv ℝ n (-C) q‖ at ha
  simp only [iteratedFDeriv_neg_apply,norm_neg] at hc ha
  constructor
  · exact hc
  · linarith

/-- Repeated differentiation reduces every higher inverse-power mode to
joint jets of the actual inverse-square cosine and sine series. -/
theorem boundaryDampedPowerSeries_joint_jet_iterated_recurrence
    {q : ℝ × ℝ} (hq : 0 < q.1) (m n : ℕ) :
    ‖iteratedFDeriv ℝ (n+m) (fun x : ℝ × ℝ => boundaryDampedCosinePowerSeries (m+2) x.1 x.2) q‖ +
    ‖iteratedFDeriv ℝ (n+m) (fun x : ℝ × ℝ => boundaryDampedSinePowerSeries (m+2) x.1 x.2) q‖ ≤
      (2:ℝ)^m *
        (‖iteratedFDeriv ℝ n (fun x : ℝ × ℝ => boundaryDampedCosinePowerSeries 2 x.1 x.2) q‖ +
         ‖iteratedFDeriv ℝ n (fun x : ℝ × ℝ => boundaryDampedSinePowerSeries 2 x.1 x.2) q‖) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h := boundaryDampedPowerSeries_joint_jet_recurrence (p := m+2) (by omega) hq (n+m)
    change ‖iteratedFDeriv ℝ (n+(m+1)) (fun x : ℝ × ℝ => boundaryDampedCosinePowerSeries (m+1+2) x.1 x.2) q‖ +
      ‖iteratedFDeriv ℝ (n+(m+1)) (fun x : ℝ × ℝ => boundaryDampedSinePowerSeries (m+1+2) x.1 x.2) q‖ ≤ _
    rw [show n+(m+1) = n+m+1 by omega, show m+1+2 = (m+2)+1 by omega]
    rw [pow_succ]
    nlinarith [h.1, h.2]


end SteklovLean.Realization.Finite
