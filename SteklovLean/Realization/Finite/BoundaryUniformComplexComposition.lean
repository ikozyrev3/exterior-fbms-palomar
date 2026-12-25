module

public import SteklovLean.Realization.Finite.BoundaryCriticalInverseRatioHolder
public import SteklovLean.Realization.Finite.BridgeScaledLogWideAnnulus
public import SteklovLean.Realization.Finite.ScaledHolderLinearPost

@[expose] public section

noncomputable section
open Set Filter Metric Function
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite
open ScaledHolder BridgeScale
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000

/-- Complex fields with one scaled linear rate for the whole family. -/
def UniformComplexPhysicalLinearRate {P : Type*} (k : ℕ) (α : ℝ) (Q : P → ℂ → ℂ) : Prop :=
  ∃ ε A : ℝ, 0 < ε ∧ 0 < A ∧ ∀ p : P, ∀ r : ℝ, 0 < r → r < ε →
    MemScaledHolder (complexHalfAnnulus r (2*r)) k α r (Q p) ∧
    scaledHolderNorm (complexHalfAnnulus r (2*r)) k α r (Q p) ≤ A*r

/-- A smooth scalar function of a uniformly linearly small complex family
has a uniform scaled Hölder bound on the full closed physical half-annuli. -/
theorem uniform_smooth_comp_complexLinearRate_holder {P : Type*}
    (Q : P → ℂ → ℂ) (ψ : ℂ → ℝ) (hψ : ContDiffAt ℝ ∞ ψ 0)
    (k : ℕ) {α : ℝ} (hα : 0 < α) (hα1 : α < 1)
    (hQ : UniformComplexPhysicalLinearRate (k+1) α Q)
    (hs : ∃ η : ℝ, 0 < η ∧ ∀ p : P, ∀ z : ℂ, ‖z‖ < η → z ≠ 0 →
      ContDiffAt ℝ (k+1) (Q p) z) :
    UniformPhysicalRateHolder k α (fun p => ψ ∘ Q p) (fun _ => 1) := by
  obtain ⟨ε,A,hε,hA,hbound⟩ := hQ
  obtain ⟨δ,B,hδ,hB,hψjets⟩ := smoothGerm_finite_jets_bound ψ hψ (k+1)
  obtain ⟨η,hη,hsmooth⟩ := hs
  let K := max A 1
  have hK : 1 ≤ K := le_max_right _ _
  let ε' := min ε (min (δ/(A+1)) (min (η/3) 1))
  have hε' : 0 < ε' := by dsimp [ε']; positivity
  let B' := ((k+1).factorial:ℝ)*B*K^(k+1)
  let C := ((k:ℝ)+1+(1+Real.pi)*(4:ℝ)^(1-α))*B'+1
  have hB' : 0 < B' := by dsimp [B']; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨ε',C,hε',hC,?_⟩
  intro p r hr hre
  have hrε : r < ε := hre.trans_le (min_le_left _ _)
  have hrδ : r < δ/(A+1) := (hre.trans_le (min_le_right _ _)).trans_le (min_le_left _ _)
  have hrη : r < η/3 := ((hre.trans_le (min_le_right _ _)).trans_le (min_le_right _ _)).trans_le (min_le_left _ _)
  have hr1 : r ≤ 1 := (((hre.trans_le (min_le_right _ _)).trans_le (min_le_right _ _)).trans_le (min_le_right _ _)).le
  let S := complexHalfAnnulus r (2*r)
  have huniq : UniqueDiffOn ℝ S := complexHalfAnnulus_uniqueDiffOn hr (by linarith)
  have hQr := hbound p r hr hrε
  have hQat (z : ℂ) (hz : z ∈ S) : ContDiffAt ℝ (k+1) (Q p) z := by
    apply hsmooth p z
    · linarith [hz.1.2]
    · exact norm_pos_iff.mp (hr.trans_le hz.1.1)
  have hscaled (j : ℕ) (hj : j ≤ k+1) (z : ℂ) (hz : z ∈ S) :
      r^j*‖iteratedFDeriv ℝ j (Q p) z‖ ≤ A*r := by
    have hh := scaled_jet_le_norm_of_contDiffAt huniq hQr.1 hj hz ((hQat z hz).of_le (by exact_mod_cast hj))
    exact hh.trans hQr.2
  have hsmall (z : ℂ) (hz : z ∈ S) : Q p z ∈ Metric.ball 0 δ := by
    have hh := hscaled 0 (by omega) z hz
    simp only [pow_zero,one_mul,norm_iteratedFDeriv_zero] at hh
    have hmul : (A+1)*r < δ := by simpa [mul_comm] using (lt_div_iff₀ (by positivity : 0 < A+1)).mp hrδ
    simpa [Metric.mem_ball,dist_zero_right] using (show ‖Q p z‖ < δ by linarith)
  have hQder (i : ℕ) (hi : 1 ≤ i) (hi' : i ≤ k+1) (z : ℂ) (hz : z ∈ S) :
      ‖iteratedFDeriv ℝ i (Q p) z‖ ≤ (K/r)^i := by
    have hh := hscaled i hi' z hz
    have hA' : A*r ≤ K := (mul_le_of_le_one_right hA.le hr1).trans (le_max_left _ _)
    have hpow : K ≤ K^i := le_self_pow₀ hK (by omega)
    rw [div_pow]
    apply (le_div_iff₀ (pow_pos hr i)).mpr
    rw [mul_comm]
    exact hh.trans (hA'.trans hpow)
  have hP (z : ℂ) (hz : z ∈ S) : ContDiffAt ℝ (k+1) (ψ ∘ Q p) z :=
    ((hψjets (Q p z) (hsmall z hz)).1.of_le (by simp)).comp z (hQat z hz)
  have hjet (j : ℕ) (hj : j ≤ k+1) (z : ℂ) (hz : z ∈ S) :
      r^j*‖iteratedFDerivWithin ℝ j (ψ ∘ Q p) S z‖ ≤ B' := by
    rw [iteratedFDerivWithin_eq_iteratedFDeriv huniq ((hP z hz).of_le (by exact_mod_cast hj)) hz]
    have hh := norm_iteratedFDeriv_comp_finite_germs j ((hQat z hz).of_le (by exact_mod_cast hj))
      (((hψjets (Q p z) (hsmall z hz)).1).of_le (by exact_mod_cast (show j ≤ k+2 by omega)))
      B (K/r) (fun i hi => (hψjets (Q p z) (hsmall z hz)).2 i (by omega))
      (fun i hi hi' => hQder i hi (hi'.trans hj) z hz)
    have hfac : (j.factorial:ℝ) ≤ (k+1).factorial := by exact_mod_cast Nat.factorial_le hj
    have hpow : K^j ≤ K^(k+1) := pow_le_pow_right₀ hK hj
    have hval : (j.factorial:ℝ)*B*K^j ≤ B' := by dsimp [B']; gcongr
    have hcancel : r^j*((j.factorial:ℝ)*B*(K/r)^j) = (j.factorial:ℝ)*B*K^j := by
      rw [div_pow]; field_simp
    calc
      _ ≤ r^j*((j.factorial:ℝ)*B*(K/r)^j) := mul_le_mul_of_nonneg_left hh (pow_nonneg hr.le _)
      _ = _ := hcancel
      _ ≤ B' := hval
  have hu : ContDiffOn ℝ (k+1) (ψ ∘ Q p) S := fun z hz => (hP z hz).contDiffWithinAt
  have hh := wide_halfAnnulus_scaled_holder_from_jets (u := ψ ∘ Q p) (k := k) (Λ := 2)
    (by norm_num) hα hα1 hr hB'.le (by simpa [S] using hu) (by simpa [S] using hjet)
  exact ⟨hh.1,by simpa using hh.2.trans (by dsimp [C]; norm_num)⟩

/-- Uniform bounds on both genuine real components control the complex field. -/
theorem uniformComplexPhysicalLinearRate_of_components {P : Type*}
    (R : P → ℂ → ℂ) (k : ℕ) {α : ℝ}
    (hre : UniformPhysicalRateHolder k α (fun p z => (R p z).re) (fun r => r))
    (him : UniformPhysicalRateHolder k α (fun p z => (R p z).im) (fun r => r)) :
    UniformComplexPhysicalLinearRate k α R := by
  obtain ⟨ε,A,hε,hA,hre⟩ := hre
  obtain ⟨δ,B,hδ,hB,him⟩ := him
  let L₁ : ℝ →L[ℝ] ℂ := Complex.equivRealProdCLM.symm.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ ℝ ℝ)
  let L₂ : ℝ →L[ℝ] ℂ := Complex.equivRealProdCLM.symm.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ ℝ ℝ)
  let C := ‖L₁‖*A+‖L₂‖*B+1
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨min ε δ,C,lt_min hε hδ,hC,?_⟩
  intro p r hr hre'
  let S := complexHalfAnnulus r (2*r)
  have hu : UniqueDiffOn ℝ S := complexHalfAnnulus_uniqueDiffOn hr (by linarith)
  have h1 := hre p r hr (hre'.trans_le (min_le_left _ _))
  have h2 := him p r hr (hre'.trans_le (min_le_right _ _))
  have hm1 := memScaledHolder_linear_post hu L₁ h1.1
  have hm2 := memScaledHolder_linear_post hu L₂ h2.1
  have hn1 := scaledHolderNorm_linear_post_le hu L₁ h1.1
  have hn2 := scaledHolderNorm_linear_post_le hu L₂ h2.1
  have he : (L₁ ∘ (fun z => (R p z).re))+(L₂ ∘ (fun z => (R p z).im)) = R p := by
    funext z
    apply Complex.ext <;> simp [L₁,L₂,Function.comp_def]
  have hm := hm1.add hm2 hu
  have hb := scaledHolderNorm_add_le hu hm1 hm2
  change MemScaledHolder S k α r ((L₁ ∘ (fun z => (R p z).re))+(L₂ ∘ (fun z => (R p z).im))) at hm
  change scaledHolderNorm S k α r ((L₁ ∘ (fun z => (R p z).re))+(L₂ ∘ (fun z => (R p z).im))) ≤ _ at hb
  rw [he] at hm hb
  refine ⟨hm,hb.trans ?_⟩
  have h1' := mul_le_mul_of_nonneg_left h1.2 (norm_nonneg L₁)
  have h2' := mul_le_mul_of_nonneg_left h2.2 (norm_nonneg L₂)
  dsimp [C]
  nlinarith

/-- The imaginary logarithm of a uniformly linearly small complex family
inherits the same uniform linear rate on physical half-annuli. -/
theorem uniform_complexLog_one_add_im_linearRate_holder {P : Type*}
    (R : P → ℂ → ℂ) (k : ℕ) {α : ℝ} (hα : 0 < α) (hα1 : α < 1)
    (hR : UniformComplexPhysicalLinearRate (k+1) α R)
    (hs : ∃ η : ℝ, 0 < η ∧ ∀ p : P, ∀ z : ℂ, ‖z‖ < η → z ≠ 0 →
      ContDiffAt ℝ (k+1) (R p) z)
    (hre : UniformPhysicalRateHolder k α (fun p z => (R p z).re) (fun r => r))
    (him : UniformPhysicalRateHolder k α (fun p z => (R p z).im) (fun r => r)) :
    UniformPhysicalRateHolder k α (fun p z => (Complex.log (1+R p z)).im) (fun r => r) := by
  have hlog : AnalyticAt ℂ (fun w : ℂ => Complex.log (1+w)) 0 := by
    have hi : AnalyticAt ℂ (fun w : ℂ => 1+w) 0 := by fun_prop
    have ho : AnalyticAt ℂ Complex.log ((fun w : ℂ => 1+w) 0) := by
      apply analyticAt_clog
      simp [Complex.slitPlane]
    simpa [Function.comp_def] using ho.comp hi
  obtain ⟨ψ,hψ,hfactor⟩ := hlog.exists_eq_sum_add_pow_mul 1
  have he (w : ℂ) : Complex.log (1+w) = w*ψ w := by
    have hh := hfactor w
    simpa using hh
  have hψR : ContDiffAt ℝ ∞ (fun w : ℂ => (ψ w).re) 0 :=
    Complex.reCLM.contDiff.contDiffAt.comp 0 ((hψ.contDiffAt (n := ∞)).restrict_scalars ℝ)
  have hψI : ContDiffAt ℝ ∞ (fun w : ℂ => (ψ w).im) 0 :=
    Complex.imCLM.contDiff.contDiffAt.comp 0 ((hψ.contDiffAt (n := ∞)).restrict_scalars ℝ)
  have h1 := uniform_smooth_comp_complexLinearRate_holder R (fun w => (ψ w).re) hψR k hα hα1 hR hs
  have h2 := uniform_smooth_comp_complexLinearRate_holder R (fun w => (ψ w).im) hψI k hα hα1 hR hs
  have ha := uniformPhysicalRateHolder_mul (fun r hr => hr.le) hre h2
  have hb := uniformPhysicalRateHolder_mul (fun r hr => hr.le) him h1
  have hc := uniformPhysicalRateHolder_add ha hb
  have hf : (fun p => (fun z => (R p z).re*((fun w => (ψ w).im) ∘ R p) z) +
      (fun z => (R p z).im*((fun w => (ψ w).re) ∘ R p) z)) =
      (fun p z => (Complex.log (1+R p z)).im) := by
    funext p z
    rw [he,Complex.mul_im]
    rfl
  rw [hf] at hc
  simpa using hc


end SteklovLean.Realization.Finite
