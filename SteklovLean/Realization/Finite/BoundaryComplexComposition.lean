module

public import SteklovLean.Realization.Finite.BoundaryPhysicalRateAlgebra
public import SteklovLean.Realization.Finite.BridgeScaledLogWideAnnulus
public import SteklovLean.Realization.Finite.ScaledHolderLinearPost

@[expose] public section

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite
open ScaledHolder BridgeScale
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000

/-- A smooth scalar function of a linearly small complex field has a
uniform scaled Hölder norm on closed physical half-annuli. -/
theorem smooth_comp_complexLinearRate_closed_holder_uniform
    (Q : ℂ → ℂ)
    (hQ : ∀ n : ℕ, ∀ (α : ℝ), 0 < α → α < 1 →
      ∃ ε A : ℝ, 0 < ε ∧ 0 < A ∧ ∀ r : ℝ, 0 < r → r < ε →
        MemScaledHolder (complexHalfAnnulus r (2*r)) n α r Q ∧
        scaledHolderNorm (complexHalfAnnulus r (2*r)) n α r Q ≤ A*r)
    (hs : ∀ n : ℕ, ∀ᶠ z : ℂ in 𝓝 0, z ≠ 0 → ContDiffAt ℝ n Q z)
    (ψ : ℂ → ℝ) (hψ : ContDiffAt ℝ ∞ ψ 0)
    (k : ℕ) {α : ℝ} (hα : 0 < α) (hα1 : α < 1) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∀ r : ℝ, 0 < r → r < ε →
      MemScaledHolder (complexHalfAnnulus r (2*r)) k α r (ψ ∘ Q) ∧
      scaledHolderNorm (complexHalfAnnulus r (2*r)) k α r (ψ ∘ Q) ≤ C := by
  obtain ⟨ε,A,hε,hA,hbound⟩ := hQ (k+1) α hα hα1
  obtain ⟨δ,B,hδ,hB,hψjets⟩ := smoothGerm_finite_jets_bound ψ hψ (k+1)
  obtain ⟨η,hη,hsmooth⟩ := Metric.eventually_nhds_iff.mp (hs (k+1))
  let K := max A 1
  have hK : 1 ≤ K := le_max_right _ _
  let ε' := min ε (min (δ/(A+1)) (min (η/3) 1))
  have hε' : 0 < ε' := by dsimp [ε']; positivity
  let B' := ((k+1).factorial:ℝ)*B*K^(k+1)
  let C := ((k:ℝ)+1+(1+Real.pi)*(4:ℝ)^(1-α))*B'+1
  have hB' : 0 < B' := by dsimp [B']; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨ε',C,hε',hC,?_⟩
  intro r hr hre
  have hrε : r < ε := hre.trans_le (min_le_left _ _)
  have hrδ : r < δ/(A+1) := (hre.trans_le (min_le_right _ _)).trans_le (min_le_left _ _)
  have hrη : r < η/3 := ((hre.trans_le (min_le_right _ _)).trans_le (min_le_right _ _)).trans_le (min_le_left _ _)
  have hr1 : r ≤ 1 := (((hre.trans_le (min_le_right _ _)).trans_le (min_le_right _ _)).trans_le (min_le_right _ _)).le
  let S := complexHalfAnnulus r (2*r)
  have huniq : UniqueDiffOn ℝ S := complexHalfAnnulus_uniqueDiffOn hr (by linarith)
  have hQr := hbound r hr hrε
  have hQat (z : ℂ) (hz : z ∈ S) : ContDiffAt ℝ (k+1) Q z := by
    have hzpos : 0 < ‖z‖ := hr.trans_le hz.1.1
    apply hsmooth
    · simpa [Metric.mem_ball,dist_zero_right] using (show ‖z‖ < η by linarith [hz.1.2])
    · exact norm_pos_iff.mp hzpos
  have hscaled (j : ℕ) (hj : j ≤ k+1) (z : ℂ) (hz : z ∈ S) :
      r^j*‖iteratedFDeriv ℝ j Q z‖ ≤ A*r := by
    have hh := scaled_jet_le_norm_of_contDiffAt huniq hQr.1 hj hz ((hQat z hz).of_le (by exact_mod_cast hj))
    exact hh.trans hQr.2
  have hsmall (z : ℂ) (hz : z ∈ S) : Q z ∈ Metric.ball 0 δ := by
    have hh := hscaled 0 (by omega) z hz
    simp only [pow_zero,one_mul,norm_iteratedFDeriv_zero] at hh
    have hmul : (A+1)*r < δ := by simpa [mul_comm] using (lt_div_iff₀ (by positivity : 0 < A+1)).mp hrδ
    simpa [Metric.mem_ball,dist_zero_right] using (show ‖Q z‖ < δ by linarith)
  have hQder (i : ℕ) (hi : 1 ≤ i) (hi' : i ≤ k+1) (z : ℂ) (hz : z ∈ S) :
      ‖iteratedFDeriv ℝ i Q z‖ ≤ (K/r)^i := by
    have hh := hscaled i hi' z hz
    have hsq : r ≤ 1 := hr1
    have hA' : A*r ≤ K := by
      calc
        _ ≤ A := mul_le_of_le_one_right hA.le hsq
        _ ≤ K := le_max_left _ _
    have hpow : K ≤ K^i := le_self_pow₀ hK (by omega)
    rw [div_pow]
    apply (le_div_iff₀ (pow_pos hr i)).mpr
    rw [mul_comm]
    exact hh.trans (hA'.trans hpow)
  have hP (z : ℂ) (hz : z ∈ S) : ContDiffAt ℝ (k+1) (ψ ∘ Q) z :=
    ((hψjets (Q z) (hsmall z hz)).1.of_le (by simp)).comp z (hQat z hz)
  have hjet (j : ℕ) (hj : j ≤ k+1) (z : ℂ) (hz : z ∈ S) :
      r^j*‖iteratedFDerivWithin ℝ j (ψ ∘ Q) S z‖ ≤ B' := by
    rw [iteratedFDerivWithin_eq_iteratedFDeriv huniq ((hP z hz).of_le (by exact_mod_cast hj)) hz]
    have hh := norm_iteratedFDeriv_comp_finite_germs j ((hQat z hz).of_le (by exact_mod_cast hj))
      (((hψjets (Q z) (hsmall z hz)).1).of_le (by exact_mod_cast (show j ≤ k+2 by omega)))
      B (K/r) (fun i hi => (hψjets (Q z) (hsmall z hz)).2 i (by omega))
      (fun i hi hi' => hQder i hi (hi'.trans hj) z hz)
    have hfac : (j.factorial:ℝ) ≤ (k+1).factorial := by exact_mod_cast Nat.factorial_le hj
    have hpow : K^j ≤ K^(k+1) := pow_le_pow_right₀ hK hj
    have hval : (j.factorial:ℝ)*B*K^j ≤ B' := by
      dsimp [B']
      gcongr
    have hcancel : r^j*((j.factorial:ℝ)*B*(K/r)^j) = (j.factorial:ℝ)*B*K^j := by
      rw [div_pow]
      field_simp
    calc
      _ ≤ r^j*((j.factorial:ℝ)*B*(K/r)^j) := mul_le_mul_of_nonneg_left hh (pow_nonneg hr.le _)
      _ = _ := hcancel
      _ ≤ B' := hval
  have hu : ContDiffOn ℝ (k+1) (ψ ∘ Q) S := fun z hz => (hP z hz).contDiffWithinAt
  have hh := wide_halfAnnulus_scaled_holder_from_jets (u := ψ ∘ Q) (k := k) (Λ := 2)
    (by norm_num) hα hα1 hr hB'.le (by simpa [S] using hu) (by simpa [S] using hjet)
  exact ⟨hh.1,hh.2.trans (by dsimp [C]; norm_num)⟩

/-- Two linearly small scalar components give the same order for the
actual complex-valued field and its true scaled Hölder norm. -/
theorem complex_from_realImag_linearRate_closed_holder
    (R : ℂ → ℂ) (k : ℕ) {α : ℝ}
    (hre : PhysicalRateHolder k α (fun z => (R z).re) (fun r => r))
    (him : PhysicalRateHolder k α (fun z => (R z).im) (fun r => r)) :
    ∃ ε A : ℝ, 0 < ε ∧ 0 < A ∧ ∀ r : ℝ, 0 < r → r < ε →
      MemScaledHolder (complexHalfAnnulus r (2*r)) k α r R ∧
      scaledHolderNorm (complexHalfAnnulus r (2*r)) k α r R ≤ A*r := by
  obtain ⟨ε,A,hε,hA,hre⟩ := hre
  obtain ⟨δ,B,hδ,hB,him⟩ := him
  let L₁ : ℝ →L[ℝ] ℂ := Complex.equivRealProdCLM.symm.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ ℝ ℝ)
  let L₂ : ℝ →L[ℝ] ℂ := Complex.equivRealProdCLM.symm.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ ℝ ℝ)
  let C := ‖L₁‖*A+‖L₂‖*B+1
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨min ε δ,C,lt_min hε hδ,hC,?_⟩
  intro r hr hre'
  let S := complexHalfAnnulus r (2*r)
  have hu : UniqueDiffOn ℝ S := complexHalfAnnulus_uniqueDiffOn hr (by linarith)
  have h1 := hre r hr (hre'.trans_le (min_le_left _ _))
  have h2 := him r hr (hre'.trans_le (min_le_right _ _))
  have hm1 := memScaledHolder_linear_post hu L₁ h1.1
  have hm2 := memScaledHolder_linear_post hu L₂ h2.1
  have hn1 := scaledHolderNorm_linear_post_le hu L₁ h1.1
  have hn2 := scaledHolderNorm_linear_post_le hu L₂ h2.1
  have he : (L₁ ∘ (fun z => (R z).re))+(L₂ ∘ (fun z => (R z).im)) = R := by
    funext z
    apply Complex.ext <;> simp [L₁,L₂,Function.comp_def]
  have hm := hm1.add hm2 hu
  have hb := scaledHolderNorm_add_le hu hm1 hm2
  change MemScaledHolder S k α r ((L₁ ∘ (fun z => (R z).re))+(L₂ ∘ (fun z => (R z).im))) at hm
  change scaledHolderNorm S k α r ((L₁ ∘ (fun z => (R z).re))+(L₂ ∘ (fun z => (R z).im))) ≤ _ at hb
  rw [he] at hm hb
  refine ⟨hm,hb.trans ?_⟩
  have h1' := mul_le_mul_of_nonneg_left h1.2 (norm_nonneg L₁)
  have h2' := mul_le_mul_of_nonneg_left h2.2 (norm_nonneg L₂)
  dsimp [C]
  nlinarith

/-- The imaginary part of the literal complex logarithm of one plus a
linearly small complex field has the same linear scaled Hölder rate. -/
theorem complexLog_one_add_im_linearRate_closed_holder
    (R : ℂ → ℂ)
    (hR : ∀ n : ℕ, ∀ (α : ℝ), 0 < α → α < 1 →
      ∃ ε A : ℝ, 0 < ε ∧ 0 < A ∧ ∀ r : ℝ, 0 < r → r < ε →
        MemScaledHolder (complexHalfAnnulus r (2*r)) n α r R ∧
        scaledHolderNorm (complexHalfAnnulus r (2*r)) n α r R ≤ A*r)
    (hs : ∀ n : ℕ, ∀ᶠ z : ℂ in 𝓝 0, z ≠ 0 → ContDiffAt ℝ n R z)
    (k : ℕ) {α : ℝ} (hα : 0 < α) (hα1 : α < 1)
    (hre : PhysicalRateHolder k α (fun z => (R z).re) (fun r => r))
    (him : PhysicalRateHolder k α (fun z => (R z).im) (fun r => r)) :
    PhysicalRateHolder k α (fun z => (Complex.log (1+R z)).im) (fun r => r) := by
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
  obtain ⟨ε,A,hε,hA,h1⟩ := smooth_comp_complexLinearRate_closed_holder_uniform R hR hs
    (fun w => (ψ w).re) hψR k hα hα1
  obtain ⟨δ,B,hδ,hB,h2⟩ := smooth_comp_complexLinearRate_closed_holder_uniform R hR hs
    (fun w => (ψ w).im) hψI k hα hα1
  have h1' : PhysicalRateHolder k α (fun z => (ψ (R z)).re) (fun _ => 1) :=
    ⟨ε,A,hε,hA,fun r hr hre' => by simpa [Function.comp_def] using h1 r hr hre'⟩
  have h2' : PhysicalRateHolder k α (fun z => (ψ (R z)).im) (fun _ => 1) :=
    ⟨δ,B,hδ,hB,fun r hr hre' => by simpa [Function.comp_def] using h2 r hr hre'⟩
  have ha := physicalRateHolder_mul (fun r hr => hr.le) (fun _ _ => zero_le_one) hre h2'
  have hb := physicalRateHolder_mul (fun r hr => hr.le) (fun _ _ => zero_le_one) him h1'
  have hc := physicalRateHolder_add ha hb
  have hf : ((fun z => (R z).re*(ψ (R z)).im)+(fun z => (R z).im*(ψ (R z)).re)) =
      (fun z => (Complex.log (1+R z)).im) := by
    funext z
    rw [he,Complex.mul_im]
    rfl
  rw [hf] at hc
  simpa using hc

/-- A scaled rate depends only on the punctured closed physical germ. -/
theorem PhysicalRateHolder.congr_punctured_closed_germ
    {k : ℕ} {α : ℝ} {f g : ℂ → ℝ} {rate : ℝ → ℝ}
    (hf : PhysicalRateHolder k α f rate)
    (he : ∀ᶠ z : ℂ in 𝓝 0, 0 ≤ z.re → z ≠ 0 → f z = g z) :
    PhysicalRateHolder k α g rate := by
  obtain ⟨ε,C,hε,hC,hf⟩ := hf
  obtain ⟨δ,hδ,hnear⟩ := Metric.eventually_nhds_iff.mp he
  refine ⟨min ε (δ/3),C,lt_min hε (by positivity),hC,?_⟩
  intro r hr hre
  have hb := hf r hr (hre.trans_le (min_le_left _ _))
  let S := complexHalfAnnulus r (2*r)
  have heq : EqOn f g S := by
    intro z hz
    have hzn : z ≠ 0 := norm_pos_iff.mp (hr.trans_le hz.1.1)
    apply hnear _ hz.2 hzn
    have hrδ := hre.trans_le (min_le_right ε (δ/3))
    simpa [dist_zero_right] using (show ‖z‖ < δ by linarith [hz.1.2])
  have hnorm := congrArg ENNReal.toReal (eScaledHolderNorm_congr S k α r heq)
  change scaledHolderNorm S k α r f = scaledHolderNorm S k α r g at hnorm
  refine ⟨hb.1.congr heq,?_⟩
  change scaledHolderNorm S k α r g ≤ _
  rw [← hnorm]
  exact hb.2

/-- The true relative inverse-chart error tends to zero at the marked
physical center; the division is the literal total complex division. -/
theorem nativeBoundary_relativeInverseComplex_tendsto_zero {c : ℝ}
    (hc : 0 < c) (hc1 : c < 1) (θ : ℝ)
    (g : (ℝ × ℝ) × (ℝ × ℝ) → ℝ × ℝ)
    (hg : ContDiffAt ℝ ∞ (nativeBoundaryPhysicalInverse c θ g) 0)
    (hg0 : nativeBoundaryPhysicalInverse c θ g 0 = 0)
    (hgeom : ∀ᶠ x : ℝ × ℝ in 𝓝 0,
      nativeBoundaryHorizontal c θ (nativeBoundaryPhysicalInverse c θ g x) = x) :
    Tendsto (fun z : ℂ =>
      ((c:ℂ)*Complex.mk (nativeBoundaryPhysicalInverse c θ g (z.re,z.im)).1
        (nativeBoundaryPhysicalInverse c θ g (z.re,z.im)).2-z)/z) (𝓝 0) (𝓝 0) := by
  let W : ℂ → ℝ × ℝ := fun z => nativeBoundaryPhysicalInverse c θ g (z.re,z.im)
  let A : ℂ → ℝ := fun z => c*(W z).1-z.re
  let B : ℂ → ℝ := fun z => c*(W z).2-z.im
  let N : ℂ → ℂ := fun z => ((c:ℂ)*Complex.mk (W z).1 (W z).2-z)
  obtain ⟨hA,hA0,hAd,hB,hB0,hBd⟩ := nativeBoundary_normalizedInverseDeviation_zero_jet hc hc1 θ g hg hg0 hgeom
  have hAder : HasFDerivAt A (0 : ℂ →L[ℝ] ℝ) 0 := by
    rw [← hAd]
    exact (hA.differentiableAt (by simp)).hasFDerivAt
  have hBder : HasFDerivAt B (0 : ℂ →L[ℝ] ℝ) 0 := by
    rw [← hBd]
    exact (hB.differentiableAt (by simp)).hasFDerivAt
  have hpair := hAder.prodMk hBder
  have hNder : HasFDerivAt N (0 : ℂ →L[ℝ] ℂ) 0 := by
    have hh := Complex.equivRealProdCLM.symm.hasFDerivAt.comp 0 hpair
    convert hh using 1
    · funext z
      apply Complex.ext <;> simp [N,A,B,W]
    · ext z
      change 0 = Complex.equivRealProdCLM.symm (0 : ℝ × ℝ)
      simp
  have hN0 : N 0 = 0 := by
    apply Complex.ext <;> simp [N,W,show ((0,0):ℝ × ℝ) = 0 from rfl,hg0]
  have ho : N =o[𝓝 (0:ℂ)] (fun z : ℂ => z) := by
    simpa [hN0] using hNder.isLittleO
  have hzero : ∀ z : ℂ, z = 0 → N z = 0 := by intro z hz; simpa [hz] using hN0
  have hlim := (Asymptotics.isLittleO_iff_tendsto hzero).mp ho
  simpa [N,W,Function.comp_def] using hlim

/-- The change of the genuine principal angle under the actual inverse
chart is O(r) in every closed physical half-annular Hölder norm. -/
theorem nativeBoundary_inverse_argument_change_closed_holder {c : ℝ}
    (hc : 0 < c) (hc1 : c < 1) (θ : ℝ)
    (g : (ℝ × ℝ) × (ℝ × ℝ) → ℝ × ℝ)
    (hg : ContDiffAt ℝ ∞ (nativeBoundaryPhysicalInverse c θ g) 0)
    (hg0 : nativeBoundaryPhysicalInverse c θ g 0 = 0)
    (hgeom : ∀ᶠ x : ℝ × ℝ in 𝓝 0,
      nativeBoundaryHorizontal c θ (nativeBoundaryPhysicalInverse c θ g x) = x)
    (k : ℕ) {α : ℝ} (hα : 0 < α) (hα1 : α < 1) :
    let W : ℂ → ℝ × ℝ := fun z => nativeBoundaryPhysicalInverse c θ g (z.re,z.im)
    PhysicalRateHolder k α (fun z => Complex.arg (Complex.mk (W z).1 (W z).2)-Complex.arg z)
      (fun r => r) := by
  dsimp only
  let W : ℂ → ℝ × ℝ := fun z => nativeBoundaryPhysicalInverse c θ g (z.re,z.im)
  let R : ℂ → ℂ := fun z => ((c:ℂ)*Complex.mk (W z).1 (W z).2-z)/z
  have hcomp (n : ℕ) (a : ℝ) (ha : 0 < a) (ha1 : a < 1) :
      PhysicalRateHolder n a (fun z => (R z).re) (fun r => r) ∧
      PhysicalRateHolder n a (fun z => (R z).im) (fun r => r) :=
    nativeBoundary_relativeInverseComplex_closed_holder hc hc1 θ g hg hg0 hgeom n ha ha1
  have hR (n : ℕ) (a : ℝ) (ha : 0 < a) (ha1 : a < 1) :
      ∃ ε A : ℝ, 0 < ε ∧ 0 < A ∧ ∀ r : ℝ, 0 < r → r < ε →
        MemScaledHolder (complexHalfAnnulus r (2*r)) n a r R ∧
        scaledHolderNorm (complexHalfAnnulus r (2*r)) n a r R ≤ A*r :=
    complex_from_realImag_linearRate_closed_holder R n (hcomp n a ha ha1).1 (hcomp n a ha ha1).2
  have hW : ContDiffAt ℝ ∞ W 0 := by
    simpa [W,Function.comp_def] using hg.comp (0:ℂ) Complex.equivRealProdCLM.contDiff.contDiffAt
  have hs : ∀ n : ℕ, ∀ᶠ z : ℂ in 𝓝 0, z ≠ 0 → ContDiffAt ℝ n R z := by
    intro n
    filter_upwards [(hW.of_le (show (n:ℕ∞ω) ≤ ∞ by simp)).eventually (by simp)] with z hz hne
    have hmk : ContDiffAt ℝ n (fun z => Complex.mk (W z).1 (W z).2) z := by
      have he : (fun z => Complex.mk (W z).1 (W z).2) = Complex.equivRealProdCLM.symm ∘ W := by
        funext z
        apply Complex.ext <;> simp
      rw [he]
      exact Complex.equivRealProdCLM.symm.contDiff.contDiffAt.comp z hz
    have hinv : ContDiffAt ℝ n (fun z : ℂ => z⁻¹) z :=
      ((contDiffAt_id.inv hne : ContDiffAt ℂ n (fun z : ℂ => z⁻¹) z)).restrict_scalars ℝ
    simpa [R,div_eq_mul_inv] using ((contDiffAt_const.mul hmk).sub contDiffAt_id).mul hinv
  have hlog := complexLog_one_add_im_linearRate_closed_holder R hR hs k hα hα1
    (hcomp k α hα hα1).1 (hcomp k α hα hα1).2
  apply hlog.congr_punctured_closed_germ
  have hRlim : Tendsto R (𝓝 0) (𝓝 0) :=
    nativeBoundary_relativeInverseComplex_tendsto_zero hc hc1 θ g hg hg0 hgeom
  filter_upwards [hRlim.eventually (Metric.ball_mem_nhds (0:ℂ) (by norm_num : (0:ℝ)<1))] with z hz hside hzne
  have hsmall : ‖R z‖ < 1 := by simpa [Metric.mem_ball,dist_zero_right] using hz
  have honeRe : 0 < (1+R z).re := by
    have hh := Complex.abs_re_le_norm (R z)
    simp only [Complex.add_re,Complex.one_re]
    linarith [neg_abs_le (R z).re]
  have hone : 1+R z ≠ 0 := by
    intro he
    have hh : (1+R z).re = 0 := by rw [he]; rfl
    linarith
  have hA := abs_le.mp (Complex.abs_arg_le_pi_div_two_iff.mpr hside)
  have hB := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl honeRe))
  have hsum : Complex.arg z+Complex.arg (1+R z) ∈ Ioc (-Real.pi) Real.pi := by
    constructor <;> linarith [Real.pi_pos]
  have harg := Complex.arg_mul hzne hone hsum
  have heq : z*(1+R z) = (c:ℂ)*Complex.mk (W z).1 (W z).2 := by
    dsimp [R]
    field_simp
    ring
  rw [heq,Complex.arg_real_mul _ hc] at harg
  simp only [Complex.log_im]
  linarith


end SteklovLean.Realization.Finite
