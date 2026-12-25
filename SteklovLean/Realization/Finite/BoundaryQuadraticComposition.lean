module

public import SteklovLean.Realization.Finite.BoundaryPhysicalRadialHolder
public import SteklovLean.Realization.Finite.BridgeScaledLogWideAnnulus

@[expose] public section

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite
open ScaledHolder BridgeScale
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000

/-- Smooth outer functions of a quadratically small scaled field have a
uniform scaled Hölder norm on closed physical half-annuli. -/
theorem smooth_comp_quadratic_closed_holder_uniform
    (Q : ℂ → ℝ)
    (hQ : ∀ n : ℕ, ∀ (α : ℝ), 0 < α → α < 1 →
      ∃ ε A : ℝ, 0 < ε ∧ 0 < A ∧ ∀ r : ℝ, 0 < r → r < ε →
        MemScaledHolder (complexHalfAnnulus r (2*r)) n α r Q ∧
        scaledHolderNorm (complexHalfAnnulus r (2*r)) n α r Q ≤ A*r^2)
    (hs : ∀ n : ℕ, ∀ᶠ z : ℂ in 𝓝 0, z ≠ 0 → ContDiffAt ℝ n Q z)
    (ψ : ℝ → ℝ) (hψ : ContDiffAt ℝ ∞ ψ 0)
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
      r^j*‖iteratedFDeriv ℝ j Q z‖ ≤ A*r^2 := by
    have hh := scaled_jet_le_norm_of_contDiffAt huniq hQr.1 hj hz ((hQat z hz).of_le (by exact_mod_cast hj))
    exact hh.trans hQr.2
  have hsmall (z : ℂ) (hz : z ∈ S) : Q z ∈ Metric.ball 0 δ := by
    have hh := hscaled 0 (by omega) z hz
    simp only [pow_zero,one_mul,norm_iteratedFDeriv_zero,Real.norm_eq_abs] at hh
    have hsq : r^2 ≤ r := by nlinarith
    have hmul : (A+1)*r < δ := by simpa [mul_comm] using (lt_div_iff₀ (by positivity : 0 < A+1)).mp hrδ
    have hrbound : A*r^2 ≤ A*r := mul_le_mul_of_nonneg_left hsq hA.le
    simpa [Metric.mem_ball,Real.dist_eq] using (show |Q z| < δ by linarith)
  have hQder (i : ℕ) (hi : 1 ≤ i) (hi' : i ≤ k+1) (z : ℂ) (hz : z ∈ S) :
      ‖iteratedFDeriv ℝ i Q z‖ ≤ (K/r)^i := by
    have hh := hscaled i hi' z hz
    have hsq : r^2 ≤ 1 := by nlinarith
    have hA' : A*r^2 ≤ K := by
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

/-- The literal logarithm of one plus a quadratically small field remains
quadratically small in every finite scaled Hölder norm. -/
theorem log_one_add_quadratic_closed_holder
    (Q : ℂ → ℝ)
    (hQ : ∀ n : ℕ, ∀ (α : ℝ), 0 < α → α < 1 →
      ∃ ε A : ℝ, 0 < ε ∧ 0 < A ∧ ∀ r : ℝ, 0 < r → r < ε →
        MemScaledHolder (complexHalfAnnulus r (2*r)) n α r Q ∧
        scaledHolderNorm (complexHalfAnnulus r (2*r)) n α r Q ≤ A*r^2)
    (hs : ∀ n : ℕ, ∀ᶠ z : ℂ in 𝓝 0, z ≠ 0 → ContDiffAt ℝ n Q z)
    (k : ℕ) {α : ℝ} (hα : 0 < α) (hα1 : α < 1) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∀ r : ℝ, 0 < r → r < ε →
      MemScaledHolder (complexHalfAnnulus r (2*r)) k α r (fun z => Real.log (1+Q z)) ∧
      scaledHolderNorm (complexHalfAnnulus r (2*r)) k α r (fun z => Real.log (1+Q z)) ≤ C*r^2 := by
  have hlog : AnalyticAt ℝ (fun x : ℝ => Real.log (1+x)) 0 := by
    have hi : AnalyticAt ℝ (fun x : ℝ => 1+x) 0 := by fun_prop
    have ho : AnalyticAt ℝ Real.log ((fun x : ℝ => 1+x) 0) := by
      simpa using analyticAt_log (show 0 < (1:ℝ) by norm_num)
    simpa [Function.comp_def] using ho.comp hi
  obtain ⟨ψ,hψ,hfactor⟩ := hlog.exists_eq_sum_add_pow_mul 1
  have he (x : ℝ) : Real.log (1+x) = x*ψ x := by
    have hh := hfactor x
    simpa using hh
  obtain ⟨ε,A,hε,hA,hbound⟩ := hQ k α hα hα1
  obtain ⟨δ,B,hδ,hB,houter⟩ := smooth_comp_quadratic_closed_holder_uniform Q hQ hs ψ
    (hψ.contDiffAt (n := ∞)) k hα hα1
  let K := (2:ℝ)^(2*(k+1))*(chartProductConstant k : ℝ)
  have hK : 0 < K := by
    dsimp [K]
    have hh : 0 < (chartProductConstant k : ℝ) := by exact_mod_cast chartProductConstant_pos k
    positivity
  refine ⟨min ε δ,K*A*B,lt_min hε hδ,by positivity,?_⟩
  intro r hr hre
  have h1 := hbound r hr (hre.trans_le (min_le_left _ _))
  have h2 := houter r hr (hre.trans_le (min_le_right _ _))
  have hmul := complexHalfAnnulus_scaled_mul hr k h1.1 h2.1
  have hf : (fun z => Real.log (1+Q z)) = (fun z => Q z*(ψ ∘ Q) z) := by
    funext z
    exact he (Q z)
  rw [hf]
  refine ⟨hmul.1,hmul.2.trans ?_⟩
  have hb := mul_le_mul h1.2 h2.2 ENNReal.toReal_nonneg (by positivity : 0 ≤ A*r^2)
  have hb' := mul_le_mul_of_nonneg_left hb hK.le
  dsimp [K] at *
  nlinarith

/-- The logarithmic height correction in the actual spherical chart has
quadratic scaled Hölder norm on the entire closed physical half-annulus. -/
theorem nativeBoundary_physicalHeight_log_closed_holder {c : ℝ}
    (hc : 0 < c) (hc1 : c < 1) (θ : ℝ)
    (g : (ℝ × ℝ) × (ℝ × ℝ) → ℝ × ℝ)
    (hg : ContDiffAt ℝ ∞ (nativeBoundaryPhysicalInverse c θ g) 0)
    (hg0 : nativeBoundaryPhysicalInverse c θ g 0 = 0)
    (k : ℕ) {α : ℝ} (hα : 0 < α) (hα1 : α < 1) :
    let H : ℂ → ℝ := fun z => nativeBoundaryChartHeight c θ
      (nativeBoundaryPhysicalInverse c θ g (z.re,z.im))
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∀ r : ℝ, 0 < r → r < ε →
      let U : ℂ → ℝ := fun z => Real.log (1+(H z)^2/‖z‖^2)
      MemScaledHolder (complexHalfAnnulus r (2*r)) k α r U ∧
      scaledHolderNorm (complexHalfAnnulus r (2*r)) k α r U ≤ C*r^2 := by
  dsimp only
  let H : ℂ → ℝ := fun z => nativeBoundaryChartHeight c θ
      (nativeBoundaryPhysicalInverse c θ g (z.re,z.im))
  let Q : ℂ → ℝ := fun z => (H z)^2/‖z‖^2
  have hQ (n : ℕ) (a : ℝ) (ha : 0 < a) (ha1 : a < 1) :
      ∃ ε A : ℝ, 0 < ε ∧ 0 < A ∧ ∀ r : ℝ, 0 < r → r < ε →
        MemScaledHolder (complexHalfAnnulus r (2*r)) n a r Q ∧
        scaledHolderNorm (complexHalfAnnulus r (2*r)) n a r Q ≤ A*r^2 :=
    nativeBoundary_physicalHeight_ratio_closed_holder hc hc1 θ g hg hg0 n ha ha1
  have hH := (nativeBoundary_physicalHeight_zero_first_jet hc hc1 θ g hg hg0).1
  have hs : ∀ n : ℕ, ∀ᶠ z : ℂ in 𝓝 0, z ≠ 0 → ContDiffAt ℝ n Q z := by
    intro n
    filter_upwards [(hH.of_le (show (n:ℕ∞ω) ≤ ∞ by simp)).eventually (by simp)] with z hz hne
    have hn : ContDiffAt ℝ n (fun z : ℂ => ‖z‖) z := contDiffAt_norm ℝ hne
    exact (hz.pow 2).div (hn.pow 2) (pow_ne_zero 2 (norm_ne_zero_iff.mpr hne))
  exact log_one_add_quadratic_closed_holder Q hQ hs k hα hα1


end SteklovLean.Realization.Finite
