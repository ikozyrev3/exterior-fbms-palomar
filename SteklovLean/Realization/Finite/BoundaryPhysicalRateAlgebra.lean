module

public import SteklovLean.Realization.Finite.BoundaryPhysicalHalfTailAnalytic
public import SteklovLean.Realization.Finite.BoundaryPhysicalPoissonChain
public import SteklovLean.Realization.Finite.BoundaryPhysicalRadialHolder

@[expose] public section

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite
open ScaledHolder
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000

/-- A local scaled Hölder estimate with an explicit nonnegative rate. -/
def PhysicalRateHolder (k : ℕ) (α : ℝ) (f : ℂ → ℝ) (rate : ℝ → ℝ) : Prop :=
  ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∀ r : ℝ, 0 < r → r < ε →
    MemScaledHolder (complexHalfAnnulus r (2*r)) k α r f ∧
      scaledHolderNorm (complexHalfAnnulus r (2*r)) k α r f ≤ C*rate r

/-- Original scaled Hölder rates are stable under sums. -/
theorem physicalRateHolder_add {k : ℕ} {α : ℝ} {f g : ℂ → ℝ} {rate : ℝ → ℝ}
    (hf : PhysicalRateHolder k α f rate) (hg : PhysicalRateHolder k α g rate) :
    PhysicalRateHolder k α (f+g) rate := by
  obtain ⟨ε,A,hε,hA,hf⟩ := hf
  obtain ⟨δ,B,hδ,hB,hg⟩ := hg
  refine ⟨min ε δ,A+B,lt_min hε hδ,by positivity,?_⟩
  intro r hr hre
  have h1 := hf r hr (hre.trans_le (min_le_left _ _))
  have h2 := hg r hr (hre.trans_le (min_le_right _ _))
  have hu := complexHalfAnnulus_uniqueDiffOn hr (by linarith : r < 2*r)
  refine ⟨h1.1.add h2.1 hu,?_⟩
  exact (scaledHolderNorm_add_le hu h1.1 h2.1).trans (by linarith [h1.2,h2.2])

/-- Multiplication retains both explicit rates and the actual closed carrier. -/
theorem physicalRateHolder_mul {k : ℕ} {α : ℝ} {f g : ℂ → ℝ} {p q : ℝ → ℝ}
    (hp : ∀ r, 0 < r → 0 ≤ p r) (_hq : ∀ r, 0 < r → 0 ≤ q r)
    (hf : PhysicalRateHolder k α f p) (hg : PhysicalRateHolder k α g q) :
    PhysicalRateHolder k α (fun z => f z*g z) (fun r => p r*q r) := by
  obtain ⟨ε,A,hε,hA,hf⟩ := hf
  obtain ⟨δ,B,hδ,hB,hg⟩ := hg
  let K := (2:ℝ)^(2*(k+1))*(chartProductConstant k : ℝ)
  have hK : 0 < K := by
    dsimp [K]
    have hh : 0 < (chartProductConstant k : ℝ) := by exact_mod_cast chartProductConstant_pos k
    positivity
  refine ⟨min ε δ,K*A*B,lt_min hε hδ,by positivity,?_⟩
  intro r hr hre
  have h1 := hf r hr (hre.trans_le (min_le_left _ _))
  have h2 := hg r hr (hre.trans_le (min_le_right _ _))
  obtain ⟨hm,hbound⟩ := complexHalfAnnulus_scaled_mul hr k h1.1 h2.1
  refine ⟨hm,hbound.trans ?_⟩
  have hb := mul_le_mul h1.2 h2.2 ENNReal.toReal_nonneg (mul_nonneg hA.le (hp r hr))
  have hb' := mul_le_mul_of_nonneg_left hb hK.le
  dsimp [K] at *
  nlinarith

/-- Scalar multiplication retains a nonnegative rate. -/
theorem physicalRateHolder_smul {k : ℕ} {α : ℝ} {f : ℂ → ℝ} {p : ℝ → ℝ}
    (hp : ∀ r, 0 < r → 0 ≤ p r) (b : ℝ) (hf : PhysicalRateHolder k α f p) :
    PhysicalRateHolder k α (b • f) p := by
  obtain ⟨ε,A,hε,hA,hf⟩ := hf
  refine ⟨ε,(|b|+1)*A,hε,by positivity,?_⟩
  intro r hr hre
  have hh := hf r hr hre
  have hu := complexHalfAnnulus_uniqueDiffOn hr (by linarith : r < 2*r)
  refine ⟨hh.1.const_smul hu b,?_⟩
  rw [scaledHolderNorm_smul _ hu hh.1,Real.norm_eq_abs]
  have h := mul_le_mul_of_nonneg_left hh.2 (abs_nonneg b)
  nlinarith [hp r hr,mul_nonneg hA.le (hp r hr)]

/-- A smooth physical germ with zero first jet is quadratically small in
all finite scaled Hölder norms. -/
theorem physicalRateHolder_smooth_zero_jet (f : ℂ → ℝ)
    (hf : ContDiffAt ℝ ∞ f 0) (hf0 : f 0 = 0) (hfd : fderiv ℝ f 0 = 0)
    (k : ℕ) {α : ℝ} (hα : 0 < α) (hα1 : α < 1) :
    PhysicalRateHolder k α f (fun r => r^2) := by
  obtain ⟨ε,C,hε,hC,h⟩ := smoothGerm_centered_closed_halfAnnulus_holder f hf k hα hα1
  have he : centeredAffineRemainder f = f := by funext z; simp [centeredAffineRemainder,hf0,hfd]
  rw [he] at h
  exact ⟨ε,C,hε,hC,h⟩

/-- The ratio of a quadratic complex error to the physical complex radius
has linear scaled Hölder size, for both its genuine real coordinates. -/
theorem physicalQuadraticComplex_div_radius_closed_holder
    (A B : ℂ → ℝ) (hA : ContDiffAt ℝ ∞ A 0) (hA0 : A 0 = 0) (hAd : fderiv ℝ A 0 = 0)
    (hB : ContDiffAt ℝ ∞ B 0) (hB0 : B 0 = 0) (hBd : fderiv ℝ B 0 = 0)
    (k : ℕ) {α : ℝ} (hα : 0 < α) (hα1 : α < 1) :
    PhysicalRateHolder k α (fun z =>
      (A z*z.re+B z*z.im)*physicalRadiusSquaredReciprocal z) (fun r => r) ∧
    PhysicalRateHolder k α (fun z =>
      (B z*z.re-A z*z.im)*physicalRadiusSquaredReciprocal z) (fun r => r) := by
  have hrpos : ∀ r : ℝ, 0 < r → 0 ≤ r := fun _ h => h.le
  have hsq : ∀ r : ℝ, 0 < r → 0 ≤ r^2 := fun _ _ => sq_nonneg _
  have hq : ∀ r : ℝ, 0 < r → 0 ≤ (r^2)⁻¹ := fun _ _ => inv_nonneg.mpr (sq_nonneg _)
  have hA' := physicalRateHolder_smooth_zero_jet A hA hA0 hAd k hα hα1
  have hB' := physicalRateHolder_smooth_zero_jet B hB hB0 hBd k hα hα1
  have hre : PhysicalRateHolder k α (fun z : ℂ => z.re) (fun r => r) := by
    have hs (z : ℂ) (_ : 0 ≤ z.re) (_ : z ≠ 0) : ContDiffAt ℝ ∞ (fun z : ℂ => z.re) z :=
      Complex.reCLM.contDiff.contDiffAt
    have hh (r : ℝ) (hr : 0 < r) (z : ℂ) : (r • z).re = r^1*z.re := by simp
    obtain ⟨C,hC,h⟩ := physicalHalfAnnulus_homogeneous_closed_holder (fun z : ℂ => z.re) 1 k hα hα1 hs hh
    exact ⟨1,C,by norm_num,hC,fun r hr _ => by simpa using h r hr⟩
  have him : PhysicalRateHolder k α (fun z : ℂ => z.im) (fun r => r) := by
    have hs (z : ℂ) (_ : 0 ≤ z.re) (_ : z ≠ 0) : ContDiffAt ℝ ∞ (fun z : ℂ => z.im) z :=
      Complex.imCLM.contDiff.contDiffAt
    have hh (r : ℝ) (hr : 0 < r) (z : ℂ) : (r • z).im = r^1*z.im := by simp
    obtain ⟨C,hC,h⟩ := physicalHalfAnnulus_homogeneous_closed_holder (fun z : ℂ => z.im) 1 k hα hα1 hs hh
    exact ⟨1,C,by norm_num,hC,fun r hr _ => by simpa using h r hr⟩
  have hR : PhysicalRateHolder k α physicalRadiusSquaredReciprocal (fun r => (r^2)⁻¹) := by
    obtain ⟨C,hC,h⟩ := physicalRadiusSquaredReciprocal_closed_holder k hα hα1
    exact ⟨1,C,by norm_num,hC,fun r hr _ => by simpa [div_eq_mul_inv] using h r hr⟩
  have hAR := physicalRateHolder_mul hsq hrpos hA' hre
  have hBI := physicalRateHolder_mul hsq hrpos hB' him
  have hBR := physicalRateHolder_mul hsq hrpos hB' hre
  have hAI := physicalRateHolder_mul hsq hrpos hA' him
  have hneg := physicalRateHolder_smul (fun r (_ : 0 < r) => mul_nonneg (sq_nonneg r) (le_of_lt ‹0 < r›)) (-1) hAI
  have hs := physicalRateHolder_add hAR hBI
  have ht := physicalRateHolder_add hBR hneg
  have hs' := physicalRateHolder_mul (fun r hr => mul_nonneg (sq_nonneg r) hr.le) hq hs hR
  have ht' := physicalRateHolder_mul (fun r hr => mul_nonneg (sq_nonneg r) hr.le) hq ht hR
  constructor
  · obtain ⟨ε,C,hε,hC,h⟩ := hs'
    refine ⟨ε,C,hε,hC,?_⟩
    intro r hr hre'
    have hh := h r hr hre'
    have hf : (fun z => ((fun z => A z*z.re)+(fun z => B z*z.im)) z * physicalRadiusSquaredReciprocal z) =
        (fun z => (A z*z.re+B z*z.im)*physicalRadiusSquaredReciprocal z) := by ext z; rfl
    rw [hf] at hh
    have hrid : r^2*r*(r^2)⁻¹ = r := by field_simp
    simpa [hrid] using hh
  · obtain ⟨ε,C,hε,hC,h⟩ := ht'
    refine ⟨ε,C,hε,hC,?_⟩
    intro r hr hre'
    have hh := h r hr hre'
    have hf : (fun z => ((fun z => B z*z.re)+(-1:ℝ) • (fun z => A z*z.im)) z * physicalRadiusSquaredReciprocal z) =
        (fun z => (B z*z.re-A z*z.im)*physicalRadiusSquaredReciprocal z) := by
      funext z
      simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,neg_one_mul]
      ring
    rw [hf] at hh
    have hrid : r^2*r*(r^2)⁻¹ = r := by field_simp
    simpa [hrid] using hh

/-- The nonlinear part of the actual inverse physical chart has a zero
first jet after the conformal scale is normalized. -/
theorem nativeBoundary_normalizedInverseDeviation_zero_jet {c : ℝ}
    (hc : 0 < c) (hc1 : c < 1) (θ : ℝ)
    (g : (ℝ × ℝ) × (ℝ × ℝ) → ℝ × ℝ)
    (hg : ContDiffAt ℝ ∞ (nativeBoundaryPhysicalInverse c θ g) 0)
    (hg0 : nativeBoundaryPhysicalInverse c θ g 0 = 0)
    (hgeom : ∀ᶠ x : ℝ × ℝ in 𝓝 0,
      nativeBoundaryHorizontal c θ (nativeBoundaryPhysicalInverse c θ g x) = x) :
    let W : ℂ → ℝ × ℝ := fun z => nativeBoundaryPhysicalInverse c θ g (z.re,z.im)
    let A : ℂ → ℝ := fun z => c*(W z).1-z.re
    let B : ℂ → ℝ := fun z => c*(W z).2-z.im
    ContDiffAt ℝ ∞ A 0 ∧ A 0 = 0 ∧ fderiv ℝ A 0 = 0 ∧
      ContDiffAt ℝ ∞ B 0 ∧ B 0 = 0 ∧ fderiv ℝ B 0 = 0 := by
  dsimp only
  let W : ℂ → ℝ × ℝ := fun z => nativeBoundaryPhysicalInverse c θ g (z.re,z.im)
  let A : ℂ → ℝ := fun z => c*(W z).1-z.re
  let B : ℂ → ℝ := fun z => c*(W z).2-z.im
  have hW : ContDiffAt ℝ ∞ W 0 := by
    simpa [W,Function.comp_def] using hg.comp (0:ℂ) Complex.equivRealProdCLM.contDiff.contDiffAt
  have hW0 : W 0 = 0 := by simpa [W,show ((0,0):ℝ × ℝ) = 0 from rfl] using hg0
  have hWinv := nativeBoundaryPhysicalInverse_hasFDerivAt_center hc hc1 θ g
    (hg.of_le (by simp)) hg0 hgeom
  have hWder : HasFDerivAt W
      ((c⁻¹ • ContinuousLinearMap.id ℝ (ℝ × ℝ)).comp Complex.equivRealProdCLM.toContinuousLinearMap) 0 := by
    have hh := hWinv.comp (0:ℂ) Complex.equivRealProdCLM.hasFDerivAt
    simpa [W,Function.comp_def] using hh
  have hAd : HasFDerivAt A (0 : ℂ →L[ℝ] ℝ) 0 := by
    have hh := ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp 0 hWder).const_mul c |>.sub Complex.reCLM.hasFDerivAt
    convert hh using 1
    · funext z
      simp [A]
    · ext z
      simp [ContinuousLinearMap.comp_apply,hc.ne']
  have hBd : HasFDerivAt B (0 : ℂ →L[ℝ] ℝ) 0 := by
    have hh := ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp 0 hWder).const_mul c |>.sub Complex.imCLM.hasFDerivAt
    convert hh using 1
    · funext z
      simp [B]
    · ext z
      simp [ContinuousLinearMap.comp_apply,hc.ne']
  refine ⟨(contDiffAt_const.mul hW.fst).sub Complex.reCLM.contDiff.contDiffAt,?_,hAd.fderiv,
    (contDiffAt_const.mul hW.snd).sub Complex.imCLM.contDiff.contDiffAt,?_,hBd.fderiv⟩
  · change A 0 = 0
    simp [A,hW0]
  · change B 0 = 0
    simp [B,hW0]

/-- Both coordinates of the normalized inverse deviation divided by the
physical radius have order-r closed half-annulus Hölder norms. -/
theorem nativeBoundary_normalizedInverse_ratio_closed_holder {c : ℝ}
    (hc : 0 < c) (hc1 : c < 1) (θ : ℝ)
    (g : (ℝ × ℝ) × (ℝ × ℝ) → ℝ × ℝ)
    (hg : ContDiffAt ℝ ∞ (nativeBoundaryPhysicalInverse c θ g) 0)
    (hg0 : nativeBoundaryPhysicalInverse c θ g 0 = 0)
    (hgeom : ∀ᶠ x : ℝ × ℝ in 𝓝 0,
      nativeBoundaryHorizontal c θ (nativeBoundaryPhysicalInverse c θ g x) = x)
    (k : ℕ) {α : ℝ} (hα : 0 < α) (hα1 : α < 1) :
    let W : ℂ → ℝ × ℝ := fun z => nativeBoundaryPhysicalInverse c θ g (z.re,z.im)
    let A : ℂ → ℝ := fun z => c*(W z).1-z.re
    let B : ℂ → ℝ := fun z => c*(W z).2-z.im
    PhysicalRateHolder k α (fun z =>
      (A z*z.re+B z*z.im)*physicalRadiusSquaredReciprocal z) (fun r => r) ∧
    PhysicalRateHolder k α (fun z =>
      (B z*z.re-A z*z.im)*physicalRadiusSquaredReciprocal z) (fun r => r) := by
  obtain ⟨hA,hA0,hAd,hB,hB0,hBd⟩ := nativeBoundary_normalizedInverseDeviation_zero_jet hc hc1 θ g hg hg0 hgeom
  exact physicalQuadraticComplex_div_radius_closed_holder _ _ hA hA0 hAd hB hB0 hBd k hα hα1

/-- The two actual components of the relative complex inverse-chart error
are O(r) in every finite physical scaled Hölder norm. -/
theorem nativeBoundary_relativeInverseComplex_closed_holder {c : ℝ}
    (hc : 0 < c) (hc1 : c < 1) (θ : ℝ)
    (g : (ℝ × ℝ) × (ℝ × ℝ) → ℝ × ℝ)
    (hg : ContDiffAt ℝ ∞ (nativeBoundaryPhysicalInverse c θ g) 0)
    (hg0 : nativeBoundaryPhysicalInverse c θ g 0 = 0)
    (hgeom : ∀ᶠ x : ℝ × ℝ in 𝓝 0,
      nativeBoundaryHorizontal c θ (nativeBoundaryPhysicalInverse c θ g x) = x)
    (k : ℕ) {α : ℝ} (hα : 0 < α) (hα1 : α < 1) :
    let W : ℂ → ℝ × ℝ := fun z => nativeBoundaryPhysicalInverse c θ g (z.re,z.im)
    let R : ℂ → ℂ := fun z => ((c:ℂ)*Complex.mk (W z).1 (W z).2-z)/z
    PhysicalRateHolder k α (fun z => (R z).re) (fun r => r) ∧
      PhysicalRateHolder k α (fun z => (R z).im) (fun r => r) := by
  dsimp only
  let W : ℂ → ℝ × ℝ := fun z => nativeBoundaryPhysicalInverse c θ g (z.re,z.im)
  let A : ℂ → ℝ := fun z => c*(W z).1-z.re
  let B : ℂ → ℝ := fun z => c*(W z).2-z.im
  let R : ℂ → ℂ := fun z => ((c:ℂ)*Complex.mk (W z).1 (W z).2-z)/z
  have h := nativeBoundary_normalizedInverse_ratio_closed_holder hc hc1 θ g hg hg0 hgeom k hα hα1
  have hre : (fun z => (R z).re) = (fun z =>
      (A z*z.re+B z*z.im)*physicalRadiusSquaredReciprocal z) := by
    funext z
    simp [R,A,B,physicalRadiusSquaredReciprocal,Complex.normSq_apply,
      Complex.sq_norm,div_eq_mul_inv]
    ring
  have him : (fun z => (R z).im) = (fun z =>
      (B z*z.re-A z*z.im)*physicalRadiusSquaredReciprocal z) := by
    funext z
    simp [R,A,B,physicalRadiusSquaredReciprocal,Complex.normSq_apply,
      Complex.sq_norm,div_eq_mul_inv]
    ring
  rw [hre,him]
  exact h


end SteklovLean.Realization.Finite
