module

public import SteklovLean.Realization.Finite.BoundaryCubicPhysicalCoefficient
public import SteklovLean.Realization.Finite.BoundaryPhysicalInverseGap
public import SteklovLean.Realization.Finite.BoundaryRadialReciprocalHessian
public import SteklovLean.Realization.Finite.ComplexHalfAnnulusProduct

@[expose] public section

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite
open ScaledHolder
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000

/-- Reciprocal of the actual squared physical complex radius. -/
def physicalRadiusSquaredReciprocal (z : ℂ) : ℝ := (‖z‖^2)⁻¹

/-- The true inverse squared radius has the sharp r⁻² scaled Hölder norm
on the complete closed physical half-annulus, to any finite order. -/
theorem physicalRadiusSquaredReciprocal_closed_holder
    (k : ℕ) {α : ℝ} (hα : 0 < α) (hα1 : α < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, 0 < r →
      MemScaledHolder (complexHalfAnnulus r (2*r)) k α r physicalRadiusSquaredReciprocal ∧
      scaledHolderNorm (complexHalfAnnulus r (2*r)) k α r physicalRadiusSquaredReciprocal ≤ C/r^2 := by
  let S : Set ℂ := complexHalfAnnulus 1 2
  have hSclosed : IsClosed S := by
    dsimp [S,complexHalfAnnulus,closedAnnulus]
    exact ((isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const)).inter
        (isClosed_le continuous_const Complex.continuous_re)
  have hcompact : IsCompact S := by
    apply (isCompact_closedBall (0:ℂ) 2).of_isClosed_subset hSclosed
    intro z hz
    simpa [Metric.mem_closedBall,dist_zero_right] using hz.1.2
  have hlocal (z : ℂ) (hz : z ∈ S) : ContDiffAt ℝ ∞ physicalRadiusSquaredReciprocal z := by
    have hz0 : z ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) hz.1.1)
    have hn : ContDiffAt ℝ ∞ (fun w : ℂ => ‖w‖^2) z := (contDiffAt_norm ℝ hz0).pow 2
    exact hn.inv (pow_ne_zero 2 (norm_ne_zero_iff.mpr hz0))
  obtain ⟨B,hB,hjets⟩ := BoundaryCollar.compact_bounds hcompact (fun z hz => hlocal z hz) (k+1)
  have huniq : UniqueDiffOn ℝ S := complexHalfAnnulus_uniqueDiffOn (by norm_num) (by norm_num)
  have hu : ContDiffOn ℝ (k+1) physicalRadiusSquaredReciprocal S :=
    fun z hz => ((hlocal z hz).of_le (by simp)).contDiffWithinAt
  have hj (j : ℕ) (hj : j ≤ k+1) (z : ℂ) (hz : z ∈ S) :
      (1:ℝ)^j*‖iteratedFDerivWithin ℝ j physicalRadiusSquaredReciprocal S z‖ ≤ B := by
    rw [iteratedFDerivWithin_eq_iteratedFDeriv huniq ((hlocal z hz).of_le (by simp)) hz]
    simpa using hjets z hz j hj
  have hu1 := wide_halfAnnulus_scaled_holder_from_jets (u := physicalRadiusSquaredReciprocal)
    (k := k) (Λ := 2) (R := 1) (B := B) (by norm_num) hα hα1 (by norm_num) (by linarith) (by simpa [S] using hu) (by simpa [S] using hj)
  have huS : MemScaledHolder S k α 1 physicalRadiusSquaredReciprocal := by simpa [S] using hu1.1
  let C := ((k:ℝ)+1+(1+Real.pi)*(4:ℝ)^(1-α))*B+1
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C,hC,?_⟩
  intro r hr
  let T := complexHalfAnnulus r (2*r)
  have hT : UniqueDiffOn ℝ T := complexHalfAnnulus_uniqueDiffOn hr (by linarith)
  have hpre : (fun z : ℂ => r • z) ⁻¹' T = S := by
    ext z
    change (r ≤ ‖r • z‖ ∧ ‖r • z‖ ≤ 2*r) ∧ 0 ≤ (r • z).re ↔
      ((1 ≤ ‖z‖ ∧ ‖z‖ ≤ 2) ∧ 0 ≤ z.re)
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hr]
    simp only [Complex.real_smul,Complex.mul_re,
      Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    constructor <;> intro h <;> constructor
    · constructor <;> nlinarith [h.1.1,h.1.2]
    · nlinarith [h.2]
    · constructor <;> nlinarith [h.1.1,h.1.2]
    · exact mul_nonneg hr.le h.2
  have hscale : (fun z : ℂ => physicalRadiusSquaredReciprocal (r • z)) =
      (r⁻¹^2) • physicalRadiusSquaredReciprocal := by
    funext z
    simp [physicalRadiusSquaredReciprocal,Real.norm_eq_abs,abs_of_pos hr,
      mul_pow,mul_inv_rev,inv_pow,smul_eq_mul,mul_comm]
  have hm0 : MemScaledHolder ((fun z : ℂ => r • z) ⁻¹' T) k α 1
      (fun z => physicalRadiusSquaredReciprocal (r • z)) := by
    rw [hpre,hscale]
    exact huS.const_smul huniq _
  have hm := (memScaledHolder_dilation_iff T hT physicalRadiusSquaredReciprocal hr k α).1 hm0
  have hn := scaledHolderNorm_dilation T hT physicalRadiusSquaredReciprocal hr k α hm
  rw [hpre,hscale,scaledHolderNorm_smul S huniq huS] at hn
  simp only [Real.norm_eq_abs,abs_pow,abs_inv,abs_of_pos hr] at hn
  refine ⟨hm,?_⟩
  rw [← hn]
  have hU : scaledHolderNorm S k α 1 physicalRadiusSquaredReciprocal ≤ C := by
    dsimp [C]
    have hh : scaledHolderNorm S k α 1 physicalRadiusSquaredReciprocal ≤
        ((k:ℝ)+1+(1+Real.pi)*(4:ℝ)^(1-α))*B := by
      simpa [S, show (2:ℝ)*2 = 4 by norm_num] using hu1.2
    linarith
  calc
    _ ≤ (r⁻¹)^2*C := mul_le_mul_of_nonneg_left hU (sq_nonneg _)
    _ = C/r^2 := by rw [div_eq_mul_inv,inv_pow]; ring

/-- The square of any actual smooth quadratic-zero height divided by the
squared physical radius has a sharp quadratic scaled Hölder norm, including
both edge rays and all finite derivative orders. -/
theorem smoothQuadraticHeight_squared_over_radius_closed_holder
    (H : ℂ → ℝ) (hH : ContDiffAt ℝ ∞ H 0) (hH0 : H 0 = 0)
    (hHd : fderiv ℝ H 0 = 0) (k : ℕ) {α : ℝ} (hα : 0 < α) (hα1 : α < 1) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∀ r : ℝ, 0 < r → r < ε →
      let U : ℂ → ℝ := fun z => H z^2 * physicalRadiusSquaredReciprocal z
      MemScaledHolder (complexHalfAnnulus r (2*r)) k α r U ∧
      scaledHolderNorm (complexHalfAnnulus r (2*r)) k α r U ≤ C*r^2 := by
  obtain ⟨ε,A,hε,hA,hheight⟩ := smoothGerm_centered_closed_halfAnnulus_holder H hH k hα hα1
  have he : centeredAffineRemainder H = H := by
    funext z
    simp [centeredAffineRemainder,hH0,hHd]
  rw [he] at hheight
  obtain ⟨B,hB,hrad⟩ := physicalRadiusSquaredReciprocal_closed_holder k hα hα1
  let K := (2:ℝ)^(2*(k+1))*(chartProductConstant k : ℝ)
  have hK : 0 < K := by
    dsimp [K]
    have hh : 0 < (chartProductConstant k : ℝ) := by exact_mod_cast chartProductConstant_pos k
    positivity
  let C := K^2*A^2*B
  refine ⟨ε,C,hε,by dsimp [C]; positivity,?_⟩
  intro r hr hre U
  have h1 := hheight r hr hre
  have h2 := hrad r hr
  obtain ⟨hs,hsp⟩ := complexHalfAnnulus_scaled_mul hr k h1.1 h1.1
  obtain ⟨hm,hmp⟩ := complexHalfAnnulus_scaled_mul hr k hs h2.1
  have heU : U = (fun z => (H z*H z)*physicalRadiusSquaredReciprocal z) := by
    funext z
    dsimp [U]
    ring
  rw [heU]
  refine ⟨hm,hmp.trans ?_⟩
  have hnormH : 0 ≤ scaledHolderNorm (complexHalfAnnulus r (2*r)) k α r H := ENNReal.toReal_nonneg
  have hnormR : 0 ≤ scaledHolderNorm (complexHalfAnnulus r (2*r)) k α r physicalRadiusSquaredReciprocal := ENNReal.toReal_nonneg
  have hsBound : scaledHolderNorm (complexHalfAnnulus r (2*r)) k α r (fun z => H z*H z) ≤
      K*(A*r^2)*(A*r^2) := by
    apply hsp.trans
    dsimp [K]
    gcongr <;> exact h1.2
  have hb := mul_le_mul hsBound h2.2 hnormR (by positivity : 0 ≤ K*(A*r^2)*(A*r^2))
  have hb' := mul_le_mul_of_nonneg_left hb hK.le
  have hid : K*(K*(A*r^2)*(A*r^2))*(B/r^2) = C*r^2 := by
    dsimp [C]
    field_simp
  rw [← hid]
  simpa [K,mul_assoc] using hb'

/-- The literal spherical-chart graph height in a chosen physical inverse
has the required smooth vanishing first jet. -/
theorem nativeBoundary_physicalHeight_zero_first_jet {c : ℝ}
    (hc : 0 < c) (hc1 : c < 1) (θ : ℝ)
    (g : (ℝ × ℝ) × (ℝ × ℝ) → ℝ × ℝ)
    (hg : ContDiffAt ℝ ∞ (nativeBoundaryPhysicalInverse c θ g) 0)
    (hg0 : nativeBoundaryPhysicalInverse c θ g 0 = 0) :
    let H : ℂ → ℝ := fun z => nativeBoundaryChartHeight c θ
      (nativeBoundaryPhysicalInverse c θ g (z.re,z.im))
    ContDiffAt ℝ ∞ H 0 ∧ H 0 = 0 ∧ fderiv ℝ H 0 = 0 := by
  dsimp only
  let V := nativeBoundaryChartHeight c θ
  let W : ℂ → ℝ × ℝ := fun z => nativeBoundaryPhysicalInverse c θ g (z.re,z.im)
  let H : ℂ → ℝ := fun z => V (W z)
  have hV : ContDiffAt ℝ ∞ V 0 := by
    have ht : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => (Real.artanh c+q.1,θ+q.2)) 0 := by fun_prop
    have hf := (articleAnnulusVerticalParam_contDiffAt hc hc1 θ).snd
    have hf' : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => (articleAnnulusVerticalParam c θ q).2)
        ((fun q : ℝ × ℝ => (Real.artanh c+q.1,θ+q.2)) 0) := by simpa using hf
    change ContDiffAt ℝ ∞ (fun q : ℝ × ℝ =>
      (articleAnnulusVerticalParam c θ (Real.artanh c+q.1,θ+q.2)).2) 0
    simpa [Function.comp_def] using hf'.comp 0 ht
  have hW : ContDiffAt ℝ ∞ W 0 := by
    simpa [W,Function.comp_def] using hg.comp (0:ℂ) Complex.equivRealProdCLM.contDiff.contDiffAt
  have hW0 : W 0 = 0 := by simpa [W,show ((0,0):ℝ × ℝ) = 0 from rfl] using hg0
  obtain ⟨_,hV0,hVd⟩ := nativeBoundaryChartHeight_zero_first_jet hc hc1 θ
  have hH : ContDiffAt ℝ ∞ H 0 := (hW0 ▸ hV).comp 0 hW
  have hH0 : H 0 = 0 := by simp [H,V,hW0,hV0]
  have hHd : fderiv ℝ H 0 = 0 := by
    have hh := fderiv_comp (0:ℂ) ((hW0 ▸ hV).differentiableAt (by simp))
      (hW.differentiableAt (by simp))
    change fderiv ℝ H 0 = _ at hh
    rw [hh,hW0,hVd]
    simp
  exact ⟨hH,hH0,hHd⟩

/-- The exact spherical graph's height-square/radius-square factor is
quadratically controlled on the actual closed physical half-annulus. -/
theorem nativeBoundary_physicalHeight_ratio_closed_holder {c : ℝ}
    (hc : 0 < c) (hc1 : c < 1) (θ : ℝ)
    (g : (ℝ × ℝ) × (ℝ × ℝ) → ℝ × ℝ)
    (hg : ContDiffAt ℝ ∞ (nativeBoundaryPhysicalInverse c θ g) 0)
    (hg0 : nativeBoundaryPhysicalInverse c θ g 0 = 0)
    (k : ℕ) {α : ℝ} (hα : 0 < α) (hα1 : α < 1) :
    let H : ℂ → ℝ := fun z => nativeBoundaryChartHeight c θ
      (nativeBoundaryPhysicalInverse c θ g (z.re,z.im))
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∀ r : ℝ, 0 < r → r < ε →
      let U : ℂ → ℝ := fun z => (H z)^2 / ‖z‖^2
      MemScaledHolder (complexHalfAnnulus r (2*r)) k α r U ∧
      scaledHolderNorm (complexHalfAnnulus r (2*r)) k α r U ≤ C*r^2 := by
  dsimp only
  let H : ℂ → ℝ := fun z => nativeBoundaryChartHeight c θ
      (nativeBoundaryPhysicalInverse c θ g (z.re,z.im))
  obtain ⟨hH,hH0,hHd⟩ := nativeBoundary_physicalHeight_zero_first_jet hc hc1 θ g hg hg0
  obtain ⟨ε,C,hε,hC,h⟩ := smoothQuadraticHeight_squared_over_radius_closed_holder H hH hH0 hHd k hα hα1
  refine ⟨ε,C,hε,hC,?_⟩
  intro r hr hre
  have hh := h r hr hre
  simpa [H,physicalRadiusSquaredReciprocal,div_eq_mul_inv] using hh


end SteklovLean.Realization.Finite
