module

public import SteklovLean.Realization.Finite.AnnulusPhysicalGraph
public import SteklovLean.Realization.Finite.DoublingInputChart

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology BigOperators ContDiff NNReal
namespace SteklovLean.Realization.Finite
set_option backward.isDefEq.respectTransparency false

/-- The actual annulus lies outside the unit sphere from its physical
boundary onward. The boundary value is exactly one, and the genuine
meridional radius is strictly increasing after that boundary. -/
theorem annulusPosition_norm_ge_one_of_boundary
    {c t θ : ℝ} (hc : 0 < c) (hc1 : c < 1)
    (ht : Real.artanh c ≤ t) :
    1 ≤ ‖annulusPosition c t θ‖ := by
  have hboundary : ‖annulusPosition c (Real.artanh c) θ‖ = 1 := by
    have hs := annulus_boundary_norm_sq hc hc1 θ
    rw [norm_eq_sqrt_real_inner, hs]
    norm_num
  by_cases heq : t = Real.artanh c
  · simpa [heq] using le_of_eq hboundary.symm
  · have hlt : Real.artanh c < t := lt_of_le_of_ne ht (Ne.symm heq)
    have hmono := annulusPosition_norm_strictMonoOn c hc hc1 θ
      (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) hlt
    exact (le_of_lt (by simpa only [hboundary] using hmono))

/-- The explicit annular scale bound from item (3) of the source's
`lem:uniformgeometry`, on the actual end window `t₀ ≤ t ≤ T+2` with
`T=t₀+10 log(1/d)`. The constant is independent of `d`; the geometric
patch and Green estimates in the rest of that lemma are separate claims. -/
theorem finiteDoublingAnnulus_scale_bound_of_end_window
    {d δ t : ℝ} (hd : 0 < d) (hdSmall : d < 1/2)
    (_hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (ht₀ : Real.artanh (Real.sqrt ((1-d)/2)) ≤ t)
    (htEnd : t ≤ Real.artanh (Real.sqrt ((1-d)/2)) +
      10 * Real.log (d⁻¹) + 2) :
    Real.sqrt ((1-d)/2) ≤ annulusRadius (Real.sqrt ((1-d)/2)) t ∧
      annulusRadius (Real.sqrt ((1-d)/2)) t ≤
        Real.exp (Real.artanh (Real.sqrt (1/2)) + 2) * (d⁻¹)^10 ∧
      Real.exp (δ*t) ≤ Real.exp (Real.artanh (Real.sqrt (1/2)) + 2) * (d⁻¹)^10 := by
  let c : ℝ := Real.sqrt ((1-d)/2)
  let c₀ : ℝ := Real.sqrt (1/2)
  have hdhalf : (1-d)/2 > 0 := by linarith
  have hcpos : 0 < c := by
    dsimp [c]
    exact Real.sqrt_pos.2 hdhalf
  have hcSq : c^2 = (1-d)/2 := by
    dsimp [c]
    rw [Real.sq_sqrt]
    linarith
  have hcmaxSq : c₀^2 = (1/2 : ℝ) := by
    dsimp [c₀]
    rw [Real.sq_sqrt]
    norm_num
  have hcmaxPos : 0 < c₀ := by
    dsimp [c₀]
    exact Real.sqrt_pos.2 (by norm_num)
  have hcmaxLt : c₀ < 1 := by
    nlinarith [hcmaxSq, hcmaxPos]
  have hcLt : c < 1 := by
    have hsq : c^2 < 1 := by rw [hcSq]; linarith
    nlinarith [hcpos]
  have hcLeMax : c ≤ c₀ := by
    change Real.sqrt ((1-d)/2) ≤ Real.sqrt (1/2)
    apply Real.sqrt_le_sqrt
    linarith
  have ht₀c : Real.artanh c ≤ t := by simpa only [c] using ht₀
  have htEndc : t ≤ Real.artanh c + 10 * Real.log (d⁻¹) + 2 := by
    simpa only [c] using htEnd
  have hArtanhNonneg : 0 ≤ Real.artanh c := by
    have hh := Real.artanh_le_artanh (x := 0) (y := c) (by norm_num) hcLt hcpos.le
    simpa using hh
  have hArtanhLe : Real.artanh c ≤ Real.artanh c₀ :=
    Real.artanh_le_artanh (by linarith [hcpos]) hcmaxLt hcLeMax
  have htNonneg : 0 ≤ t := hArtanhNonneg.trans ht₀c
  have hboundary : annulusRadius c (Real.artanh c) = c :=
    annulusRadius_boundary hcpos hcLt
  have hcoshLower : Real.cosh (Real.artanh c) ≤ Real.cosh t := by
    apply Real.cosh_le_cosh.mpr
    simpa [abs_of_nonneg hArtanhNonneg, abs_of_nonneg htNonneg] using ht₀c
  have hneckNonneg : 0 ≤ neckScale c := by
    dsimp [neckScale]
    positivity
  have hRadiusLower : c ≤ annulusRadius c t := by
    calc
      c = annulusRadius c (Real.artanh c) := hboundary.symm
      _ = neckScale c * Real.cosh (Real.artanh c) := by rw [annulusRadius]
      _ ≤ neckScale c * Real.cosh t :=
        mul_le_mul_of_nonneg_left hcoshLower hneckNonneg
      _ = annulusRadius c t := by rw [annulusRadius]
  have hcoshExp : Real.cosh t ≤ Real.exp t := by
    rw [Real.cosh_eq]
    have hneg : Real.exp (-t) ≤ Real.exp t := Real.exp_le_exp.mpr (by linarith)
    nlinarith
  have hrootNonneg : 0 ≤ Real.sqrt (1-c^2) := Real.sqrt_nonneg _
  have hrootSq : (Real.sqrt (1-c^2))^2 = 1-c^2 :=
    Real.sq_sqrt (by nlinarith [hcSq, hdSmall])
  have hrootLe : Real.sqrt (1-c^2) ≤ 1 := by
    nlinarith [hrootSq]
  have hneckLe : neckScale c ≤ 1 := by
    dsimp [neckScale]
    calc
      c * Real.sqrt (1-c^2) ≤ 1 * Real.sqrt (1-c^2) :=
        mul_le_mul_of_nonneg_right hcLt.le hrootNonneg
      _ ≤ 1 * 1 := mul_le_mul_of_nonneg_left hrootLe (by norm_num)
      _ = 1 := one_mul _
  have hexp10 : Real.exp (10 * Real.log (d⁻¹)) = (d⁻¹)^10 := by
    calc
      Real.exp (10 * Real.log (d⁻¹)) = (Real.exp (Real.log (d⁻¹)))^10 := by
        simpa using (Real.exp_nat_mul (Real.log (d⁻¹)) 10)
      _ = (d⁻¹)^10 := by rw [Real.exp_log (inv_pos.mpr hd)]
  have hExpWindow : Real.exp t ≤
      Real.exp (Real.artanh c₀ + 2) * (d⁻¹)^10 := by
    have hbound : Real.exp t ≤
        Real.exp (Real.artanh c + 10*Real.log (d⁻¹) + 2) :=
      Real.exp_le_exp.mpr (by linarith [htEndc, hArtanhLe])
    have hexpSplit : Real.exp (Real.artanh c + 10*Real.log (d⁻¹) + 2) =
        Real.exp (Real.artanh c) * (d⁻¹)^10 * Real.exp 2 := by
      simp only [Real.exp_add, hexp10]
    calc
      Real.exp t ≤ Real.exp (Real.artanh c + 10*Real.log (d⁻¹) + 2) := hbound
      _ = Real.exp (Real.artanh c) * (d⁻¹)^10 * Real.exp 2 := hexpSplit
      _ ≤ Real.exp (Real.artanh c₀) * (d⁻¹)^10 * Real.exp 2 := by
        apply mul_le_mul_of_nonneg_right
        · exact mul_le_mul_of_nonneg_right
            (Real.exp_le_exp.mpr hArtanhLe) (pow_nonneg (inv_nonneg.mpr hd.le) 10)
        · exact Real.exp_nonneg 2
      _ = Real.exp (Real.artanh c₀ + 2) * (d⁻¹)^10 := by
        rw [Real.exp_add]
        ring
  have hRadiusUpper : annulusRadius c t ≤
      Real.exp (Real.artanh c₀ + 2) * (d⁻¹)^10 := by
    rw [annulusRadius]
    calc
      neckScale c * Real.cosh t ≤ 1 * Real.exp t :=
        mul_le_mul hneckLe hcoshExp (Real.cosh_pos t).le (by norm_num)
      _ = Real.exp t := one_mul _
      _ ≤ Real.exp (Real.artanh c₀ + 2) * (d⁻¹)^10 := hExpWindow
  have hδt : δ*t ≤ t := by
    calc
      δ*t ≤ 1*t := mul_le_mul_of_nonneg_right hδ1 htNonneg
      _ = t := one_mul _
  have hExpδ : Real.exp (δ*t) ≤ Real.exp t := Real.exp_le_exp.mpr hδt
  refine ⟨?_, hRadiusUpper, hExpδ.trans hExpWindow⟩
  simpa only [c] using hRadiusLower


/-- Every ORIGINAL coordinate difference is controlled by the standard
seven-group ambient norm, retaining both source index families. -/
theorem doublingCoordinateDifference_abs_le {I J : Type*} [Fintype I] [Fintype J]
    (y z : FiniteDoublingCoordinates I J) :
    |doublingVarsigma y-doublingVarsigma z| ≤ ‖y-z‖ ∧
    |doublingBackground y-doublingBackground z| ≤ ‖y-z‖ ∧
    (∀ i, |doublingFullWeight y i-doublingFullWeight z i| ≤ ‖y-z‖) ∧
    (∀ j, |doublingBoundaryWeight y j-doublingBoundaryWeight z j| ≤ ‖y-z‖) ∧
    (∀ i, |doublingOffset y i-doublingOffset z i| ≤ ‖y-z‖) ∧
    (∀ i, |doublingAngle y i-doublingAngle z i| ≤ ‖y-z‖) ∧
    (∀ j, |doublingBoundaryAngle y j-doublingBoundaryAngle z j| ≤ ‖y-z‖) := by
  have h1 := norm_snd_le (y-z)
  have h2 := (norm_snd_le (y-z).2).trans h1
  have h3 := (norm_snd_le (y-z).2.2).trans h2
  have h4 := (norm_snd_le (y-z).2.2.2).trans h3
  have h5 := (norm_snd_le (y-z).2.2.2.2).trans h4
  refine ⟨norm_fst_le (y-z),(norm_fst_le (y-z).2).trans h1,?_,?_,?_,?_,?_⟩
  · intro i
    exact (norm_le_pi_norm (y-z).2.2.1 i).trans ((norm_fst_le (y-z).2.2).trans h2)
  · intro j
    exact (norm_le_pi_norm (y-z).2.2.2.1 j).trans ((norm_fst_le (y-z).2.2.2).trans h3)
  · intro i
    exact (norm_le_pi_norm (y-z).2.2.2.2.1 i).trans ((norm_fst_le (y-z).2.2.2.2).trans h4)
  · intro i
    exact (norm_le_pi_norm (y-z).2.2.2.2.2.1 i).trans ((norm_fst_le (y-z).2.2.2.2.2).trans h5)
  · intro j
    exact (norm_le_pi_norm (y-z).2.2.2.2.2.2 j).trans ((norm_snd_le (y-z).2.2.2.2.2).trans h5)

/-- The ORIGINAL constrained affine input chart has a fixed ambient norm
bound relative to the actual polygon datum, by its genuine linear embedding. -/
theorem polygonDoublingInputChart_ambient_deviation_bound (gamma b : ℕ) [NeZero gamma] [NeZero b] :
    ∃ A : ℝ, 0 < A ∧ ∀ v : DoublingInputVariations gamma b,
      ‖polygonDoublingInputChart gamma b v-regularPolygonDoublingCoordinates gamma b‖ ≤ A*‖v‖ := by
  let L : DoublingInputVariations gamma b →L[ℝ] FiniteDoublingCoordinates (ZMod gamma) (ZMod b) :=
    LinearMap.toContinuousLinearMap (doublingInputEmbedding gamma b)
  refine ⟨‖L‖+1,by positivity,?_⟩
  intro v
  have he : polygonDoublingInputChart gamma b v-regularPolygonDoublingCoordinates gamma b = L v := by
    rw [polygonDoublingInputChart_eq_add,add_sub_cancel_left]
    rfl
  rw [he]
  exact (L.le_opNorm v).trans (by nlinarith only [norm_nonneg v])


end SteklovLean.Realization.Finite


