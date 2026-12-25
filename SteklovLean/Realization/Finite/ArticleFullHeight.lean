module

public import SteklovLean.Realization.Finite.ArticleFullGapLower
public import SteklovLean.Realization.Finite.ArticleFullPlacement

@[expose] public section

/-! Localisation of full bridges including both forced harmonics and both collars. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SteklovLean.Realization.Finite.BridgeScale
open ScaledHolder

variable {χ : ℝ → ℝ} (hc : ContDiff ℝ ∞ χ) (he : ∀ x, χ (-x) = χ x)
    (hs : tsupport χ ⊆ Ioo (-1) 1) (hn : ∀ x, 0 ≤ χ x) (hm : 0 < forceMass χ)
    {a k b c ρ R α : ℝ} (ha : 0 < a) (hk : a*(14+3*|k|/4) ≤ 1/4)
    (hb : |b|+|c| ≤ 1/24) (hr : a*(Real.cosh 1 + 1) ≤ ρ)
    (B : ℝ → ℝ → ℝ)
    (hB : MemScaledHolder (Metric.ball (0 : ℝ × ℝ) R) 6 α R (Function.uncurry B))
    (hM : scaledHolderNorm (Metric.ball (0 : ℝ × ℝ) R) 6 α R (Function.uncurry B) ≤ R/64)
    (hmatch : R = 5/2 * ρ)

include hc he hs hn hm ha hk hb hr hB hM hmatch in
theorem fullInner_height (s : ℝ) (φ : Real.Angle)
    (hu : fullRadius χ a k b c (s,φ) ≤ 2*ρ) :
    |fullPoint χ a k b c B (s,φ) 2| ≤ 4*ρ := by
  induction φ using Real.Angle.induction_on with
  | h φ =>
  rw [fullRadius_coe] at hu
  change |fullLift χ a k b c B (s,φ) 2| ≤ _
  rw [full_vertical]
  have hwaist : 2*a ≤ ρ := by nlinarith [Real.one_le_cosh 1]
  have hd := full_deviation hc he hs hn hm ha hk hb s φ
  have hw : a*Real.cosh s < R := by linarith [(abs_le.mp hd).1]
  have hmem : ray φ (a*Real.cosh s) ∈ Metric.ball (0 : ℝ × ℝ) R := by
    rw [Metric.mem_ball,dist_zero_right]
    refine lt_of_le_of_lt ((norm_prod_le_iff).mpr ?_) hw
    simp only [ray,Real.norm_eq_abs,abs_mul,abs_of_pos ha,abs_of_pos (Real.cosh_pos s)]
    exact ⟨mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _),
      mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)⟩
  have hf := (fullGraph_point_bound hB hmem).trans hM
  have hab : |s| ≤ Real.cosh s := by
    simpa using (Real.self_le_sinh_iff.mpr (abs_nonneg s)).trans (Real.sinh_lt_cosh |s|).le
  have hsh : |Real.sinh s| ≤ Real.cosh s := by
    rw [abs_le]
    constructor
    · linarith [Real.sinh_lt_cosh (-s),Real.sinh_neg s,Real.cosh_neg s]
    · exact (Real.sinh_lt_cosh s).le
  refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  rw [abs_mul,abs_of_pos ha,abs_mul,abs_sub_comm]
  linarith [mul_le_mul_of_nonneg_left hab ha.le,
    mul_le_mul hd hsh (abs_nonneg _) (by positivity)]

include hc he hs hn hm ha hk hb hr hB hM hmatch in
theorem fullBlend_height (gap : ℝ × ℝ → ℝ) (outer : ℝ → ℝ × ℝ → ℝ)
    (d : ℝ) (hd : |d| = 1) (x : ℝ × ℝ) (hx : x ∈ fullAnnulus ρ)
    (hg : a ≤ gap x ∧ gap x ≤ 2*physicalRadiusFlatDisplacement x + a)
    (hmid : R ≤ physicalRadiusFlatDisplacement x → |Function.uncurry B x| ≤ ρ)
    (ho : (3*ρ)^2 ≤ articlePregluingRadiusSq x →
      |outer d x - articlePregluingPlateauGraph d (Function.uncurry B) gap x| ≤ ρ) :
    |fullInterpolant χ a k b c ρ B gap outer d x| ≤ 11*ρ := by
  have hp : 0 < ρ := lt_of_lt_of_le (by positivity) hr
  have hplate : |articlePregluingPlateauGraph d (Function.uncurry B) gap x| ≤ 10*ρ := by
    have hmx : |Function.uncurry B x| ≤ ρ := by
      rcases lt_or_ge (physicalRadiusFlatDisplacement x) R with h|h
      · have hx' : x ∈ Metric.ball (0 : ℝ × ℝ) R := by
          rw [Metric.mem_ball,dist_zero_right]
          exact (physicalRadiusFlatDisplacement_norm_bounds x).1.trans_lt h
        exact ((fullGraph_point_bound hB hx').trans hM).trans (by linarith)
      · exact hmid h
    have hx' : physicalRadiusFlatDisplacement x ≤ 4*ρ := Real.sqrt_le_iff.mpr ⟨by positivity,hx.2⟩
    unfold articlePregluingPlateauGraph
    apply (abs_add_le _ _).trans
    rw [abs_mul,hd,one_mul,abs_of_pos (ha.trans_le hg.1)]
    nlinarith [Real.one_le_cosh 1,hg.2]
  have hout : |articlePregluingOuterInterpolation ρ
      (articlePregluingPlateauGraph d (Function.uncurry B) gap) (outer d) x| ≤ 11*ρ := by
    rcases le_total (articlePregluingRadiusSq x) ((3*ρ)^2) with h|h
    · rw [articlePregluingOuterInterpolation_eq_plateau hp _ _ _ h]
      exact hplate.trans (by linarith)
    · apply articlePregluingGraphBlend_abs_le_of_abs_le _ _ _ _ (hplate.trans (by linarith))
      rw [abs_le] at hplate ⊢
      constructor <;> linarith [abs_le.mp (ho h)]
  unfold fullInterpolant
  rcases le_total (articlePregluingRadiusSq x) ((2*ρ)^2) with h|h
  · apply articlePregluingGraphBlend_abs_le_of_abs_le _ _ _ _ _ hout
    have hu : ρ ≤ Real.sqrt (articlePregluingRadiusSq x) :=
      (Real.le_sqrt hp.le ((sq_nonneg _).trans hx.1)).mpr hx.1
    have ht := (fullCut_spec hc he hs hn hm ha hk hb (hr.trans hu) hd (fullAngle x)).2.1
    exact (fullInner_height hc he hs hn hm ha hk hb hr B hB hM hmatch _ _
      (ht.trans_le (Real.sqrt_le_iff.mpr ⟨by positivity,h⟩))).trans (by linarith)
  · rw [articlePregluingThreeStageInterpolation_eq_outer hp _ _ _ _ h]
    exact hout

open FraserSargentProperEmbedding (HalfCylinder)

theorem fullPlace_norm_sq {u : ℝ} (hu : 0 < u) (hu1 : u < 1)
    (p : HalfCylinder (Real.artanh u)) (X : ExteriorAmbient) :
    ‖X‖^2 = fullHorizontalRadius p (fullPlace hu hu1 p X)^2 + X.ofLp 2 ^ 2 := by
  rw [fullPlace_radius_sq,← real_inner_self_eq_norm_sq]
  simp only [EuclideanSpace.inner_eq_star_dotProduct,dotProduct,Fin.sum_univ_three,star_trivial,sq]


end SteklovLean.Realization.Finite.BridgeScale
