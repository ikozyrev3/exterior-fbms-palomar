module

public import SteklovLean.Realization.Finite.InteriorHeightJointJets
public import SteklovLean.Realization.Finite.UniformGeometryInteriorPoleFirstJet

@[expose] public section

/-! All-order target estimates on active subsets of a fixed compact
four-coordinate box. The box may meet the pole diagonal; only active points
are required to satisfy the native cylinder gap. -/

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite

/-- Every positive-order jet of the original flat logarithmic target is
bounded on an active subset of a compact article-coordinate carrier. The
smooth logarithmic correction is controlled on the full compact carrier,
while only active points need the native physical pole gap. -/
theorem exists_interiorFlatLogTarget_joint_jet_native_gap_bound_on_subset
    (n : ℕ) (hn : 0 < n)
    {K : Set ArticlePoleCoordinates} (hK : IsCompact K)
    (hangle : ∀ q ∈ K, |q.2.1 - q.2.2| ≤ Real.pi)
    : ∃ C B : ℝ, 0 < C ∧ 0 < B ∧ ∀ {S : Set ArticlePoleCoordinates}
      (hSK : S ⊆ K) {T κ d : ℝ}
      (hRadial : ∀ q ∈ S, T ≤ q.1.1 ∧ T ≤ q.1.2)
      (hκ : 0 < κ) (hd : 0 < d) (N : ℕ)
      (hgap : ∀ (q : ArticlePoleCoordinates) (hq : q ∈ S),
      κ * d ^ N ≤ cylinderPoleChordSeparation
        (articlePoleSourcePoint q (hRadial q hq).2)
        (articlePoleTargetPoint q (hRadial q hq).1)), ∀ q ∈ S,
      ‖iteratedFDeriv ℝ n
        (fun y : ArticlePoleCoordinates =>
          interiorFlatLogTarget y.1.1 y.1.2 y.2.1 y.2.2) q‖ ≤
        (C / (κ * d ^ N / Real.sqrt 2) ^ n) *
            ‖articlePoleRelativePlaneCLM‖ ^ n + B := by
  obtain ⟨C, hC, hpole⟩ := exists_flatLogNormPole_jet_bound n hn
  let H : ArticlePoleCoordinates → ℝ := fun q =>
    (q.1.1 - q.1.2) / 2 +
      smoothLogarithmicPoleCorrection
        (q.1.1 - q.1.2, q.2.1 - q.2.2)
  have hlinear : ContDiff ℝ ∞
      (fun q : ArticlePoleCoordinates => (q.1.1 - q.1.2) / 2) := by fun_prop
  have hrelative : ContDiff ℝ ∞
      (fun q : ArticlePoleCoordinates =>
        (q.1.1 - q.1.2, q.2.1 - q.2.2)) := by fun_prop
  have hHpoint : ∀ q ∈ K, ContDiffAt ℝ ∞ H q := by
    intro q hq
    have hlog : ContDiffAt ℝ ∞ smoothLogarithmicPoleCorrection
        (q.1.1 - q.1.2, q.2.1 - q.2.2) :=
      (smoothLogarithmicPoleCorrection_contDiffAt_physical_strip
        (q.1.1 - q.1.2, q.2.1 - q.2.2) (hangle q hq)).of_le (by simp)
    have hlogComp : ContDiffAt ℝ ∞
        (fun y : ArticlePoleCoordinates =>
          smoothLogarithmicPoleCorrection (y.1.1 - y.1.2, y.2.1 - y.2.2)) q := by
      simpa only [Function.comp_def] using hlog.comp q hrelative.contDiffAt
    change ContDiffAt ℝ ∞
      ((fun y : ArticlePoleCoordinates => (y.1.1 - y.1.2) / 2) +
        fun y => smoothLogarithmicPoleCorrection
          (y.1.1 - y.1.2, y.2.1 - y.2.2)) q
    exact hlinear.contDiffAt.add hlogComp
  have hHcont : ContinuousOn
      (fun q : ArticlePoleCoordinates => ‖iteratedFDeriv ℝ n H q‖) K := by
    intro q hq
    exact ((hHpoint q hq).continuousAt_iteratedFDeriv (by simp)).norm.continuousWithinAt
  obtain ⟨B₀, hB₀⟩ := hK.bddAbove_image hHcont
  let B := max B₀ 0 + 1
  have hB : 0 < B := by dsimp [B]; positivity
  have hseparatorCont : Continuous
      (fun q : ArticlePoleCoordinates =>
        Complex.exp ((q.1.1 : ℂ) + (q.2.1 : ℂ) * Complex.I)) := by fun_prop
  have hsourceCont : Continuous
      (fun q : ArticlePoleCoordinates => Complex.exp
        ((q.1.2 : ℂ) + (q.2.2 : ℂ) * Complex.I)) := by fun_prop
  refine ⟨C, B, hC, hB, ?_⟩
  intro S hSK T κ d hRadial hκ hd N hgap q hq
  have hnative : κ * d ^ N ≤ articlePoleNativeChordSeparation q := by
    rw [articlePoleNativeChordSeparation_eq_cylinderPoleChordSeparation q
      (hRadial q hq).2 (hRadial q hq).1]
    exact hgap q hq
  have hnativePos : 0 < articlePoleNativeChordSeparation q :=
    (mul_pos hκ (pow_pos hd N)).trans_le hnative
  have hrelativeOffDiagonal : q.1.1 ≠ q.1.2 ∨
      ((q.2.1 - q.2.2 : ℝ) : Real.Angle) ≠ 0 := by
    by_contra h
    push Not at h
    have hzero : articlePoleNativeChordSeparation q = 0 := by
      simp [articlePoleNativeChordSeparation, h.1, h.2, angleChord_zero]
    linarith
  have hrelativeExp := (cylinderComplexPoint_ne_iff_native_separation
    q.1.1 q.1.2 (q.2.1 - q.2.2)).2 hrelativeOffDiagonal
  have hdiag : Complex.exp ((q.1.1 : ℂ) + (q.2.1 : ℂ) * Complex.I) ≠
      Complex.exp ((q.1.2 : ℂ) + (q.2.2 : ℂ) * Complex.I) :=
    (twoAngleComplexPoints_ne_iff_relative q.1.1 q.1.2 q.2.1 q.2.2).2 hrelativeExp
  have hdisp := articlePoleRelativeDisplacement_norm_ge_nativeChordSeparation_div_sqrt_two q
  have hden : κ * d ^ N / Real.sqrt 2 ≤
      ‖articlePoleRelativeDisplacement q‖ := by
    exact (div_le_div_of_nonneg_right hnative (by positivity)).trans hdisp
  have hdenPos : 0 < κ * d ^ N / Real.sqrt 2 := by positivity
  have hpow := pow_le_pow_left₀ (le_of_lt hdenPos) hden n
  have hplaneNe : articlePoleRelativePlane q ≠ 0 := by
    intro hz
    have hplaneNorm : ‖articlePoleRelativePlane q‖ =
        ‖articlePoleRelativeDisplacement q‖ := by
      change ‖Complex.orthonormalBasisOneI.repr
        (articlePoleRelativeDisplacement q)‖ = _
      rw [LinearIsometryEquiv.norm_map]
    have hnorm : ‖articlePoleRelativeDisplacement q‖ = 0 := by
      rw [← hplaneNorm, hz]
      simp
    have hdispZero : articlePoleRelativeDisplacement q = 0 := norm_eq_zero.mp hnorm
    have hwexp := relativeComplexPoints_displacement_exp_ne_one q.1.1 q.1.2
      (q.2.1 - q.2.2)
      ((twoAngleComplexPoints_ne_iff_relative _ _ _ _).mp hdiag)
    have hdispExp : Complex.exp (articlePoleRelativeDisplacement q) ≠ 1 := by
      simpa [articlePoleRelativeDisplacement] using hwexp
    exact hdispExp (by simp [hdispZero])
  have hflatAt : ContDiffAt ℝ n
      (fun y : ArticlePoleCoordinates => flatLogNormPole (articlePoleRelativePlane y)) q :=
    (flatLogNormPole_contDiffAt_of_ne_zero hplaneNe n).comp q
      articlePoleRelativePlaneCLM.contDiff.contDiffAt
  have hflatPull := linearPullback_iteratedFDeriv_norm_bound_at
    articlePoleRelativePlaneCLM n q
      (flatLogNormPole_contDiffAt_of_ne_zero hplaneNe ∞)
  have hplaneNorm : ‖articlePoleRelativePlane q‖ =
      ‖articlePoleRelativeDisplacement q‖ := by
    change ‖Complex.orthonormalBasisOneI.repr
      (articlePoleRelativeDisplacement q)‖ = _
    rw [LinearIsometryEquiv.norm_map]
  have hflatBound :
      ‖iteratedFDeriv ℝ n
        (fun y : ArticlePoleCoordinates => flatLogNormPole (articlePoleRelativePlane y)) q‖ ≤
        (C / ‖articlePoleRelativeDisplacement q‖ ^ n) *
          ‖articlePoleRelativePlaneCLM‖ ^ n := by
    calc
      _ ≤ ‖iteratedFDeriv ℝ n flatLogNormPole
          (articlePoleRelativePlane q)‖ * ‖articlePoleRelativePlaneCLM‖ ^ n := hflatPull
      _ ≤ (C / ‖articlePoleRelativePlane q‖ ^ n) *
          ‖articlePoleRelativePlaneCLM‖ ^ n :=
        mul_le_mul_of_nonneg_right (hpole _ hplaneNe)
          (pow_nonneg (norm_nonneg _) n)
      _ = _ := by rw [hplaneNorm]
  have hcoeff :
      (C / ‖articlePoleRelativeDisplacement q‖ ^ n) *
          ‖articlePoleRelativePlaneCLM‖ ^ n ≤
        (C / (κ * d ^ N / Real.sqrt 2) ^ n) *
          ‖articlePoleRelativePlaneCLM‖ ^ n := by
    apply mul_le_mul_of_nonneg_right _ (pow_nonneg (norm_nonneg _) n)
    exact div_le_div₀ hC.le le_rfl (pow_pos hdenPos n) hpow
  have htargetEq : (fun y : ArticlePoleCoordinates =>
      interiorFlatLogTarget y.1.1 y.1.2 y.2.1 y.2.2) =ᶠ[𝓝 q]
      (fun y => flatLogNormPole (articlePoleRelativePlane y) + H y) := by
    filter_upwards [(isOpen_ne_fun hseparatorCont hsourceCont).mem_nhds hdiag]
      with y hy
    have hbase := interiorFlatLogTarget_eq_flatLogNormPole_add_articlePoleSmoothLogPart y hy
    simpa [H, articlePoleSmoothLogPart] using hbase
  have hHAt : ContDiffAt ℝ n H q := (hHpoint q (hSK hq)).of_le (by simp)
  have hadd := iteratedFDeriv_add_apply (𝕜 := ℝ) (i := n) (x := q)
    (f := fun y : ArticlePoleCoordinates => flatLogNormPole (articlePoleRelativePlane y))
    (g := H) hflatAt hHAt
  have hHbound : ‖iteratedFDeriv ℝ n H q‖ ≤ B := by
    have hb := hB₀ (Set.mem_image_of_mem _ (hSK hq))
    dsimp [B]
    exact hb.trans (by linarith [le_max_left B₀ 0])
  have hjetEq := (htargetEq.iteratedFDeriv ℝ n).eq_of_nhds
  rw [hjetEq]
  change ‖iteratedFDeriv ℝ n
      ((fun y : ArticlePoleCoordinates => flatLogNormPole (articlePoleRelativePlane y)) + H) q‖ ≤ _
  rw [hadd]
  calc
    _ ≤ ‖iteratedFDeriv ℝ n
          (fun y : ArticlePoleCoordinates => flatLogNormPole (articlePoleRelativePlane y)) q‖ +
        ‖iteratedFDeriv ℝ n H q‖ := norm_add_le _ _
    _ ≤ (C / (κ * d ^ N / Real.sqrt 2) ^ n) *
          ‖articlePoleRelativePlaneCLM‖ ^ n + B := add_le_add
            (hflatBound.trans (by gcongr)) hHbound

/-- The zeroth flat-target jet is bounded on an active subset of a compact
article-coordinate carrier. The logarithmic smooth correction and the
relative displacement upper bound are controlled on the full carrier. -/
theorem exists_interiorFlatLogTarget_joint_value_native_gap_bound_on_subset
    {K : Set ArticlePoleCoordinates} (hK : IsCompact K)
    (hangle : ∀ q ∈ K, |q.2.1 - q.2.2| ≤ Real.pi)
    : ∃ C : ℝ, 0 < C ∧ ∀ {S : Set ArticlePoleCoordinates}
      (hSK : S ⊆ K) {T κ d : ℝ}
      (hRadial : ∀ q ∈ S, T ≤ q.1.1 ∧ T ≤ q.1.2)
      (hκ : 0 < κ) (hd : 0 < d) (N : ℕ)
      (hgap : ∀ (q : ArticlePoleCoordinates) (hq : q ∈ S),
      κ * d ^ N ≤ cylinderPoleChordSeparation
        (articlePoleSourcePoint q (hRadial q hq).2)
        (articlePoleTargetPoint q (hRadial q hq).1)), ∀ q ∈ S,
      ‖interiorFlatLogTarget q.1.1 q.1.2 q.2.1 q.2.2‖ ≤
        C * (1 + 1 / (κ * d ^ N / Real.sqrt 2)) := by
  have hHpoint : ∀ q ∈ K, ContDiffAt ℝ ∞ articlePoleSmoothLogPart q := by
    intro q hq
    have hlog := (smoothLogarithmicPoleCorrection_contDiffAt_physical_strip
      (q.1.1 - q.1.2, q.2.1 - q.2.2) (hangle q hq)).of_le
        (m := (∞ : ℕ∞ω)) (by simp)
    have hrelative : ContDiff ℝ ∞ (fun y : ArticlePoleCoordinates =>
        (y.1.1 - y.1.2, y.2.1 - y.2.2)) := by fun_prop
    have hlogComp : ContDiffAt ℝ ∞
        (fun y : ArticlePoleCoordinates => smoothLogarithmicPoleCorrection
          (y.1.1 - y.1.2, y.2.1 - y.2.2)) q := by
      simpa only [Function.comp_def] using hlog.comp q hrelative.contDiffAt
    change ContDiffAt ℝ ∞
      ((fun y : ArticlePoleCoordinates => (y.1.1 - y.1.2) / 2) +
        fun y => smoothLogarithmicPoleCorrection
          (y.1.1 - y.1.2, y.2.1 - y.2.2)) q
    have hlin : ContDiffAt ℝ ∞
        (fun y : ArticlePoleCoordinates => (y.1.1 - y.1.2) / 2) q := by fun_prop
    exact hlin.add hlogComp
  have hHcont : ContinuousOn (fun q : ArticlePoleCoordinates =>
      ‖articlePoleSmoothLogPart q‖) K := by
    intro q hq
    exact ((hHpoint q hq).continuousAt.continuousWithinAt).norm
  obtain ⟨B₀, hB₀⟩ := hK.bddAbove_image hHcont
  let B := max B₀ 0 + 1
  have hB : 0 < B := by dsimp [B]; positivity
  have hdispCont : Continuous (fun q : ArticlePoleCoordinates =>
      ‖articlePoleRelativeDisplacement q‖) := by
    change Continuous (fun q : ArticlePoleCoordinates =>
      ‖articlePoleRelativeDisplacementCLM q‖)
    exact articlePoleRelativeDisplacementCLM.continuous.norm
  obtain ⟨R₀, hR₀⟩ := hK.bddAbove_image hdispCont.continuousOn
  let R := max R₀ 0 + 1
  have hR : 0 < R := by dsimp [R]; positivity
  refine ⟨R + B + 1, by positivity, ?_⟩
  intro S hSK T κ d hRadial hκ hd N hgap q hq
  have hnative : κ * d ^ N ≤ articlePoleNativeChordSeparation q := by
    rw [articlePoleNativeChordSeparation_eq_cylinderPoleChordSeparation q
      (hRadial q hq).2 (hRadial q hq).1]
    exact hgap q hq
  have hnativePos : 0 < articlePoleNativeChordSeparation q :=
    (mul_pos hκ (pow_pos hd N)).trans_le hnative
  have hdisp := articlePoleRelativeDisplacement_norm_ge_nativeChordSeparation_div_sqrt_two q
  have hdelta : κ * d ^ N / Real.sqrt 2 ≤
      ‖articlePoleRelativeDisplacement q‖ :=
    (div_le_div_of_nonneg_right hnative (by positivity)).trans hdisp
  have hdeltaPos : 0 < κ * d ^ N / Real.sqrt 2 := by positivity
  have hdispPos : 0 < ‖articlePoleRelativeDisplacement q‖ := hdeltaPos.trans_le hdelta
  have hinv' : 1 / ‖articlePoleRelativeDisplacement q‖ ≤
      1 / (κ * d ^ N / Real.sqrt 2) :=
    one_div_le_one_div_of_le hdeltaPos hdelta
  have hinv : (‖articlePoleRelativeDisplacement q‖)⁻¹ ≤
      (κ * d ^ N / Real.sqrt 2)⁻¹ := by simpa only [one_div] using hinv'
  have hrUpper : ‖articlePoleRelativeDisplacement q‖ ≤ R := by
    have hh := hR₀ (Set.mem_image_of_mem _ (hSK hq))
    exact hh.trans (by linarith [le_max_left R₀ 0])
  have hrelativeOffDiagonal : q.1.1 ≠ q.1.2 ∨
      ((q.2.1 - q.2.2 : ℝ) : Real.Angle) ≠ 0 := by
    by_contra h
    push Not at h
    have hz : articlePoleNativeChordSeparation q = 0 := by
      simp [articlePoleNativeChordSeparation, h.1, h.2, angleChord_zero]
    linarith
  have hrelativeExp := (cylinderComplexPoint_ne_iff_native_separation
    q.1.1 q.1.2 (q.2.1 - q.2.2)).2 hrelativeOffDiagonal
  have hdiag : Complex.exp ((q.1.1 : ℂ) + (q.2.1 : ℂ) * Complex.I) ≠
      Complex.exp ((q.1.2 : ℂ) + (q.2.2 : ℂ) * Complex.I) :=
    (twoAngleComplexPoints_ne_iff_relative q.1.1 q.1.2 q.2.1 q.2.2).2 hrelativeExp
  have hbase := interiorFlatLogTarget_eq_flatLogNormPole_add_articlePoleSmoothLogPart q hdiag
  have hplaneNorm : ‖articlePoleRelativePlane q‖ =
      ‖articlePoleRelativeDisplacement q‖ := by
    change ‖Complex.orthonormalBasisOneI.repr
      (articlePoleRelativeDisplacement q)‖ = _
    rw [LinearIsometryEquiv.norm_map]
  have hflat : flatLogNormPole (articlePoleRelativePlane q) =
      Real.log ‖articlePoleRelativeDisplacement q‖ := by
    change Real.log ‖Complex.orthonormalBasisOneI.repr
      (articlePoleRelativeDisplacement q)‖ = _
    rw [LinearIsometryEquiv.norm_map]
  have htarget : interiorFlatLogTarget q.1.1 q.1.2 q.2.1 q.2.2 =
      Real.log ‖articlePoleRelativeDisplacement q‖ + articlePoleSmoothLogPart q := by
    rw [hflat] at hbase
    exact hbase
  have hlog : |Real.log ‖articlePoleRelativeDisplacement q‖| ≤
      ‖articlePoleRelativeDisplacement q‖ +
        (‖articlePoleRelativeDisplacement q‖)⁻¹ := by
    have hlogpos := Real.log_le_self (le_of_lt hdispPos)
    have hloginv : -Real.log ‖articlePoleRelativeDisplacement q‖ ≤
        (‖articlePoleRelativeDisplacement q‖)⁻¹ := by
      calc
        -Real.log ‖articlePoleRelativeDisplacement q‖ =
            Real.log (‖articlePoleRelativeDisplacement q‖)⁻¹ := by rw [Real.log_inv]
        _ ≤ (‖articlePoleRelativeDisplacement q‖)⁻¹ :=
          Real.log_le_self (inv_nonneg.mpr hdispPos.le)
    rw [abs_le]
    constructor <;> nlinarith [hlogpos, hloginv,
      inv_nonneg.mpr hdispPos.le]
  have hHbound : ‖articlePoleSmoothLogPart q‖ ≤ B := by
    have hh := hB₀ (Set.mem_image_of_mem _ (hSK hq))
    dsimp [B]
    exact hh.trans (by linarith [le_max_left B₀ 0])
  have hnormTarget : ‖Real.log ‖articlePoleRelativeDisplacement q‖ +
      articlePoleSmoothLogPart q‖ ≤ R + (κ * d ^ N / Real.sqrt 2)⁻¹ + B := by
    calc
      _ ≤ ‖Real.log ‖articlePoleRelativeDisplacement q‖‖ +
          ‖articlePoleSmoothLogPart q‖ := norm_add_le _ _
      _ ≤ R + (κ * d ^ N / Real.sqrt 2)⁻¹ + B := by
        rw [Real.norm_eq_abs]
        linarith [hlog, hrUpper, hinv]
  rw [htarget]
  calc
    _ ≤ R + (κ * d ^ N / Real.sqrt 2)⁻¹ + B := hnormTarget
    _ ≤ (R + B + 1) * (1 + 1 / (κ * d ^ N / Real.sqrt 2)) := by
      rw [one_div]
      nlinarith [mul_nonneg (add_nonneg hR.le hB.le)
        (inv_nonneg.mpr hdeltaPos.le)]

/-- Transfer the active-subset all-order target estimate to the rotationally
normalized relative-angle chart. The compact carrier may meet the pole
diagonal; the native cylinder gap is required only on the active subset. -/
theorem exists_articleRelativeFlatLogTarget_joint_jet_native_gap_bound_on_subset
    (n : ℕ) (hn : 0 < n)
    {K : Set ArticleRelativePoleCoordinates} (hK : IsCompact K)
    (hangle : ∀ z ∈ K, |z.2| ≤ Real.pi)
    : ∃ C B : ℝ, 0 < C ∧ 0 < B ∧ ∀ {S : Set ArticleRelativePoleCoordinates}
      (hSK : S ⊆ K) {T κ d : ℝ}
      (hRadial : ∀ z ∈ K, T ≤ z.1.1 ∧ T ≤ z.1.2)
      (hκ : 0 < κ) (hd : 0 < d) (N : ℕ)
      (hgap : ∀ z ∈ S,
        κ * d ^ N ≤ articlePoleNativeChordSeparation
          (articleRelativePoleCoordinateMap z)), ∀ z ∈ S,
      ‖iteratedFDeriv ℝ n
        (fun y : ArticleRelativePoleCoordinates =>
          interiorFlatLogTarget y.1.1 y.1.2 y.2 0) z‖ ≤
        (C / (κ * d ^ N / Real.sqrt 2) ^ n) *
          ‖articlePoleRelativePlaneCLM‖ ^ n *
          ‖articleRelativePoleCoordinateMap‖ ^ n + B := by
  let K4 : Set ArticlePoleCoordinates := articleRelativePoleCoordinateMap '' K
  have hK4 : IsCompact K4 := hK.image articleRelativePoleCoordinateMap.continuous
  have hangle4 : ∀ q ∈ K4, |q.2.1 - q.2.2| ≤ Real.pi := by
    rintro q ⟨z, hz, rfl⟩
    simpa [articleRelativePoleCoordinateMap] using hangle z hz
  obtain ⟨C, B, hC, hB, hjet⟩ :=
    exists_interiorFlatLogTarget_joint_jet_native_gap_bound_on_subset
      n hn hK4 hangle4
  let B' := B * ‖articleRelativePoleCoordinateMap‖ ^ n + 1
  have hB' : 0 < B' := by dsimp [B']; positivity
  refine ⟨C, B', hC, hB', ?_⟩
  intro S hSK T κ d hRadial hκ hd N hgap z hz
  let S4 : Set ArticlePoleCoordinates := articleRelativePoleCoordinateMap '' S
  have hS4K4 : S4 ⊆ K4 := by
    rintro q ⟨y, hy, rfl⟩
    exact Set.mem_image_of_mem _ (hSK hy)
  have hRadial4 : ∀ q ∈ K4, T ≤ q.1.1 ∧ T ≤ q.1.2 := by
    rintro q ⟨y, hy, rfl⟩
    exact hRadial y hy
  have hRadial4S : ∀ q ∈ S4, T ≤ q.1.1 ∧ T ≤ q.1.2 := by
    intro q hq
    exact hRadial4 q (hS4K4 hq)
  have hgap4 : ∀ (q : ArticlePoleCoordinates) (hq : q ∈ S4), κ * d ^ N ≤
      cylinderPoleChordSeparation
        (articlePoleSourcePoint q (hRadial4S q hq).2)
        (articlePoleTargetPoint q (hRadial4S q hq).1) := by
    intro q hq
    rcases hq with ⟨y, hy, rfl⟩
    have hR := hRadial y (hSK hy)
    rw [← articlePoleNativeChordSeparation_eq_cylinderPoleChordSeparation
      (articleRelativePoleCoordinateMap y) hR.2 hR.1]
    exact hgap y hy
  let q := articleRelativePoleCoordinateMap z
  have hnativePos : 0 < articlePoleNativeChordSeparation q :=
    (mul_pos hκ (pow_pos hd N)).trans_le (by simpa [q] using hgap z hz)
  have hrelativeOffDiagonal : q.1.1 ≠ q.1.2 ∨
      ((q.2.1 - q.2.2 : ℝ) : Real.Angle) ≠ 0 := by
    by_contra h
    push Not at h
    have hzero : articlePoleNativeChordSeparation q = 0 := by
      simp [articlePoleNativeChordSeparation, h.1, h.2, angleChord_zero]
    linarith
  have hrelativeExp := (cylinderComplexPoint_ne_iff_native_separation
    q.1.1 q.1.2 (q.2.1 - q.2.2)).2 hrelativeOffDiagonal
  have hdiag : Complex.exp ((q.1.1 : ℂ) + (q.2.1 : ℂ) * Complex.I) ≠
      Complex.exp ((q.1.2 : ℂ) + (q.2.2 : ℂ) * Complex.I) :=
    (twoAngleComplexPoints_ne_iff_relative q.1.1 q.1.2 q.2.1 q.2.2).2 hrelativeExp
  have hcustom := interiorFlatLogTarget_joint_contDiffAt q hdiag
  have hpull := linearPullback_iteratedFDeriv_norm_bound_at
    articleRelativePoleCoordinateMap n z
      (f := fun y : ArticlePoleCoordinates =>
        interiorFlatLogTarget y.1.1 y.1.2 y.2.1 y.2.2) hcustom
  have htarget := hjet hS4K4 hRadial4S hκ hd N hgap4 q
    (Set.mem_image_of_mem _ hz)
  have hbound :
      ‖iteratedFDeriv ℝ n
        (fun y : ArticleRelativePoleCoordinates =>
          interiorFlatLogTarget y.1.1 y.1.2 y.2 0) z‖ ≤
        ((C / (κ * d ^ N / Real.sqrt 2) ^ n) *
          ‖articlePoleRelativePlaneCLM‖ ^ n + B) *
            ‖articleRelativePoleCoordinateMap‖ ^ n := by
    calc
      _ ≤ ‖iteratedFDeriv ℝ n
          (fun y : ArticlePoleCoordinates =>
            interiorFlatLogTarget y.1.1 y.1.2 y.2.1 y.2.2) q‖ *
            ‖articleRelativePoleCoordinateMap‖ ^ n := by
        simpa [q, articleRelativePoleCoordinateMap] using hpull
      _ ≤ _ := mul_le_mul_of_nonneg_right htarget
        (pow_nonneg (norm_nonneg _) n)
  calc
    _ ≤ (C / (κ * d ^ N / Real.sqrt 2) ^ n) *
          ‖articlePoleRelativePlaneCLM‖ ^ n *
          ‖articleRelativePoleCoordinateMap‖ ^ n +
          B * ‖articleRelativePoleCoordinateMap‖ ^ n := by
      simpa only [add_mul] using hbound
    _ ≤ (C / (κ * d ^ N / Real.sqrt 2) ^ n) *
          ‖articlePoleRelativePlaneCLM‖ ^ n *
          ‖articleRelativePoleCoordinateMap‖ ^ n + B' := by
      dsimp [B']
      nlinarith [mul_nonneg hB.le
        (pow_nonneg (norm_nonneg articleRelativePoleCoordinateMap) n)]

/-- Value estimate in the same relative chart on a parameter-dependent active
subset. The compact angular strip controls the smooth correction everywhere;
only active points need the native chord gap. -/
theorem exists_articleRelativeFlatLogTarget_joint_value_native_gap_bound_on_subset
    {K : Set ArticleRelativePoleCoordinates} (hK : IsCompact K)
    (hangle : ∀ z ∈ K, |z.2| ≤ Real.pi)
    : ∃ C : ℝ, 0 < C ∧ ∀ {S : Set ArticleRelativePoleCoordinates}
      (hSK : S ⊆ K) {T κ d : ℝ}
      (hRadial : ∀ z ∈ K, T ≤ z.1.1 ∧ T ≤ z.1.2)
      (hκ : 0 < κ) (hd : 0 < d) (N : ℕ)
      (hgap : ∀ z ∈ S,
        κ * d ^ N ≤ articlePoleNativeChordSeparation
          (articleRelativePoleCoordinateMap z)), ∀ z ∈ S,
      ‖interiorFlatLogTarget z.1.1 z.1.2 z.2 0‖ ≤
        C * (1 + 1 / (κ * d ^ N / Real.sqrt 2)) := by
  let K4 : Set ArticlePoleCoordinates := articleRelativePoleCoordinateMap '' K
  have hK4 : IsCompact K4 := hK.image articleRelativePoleCoordinateMap.continuous
  have hangle4 : ∀ q ∈ K4, |q.2.1 - q.2.2| ≤ Real.pi := by
    rintro q ⟨z, hz, rfl⟩
    simpa [articleRelativePoleCoordinateMap] using hangle z hz
  obtain ⟨C, hC, hvalue⟩ :=
    exists_interiorFlatLogTarget_joint_value_native_gap_bound_on_subset
      hK4 hangle4
  refine ⟨C, hC, ?_⟩
  intro S hSK T κ d hRadial hκ hd N hgap z hz
  let S4 : Set ArticlePoleCoordinates := articleRelativePoleCoordinateMap '' S
  have hS4K4 : S4 ⊆ K4 := by
    rintro q ⟨y, hy, rfl⟩
    exact Set.mem_image_of_mem _ (hSK hy)
  have hRadial4 : ∀ q ∈ K4, T ≤ q.1.1 ∧ T ≤ q.1.2 := by
    rintro q ⟨y, hy, rfl⟩
    exact hRadial y hy
  have hRadial4S : ∀ q ∈ S4, T ≤ q.1.1 ∧ T ≤ q.1.2 := by
    intro q hq
    exact hRadial4 q (hS4K4 hq)
  have hgap4 : ∀ (q : ArticlePoleCoordinates) (hq : q ∈ S4), κ * d ^ N ≤
      cylinderPoleChordSeparation
        (articlePoleSourcePoint q (hRadial4S q hq).2)
        (articlePoleTargetPoint q (hRadial4S q hq).1) := by
    intro q hq
    rcases hq with ⟨y, hy, rfl⟩
    have hR := hRadial y (hSK hy)
    rw [← articlePoleNativeChordSeparation_eq_cylinderPoleChordSeparation
      (articleRelativePoleCoordinateMap y) hR.2 hR.1]
    exact hgap y hy
  simpa [articleRelativePoleCoordinateMap] using
    hvalue hS4K4 hRadial4S hκ hd N hgap4
      (articleRelativePoleCoordinateMap z) (Set.mem_image_of_mem _ hz)

/-- Every positive-order jet of the exact normalized nonreflected error has
polynomial inverse-gap growth on an active subset of a fixed compact relative
chart. The smooth coefficient and remainder are controlled on the whole
compact chart; only active points need the native pole gap. -/
theorem exists_nonreflectedNormalizedFamily_joint_jet_native_gap_bound_on_subset
    (n : ℕ) (hn : 0 < n)
    {K : Set ArticleRelativePoleCoordinates} (hK : IsCompact K)
    (hangle : ∀ z ∈ K, |z.2| ≤ Real.pi)
    : ∃ C : ℝ, 0 < C ∧ ∀ {S : Set ArticleRelativePoleCoordinates}
      (hSK : S ⊆ K) {T κ d : ℝ}
      (hRadial : ∀ z ∈ K, T ≤ z.1.1 ∧ T ≤ z.1.2)
      (hκ : 0 < κ) (hd : 0 < d) (N : ℕ)
      (hgap : ∀ z ∈ S,
        κ * d ^ N ≤ articlePoleNativeChordSeparation
          (articleRelativePoleCoordinateMap z)),
      ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, ∀ z ∈ S,
        ‖iteratedFDeriv ℝ n
          (fun y : ArticleRelativePoleCoordinates =>
            nonreflectedNormalizedFamily p y.1.1 y.1.2 y.2) z‖ ≤
          C * (1 + (κ * d ^ N / Real.sqrt 2)⁻¹ ^ (n + 1)) := by
  classical
  have htargetOrder : ∀ m, m ≤ n → ∃ A : ℝ, 0 < A ∧
      ∀ {S : Set ArticleRelativePoleCoordinates} (hSK : S ⊆ K) {T κ d : ℝ}
        (hRadial : ∀ z ∈ K, T ≤ z.1.1 ∧ T ≤ z.1.2)
        (hκ : 0 < κ) (hd : 0 < d) (N : ℕ)
        (hgap : ∀ z ∈ S,
          κ * d ^ N ≤ articlePoleNativeChordSeparation
            (articleRelativePoleCoordinateMap z)),
        ∀ z ∈ S, ‖iteratedFDeriv ℝ m
          (fun y : ArticleRelativePoleCoordinates =>
            interiorFlatLogTarget y.1.1 y.1.2 y.2 0) z‖ ≤
          A * (1 + (κ * d ^ N / Real.sqrt 2)⁻¹ ^ (n + 1)) := by
    intro m hm
    by_cases hm0 : m = 0
    · subst m
      obtain ⟨A₀, hA₀, hvalue⟩ :=
        exists_articleRelativeFlatLogTarget_joint_value_native_gap_bound_on_subset
          hK hangle
      let A := 2 * A₀ + 1
      have hA : 0 < A := by dsimp [A]; positivity
      refine ⟨A, hA, ?_⟩
      intro S hSK T κ d hRadial hκ hd N hgap z hz
      let δ := κ * d ^ N / Real.sqrt 2
      let ρ := δ⁻¹
      let growth := 1 + ρ ^ (n + 1)
      have hδpos : 0 < δ := by dsimp [δ]; positivity
      have hρpos : 0 < ρ := by dsimp [ρ]; positivity
      have hgrowth : 1 ≤ growth := by
        dsimp [growth]
        exact le_add_of_nonneg_right (pow_nonneg hρpos.le _)
      have hzero : ‖iteratedFDeriv ℝ 0
          (fun y : ArticleRelativePoleCoordinates =>
            interiorFlatLogTarget y.1.1 y.1.2 y.2 0) z‖ =
          ‖interiorFlatLogTarget z.1.1 z.1.2 z.2 0‖ := by simp
      rw [hzero]
      have hfacRho : 1 + ρ ≤ 2 * growth := by
        by_cases hρ : ρ ≤ 1
        · dsimp [growth]
          nlinarith [pow_nonneg hρpos.le (n + 1)]
        · have hρbase : 1 ≤ ρ := le_of_not_ge hρ
          have hpow : ρ ^ 1 ≤ ρ ^ (n + 1) :=
            pow_le_pow_right₀ hρbase (by omega)
          dsimp [growth]
          nlinarith [hpow]
      have hinvEq : 1 / δ = ρ := by simp [ρ, one_div]
      have hfac : 1 + 1 / δ ≤ 2 * growth := by
        rw [hinvEq]
        exact hfacRho
      have hval := hvalue hSK hRadial hκ hd N hgap z hz
      calc
        _ ≤ A₀ * (1 + 1 / δ) := by simpa [δ, one_div] using hval
        _ ≤ A₀ * (2 * growth) := mul_le_mul_of_nonneg_left hfac hA₀.le
        _ = (2 * A₀) * growth := by ring
        _ ≤ A * growth := by
          dsimp [A]
          nlinarith [mul_nonneg (show 0 ≤ growth by linarith [hgrowth])
            (show 0 ≤ 1 by norm_num)]
    · have hmpos : 0 < m := Nat.pos_of_ne_zero hm0
      obtain ⟨Cjet, Bjet, hCjet, hBjet, hjet⟩ :=
        exists_articleRelativeFlatLogTarget_joint_jet_native_gap_bound_on_subset
          m hmpos hK hangle
      let U := ‖articlePoleRelativePlaneCLM‖ ^ m *
        ‖articleRelativePoleCoordinateMap‖ ^ m
      let A := Cjet * U + Bjet + 1
      have hA : 0 < A := by dsimp [A, U]; positivity
      refine ⟨A, hA, ?_⟩
      intro S hSK T κ d hRadial hκ hd N hgap z hz
      let δ := κ * d ^ N / Real.sqrt 2
      let ρ := δ⁻¹
      let growth := 1 + ρ ^ (n + 1)
      have hδpos : 0 < δ := by dsimp [δ]; positivity
      have hρpos : 0 < ρ := by dsimp [ρ]; positivity
      have hgrowth : 1 ≤ growth := by
        dsimp [growth]
        exact le_add_of_nonneg_right (pow_nonneg hρpos.le _)
      have hpow : ρ ^ m ≤ growth := by
        by_cases hρ : ρ ≤ 1
        · have hp : ρ ^ m ≤ 1 := pow_le_one₀ hρpos.le hρ
          dsimp [growth]
          nlinarith [hp, pow_nonneg hρpos.le (n + 1)]
        · have hρbase : 1 ≤ ρ := le_of_not_ge hρ
          have hp := pow_le_pow_right₀ hρbase (by omega : m ≤ n + 1)
          dsimp [growth]
          nlinarith [hp]
      have hdiv : Cjet / δ ^ m = Cjet * ρ ^ m := by
        dsimp [ρ]
        rw [div_eq_mul_inv, inv_pow]
      have hCU : 0 ≤ Cjet * U := by dsimp [U]; positivity
      have hcoeff : (Cjet / δ ^ m) * U ≤ Cjet * U * growth := by
        calc
          (Cjet / δ ^ m) * U = (Cjet * ρ ^ m) * U := by rw [hdiv]
          _ = (Cjet * U) * ρ ^ m := by ring
          _ ≤ (Cjet * U) * growth :=
            mul_le_mul_of_nonneg_left hpow (by positivity)
      have htarget := hjet hSK hRadial hκ hd N hgap z hz
      calc
        _ ≤ (Cjet / δ ^ m) * U + Bjet := by
          simpa [δ, U, mul_assoc] using htarget
        _ ≤ Cjet * U * growth + Bjet := add_le_add hcoeff le_rfl
        _ ≤ A * growth := by
          dsimp [A]
          nlinarith [mul_nonneg hCU (sub_nonneg.mpr hgrowth),
            mul_nonneg hBjet.le (sub_nonneg.mpr hgrowth)]
  let Ajet : ℕ → ℝ := fun i =>
    if hi : i ≤ n then Classical.choose (htargetOrder i hi) else 1
  have hAjetPos (i : ℕ) (hi : i ≤ n) : 0 < Ajet i := by
    dsimp [Ajet]
    rw [dif_pos hi]
    exact (Classical.choose_spec (htargetOrder i hi)).1
  have hAjetBound (i : ℕ) (hi : i ≤ n)
      {S : Set ArticleRelativePoleCoordinates} (hSK : S ⊆ K) {T κ d : ℝ}
      (hRadial : ∀ z ∈ K, T ≤ z.1.1 ∧ T ≤ z.1.2)
      (hκ : 0 < κ) (hd : 0 < d) (N : ℕ)
      (hgap : ∀ z ∈ S,
        κ * d ^ N ≤ articlePoleNativeChordSeparation
          (articleRelativePoleCoordinateMap z))
      (z : ArticleRelativePoleCoordinates) (hz : z ∈ S) :
      ‖iteratedFDeriv ℝ i
        (fun y : ArticleRelativePoleCoordinates =>
          interiorFlatLogTarget y.1.1 y.1.2 y.2 0) z‖ ≤
        Ajet i * (1 + (κ * d ^ N / Real.sqrt 2)⁻¹ ^ (n + 1)) := by
    dsimp [Ajet]
    rw [dif_pos hi]
    exact (Classical.choose_spec (htargetOrder i hi)).2
      hSK hRadial hκ hd N hgap z hz
  let Mjet : ℕ → ℝ := fun i =>
    Classical.choose (articleScaledTargetMultiplier_joint_compact_bound i hK)
  have hMjetPos (i : ℕ) : 0 < Mjet i :=
    (Classical.choose_spec (articleScaledTargetMultiplier_joint_compact_bound i hK)).1
  have hMjetBound (i : ℕ) (p : ℝ × ℝ)
      (hp : p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)
      (z : ArticleRelativePoleCoordinates) (hz : z ∈ K) :
      ‖iteratedFDeriv ℝ i
        (fun y : ArticleRelativePoleCoordinates => articleScaledTargetMultiplier p y) z‖ ≤
        Mjet i :=
    (Classical.choose_spec (articleScaledTargetMultiplier_joint_compact_bound i hK)).2
      p hp z hz
  let Atarget := 1 + ∑ i ∈ Finset.range (n + 1), Ajet i
  have hAtargetSum : 0 ≤ ∑ i ∈ Finset.range (n + 1), Ajet i := by
    apply Finset.sum_nonneg
    intro i hi
    exact (hAjetPos i (by simp only [Finset.mem_range] at hi; omega)).le
  have hAtarget : 0 < Atarget := by dsimp [Atarget]; linarith
  have hAjet_le (i : ℕ) (hi : i ≤ n) : Ajet i ≤ Atarget := by
    have himem : i ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
    have hsum : Ajet i ≤ ∑ j ∈ Finset.range (n + 1), Ajet j := by
      apply Finset.single_le_sum
      · intro j hj
        exact (hAjetPos j (by simp only [Finset.mem_range] at hj; omega)).le
      · exact himem
    dsimp [Atarget]
    linarith
  let Msum := ∑ i ∈ Finset.range (n + 1),
    (n.choose i : ℝ) * Mjet i
  have hMsum : 0 ≤ Msum := by
    dsimp [Msum]
    apply Finset.sum_nonneg
    intro i hi
    exact mul_nonneg (Nat.cast_nonneg _) (hMjetPos i).le
  obtain ⟨Brem, hBrem, hRemainder⟩ :=
    articleScaledSmoothRemainder_joint_compact_bound n hK
  refine ⟨Msum * Atarget + Brem + 1, by positivity, ?_⟩
  intro S hSK T κ d hRadial hκ hd N hgap p hp z hz
  let δ := κ * d ^ N / Real.sqrt 2
  let ρ := δ⁻¹
  let growth := 1 + ρ ^ (n + 1)
  have hgrowth : 1 ≤ growth := by
    dsimp [growth]
    exact le_add_of_nonneg_right (pow_nonneg (by positivity) _)
  have htargetAll (i : ℕ) (hi : i ≤ n) (z : ArticleRelativePoleCoordinates)
      (hz : z ∈ S) :
      ‖iteratedFDeriv ℝ i
        (fun y : ArticleRelativePoleCoordinates =>
          interiorFlatLogTarget y.1.1 y.1.2 y.2 0) z‖ ≤ Atarget * growth := by
    calc
      _ ≤ Ajet i * growth := by
        simpa [growth, δ, ρ] using hAjetBound i hi hSK hRadial hκ hd N hgap z hz
      _ ≤ Atarget * growth := mul_le_mul_of_nonneg_right
        (hAjet_le i hi) (by positivity)
  let G : ArticleRelativePoleCoordinates → ℝ := fun y =>
    interiorFlatLogTarget y.1.1 y.1.2 y.2 0
  let A : ArticleRelativePoleCoordinates → ℝ := fun y =>
    articleScaledTargetMultiplier p y
  let R : ArticleRelativePoleCoordinates → ℝ := fun y =>
    articleScaledSmoothRemainder p y
  let q := articleRelativePoleCoordinateMap z
  have hnativePos : 0 < articlePoleNativeChordSeparation q :=
    (mul_pos hκ (pow_pos hd N)).trans_le (by simpa [q] using hgap z hz)
  have hrelativeOffDiagonal : q.1.1 ≠ q.1.2 ∨
      ((q.2.1 - q.2.2 : ℝ) : Real.Angle) ≠ 0 := by
    by_contra h
    push Not at h
    have hzero : articlePoleNativeChordSeparation q = 0 := by
      simp [articlePoleNativeChordSeparation, h.1, h.2, angleChord_zero]
    linarith
  have hrelativeExp := (cylinderComplexPoint_ne_iff_native_separation
    q.1.1 q.1.2 (q.2.1 - q.2.2)).2 hrelativeOffDiagonal
  have hdiag : Complex.exp ((q.1.1 : ℂ) + (q.2.1 : ℂ) * Complex.I) ≠
      Complex.exp ((q.1.2 : ℂ) + (q.2.2 : ℂ) * Complex.I) :=
    (twoAngleComplexPoints_ne_iff_relative q.1.1 q.1.2 q.2.1 q.2.2).2 hrelativeExp
  have htargetAt : ContDiffAt ℝ ∞ G z := by
    dsimp [G]
    have hcustom := interiorFlatLogTarget_joint_contDiffAt q hdiag
    simpa [articleRelativePoleCoordinateMap, Function.comp_def] using
      hcustom.comp z articleRelativePoleCoordinateMap.contDiff.contDiffAt
  have hmultAt : ContDiffAt ℝ ∞ A z := by
    dsimp [A]
    have hjoint := articleScaledTargetMultiplier_contDiffAt (p, z) hp.1.1
    have hmap : ContDiffAt ℝ ∞
        (fun y : ArticleRelativePoleCoordinates => (p, y)) z := by fun_prop
    simpa only [Function.comp_def] using hjoint.comp z hmap
  have hremAt : ContDiffAt ℝ ∞ R z := by
    dsimp [R]
    have hjoint := articleScaledSmoothRemainder_contDiffAt (p, z) hp.1.1
    have hmap : ContDiffAt ℝ ∞
        (fun y : ArticleRelativePoleCoordinates => (p, y)) z := by fun_prop
    simpa only [Function.comp_def] using hjoint.comp z hmap
  have hproductAt : ContDiffAt ℝ ∞ (fun y => A y * G y) z := hmultAt.mul htargetAt
  have hadd := iteratedFDeriv_add_apply (𝕜 := ℝ) (i := n) (x := z)
    (f := fun y : ArticleRelativePoleCoordinates => A y * G y) (g := R)
    (hproductAt.of_le (by simp)) (hremAt.of_le (by simp))
  have hproduct := iteratedFDeriv_mul_norm_bound_at A G z n hmultAt htargetAt
  have hproductsBound :
      ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) *
        ‖iteratedFDeriv ℝ i A z‖ * ‖iteratedFDeriv ℝ (n - i) G z‖ ≤
        Msum * (Atarget * growth) := by
    calc
      _ ≤ ∑ i ∈ Finset.range (n + 1),
          ((n.choose i : ℝ) * Mjet i) * (Atarget * growth) := by
        apply Finset.sum_le_sum
        intro i hi
        have hiLe : i ≤ n := by simp only [Finset.mem_range] at hi; omega
        have hAi := hMjetBound i p hp z (hSK hz)
        have hGi := htargetAll (n - i) (Nat.sub_le _ _) z hz
        have hmul := mul_le_mul hAi hGi (norm_nonneg _) (hMjetPos i).le
        calc
          (n.choose i : ℝ) * ‖iteratedFDeriv ℝ i A z‖ *
              ‖iteratedFDeriv ℝ (n - i) G z‖ =
              (n.choose i : ℝ) *
                (‖iteratedFDeriv ℝ i A z‖ *
                  ‖iteratedFDeriv ℝ (n - i) G z‖) := by ring
          _ ≤ (n.choose i : ℝ) * (Mjet i * (Atarget * growth)) :=
            mul_le_mul_of_nonneg_left hmul (by positivity)
          _ = ((n.choose i : ℝ) * Mjet i) * (Atarget * growth) := by ring
      _ = Msum * (Atarget * growth) := by
        simp [Msum, Finset.sum_mul, mul_assoc]
  have hRbound : ‖iteratedFDeriv ℝ n R z‖ ≤ Brem := hRemainder p hp z (hSK hz)
  have hdecomp : (fun y : ArticleRelativePoleCoordinates =>
      nonreflectedNormalizedFamily p y.1.1 y.1.2 y.2) =
      (fun y => A y * G y + R y) := by
    funext y
    exact nonreflectedNormalizedFamily_eq_articleScaledDecomposition p y
  have hderivEq := congrArg (fun f : ArticleRelativePoleCoordinates → ℝ =>
    iteratedFDeriv ℝ n f z) hdecomp
  have hadd' : iteratedFDeriv ℝ n (fun y : ArticleRelativePoleCoordinates =>
      A y * G y + R y) z = iteratedFDeriv ℝ n (fun y => A y * G y) z +
        iteratedFDeriv ℝ n R z := by
    convert hadd using 1 <;> ext y <;> rfl
  rw [hderivEq, hadd']
  calc
    _ ≤ ‖iteratedFDeriv ℝ n (fun y => A y * G y) z‖ +
        ‖iteratedFDeriv ℝ n R z‖ := norm_add_le _ _
    _ ≤ Msum * (Atarget * growth) + Brem := add_le_add
      (hproduct.trans hproductsBound) hRbound
    _ ≤ (Msum * Atarget + Brem + 1) * growth := by
      have hcoeff : 0 ≤ Msum * Atarget := mul_nonneg hMsum hAtarget.le
      have hgapGrowth : 0 ≤ growth - 1 := sub_nonneg.mpr hgrowth
      nlinarith [mul_nonneg hcoeff hgapGrowth,
        mul_nonneg hBrem.le hgapGrowth]

end SteklovLean.Realization.Finite


