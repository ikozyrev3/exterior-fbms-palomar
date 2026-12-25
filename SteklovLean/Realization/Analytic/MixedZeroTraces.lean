module

public import SteklovLean.Realization.Analytic.MixedHoleTraces

@[expose] public section

/-! A homogeneous field on the sheet with full and half holes, bounded at the end, with zero Cauchy data on the cuts vanishes. -/

noncomputable section
open scoped NNReal Topology
open Set Filter MeasureTheory
namespace Steklov.Realization.Analytic
open Holder Neck

/-- **Zero Cauchy data on the cuts of full and half holes imply `u = 0`.** -/
theorem mixed_zero_of_zero_traces {ι : Type*} [Fintype ι] {d : ℝ} (hd0 : FilledPole d) (hd : d ≤ 1 / 2)
    {τ c Sh S0 : ι → ℝ} {σs : ι → Finset ℝ} (hσ : ∀ j, IsHoleSides (filledDoublingA d) (τ j) (S0 j) (σs j))
    (hSh : ∀ j, 0 < Sh j) (hSS : ∀ j, Sh j < S0 j) (hπ : ∀ j, S0 j < Real.pi)
    (hsep : ∀ i j, i ≠ j → ∀ p, holeDist (τ i) (c i) p ≤ S0 i → S0 j ≤ holeDist (τ j) (c j) p)
    {u : ℝ × ℝ → ℝ} (hu : IsBoundedPuncturedField hd0.le hd τ c Sh u) {U D : ι → ℝ → ℝ × ℝ → ℝ}
    (hU : ∀ j, ∀ σ ∈ σs j, HasSideTraces (filledDoublingA d) (τ j) (c j) σ (Sh j) (S0 j) u (U j σ) (D j σ))
    (hU0 : ∀ j, ∀ σ ∈ σs j, ∀ φ ∈ Icc (-(Real.pi / 2)) (Real.pi / 2), U j σ (Sh j * Real.cos φ, Sh j * Real.sin φ) = 0)
    (hD0 : ∀ j, ∀ σ ∈ σs j, ∀ φ ∈ Icc (-(Real.pi / 2)) (Real.pi / 2), D j σ (Sh j * Real.cos φ, Sh j * Real.sin φ) = 0)
    (p : ℝ × ℝ) (hp : filledDoublingA d ≤ p.1) (hout : ∀ j, Sh j < holeDist (τ j) (c j) p) : u p = 0 := by
  classical
  have hpi := Real.pi_pos
  set a := filledDoublingA d with ha
  -- reduction to angles in `[0, 2π]`
  wlog hθ : p.2 ∈ Icc 0 (2 * Real.pi) generalizing p
  · let n := ⌊p.2 / (2 * Real.pi)⌋
    have hu' : Function.Periodic (fun θ => u (p.1, θ)) (2 * Real.pi) := fun θ => hu.periodic p.1 θ
    have e1 := hu'.int_mul (-n) p.2
    have hm : p.2 / (2 * Real.pi) * (2 * Real.pi) = p.2 := by field_simp
    have h := this (p.1, p.2 + ((-n : ℤ) : ℝ) * (2 * Real.pi)) (fun j => by rw [holeDist_shift]; exact hout j) hp (by
      have h1 := Int.floor_le (p.2 / (2 * Real.pi))
      have h2 := Int.lt_floor_add_one (p.2 / (2 * Real.pi))
      push_cast
      constructor
      · nlinarith
      · nlinarith)
    exact e1.symm.trans h
  by_contra hne
  -- a smaller radius
  have hS1' (j : ι) : ∃ s, Sh j < s ∧ s ≤ S0 j ∧ s < holeDist (τ j) (c j) p := by
    obtain ⟨s, h1, h2⟩ := exists_between (lt_min (hSS j) (hout j))
    exact ⟨s, h1, (h2.trans_le (min_le_left _ _)).le, h2.trans_le (min_le_right _ _)⟩
  choose S1 hS1 hS10 hS1p using hS1'
  obtain ⟨Tu, Mu, hMu⟩ := hu.bounded
  obtain ⟨T0, hT0⟩ : ∃ T0, ∀ j, τ j + S0 j ≤ T0 := by
    obtain ⟨T0, h⟩ := (Set.finite_range fun j => τ j + S0 j).bddAbove
    exact ⟨T0, fun j => h (mem_range_self j)⟩
  let T1 := max Tu T0
  -- a ball where `u` keeps its sign
  have hcu := (hu.regular p hp hout).value
  have hpos : ∀ᶠ q in 𝓝 p, (a ≤ q.1 → 0 < u p * u q) ∧ ∀ j, S1 j < holeDist (τ j) (c j) q := by
    refine Eventually.and ?_ (eventually_all.mpr fun j => (continuous_holeDist (τ j) (c j)).continuousAt.eventually (lt_mem_nhds (hS1p j)))
    have h := (continuousWithinAt_const (b := u p)).mul hcu |>.eventually (lt_mem_nhds (mul_self_pos.mpr hne))
    exact eventually_nhdsWithin_iff.mp h
  obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff.mp hpos
  -- the bump
  let t0 : Ici a := ⟨p.1, hp⟩
  have hk : 1 / 2 ≤ filledDoublingScale d p.1 := filledDoublingScale_ge_half hd0.le hd hp
  have hk0 : 0 < filledDoublingScale d p.1 := by linarith
  let r := min (1 / 2) (filledDoublingScale d p.1 * η / 4)
  have hr : 0 < r := lt_min (by norm_num) (by positivity)
  have hr1 : r ≤ 1 / 2 := min_le_left _ _
  have hr2 : 4 * r ≤ filledDoublingScale d p.1 * η := by
    have := min_le_right (1 / 2) (filledDoublingScale d p.1 * η / 4)
    linarith
  let α : ℝ≥0 := 1 / 2
  have hα : 0 < (α : ℝ) := by norm_num [α]
  have hα1 : (α : ℝ) < 1 := by norm_num [α]
  let q : Source ℂ α := holeCompactCutoffSource hr hα1.le
  have hq4 (z : ℂ) (hz : 4 ≤ ‖z‖) : values q z = 0 := holeCompactCutoffSource_zero hr hα1.le (by linarith)
  have hq0 (z : ℂ) : 0 ≤ values q z := by
    change 0 ≤ filledRadialCutoffProfile (‖z‖ / (2 * r))
    exact filledRadialCutoffProfile.nonneg
  let P := filledPhysicalPeriodizedForcing t0 p.2 q
  let g0 : ℝ × ℝ → ℝ := fun y => (filledDoublingScale d y.1) ^ 2 * P (sheetJetPoint a y)
  let g : ℝ × ℝ → ℝ := {y : ℝ × ℝ | a ≤ y.1}.indicator g0
  have hgg (y : ℝ × ℝ) (hy : a ≤ y.1) : g y = g0 y := indicator_of_mem (s := {y : ℝ × ℝ | a ≤ y.1}) hy g0
  have hsum (y : ℝ × ℝ) := filledPhysicalPeriodizedForcing_real t0 (halfLineRetraction a y.1) p.2 y.2 q
  have hP0 (y : ℝ × ℝ) : 0 ≤ P (sheetJetPoint a y) := by
    refine le_of_le_of_eq ?_ (hsum y).symm
    exact tsum_nonneg fun n => hq0 _
  have hPp : 0 < P (sheetJetPoint a p) := by
    refine lt_of_lt_of_eq ?_ (hsum p).symm
    refine lt_of_lt_of_le ?_ ((filledPhysicalPeriodizedForcing_summable hd0.le hd t0 (halfLineRetraction a p.1) p.2 p.2 q hq4).le_tsum
      0 fun n _ => hq0 _)
    have hz : ((⟨filledDoublingScale d t0.val * ((halfLineRetraction a p.1).val - t0.val),
        filledDoublingScale d t0.val * (p.2 - p.2)⟩ : ℂ) +
        ((((0 : ℤ) : ℝ) * (2 * Real.pi * filledDoublingScale d t0.val) : ℝ) : ℂ) * Complex.I) = 0 := by
      rw [halfLineRetraction_eq hp]
      apply Complex.ext <;> simp [t0]
    rw [hz]
    refine lt_of_lt_of_eq one_pos (holeCompactCutoffSource_one hr hα1.le ?_).symm
    rw [norm_zero]
    positivity
  have hPs (y : ℝ × ℝ) (hy : a ≤ y.1) (hne' : P (sheetJetPoint a y) ≠ 0) :
      0 < u p * u y ∧ ∀ j, S1 j < holeDist (τ j) (c j) y := by
    have hex : ∃ n : ℤ, values q ((⟨filledDoublingScale d t0.val * ((halfLineRetraction a y.1).val - t0.val),
        filledDoublingScale d t0.val * (y.2 - p.2)⟩ : ℂ) +
        (((n : ℝ) * (2 * Real.pi * filledDoublingScale d t0.val) : ℝ) : ℂ) * Complex.I) ≠ 0 := by
      by_contra hn
      push_neg at hn
      refine hne' ((hsum y).trans ?_)
      rw [tsum_congr hn, tsum_zero]
    obtain ⟨n, hn⟩ := hex
    have hnorm := not_le.mp fun h => hn (holeCompactCutoffSource_zero hr hα1.le h)
    rw [halfLineRetraction_eq hy] at hnorm
    have h1 := (Complex.abs_re_le_norm _).trans_lt hnorm
    have h2 := (Complex.abs_im_le_norm _).trans_lt hnorm
    have e1 : ((⟨filledDoublingScale d t0.val * (y.1 - t0.val), filledDoublingScale d t0.val * (y.2 - p.2)⟩ : ℂ) +
        (((n : ℝ) * (2 * Real.pi * filledDoublingScale d t0.val) : ℝ) : ℂ) * Complex.I).re =
        filledDoublingScale d p.1 * (y.1 - p.1) := by simp [t0]
    have e2 : ((⟨filledDoublingScale d t0.val * (y.1 - t0.val), filledDoublingScale d t0.val * (y.2 - p.2)⟩ : ℂ) +
        (((n : ℝ) * (2 * Real.pi * filledDoublingScale d t0.val) : ℝ) : ℂ) * Complex.I).im =
        filledDoublingScale d p.1 * (y.2 + n * (2 * Real.pi) - p.2) := by
      simp [t0]
      ring
    rw [e1, abs_mul, abs_of_pos hk0] at h1
    rw [e2, abs_mul, abs_of_pos hk0] at h2
    have h1' : |y.1 - p.1| < η := lt_of_mul_lt_mul_left (h1.trans_le hr2) hk0.le
    have h2' : |y.2 + n * (2 * Real.pi) - p.2| < η := lt_of_mul_lt_mul_left (h2.trans_le hr2) hk0.le
    have hb := hball (y := (y.1, y.2 + n * (2 * Real.pi))) (by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      exact max_lt h1' h2')
    have hu' : Function.Periodic (fun θ => u (y.1, θ)) (2 * Real.pi) := fun θ => hu.periodic y.1 θ
    have e3 := hu'.int_mul n y.2
    refine ⟨?_, fun j => ?_⟩
    · have := hb.1 hy
      rwa [e3] at this
    · have := hb.2 j
      rwa [holeDist_shift] at this
  -- the solution of lem:filled
  obtain ⟨-, C, V, -, -, hR, hJ, -, -⟩ := exists_filledPeriodizedNativeCorrection (δ := 1 / 2) hd0 hd hα hα1 (by norm_num)
    (by norm_num) t0 p.2 q hq4
  let v := filledNativeOmegaCorrection hd hα1.le (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1) C V
  have hvr (y : ℝ × ℝ) (hy : a ≤ y.1) : RegularAt a v y := filledCorrection_regularAt hd0.le hd hα1.le _ _ C V hy
  have hkc : Continuous (filledDoublingScale d) := by
    unfold filledDoublingScale
    fun_prop
  have hgc : Continuous g0 := ((hkc.comp continuous_fst).pow 2).mul
    ((continuous_filledPhysicalPeriodizedForcing hd0.le hd t0 p.2 q hq4).comp (continuous_sheetJetPoint a))
  let T2 := max T1 (p.1 + 13)
  have hT12 : T1 ≤ T2 := le_max_left _ _
  have hT2 : p.1 + 13 ≤ T2 := le_max_right _ _
  have hv : IsPuncturedField hd0.le hd τ c Sh v g := by
    refine ⟨fun y hy _ => hvr y hy, fun y hy _ => hgc.continuousWithinAt.congr hgg (hgg y hy), fun y hy _ => ?_, fun θ _ => ?_, fun t θ => ?_, ?_,
      filledCorrection_radialD_tendsto hd0.le hd hα1.le (by norm_num) (by norm_num) C V⟩
    · rw [hgg y hy.le]
      exact congrArg ((filledDoublingScale d y.1) ^ 2 * ·) (hJ y hy).2
    · have h := filledNativeOmegaCorrection_boundary_hasDerivWithinAt hd0.le hd hα1.le (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) ≤ 1) C V θ
      rw [hR] at h
      exact h.derivWithin (uniqueDiffOn_Ici a a self_mem_Ici)
    · simp only [v, filledNativeOmegaCorrection, filledUnitCoordinateLift]
      rw [filledDoublingArticleOmega_angle_independent hd0.le hd t (θ + 2 * Real.pi) θ]
      have e : (((0 : ℝ) + (θ + 2 * Real.pi) : ℝ) : AddCircle (2 * Real.pi)) = (((0 : ℝ) + θ : ℝ) : AddCircle (2 * Real.pi)) := by
        rw [zero_add, zero_add]
        exact AddCircle.coe_add_period (2 * Real.pi) θ
      rw [e]
    · refine ⟨a, ‖filledNativeCorrectionC2Jet hd0.le hd hα1.le (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1) C V‖,
        fun y hy => ?_⟩
      have h := filledNativeCorrectionC2Jet_value hd0.le hd hα1.le (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) ≤ 1) C V y hy
      refine le_of_eq_of_le (congrArg abs h.symm) (abs_filledC2HolderJet_values_le _ 0 _)
  have hgfar (y : ℝ × ℝ) (hy : T2 ≤ y.1) : g y = 0 := by
    have : P (sheetJetPoint a y) = 0 := filledPhysicalPeriodizedForcing_zero_far hd0.le hd t0 p.2 q hq4 _ (by
      change p.1 + 8 ≤ (halfLineRetraction a y.1).val
      rw [halfLineRetraction_eq (by linarith)]
      linarith)
    rw [hgg y (by linarith)]
    simp only [g0, this, mul_zero]
  have hghole (y : ℝ × ℝ) (h : ∃ j, holeDist (τ j) (c j) y ≤ S1 j) : g y = 0 := by
    by_cases hy : a ≤ y.1
    · by_contra hgy
      obtain ⟨j, hj⟩ := h
      rw [hgg y hy] at hgy
      exact absurd ((hPs y hy (right_ne_zero_of_mul hgy)).2 j) (not_lt.mpr hj)
    · exact indicator_of_notMem (s := {y : ℝ × ℝ | a ≤ y.1}) hy g0
  -- orthogonality
  have hMv' (y : ℝ × ℝ) (hy : T2 ≤ y.1) :
      |v y| ≤ ‖filledNativeCorrectionC2Jet hd0.le hd hα1.le (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1) C V‖ := by
    have h := filledNativeCorrectionC2Jet_value hd0.le hd hα1.le (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) ≤ 1) C V y (by linarith)
    exact le_of_eq_of_le (congrArg abs h.symm) (abs_filledC2HolderJet_values_le _ 0 _)
  have hσ1 (j : ι) := (hσ j).mono (hS10 j)
  have hπ1 (j : ι) : S1 j < Real.pi := (hS10 j).trans_lt (hπ j)
  have horth := mixed_orthogonal_of_zero_traces hd0.le hd (T1 := T2) (by linarith) hσ1
    (fun j => ((add_le_add le_rfl (hS10 j)).trans (hT0 j)).trans ((le_max_right _ _).trans hT12)) hSh hS1 hπ1
    (fun i j hij y hy => (hS10 j).trans (hsep i j hij y (hy.trans (hS10 i)))) hu hv
    (fun y hy => hMu y (((le_max_left _ _).trans hT12).trans hy)) hMv' hgfar hghole
    (fun j σ hj => (hU j σ hj).mono (hS10 j)) (fun j σ hj => hasSideTraces_of_regular (hSh j) fun z hz =>
      have h := ((hσ1 j).point (c := c j) (hπ1 j) hj hz).1
      ⟨h, hvr _ h⟩) hU0 hD0
  -- positivity
  have hρc : Continuous (sheetWeight d) :=
    continuous_iff_continuousAt.mpr fun t => (sheetWeight_hasDerivAt hd0.le hd t).continuousAt
  let h : ℝ × ℝ → ℝ := fun y => sheetWeight d y.1 * (u y * g y)
  have hhc : ContinuousOn h {y | a ≤ y.1} := by
    intro y hy
    by_cases hh : ∀ j, Sh j < holeDist (τ j) (c j) y
    · exact (hρc.comp continuous_fst).continuousWithinAt.mul ((hu.regular y hy hh).value.mul (hv.source y hy hh))
    · obtain ⟨j, hj⟩ := not_forall.mp hh
      have hev : ∀ᶠ x in 𝓝 y, g x = 0 :=
        ((continuous_holeDist (τ j) (c j)).continuousAt.eventually (gt_mem_nhds ((not_lt.mp hj).trans_lt (hS1 j)))).mono
          fun x hx => hghole x ⟨j, le_of_lt hx⟩
      exact (continuousAt_const (y := (0 : ℝ))).continuousWithinAt.congr_of_eventuallyEq
        (nhdsWithin_le_nhds (hev.mono fun x hx => by simp [h, hx])) (by simp [h, hev.self_of_nhds])
  have hhs (y : ℝ × ℝ) (hy : a ≤ y.1) : 0 ≤ u p * h y := by
    by_cases hPy : P (sheetJetPoint a y) = 0
    · have : g y = 0 := by
        rw [hgg y hy]
        simp only [g0, hPy, mul_zero]
      simp [h, this]
    · have h1 := (hPs y hy hPy).1
      have h2 : 0 ≤ g y := by
        rw [hgg y hy]
        exact mul_nonneg (sq_nonneg _) (hP0 y)
      have e : u p * h y = sheetWeight d y.1 * (u p * u y * g y) := by
        simp only [h]
        ring
      rw [e]
      exact mul_nonneg (sheetWeight_pos d y.1).le (mul_nonneg h1.le h2)
  have haT : a < T2 := by linarith
  obtain ⟨hint, hbox⟩ := box_integral (T := T2) (L := 2 * Real.pi) haT.le (by positivity) hhc
  have hzero : ∫ y in Ioc a T2 ×ˢ Ioc 0 (2 * Real.pi), u p * h y = 0 := by
    rw [integral_const_mul, ← hbox]
    exact mul_eq_zero_of_right _ horth
  have hms : MeasurableSet (Ioc a T2 ×ˢ Ioc 0 (2 * Real.pi)) := measurableSet_Ioc.prod measurableSet_Ioc
  have hae := (setIntegral_eq_zero_iff_of_nonneg_ae
    ((ae_restrict_mem hms).mono fun y hy => hhs y hy.1.1.le) (hint.const_mul (u p))).mp hzero
  have hsets : (Ioc a T2 ×ˢ Ioc 0 (2 * Real.pi) : Set (ℝ × ℝ)) =ᵐ[volume] (Icc a T2 ×ˢ Icc 0 (2 * Real.pi) : Set (ℝ × ℝ)) :=
    Measure.set_prod_ae_eq Ioc_ae_eq_Icc Ioc_ae_eq_Icc
  rw [Measure.restrict_congr_set hsets] at hae
  have heqOn := Measure.eqOn_of_ae_eq hae
    ((continuousOn_const.mul hhc).mono fun y (hy : y ∈ Icc a T2 ×ˢ Icc 0 (2 * Real.pi)) => hy.1.1) continuousOn_const (by
      rw [interior_prod_eq, interior_Icc, interior_Icc, closure_prod_eq, closure_Ioo haT.ne, closure_Ioo (by positivity)])
  have hp0 : u p * h p = 0 := heqOn (show p ∈ Icc a T2 ×ˢ Icc 0 (2 * Real.pi) from ⟨⟨hp, by linarith⟩, hθ⟩)
  have hgp : 0 < g p := by
    rw [hgg p hp]
    exact mul_pos (pow_pos hk0 2) hPp
  have e : u p * h p = sheetWeight d p.1 * (u p * u p * g p) := by
    simp only [h]
    ring
  rw [e] at hp0
  exact (mul_pos (sheetWeight_pos d p.1) (mul_pos (mul_self_pos.mpr hne) hgp)).ne' hp0


end Steklov.Realization.Analytic
