module

public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import SteklovLean.Realization.Finite.UniformGeometryInteriorPoleSubsetJets

@[expose] public section

/-! All-order bounds for the actual moving interior pole field on subsets
whose native pole gap is allowed to shrink with the doubling parameter. -/

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite

set_option maxHeartbeats 1000000 in
/-- Every positive joint Frechet jet of the actual two-angle interior pole
field has polynomial inverse-gap growth on a moving active subset of a fixed
compact relative chart. The compact chart may meet the pole diagonal; only
active points need the actual native cylinder chord gap. The actual source
and target heights, quotient-circle base angle, normalized nonreflected
family, and reflected Green series are retained. -/
theorem eventually_interiorCylinderTwoAnglePullback_relative_joint_jet_native_gap_bound
    (n : ℕ) (hn : 0 < n)
    {K : Set ArticleRelativePoleCoordinates} (hK : IsCompact K)
    (hangle : ∀ z ∈ K, |z.2| ≤ Real.pi)
    (S : ℝ → Set ArticleRelativePoleCoordinates) {κ : ℝ} (hκ : 0 < κ)
    (N : ℕ)
    (hSK : ∀ᶠ d : ℝ in 𝓝[>] 0, S d ⊆ K)
    (hgap : ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ z ∈ S d,
      κ * d ^ N ≤ articlePoleNativeChordSeparation
        (articleRelativePoleCoordinateMap z)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℝ in 𝓝[>] 0,
      d < 1 / 2 ∧ ∀ (base : AddCircle (2 * Real.pi))
        (z : ArticleRelativePoleCoordinates), z ∈ S d →
        ‖iteratedFDeriv ℝ n
          (fun y : ArticleRelativePoleCoordinates =>
            interiorCylinderTwoAnglePullback (realizationCriticalParameter d) base
              (realizationCriticalHeight d + y.1.1)
              (realizationCriticalHeight d + y.1.2) y.2 0) z‖ ≤
          C * (1 + (κ * d ^ N / Real.sqrt 2)⁻¹ ^ (n + 1)) := by
  obtain ⟨Cflat, Bflat, hCflat, hBflat, hflat⟩ :=
    exists_articleRelativeFlatLogTarget_joint_jet_native_gap_bound_on_subset
      n hn hK hangle
  obtain ⟨Csource, hCsource, hsource⟩ :=
    realizationCriticalHeight_weighted_source_rate
  have hcriticalParams := nonreflectedCriticalParameters_eventually
  obtain ⟨Cnorm, hCnorm, hnorm⟩ :=
    exists_nonreflectedNormalizedFamily_joint_jet_native_gap_bound_on_subset
      n hn hK hangle
  obtain ⟨Cgreen, hCgreen, hgreen⟩ :=
    greenReflectedSeries_joint_allOrders_critical_compact_bound n hK
  have hsmall : ∀ᶠ d : ℝ in 𝓝[>] 0,
      d * Real.log (1 / d) ≤ 1 := by
    have hlt : ∀ᶠ d : ℝ in 𝓝[>] 0, d * Real.log (1 / d) < 1 :=
      realizationCriticalErrorScale_tendsto_zero.eventually
        (isOpen_Iio.mem_nhds (by norm_num : (0 : ℝ) ∈ Iio 1))
    exact hlt.mono fun _ hd => hd.le
  have hfar := twoPointCriticalCoordinates_eventually_far hK
  have hhalf : ∀ᶠ d : ℝ in 𝓝[>] 0, d < 1 / 2 :=
    (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 2)).filter_mono
      nhdsWithin_le_nhds
  let Mflat : ℝ := ‖articlePoleRelativePlaneCLM‖ ^ n *
    ‖articleRelativePoleCoordinateMap‖ ^ n
  let Ctarget : ℝ := Cflat * Mflat + Bflat + 1
  have hCtarget : 0 < Ctarget := by dsimp [Ctarget, Mflat]; positivity
  let Cerror : ℝ := 3 * Csource * Cnorm + 2 * Cgreen
  have hCerror : 0 ≤ Cerror := by dsimp [Cerror]; positivity
  let C : ℝ := Ctarget + Cerror + 1
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  filter_upwards [hhalf, hsmall, hcriticalParams, hsource, hfar, hgreen,
    hSK, hgap, self_mem_nhdsWithin]
    with d hdhalf hsmallD hparamD hsourceD hfarD hgreenD hSKD hgapD hdpos
  refine ⟨hdhalf, ?_⟩
  intro base z hz
  have hd : 0 < d := by simpa using hdpos
  have hdmem : d ∈ Ioo (0 : ℝ) 1 := ⟨hd, by linarith⟩
  have hc := realizationCriticalParameter_mem_Ioo hdmem
  have hcrit : criticality (realizationCriticalParameter d) ≠ 0 := by
    rw [realizationCriticalParameter_criticality (by linarith : d ≤ 1)]
    exact hd.ne'
  let c := realizationCriticalParameter d
  let H := realizationCriticalHeight d
  let A := H - Real.artanh c + c⁻¹
  let p := (Real.exp (-2 * H), A / (1 + A))
  let scale := Real.exp (-2 * H) * (1 + A)
  have hparam : 0 ≤ H ∧ 0 ≤ A ∧
      p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ∧
      0 ≤ scale ∧ scale ≤ 3 * (1 + H) * d ^ (20 : ℕ) := by
    simpa [c, H, A, p, scale] using hparamD
  have hsourceBound : (1 + H) * d ^ (20 : ℕ) ≤
      Csource * d * Real.log (1 / d) := by
    simpa [H] using hsourceD
  have hscaleBound : scale ≤ 3 * Csource := by
    calc
      scale ≤ 3 * ((1 + H) * d ^ (20 : ℕ)) := by
        exact hparam.2.2.2.2.trans_eq (by ring)
      _ ≤ 3 * (Csource * d * Real.log (1 / d)) :=
        mul_le_mul_of_nonneg_left hsourceBound (by norm_num)
      _ = 3 * Csource * (d * Real.log (1 / d)) := by ring
      _ ≤ 3 * Csource := by
        calc
          _ ≤ 3 * Csource * 1 :=
            mul_le_mul_of_nonneg_left hsmallD (by positivity)
          _ = 3 * Csource := by ring
  have hzK : z ∈ K := hSKD hz
  have hnative : κ * d ^ N ≤ articlePoleNativeChordSeparation
      (articleRelativePoleCoordinateMap z) := hgapD z hz
  have hnativePos : 0 < articlePoleNativeChordSeparation
      (articleRelativePoleCoordinateMap z) :=
    (mul_pos hκ (pow_pos hd N)).trans_le hnative
  have hrelativeOff : z.1.1 ≠ z.1.2 ∨
      ((z.2 : ℝ) : Real.Angle) ≠ 0 := by
    by_contra h
    push Not at h
    have hzero : articlePoleNativeChordSeparation
        (articleRelativePoleCoordinateMap z) = 0 := by
      simp [articlePoleNativeChordSeparation, articleRelativePoleCoordinateMap,
        h.1, h.2, angleChord_zero]
    linarith
  have hrelExp := (cylinderComplexPoint_ne_iff_native_separation
    z.1.1 z.1.2 z.2).2 hrelativeOff
  have hdiagRel : Complex.exp ((z.1.1 : ℂ) + (z.2 : ℂ) * Complex.I) ≠
      Complex.exp (z.1.2 : ℂ) := by simpa using hrelExp
  have hfarz := hfarD z hzK
  have hRadial : ∀ y ∈ K,
      Real.artanh c - H ≤ y.1.1 ∧ Real.artanh c - H ≤ y.1.2 := by
    intro y hy
    have hfy := hfarD y hy
    constructor <;> dsimp [c, H] at * <;> linarith [hfy.1, hfy.2]
  let δ : ℝ := κ * d ^ N / Real.sqrt 2
  let ρ : ℝ := δ⁻¹
  let growth : ℝ := 1 + ρ ^ (n + 1)
  have hδpos : 0 < δ := by dsimp [δ]; positivity
  have hρpos : 0 < ρ := by dsimp [ρ]; positivity
  have hgrowth : 1 ≤ growth := by
    dsimp [growth]
    exact le_add_of_nonneg_right (pow_nonneg hρpos.le _)
  have hρpow : ρ ^ n ≤ growth := by
    by_cases hρ : ρ ≤ 1
    · have hp : ρ ^ n ≤ 1 := pow_le_one₀ hρpos.le hρ
      dsimp [growth]
      linarith [hp, pow_nonneg hρpos.le (n + 1)]
    · have hbase : 1 ≤ ρ := le_of_not_ge hρ
      have hp : ρ ^ n ≤ ρ ^ (n + 1) :=
        pow_le_pow_right₀ hbase (by omega)
      dsimp [growth]
      linarith [hp]
  have hanglez : |z.2| ≤ Real.pi := hangle z hzK
  have hflat := hflat hSKD hRadial hκ hd N hgapD z hz
  have hflatBound :
      ‖iteratedFDeriv ℝ n
        (fun y : ArticleRelativePoleCoordinates =>
          interiorFlatLogTarget y.1.1 y.1.2 y.2 0) z‖ ≤ Ctarget * growth := by
    have hdiv : Cflat / δ ^ n = Cflat * ρ ^ n := by
      dsimp [ρ]
      rw [div_eq_mul_inv, inv_pow]
    have hcoeff : (Cflat / δ ^ n) * Mflat ≤
        (Cflat * Mflat) * growth := by
      calc
        _ = (Cflat * ρ ^ n) * Mflat := by rw [hdiv]
        _ = (Cflat * Mflat) * ρ ^ n := by ring
        _ ≤ (Cflat * Mflat) * growth :=
          mul_le_mul_of_nonneg_left hρpow (by dsimp [Mflat]; positivity)
    calc
      _ ≤ (Cflat / δ ^ n) * Mflat + Bflat := by
        simpa [δ, Mflat, mul_assoc] using hflat
      _ ≤ (Cflat * Mflat) * growth + Bflat := add_le_add hcoeff le_rfl
      _ ≤ Ctarget * growth := by
        dsimp [Ctarget]
        nlinarith [mul_nonneg hBflat.le (sub_nonneg.mpr hgrowth),
          mul_nonneg (show 0 ≤ Cflat * Mflat by dsimp [Mflat]; positivity)
            (sub_nonneg.mpr hgrowth)]
  have hnormalizedBound := hnorm hSKD hRadial hκ hd N hgapD p hparam.2.2.1 z hz
  have hnormalizedAt : ContDiffAt ℝ ∞
      (fun y : ArticleRelativePoleCoordinates =>
        nonreflectedNormalizedFamily p y.1.1 y.1.2 y.2) z := by
    have hjoint := nonreflectedNormalizedFamily_contDiffAt (p, z)
      hparam.2.2.1.1.1 hdiagRel
    simpa only [Function.comp_def] using hjoint.comp z
      (show ContDiffAt ℝ ∞
        (fun y : ArticleRelativePoleCoordinates => (p, y)) z by fun_prop)
  have hNAt : ContDiffAt ℝ ∞
      (fun y : ArticleRelativePoleCoordinates =>
        interiorNonreflectedError c (H + y.1.1) (H + y.1.2) y.2) z := by
    have hn := relativeComplexPoints_translate_ne H z.1.1 z.1.2 z.2 hdiagRel
    convert! (interiorNonreflectedError_contDiffAt hc.1 hc.2 hcrit
      ((H + z.1.1, H + z.1.2), z.2) hn).comp z
      (show ContDiffAt ℝ ∞
        (fun y : ArticleRelativePoleCoordinates =>
          ((H + y.1.1, H + y.1.2), y.2)) z by fun_prop) using 1
  have hNlocal :
      (fun y : ArticleRelativePoleCoordinates =>
        interiorNonreflectedError c (H + y.1.1) (H + y.1.2) y.2) =ᶠ[𝓝 z]
      (fun y => scale * nonreflectedNormalizedFamily p y.1.1 y.1.2 y.2) := by
    have hF : Continuous (fun y : ArticleRelativePoleCoordinates =>
        Complex.exp ((y.1.1 : ℂ) + (y.2 : ℂ) * Complex.I)) := by fun_prop
    have hG : Continuous (fun y : ArticleRelativePoleCoordinates =>
        Complex.exp (y.1.2 : ℂ)) := by fun_prop
    filter_upwards [(isOpen_ne_fun hF hG).mem_nhds hdiagRel] with y hy
    exact interiorNonreflectedError_eq_normalized hc.1 hc.2 hcrit H
      y.1.1 y.1.2 y.2 hparam.2.1 hy
  have hNjet := (hNlocal.iteratedFDeriv ℝ n).eq_of_nhds
  have hNbound :
      ‖iteratedFDeriv ℝ n
        (fun y : ArticleRelativePoleCoordinates =>
          interiorNonreflectedError c (H + y.1.1) (H + y.1.2) y.2) z‖ ≤
        3 * Csource * Cnorm * growth := by
    rw [hNjet]
    change ‖iteratedFDeriv ℝ n
      (fun y : ArticleRelativePoleCoordinates => scale •
        nonreflectedNormalizedFamily p y.1.1 y.1.2 y.2) z‖ ≤ _
    rw [iteratedFDeriv_const_smul_apply' (hnormalizedAt.of_le (by simp)),
      norm_smul, Real.norm_eq_abs, abs_of_nonneg hparam.2.2.2.1]
    calc
      _ ≤ scale * (Cnorm * growth) :=
        mul_le_mul_of_nonneg_left hnormalizedBound hparam.2.2.2.1
      _ ≤ (3 * Csource) * (Cnorm * growth) :=
        mul_le_mul_of_nonneg_right hscaleBound (by positivity)
      _ = 3 * Csource * Cnorm * growth := by ring
  have hgreenAt : ContDiffAt ℝ ∞
      (fun y : ArticleRelativePoleCoordinates =>
        greenReflectedSeries c (H + y.1.2) (H + y.1.1, y.2)) z := by
    convert! (greenReflectedSeries_joint_contDiffAt hc.1 hc.2
      ((H + z.1.1, H + z.1.2), z.2) hfarz.1 hfarz.2).comp z
      (show ContDiffAt ℝ ∞
        (fun y : ArticleRelativePoleCoordinates =>
          ((H + y.1.1, H + y.1.2), y.2)) z by fun_prop) using 1
  have hgreenJet := hgreenD z hzK
  have hgreenTwo :
      ‖iteratedFDeriv ℝ n
        (fun y : ArticleRelativePoleCoordinates =>
          2 * greenReflectedSeries c (H + y.1.2) (H + y.1.1, y.2)) z‖ ≤
        2 * Cgreen * growth := by
    change ‖iteratedFDeriv ℝ n (fun y : ArticleRelativePoleCoordinates =>
      (2 : ℝ) • greenReflectedSeries c (H + y.1.2) (H + y.1.1, y.2)) z‖ ≤ _
    rw [iteratedFDeriv_const_smul_apply' (hgreenAt.of_le (by simp)), norm_smul,
      show ‖(2 : ℝ)‖ = 2 by norm_num]
    have hd40 : d ^ (40 : ℕ) ≤ 1 := pow_le_one₀ hd.le (by linarith [hdhalf])
    calc
      _ ≤ 2 * (Cgreen * d ^ (40 : ℕ)) := mul_le_mul_of_nonneg_left hgreenJet (by norm_num)
      _ = (2 * Cgreen) * d ^ (40 : ℕ) := by ring
      _ ≤ (2 * Cgreen) * 1 :=
        mul_le_mul_of_nonneg_left hd40 (by positivity)
      _ = 2 * Cgreen := by ring
      _ ≤ 2 * Cgreen * growth := by
        calc
          2 * Cgreen = 2 * Cgreen * 1 := by ring
          _ ≤ 2 * Cgreen * growth :=
            mul_le_mul_of_nonneg_left hgrowth (by positivity : 0 ≤ 2 * Cgreen)
  have hEdecomp := iteratedFDeriv_sub_apply (i := n) (x := z)
    (f := fun y : ArticleRelativePoleCoordinates =>
      interiorNonreflectedError c (H + y.1.1) (H + y.1.2) y.2)
    (g := fun y : ArticleRelativePoleCoordinates =>
      2 * greenReflectedSeries c (H + y.1.2) (H + y.1.1, y.2))
    (hNAt.of_le (by simp)) ((contDiffAt_const.mul hgreenAt).of_le (by simp))
  have hEbound :
      ‖iteratedFDeriv ℝ n
        (fun y : ArticleRelativePoleCoordinates =>
          interiorTwoPointError c (H + y.1.1) (H + y.1.2) y.2) z‖ ≤
        Cerror * growth := by
    change ‖iteratedFDeriv ℝ n
      (fun y : ArticleRelativePoleCoordinates =>
        interiorNonreflectedError c (H + y.1.1) (H + y.1.2) y.2 -
          2 * greenReflectedSeries c (H + y.1.2) (H + y.1.1, y.2)) z‖ ≤ _
    rw [show iteratedFDeriv ℝ n
        (fun y : ArticleRelativePoleCoordinates =>
          interiorNonreflectedError c (H + y.1.1) (H + y.1.2) y.2 -
            2 * greenReflectedSeries c (H + y.1.2) (H + y.1.1, y.2)) z =
        iteratedFDeriv ℝ n
            (fun y : ArticleRelativePoleCoordinates =>
              interiorNonreflectedError c (H + y.1.1) (H + y.1.2) y.2) z -
          iteratedFDeriv ℝ n
            (fun y : ArticleRelativePoleCoordinates =>
              2 * greenReflectedSeries c (H + y.1.2) (H + y.1.1, y.2)) z by
          convert hEdecomp using 1 <;> ext y <;> rfl]
    dsimp [Cerror]
    calc
      _ ≤ ‖iteratedFDeriv ℝ n
            (fun y : ArticleRelativePoleCoordinates =>
              interiorNonreflectedError c (H + y.1.1) (H + y.1.2) y.2) z‖ +
          ‖iteratedFDeriv ℝ n
            (fun y : ArticleRelativePoleCoordinates =>
              2 * greenReflectedSeries c (H + y.1.2) (H + y.1.1, y.2)) z‖ := norm_sub_le _ _
      _ ≤ 3 * Csource * Cnorm * growth + 2 * Cgreen * growth :=
        add_le_add hNbound hgreenTwo
      _ = (3 * Csource * Cnorm + 2 * Cgreen) * growth := by ring
  have hactualAt := interiorCylinderTwoAnglePullback_joint_contDiffAt
    hc.1 hc.2 hcrit base (articleRelativePoleCoordinateMap z)
    hfarz.1 hfarz.2 (by simpa [articleRelativePoleCoordinateMap] using hdiagRel)
  have htargetAt := interiorFlatLogTarget_joint_contDiffAt
    (articleRelativePoleCoordinateMap z)
    (by simpa [articleRelativePoleCoordinateMap] using hdiagRel)
  have hGerm := interiorCylinderTwoAnglePullback_joint_error_germ
    (c := c) (T := H) hc.1 hc.2 base (articleRelativePoleCoordinateMap z)
    (by simpa [c, H, articleRelativePoleCoordinateMap] using
      (lt_trans (lt_add_one _) hfarz.1))
    (by simpa [c, H, articleRelativePoleCoordinateMap] using
      (lt_trans (lt_add_one _) hfarz.2))
    (by simpa [articleRelativePoleCoordinateMap] using hdiagRel)
  have hGermRel :
      (fun y : ArticleRelativePoleCoordinates =>
        interiorCylinderTwoAnglePullback c base (H + y.1.1) (H + y.1.2) y.2 0 -
          interiorFlatLogTarget y.1.1 y.1.2 y.2 0) =ᶠ[𝓝 z]
      (fun y => interiorTwoPointError c (H + y.1.1) (H + y.1.2) y.2) := by
    have hcomp := hGerm.comp_tendsto
      articleRelativePoleCoordinateMap.continuous.continuousAt.tendsto
    convert hcomp using 1 <;> ext y <;> simp [articleRelativePoleCoordinateMap]
  have hactualAt' : ContDiffAt ℝ ∞
      (fun y : ArticleRelativePoleCoordinates =>
        interiorCylinderTwoAnglePullback c base (H + y.1.1) (H + y.1.2) y.2 0) z := by
    convert! hactualAt.comp z articleRelativePoleCoordinateMap.contDiff.contDiffAt using 1
  have htargetAt' : ContDiffAt ℝ ∞
      (fun y : ArticleRelativePoleCoordinates =>
        interiorFlatLogTarget y.1.1 y.1.2 y.2 0) z := by
    convert! htargetAt.comp z articleRelativePoleCoordinateMap.contDiff.contDiffAt using 1
  have hjetEq := (hGermRel.iteratedFDeriv ℝ n).eq_of_nhds
  rw [fun_iteratedFDeriv_sub_apply
    (hactualAt'.of_le (by simp)) (htargetAt'.of_le (by simp))] at hjetEq
  have hactualEq :
      iteratedFDeriv ℝ n
          (fun y : ArticleRelativePoleCoordinates =>
            interiorCylinderTwoAnglePullback c base (H + y.1.1) (H + y.1.2) y.2 0) z =
        iteratedFDeriv ℝ n
          (fun y : ArticleRelativePoleCoordinates =>
            interiorFlatLogTarget y.1.1 y.1.2 y.2 0) z +
        iteratedFDeriv ℝ n
          (fun y : ArticleRelativePoleCoordinates =>
            interiorTwoPointError c (H + y.1.1) (H + y.1.2) y.2) z := by
    rw [← hjetEq]
    abel
  rw [show realizationCriticalParameter d = c by rfl,
    show realizationCriticalHeight d = H by rfl, hactualEq]
  calc
    _ ≤ ‖iteratedFDeriv ℝ n
          (fun y : ArticleRelativePoleCoordinates =>
            interiorFlatLogTarget y.1.1 y.1.2 y.2 0) z‖ +
        ‖iteratedFDeriv ℝ n
          (fun y : ArticleRelativePoleCoordinates =>
            interiorTwoPointError c (H + y.1.1) (H + y.1.2) y.2) z‖ := norm_add_le _ _
    _ ≤ Ctarget * growth + Cerror * growth := add_le_add hflatBound hEbound
    _ ≤ C * growth := by
      dsimp [C]
      nlinarith [mul_nonneg (show 0 ≤ Ctarget + Cerror by positivity)
        (sub_nonneg.mpr hgrowth)]


end SteklovLean.Realization.Finite


