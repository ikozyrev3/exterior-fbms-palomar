module

public import SteklovLean.Realization.Analytic.FilledCylinderC2HolderJet
public import SteklovLean.Realization.Analytic.FilledPeriodizedHolderSource
public import SteklovLean.Realization.Analytic.VerticalPeriodizationCurveDerivative

@[expose] public section

/-! A `C³` function on the physical plane that vanishes for `|z| ≥ 3`, periodized around a centre of the filled annulus,
is a `C^{2,α}` jet on the closed cylinder. If the physical scale at the centre is at most `2`, the norm of the jet is at
most a constant that depends only on the function, so it does not depend on the parameter `d`. -/

noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set Filter
local instance localInstance_9ffaf776_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- The derivative in a fixed direction. -/
def planeDirectional (v : ℂ) (g : ℂ → ℝ) (z : ℂ) : ℝ := fderiv ℝ g z v

theorem contDiff_planeDirectional {m n : ℕ∞} {g : ℂ → ℝ} (hg : ContDiff ℝ n g) (hmn : m + 1 ≤ n) (v : ℂ) :
    ContDiff ℝ m (planeDirectional v g) :=
  (hg.fderiv_right (by exact_mod_cast hmn)).clm_apply contDiff_const

theorem planeDirectional_zero {v : ℂ} {g : ℂ → ℝ} {r : ℝ} (hg : ∀ z, r ≤ ‖z‖ → g z = 0) {z : ℂ} (hz : r < ‖z‖) :
    planeDirectional v g z = 0 := by
  have h : g =ᶠ[nhds z] fun _ => 0 := by
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hz] with w hw
    exact hg w (le_of_lt hw)
  unfold planeDirectional
  rw [h.fderiv_eq, fderiv_const_apply]
  rfl

theorem planeDirectional_comm {g : ℂ → ℝ} (hg : ContDiff ℝ 2 g) (v w z : ℂ) :
    planeDirectional v (planeDirectional w g) z = planeDirectional w (planeDirectional v g) z := by
  have hd : DifferentiableAt ℝ (fderiv ℝ g) z :=
    ((hg.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)) z
  have h (a b : ℂ) : planeDirectional a (planeDirectional b g) z = fderiv ℝ (fderiv ℝ g) z a b := by
    unfold planeDirectional
    have := (hd.hasFDerivAt.clm_apply (hasFDerivAt_const b z)).fderiv
    rw [this]
    simp
  rw [h, h]
  exact (hg.contDiffAt.isSymmSndFDerivAt (by simp)) v w

/-- A `C¹` function with compact support as a Hölder source. -/
theorem exists_compactSource {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1) {h : ℂ → ℝ} (hh : ContDiff ℝ 1 h) {r : ℝ}
    (hs : ∀ z, r < ‖z‖ → h z = 0) : ∃ q : Source ℂ α, ∀ z, values q z = h z := by
  have hc : HasCompactSupport h := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℂ) r) fun z hz => ?_
    rw [mem_closedBall_zero_iff]
    by_contra hcon
    exact hz (hs z (not_le.mp hcon))
  obtain ⟨C, hC⟩ := hh.lipschitzWith_of_hasCompactSupport hc (by norm_num)
  obtain ⟨M, hM⟩ := hc.exists_bound_of_continuous hh.continuous
  exact ⟨boundedLipschitzHolderSource hα1 ⟨h, hh.continuous⟩ M C hM C.coe_nonneg
    (fun x y => hC.dist_le_mul x y), fun _ => rfl⟩

section
variable {k : ℝ} (hk : 0 < k) (base : ℝ × ℝ) {h : ℂ → ℝ} (hh : ContDiff ℝ 1 h) (hs : ∀ z, 4 ≤ ‖z‖ → h z = 0)
include hk hh hs

theorem physicalCentrePeriodization_radial_deriv (s θ : ℝ) :
    HasDerivAt (fun x => physicalCentrePeriodization k base h (x, θ))
      (k * physicalCentrePeriodization k base (planeDirectional 1 h) (s, θ)) s := by
  let φ : C(ℝ, ℂ) := ⟨fun x => ((k * (x - base.1) : ℝ) : ℂ) + ((k * (θ - base.2) : ℝ) : ℂ) * Complex.I, by fun_prop⟩
  have hφ (x : ℝ) : φ x = ⟨k * (x - base.1), k * (θ - base.2)⟩ := (Complex.mk_eq_add_mul_I _ _).symm
  have hd (n : ℤ) : HasDerivAt (fun x => h (φ x + (((n : ℝ) * (2 * Real.pi * k) : ℝ) : ℂ) * Complex.I))
      (k * planeDirectional 1 h (φ s + (((n : ℝ) * (2 * Real.pi * k) : ℝ) : ℂ) * Complex.I)) s := by
    have h1 : HasDerivAt (fun x : ℝ => φ x + (((n : ℝ) * (2 * Real.pi * k) : ℝ) : ℂ) * Complex.I) (k : ℂ) s := by
      have h2 : HasDerivAt (fun x : ℝ => k * (x - base.1)) k s := by
        simpa using ((hasDerivAt_id s).sub_const base.1).const_mul k
      exact ((h2.ofReal_comp).add_const _).add_const _
    have h3 := ((hh.differentiable (by norm_num)) _).hasFDerivAt.comp_hasDerivAt s h1
    refine h3.congr_deriv ?_
    unfold planeDirectional
    rw [show (k : ℂ) = k • (1 : ℂ) by simp, map_smul, smul_eq_mul]
  have hmain := verticalPeriodization_curve_hasDerivAt (by positivity : 0 < 2 * Real.pi * k) h hs φ _ hd
  rw [tsum_mul_left] at hmain
  simp only [hφ] at hmain
  exact hmain

theorem physicalCentrePeriodization_angular_deriv (s θ : ℝ) :
    HasDerivAt (fun y => physicalCentrePeriodization k base h (s, y))
      (k * physicalCentrePeriodization k base (planeDirectional Complex.I h) (s, θ)) θ := by
  let φ : C(ℝ, ℂ) := ⟨fun y => ((k * (s - base.1) : ℝ) : ℂ) + ((k * (y - base.2) : ℝ) : ℂ) * Complex.I, by fun_prop⟩
  have hφ (y : ℝ) : φ y = ⟨k * (s - base.1), k * (y - base.2)⟩ := (Complex.mk_eq_add_mul_I _ _).symm
  have hd (n : ℤ) : HasDerivAt (fun y => h (φ y + (((n : ℝ) * (2 * Real.pi * k) : ℝ) : ℂ) * Complex.I))
      (k * planeDirectional Complex.I h (φ θ + (((n : ℝ) * (2 * Real.pi * k) : ℝ) : ℂ) * Complex.I)) θ := by
    have h1 : HasDerivAt (fun y : ℝ => φ y + (((n : ℝ) * (2 * Real.pi * k) : ℝ) : ℂ) * Complex.I)
        ((k : ℂ) * Complex.I) θ := by
      have h2 : HasDerivAt (fun y : ℝ => k * (y - base.2)) k θ := by
        simpa using ((hasDerivAt_id θ).sub_const base.2).const_mul k
      exact (((h2.ofReal_comp).mul_const Complex.I).const_add _).add_const _
    have h3 := ((hh.differentiable (by norm_num)) _).hasFDerivAt.comp_hasDerivAt θ h1
    refine h3.congr_deriv ?_
    unfold planeDirectional
    rw [show (k : ℂ) * Complex.I = k • Complex.I by simp, map_smul, smul_eq_mul]
  have hmain := verticalPeriodization_curve_hasDerivAt (by positivity : 0 < 2 * Real.pi * k) h hs φ _ hd
  rw [tsum_mul_left] at hmain
  simp only [hφ] at hmain
  exact hmain

end

/-- The norm of a periodized source is at most `96` times the norm of the source when the scale is at most `2`. -/
theorem norm_filledPeriodizedHolderSource_le {d : ℝ} {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1) (hd0 : FilledRange d)
    (hd : d ≤ 1 / 2) (t0 : Ici (filledDoublingA d)) (hk2 : filledDoublingScale d t0.val ≤ 2) (θ0 : ℝ) (q : Source ℂ α)
    (hq : ∀ z, 4 ≤ ‖z‖ → values q z = 0) : ‖filledPeriodizedHolderSource hd0 hd t0 θ0 q hq‖ ≤ 96 * ‖q‖ := by
  have h1 := scaledNorm_filledPeriodizedHolderSource_le (T := 1 / 4) hd0 hd t0 θ0 q hq zero_le_one le_rfl (by norm_num)
    (by linarith)
  rw [sourceScaledHolderNorm_eq, sourceScaledHolderNorm_eq, Real.one_rpow, one_mul] at h1
  have h2 : ‖values q‖ ≤ ‖q‖ := by rw [norm_source_eq]; exact le_max_left _ _
  have h3 : ‖quotient q‖ ≤ ‖q‖ := by rw [norm_source_eq]; exact le_max_right _ _
  have h4 : (1 / 4 : ℝ) ≤ (1 / 4 : ℝ) ^ (α : ℝ) := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_ge (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num) hα1
  set p := filledPeriodizedHolderSource hd0 hd t0 θ0 q hq
  have h5 := mul_le_mul_of_nonneg_right h4 (norm_nonneg (quotient p))
  rw [norm_source_eq]
  exact max_le (by linarith [norm_nonneg (quotient p), norm_nonneg q]) (by linarith [norm_nonneg (values p)])

/-- **The periodized jet.** -/
theorem exists_periodizedSmoothJet {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1) {g : ℂ → ℝ} (hg : ContDiff ℝ 3 g)
    (hs : ∀ z, 3 ≤ ‖z‖ → g z = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {d : ℝ}, FilledRange d → d ≤ 1 / 2 → ∀ (t0 : Ici (filledDoublingA d)),
      filledDoublingScale d t0.val ≤ 2 → ∀ θ0 : ℝ, ∃ U : FilledC2HolderJet (filledDoublingA d) α, ‖U‖ ≤ C ∧
        (∀ (s : Ici (filledDoublingA d)) (θ : ℝ), values (U.val 0) (s, (θ : AddCircle (2 * Real.pi))) =
          physicalCentrePeriodization (filledDoublingScale d t0.val) (t0.val, θ0) g (s.val, θ)) ∧
        ∀ (s : Ici (filledDoublingA d)) (θ : ℝ), values (U.val 1) (s, (θ : AddCircle (2 * Real.pi))) =
          filledDoublingScale d t0.val *
            physicalCentrePeriodization (filledDoublingScale d t0.val) (t0.val, θ0) (planeDirectional 1 g) (s.val, θ) := by
  have hx : ContDiff ℝ 2 (planeDirectional 1 g) := contDiff_planeDirectional (m := 2) (n := 3) hg (by norm_num) 1
  have hy : ContDiff ℝ 2 (planeDirectional Complex.I g) :=
    contDiff_planeDirectional (m := 2) (n := 3) hg (by norm_num) Complex.I
  have hz1 (v : ℂ) : ∀ z, 3 < ‖z‖ → planeDirectional v g z = 0 := fun z hz => planeDirectional_zero hs hz
  have hz2 (v w : ℂ) : ∀ z, 7 / 2 < ‖z‖ → planeDirectional v (planeDirectional w g) z = 0 := fun z hz =>
    planeDirectional_zero (r := 7 / 2) (fun x hx => hz1 w x (by linarith)) hz
  have hxx : ContDiff ℝ 1 (planeDirectional 1 (planeDirectional 1 g)) :=
    contDiff_planeDirectional (m := 1) (n := 2) hx (by norm_num) 1
  have hxy : ContDiff ℝ 1 (planeDirectional 1 (planeDirectional Complex.I g)) :=
    contDiff_planeDirectional (m := 1) (n := 2) hy (by norm_num) 1
  have hyy : ContDiff ℝ 1 (planeDirectional Complex.I (planeDirectional Complex.I g)) :=
    contDiff_planeDirectional (m := 1) (n := 2) hy (by norm_num) Complex.I
  obtain ⟨q0, h0⟩ := exists_compactSource hα1 (hg.of_le (by norm_num)) (fun z hz => hs z (le_of_lt hz))
  obtain ⟨q1, h1⟩ := exists_compactSource hα1 (hx.of_le (by norm_num)) (hz1 1)
  obtain ⟨q2, h2⟩ := exists_compactSource hα1 (hy.of_le (by norm_num)) (hz1 Complex.I)
  obtain ⟨q3, h3⟩ := exists_compactSource hα1 hxx (hz2 1 1)
  obtain ⟨q4, h4⟩ := exists_compactSource hα1 hxy (hz2 1 Complex.I)
  obtain ⟨q5, h5⟩ := exists_compactSource hα1 hyy (hz2 Complex.I Complex.I)
  have s0 : ∀ z, 4 ≤ ‖z‖ → values q0 z = 0 := fun z hz => (h0 z).trans (hs z (by linarith))
  have s1 : ∀ z, 4 ≤ ‖z‖ → values q1 z = 0 := fun z hz => (h1 z).trans (hz1 _ z (by linarith))
  have s2 : ∀ z, 4 ≤ ‖z‖ → values q2 z = 0 := fun z hz => (h2 z).trans (hz1 _ z (by linarith))
  have s3 : ∀ z, 4 ≤ ‖z‖ → values q3 z = 0 := fun z hz => (h3 z).trans (hz2 _ _ z (by linarith))
  have s4 : ∀ z, 4 ≤ ‖z‖ → values q4 z = 0 := fun z hz => (h4 z).trans (hz2 _ _ z (by linarith))
  have s5 : ∀ z, 4 ≤ ‖z‖ → values q5 z = 0 := fun z hz => (h5 z).trans (hz2 _ _ z (by linarith))
  set N := ‖q0‖ + ‖q1‖ + ‖q2‖ + ‖q3‖ + ‖q4‖ + ‖q5‖ with hN
  have hN0 : 0 ≤ N := by positivity
  refine ⟨4 * (96 * N), by positivity, ?_⟩
  intro d hd0 hd t0 hk2 θ0
  set k := filledDoublingScale d t0.val with hkdef
  have hk : 0 < k := filledDoublingScale_pos hd0 hd t0.property
  let P (q : Source ℂ α) (hq : ∀ z, 4 ≤ ‖z‖ → values q z = 0) := filledPeriodizedHolderSource hd0 hd t0 θ0 q hq
  have hP (q : Source ℂ α) (hq : ∀ z, 4 ≤ ‖z‖ → values q z = 0) (h : ℂ → ℝ) (hqh : ∀ z, values q z = h z)
      (s : Ici (filledDoublingA d)) (θ : ℝ) : values (P q hq) (s, (θ : AddCircle (2 * Real.pi))) =
        physicalCentrePeriodization k (t0.val, θ0) h (s.val, θ) := by
    have he : (values q : ℂ → ℝ) = h := funext hqh
    change physicalCentrePeriodization k (t0.val, θ0) (values q) (s.val, θ) = _
    rw [he]
  let U : FilledC2HolderAmbient (filledDoublingA d) α :=
    ![P q0 s0, k • P q1 s1, k • P q2 s2, k ^ 2 • P q3 s3, k ^ 2 • P q4 s4, k ^ 2 • P q5 s5]
  have rad (q r : Source ℂ α) (hq) (hr) (h : ℂ → ℝ) (hh : ContDiff ℝ 1 h) (hsh : ∀ z, 4 ≤ ‖z‖ → h z = 0)
      (hqh : ∀ z, values q z = h z) (hrh : ∀ z, values r z = planeDirectional 1 h z) (t : Ici (filledDoublingA d))
      (θ : AddCircle (2 * Real.pi)) :
      HasDerivWithinAt (fun s => values (P q hq) (halfLineRetraction (filledDoublingA d) s, θ))
        (k * values (P r hr) (t, θ)) (Ici (filledDoublingA d)) t.val := by
    obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective θ
    have hm := (physicalCentrePeriodization_radial_deriv hk (t0.val, θ0) hh hsh t.val y).hasDerivWithinAt
      (s := Ici (filledDoublingA d))
    have hv := hP r hr _ hrh t y
    refine (hm.congr_deriv (congrArg (fun x => k * x) hv.symm)).congr (fun s hs' => ?_) ?_
    · refine (hP q hq h hqh _ y).trans ?_
      rw [halfLineRetraction_eq hs']
    · refine (hP q hq h hqh _ y).trans ?_
      rw [halfLineRetraction_eq t.property]
  have ang (q r : Source ℂ α) (hq) (hr) (h : ℂ → ℝ) (hh : ContDiff ℝ 1 h) (hsh : ∀ z, 4 ≤ ‖z‖ → h z = 0)
      (hqh : ∀ z, values q z = h z) (hrh : ∀ z, values r z = planeDirectional Complex.I h z)
      (t : Ici (filledDoublingA d)) (x : ℝ) :
      HasDerivAt (fun y : ℝ => values (P q hq) (t, (y : AddCircle (2 * Real.pi))))
        (k * values (P r hr) (t, (x : AddCircle (2 * Real.pi)))) x := by
    have hm := physicalCentrePeriodization_angular_deriv hk (t0.val, θ0) hh hsh t.val x
    rw [hP r hr _ hrh t x]
    simp only [hP q hq h hqh]
    exact hm
  have hg1 : ContDiff ℝ 1 g := hg.of_le (by norm_num)
  have hx1 : ContDiff ℝ 1 (planeDirectional 1 g) := hx.of_le (by norm_num)
  have hy1 : ContDiff ℝ 1 (planeDirectional Complex.I g) := hy.of_le (by norm_num)
  have g0 : ∀ z, 4 ≤ ‖z‖ → g z = 0 := fun z hz => hs z (by linarith)
  have g1 (v : ℂ) : ∀ z, 4 ≤ ‖z‖ → planeDirectional v g z = 0 := fun z hz => hz1 v z (by linarith)
  have h4' : ∀ z, values q4 z = planeDirectional Complex.I (planeDirectional 1 g) z := fun z =>
    (h4 z).trans (planeDirectional_comm (hg.of_le (by norm_num)) 1 Complex.I z)
  have hkk (X : ℝ) : k * (k * X) = k ^ 2 * X := by ring
  let J : FilledC2HolderJet (filledDoublingA d) α := filledC2JetOfCoordinateDerivatives U
    (by
      intro i hi t θ
      fin_cases i
      · exact rad q0 q1 s0 s1 g hg1 g0 h0 h1 t θ
      · exact ((rad q1 q3 s1 s3 _ hx1 (g1 1) h1 h3 t θ).const_mul k).congr_deriv (hkk _)
      · exact ((rad q2 q4 s2 s4 _ hy1 (g1 _) h2 h4 t θ).const_mul k).congr_deriv (hkk _)
      all_goals simp at hi)
    (by
      intro i hi t x
      fin_cases i
      · simp at hi
      · simp at hi
      · simp at hi
      · exact ang q0 q2 s0 s2 g hg1 g0 h0 h2 t x
      · exact ((ang q1 q4 s1 s4 _ hx1 (g1 1) h1 h4' t x).const_mul k).congr_deriv (hkk _)
      · exact ((ang q2 q5 s2 s5 _ hy1 (g1 _) h2 h5 t x).const_mul k).congr_deriv (hkk _))
  have hbound (q : Source ℂ α) (hq) (hqN : ‖q‖ ≤ N) : ‖P q hq‖ ≤ 96 * N :=
    (norm_filledPeriodizedHolderSource_le hα1 hd0 hd t0 hk2 θ0 q hq).trans (by linarith)
  have hsmul (c : ℝ) (hc0 : 0 ≤ c) (hc : c ≤ 4) (q : Source ℂ α) (hq) (hqN : ‖q‖ ≤ N) :
      ‖c • P q hq‖ ≤ 4 * (96 * N) := by
    refine (norm_smul_le c _).trans ?_
    rw [Real.norm_eq_abs, abs_of_nonneg hc0]
    exact mul_le_mul hc (hbound q hq hqN) (norm_nonneg _) (by norm_num)
  have hk4 : k ^ 2 ≤ 4 := by nlinarith
  have n0 := norm_nonneg q0
  have n1 := norm_nonneg q1
  have n2 := norm_nonneg q2
  have n3 := norm_nonneg q3
  have n4 := norm_nonneg q4
  have n5 := norm_nonneg q5
  refine ⟨J, norm_filledC2HolderJet_le J (by positivity) ?_, fun s θ => hP q0 s0 g h0 s θ, fun s θ => ?_⟩
  · intro i
    fin_cases i
    · exact (hbound q0 s0 (by linarith)).trans (by linarith)
    · exact hsmul k hk.le (by linarith) q1 s1 (by linarith)
    · exact hsmul k hk.le (by linarith) q2 s2 (by linarith)
    · exact hsmul (k ^ 2) (by positivity) hk4 q3 s3 (by linarith)
    · exact hsmul (k ^ 2) (by positivity) hk4 q4 s4 (by linarith)
    · exact hsmul (k ^ 2) (by positivity) hk4 q5 s5 (by linarith)
  · change k * values (P q1 s1) (s, (θ : AddCircle (2 * Real.pi))) = _
    rw [hP q1 s1 _ h1 s θ]


end Steklov.Realization.Analytic
