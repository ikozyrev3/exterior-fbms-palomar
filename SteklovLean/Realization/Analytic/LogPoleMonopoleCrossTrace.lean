module

public import SteklovLean.Realization.Analytic.LogPoleRegularTrace
public import SteklovLean.Realization.Analytic.LogPoleSmoothedSeed
public import SteklovLean.Realization.Analytic.NeumannJetHalfCutTraces

@[expose] public section

/-! (eq:monopole) at the other cuts, half centres: near another half centre at angular distance at least `gap` the
logarithmic field with cut radius `R` equals a constant `K_ij`, independent of `R`, up to `O*(R)`, and its scaled conormal
derivative is `O*(R)`. -/

noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set Interface
local instance localInstance_4c27ec2b_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- All lifts of an angle stay away from `θ0`. -/
theorem angular_lift_separation {gap θ0 θ1 y : ℝ}
    (hgap : gap ≤ dist (θ1 : AddCircle (2 * Real.pi)) (θ0 : AddCircle (2 * Real.pi))) (hy : |y - θ1| ≤ gap / 4) (n : ℤ) :
    3 / 4 * gap ≤ |y - θ0 + n * (2 * Real.pi)| := by
  have h1 : dist (θ1 : AddCircle (2 * Real.pi)) (θ0 : AddCircle (2 * Real.pi)) ≤ |θ1 - θ0 + n * (2 * Real.pi)| := by
    have h2 : ((θ1 - θ0 + n * (2 * Real.pi) : ℝ) : AddCircle (2 * Real.pi)) =
        (θ1 : AddCircle (2 * Real.pi)) - (θ0 : AddCircle (2 * Real.pi)) := by
      rw [AddCircle.coe_add, AddCircle.coe_sub]
      have h3 : ((n * (2 * Real.pi) : ℝ) : AddCircle (2 * Real.pi)) = 0 := by
        rw [AddCircle.coe_eq_zero_iff]
        exact ⟨n, by simp⟩
      rw [h3, add_zero]
    rw [dist_eq_norm, ← h2, ← Real.norm_eq_abs]
    exact QuotientAddGroup.norm_mk_le_norm
  have h4 : |θ1 - θ0 + n * (2 * Real.pi)| ≤ |y - θ0 + n * (2 * Real.pi)| + |y - θ1| := by
    have h5 := abs_sub (y - θ0 + n * (2 * Real.pi)) (y - θ1)
    rwa [show y - θ0 + n * (2 * Real.pi) - (y - θ1) = θ1 - θ0 + n * (2 * Real.pi) by ring] at h5
  linarith

/-- Away from the centre the periodized seed is the periodization of the smooth one. -/
theorem logPolePhysicalPeriodizedSeed_eq_smoothed {d gap : ℝ} (hd0 : FilledRange d) (hd : d ≤ 1 / 2)
    (t : Ici (filledDoublingA d)) {θ0 θ1 : ℝ} (hgap0 : 0 < gap)
    (hgap : gap ≤ dist (θ1 : AddCircle (2 * Real.pi)) (θ0 : AddCircle (2 * Real.pi))) (p : ℝ × ℝ)
    (hp : |p.2 - θ1| ≤ gap / 4) :
    logPolePhysicalPeriodizedSeed t θ0 p =
      physicalCentrePeriodization (filledDoublingScale d t.val) (t.val, θ0) (logPoleSmoothedSeed (gap / 4)) p := by
  have hk := filledDoublingScale_pos hd0 hd t.property
  have hklo := le_trans (filledDoublingC_lower hd) (filledDoublingScale_lower hd0 hd t.property)
  unfold logPolePhysicalPeriodizedSeed physicalCentrePeriodization verticalPeriodization
  refine tsum_congr fun n => (logPoleSmoothedSeed_eq (by positivity) ?_).symm
  have h1 := angular_lift_separation hgap hp n
  refine le_trans ?_ (Complex.abs_im_le_norm _)
  have h2 : ((⟨filledDoublingScale d t.val * (p.1 - t.val), filledDoublingScale d t.val * (p.2 - θ0)⟩ : ℂ) +
      (((n : ℝ) * (2 * Real.pi * filledDoublingScale d t.val) : ℝ) : ℂ) * Complex.I).im =
        filledDoublingScale d t.val * (p.2 - θ0 + n * (2 * Real.pi)) := by
    simp
    ring
  rw [h2, abs_mul, abs_of_pos hk]
  nlinarith [abs_nonneg (p.2 - θ0 + n * (2 * Real.pi))]

theorem filledDoublingScale_boundary_le_two {d : ℝ} (hd0 : FilledRange d) (hd : d ≤ 1 / 2)
    (t : Ici (filledDoublingA d)) (ht : t.val = filledDoublingA d) : filledDoublingScale d t.val ≤ 2 := by
  have h1 : filledDoublingScale d (filledDoublingA d) = filledDoublingC d := filledDoublingScale_boundary hd0 hd
  rw [ht, h1]
  unfold filledDoublingC
  have h2 := hd0.1
  exact Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩

section
variable {d δ : ℝ} (hd0 : FilledPole d) (hd : d ≤ 1 / 2) {α : ℝ≥0} (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1)
  (hδ : 0 < δ) (hδ1 : δ < 1) (t : Ici (filledDoublingA d)) (θ0 : ℝ)

/-- The constant `K_ij`: the value of the monopole with centre `θ0` at the other centre `θ1`. -/
def logPoleCrossConstant (θ1 : ℝ) : ℝ :=
  logPolePhysicalPeriodizedSeed t θ0 (filledDoublingA d, θ1) -
    logPoleRegularValue hd0 hd hα hα1 hδ hδ1 t θ0
      ((⟨filledDoublingA d, le_refl (filledDoublingA d)⟩ : Ici (filledDoublingA d)), (θ1 : AddCircle (2 * Real.pi)))

end

/-- The estimates near a boundary point for the difference of a jet `U` of norm at most `C` and a jet `E`. -/
theorem jet_difference_estimates {a : ℝ} {α : ℝ≥0} (U E : FilledC2HolderJet a α) (ha : a ∈ Ici a) {C X R Kr A1 J1 θ1 : ℝ}
    (hUC : ‖U‖ ≤ C) (hR : 0 < R) (hR1 : R ≤ 1) (hRX : R ≤ X)
    (hv : ∀ s : Ici a, s.val ≤ a + 3 * R → ∀ y : ℝ, |y - θ1| ≤ 3 * R →
      |values (E.val 0) (s, (y : AddCircle (2 * Real.pi))) - Kr| ≤ A1)
    (hjet : ∀ h : ℝ, 0 < h → h ≤ R / 4 → ‖E - filledCylinderConstantC2Jet a α Kr‖ * h ^ 2 * (2 * h) ^ (α : ℝ) ≤ J1) :
    (∀ s : Ici a, s.val ≤ a + 3 * R → ∀ y : ℝ, |y - θ1| ≤ 3 * R →
      |values ((U - E).val 0) (s, (y : AddCircle (2 * Real.pi))) -
        (values (U.val 0) ((⟨a, ha⟩ : Ici a), (θ1 : AddCircle (2 * Real.pi))) - Kr)| ≤ 6 * C * X + A1) ∧
    ∀ h : ℝ, 0 < h → h ≤ R / 4 →
      ‖U - E - filledCylinderConstantC2Jet a α
        (values (U.val 0) ((⟨a, ha⟩ : Ici a), (θ1 : AddCircle (2 * Real.pi))) - Kr)‖ * h ^ 2 * (2 * h) ^ (α : ℝ) ≤
          2 * C * X + J1 := by
  have hC : 0 ≤ C := (norm_nonneg U).trans hUC
  generalize hV0 : values (U.val 0) ((⟨a, ha⟩ : Ici a), (θ1 : AddCircle (2 * Real.pi))) = V0
  have hV0C : |V0| ≤ C := by
    rw [← hV0]
    exact (abs_filledC2HolderJet_values_le U 0 _).trans hUC
  constructor
  · intro s hs y hy
    have h1 := abs_filledC2HolderJet_sub_boundary_le U (by positivity : 0 ≤ 3 * R)
      (fun p _ => (abs_filledC2HolderJet_values_le U 1 p).trans hUC)
      (fun p _ => (abs_filledC2HolderJet_values_le U 2 p).trans hUC) s hs θ1 y hy
    have h1' : |values (U.val 0) (s, (y : AddCircle (2 * Real.pi))) - V0| ≤ 2 * (3 * R) * C := by
      rw [← hV0]
      exact h1
    have h2 := hv s hs y hy
    have h3 : 2 * (3 * R) * C ≤ 6 * C * X := by nlinarith
    have h4 : values ((U - E).val 0) (s, (y : AddCircle (2 * Real.pi))) - (V0 - Kr) =
        (values (U.val 0) (s, (y : AddCircle (2 * Real.pi))) - V0) -
          (values (E.val 0) (s, (y : AddCircle (2 * Real.pi))) - Kr) := by
      change values (U.val 0) _ - values (E.val 0) _ - (V0 - Kr) = _
      ring
    rw [h4]
    exact (abs_sub _ _).trans (add_le_add (h1'.trans h3) h2)
  · intro h hh hhR
    have h1 := hjet h hh hhR
    have h2 : U - E - filledCylinderConstantC2Jet a α (V0 - Kr) =
        (U - filledCylinderConstantC2Jet a α V0) - (E - filledCylinderConstantC2Jet a α Kr) := by
      apply filledC2HolderJet_ext_value
      intro p
      change values (U.val 0) p - values (E.val 0) p - (V0 - Kr) =
        (values (U.val 0) p - V0) - (values (E.val 0) p - Kr)
      ring
    have h3 : ‖U - filledCylinderConstantC2Jet a α V0‖ ≤ 2 * C := by
      have h4 := (norm_filledCylinderConstantC2Jet_le a α V0).trans hV0C
      linarith [norm_sub_le U (filledCylinderConstantC2Jet a α V0)]
    have h5 : (2 * h) ^ (α : ℝ) ≤ 1 := Real.rpow_le_one (by positivity) (by linarith) α.property
    have h6 : h ^ 2 ≤ R := by nlinarith
    have h7 : h ^ 2 * (2 * h) ^ (α : ℝ) ≤ X := ((mul_le_mul h6 h5 (by positivity) hR.le).trans_eq (mul_one R)).trans hRX
    have h8 : 0 ≤ h ^ 2 * (2 * h) ^ (α : ℝ) := by positivity
    rw [h2]
    have h9 := mul_le_mul_of_nonneg_right ((norm_sub_le (U - filledCylinderConstantC2Jet a α V0)
      (E - filledCylinderConstantC2Jet a α Kr)).trans (add_le_add h3 le_rfl)) h8
    have h10 := mul_le_mul_of_nonneg_left h7 (by positivity : 0 ≤ 2 * C)
    rw [add_mul] at h9
    rw [mul_assoc] at h1 ⊢
    linarith

theorem neumann_sub {a : ℝ} {α : ℝ≥0} (U E : FilledC2HolderJet a α) (hU : ∀ θ, filledJetRobinValue 0 U θ = 0)
    (hE : ∀ θ, filledJetRobinValue 0 E θ = 0) (θ : AddCircle (2 * Real.pi)) : filledJetRobinValue 0 (U - E) θ = 0 := by
  have h1 := hU θ
  have h2 := hE θ
  unfold filledJetRobinValue at h1 h2 ⊢
  rw [zero_mul, sub_zero] at h1 h2 ⊢
  change values (U.val 1) _ - values (E.val 1) _ = 0
  rw [h1, h2, sub_zero]

/-- Points of the cut around `θ1` have angle close to `θ1`. -/
theorem cut_angle_near {d θ1 r gap : ℝ} (t : Ici (filledDoublingA d)) (hk : 1 / 2 ≤ filledDoublingScale d t.val)
    (hr : 0 ≤ r) (hrg : 8 * r ≤ gap) (x : NeckHalfAngle) :
    |(filledPhysicalRadialCurve (filledDoublingScale d t.val) (t.val, θ1) (x.val : AddCircle (2 * Real.pi)) r).2 - θ1| ≤
      gap / 4 := by
  have hk0 : 0 < filledDoublingScale d t.val := by linarith
  have h1 : (filledPhysicalRadialCurve (filledDoublingScale d t.val) (t.val, θ1) (x.val : AddCircle (2 * Real.pi)) r).2 -
      θ1 = r * circleSine (2 * Real.pi) 1 (x.val : AddCircle (2 * Real.pi)) / filledDoublingScale d t.val := by
    change θ1 + r * 1 * circleSine (2 * Real.pi) 1 (x.val : AddCircle (2 * Real.pi)) / filledDoublingScale d t.val - θ1 = _
    ring
  rw [h1, circleFirstSine_real, abs_div, abs_of_pos hk0, div_le_iff₀ hk0, abs_mul, abs_of_nonneg hr]
  have h2 : r * |Real.sin x.val| ≤ r := mul_le_of_le_one_right hr (Real.abs_sin_le_one _)
  nlinarith

theorem cut_height_ge {d θ1 r : ℝ} (t : Ici (filledDoublingA d)) (hk : 0 < filledDoublingScale d t.val) (hr : 0 ≤ r)
    (x : NeckHalfAngle) : filledDoublingA d ≤
      (filledPhysicalRadialCurve (filledDoublingScale d t.val) (t.val, θ1) (x.val : AddCircle (2 * Real.pi)) r).1 := by
  change filledDoublingA d ≤ t.val + r * 1 * circleCosine (2 * Real.pi) 1 (x.val : AddCircle (2 * Real.pi)) /
    filledDoublingScale d t.val
  rw [circleFirstCosine_real, mul_one]
  exact (mem_Ici.mp t.property).trans
    (le_add_of_nonneg_right (div_nonneg (mul_nonneg hr (Real.cos_nonneg_of_mem_Icc x.property)) hk.le))

/-- The Neumann condition for the periodized smooth seed. -/
theorem smoothedSeed_neumann {d ρ θ0 : ℝ} {α : ℝ≥0} (hρ : 0 < ρ) (t : Ici (filledDoublingA d))
    (hcentre : t.val = filledDoublingA d) (U : FilledC2HolderJet (filledDoublingA d) α)
    (hU1 : ∀ (s : Ici (filledDoublingA d)) (θ : ℝ), values (U.val 1) (s, (θ : AddCircle (2 * Real.pi))) =
      filledDoublingScale d t.val * physicalCentrePeriodization (filledDoublingScale d t.val) (t.val, θ0)
        (planeDirectional 1 (logPoleSmoothedSeed ρ)) (s.val, θ)) (θ : AddCircle (2 * Real.pi)) :
    filledJetRobinValue 0 U θ = 0 := by
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective θ
  have h1 := hU1 ⟨filledDoublingA d, le_refl (filledDoublingA d)⟩ y
  have h2 : physicalCentrePeriodization (filledDoublingScale d t.val) (t.val, θ0)
      (planeDirectional 1 (logPoleSmoothedSeed ρ)) (filledDoublingA d, y) = 0 := by
    unfold physicalCentrePeriodization verticalPeriodization
    refine (tsum_congr fun n => logPoleSmoothedSeed_normal hρ ?_).trans tsum_zero
    simp [hcentre]
  rw [h2, mul_zero] at h1
  unfold filledJetRobinValue
  rw [zero_mul, sub_zero]
  exact h1

/-- **(eq:monopole) at the other half cuts.** The constant `C` depends on `α` and `gap` only; the dependence on `d` is in
the two explicit constants. -/
theorem logPoleHomogeneousField_cross_traces {α : ℝ≥0} (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) {gap : ℝ} (hgap0 : 0 < gap) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {d δ : ℝ} (hd0 : FilledPole d) (hd : d ≤ 1 / 2) (hδ : 0 < δ) (hδ1 : δ < 1)
      (t : Ici (filledDoublingA d)) (θ0 θ1 : ℝ), t.val = filledDoublingA d →
      gap ≤ dist (θ1 : AddCircle (2 * Real.pi)) (θ0 : AddCircle (2 * Real.pi)) → ∀ {L : ℝ},
      t.val ≤ filledDoublingT d + L → ∀ {R : ℝ} (hR : 0 < R) (hR1 : R ≤ 1), R ≤ gap / 16 →
      HalfCutNeumannTraces α d t.val θ1 R (logPoleHomogeneousField hd0 hd hα hα1 hδ hδ1 t θ0 hR hR1)
        (fun _ => logPoleCrossConstant hd0 hd hα hα1 hδ hδ1 t θ0 θ1) (fun _ => 0)
        ((256 * (1 + 2 * Real.exp 2) + 1) * (320 * (512 * (4000 * (C + logPoleJetBound δ L d hα1.le +
          logPoleRegularRate δ L d t.val (filledDoublingA d + 3) hα1.le))) * (R * (1 + |Real.log R|) ^ 3))) := by
  obtain ⟨C, hC, hjets⟩ := exists_periodizedSmoothJet hα1.le
    (contDiff_logPoleSmoothedSeed (by positivity : 0 < gap / 4))
    (fun z hz => logPoleSmoothedSeed_outer (gap / 4) (by linarith))
  refine ⟨C, hC, ?_⟩
  intro d δ hd0 hd hδ hδ1 t θ0 θ1 hcentre hgap L ht R hR hR1 hRgap
  obtain ⟨U, hUC, hU0, hU1⟩ := hjets hd0.le hd t (filledDoublingScale_boundary_le_two hd0.le hd t hcentre) θ0
  have hk := filledDoublingScale_pos hd0.le hd t.property
  have hklo := le_trans (filledDoublingC_lower hd) (filledDoublingScale_lower hd0.le hd t.property)
  have hest := logPoleCorrection_near_regularValue hd0 hd hα hα1 hδ hδ1 t θ0 hcentre ht θ1 hR hR1
  rw [logPoleCorrectionJet_of_mem hd0 hd hα hα1 hδ hδ1 t θ0 hR hR1] at hest
  have hM : 0 ≤ logPoleJetBound δ L d hα1.le := logPoleJetBound_nonneg hα1 hδ hδ1 L d
  have hP : 0 ≤ logPoleRegularRate δ L d t.val (filledDoublingA d + 3) hα1.le := logPoleRegularRate_nonneg _ _ _ _ _ _
  have hRY1 : R ≤ R * (1 + |Real.log R|) ^ 3 :=
    le_mul_of_one_le_right hR.le (one_le_pow₀ (le_add_of_nonneg_right (abs_nonneg _)))
  have hRY : 0 ≤ R * (1 + |Real.log R|) ^ 3 := hR.le.trans hRY1
  have hdiff := jet_difference_estimates U _ (le_refl (filledDoublingA d)) hUC hR hR1 hRY1 hest.1 hest.2
  have hB := neumann_sub U _ (smoothedSeed_neumann (by positivity : 0 < gap / 4) t hcentre U hU1)
    (filledNativeCorrectionC2Jet_neumann hd0.le hd hα1.le hδ.le hδ1.le _ _
      (logPoleFilledCorrection_robin hd0 hd hα hα1 hδ hδ1 t θ0 hR hR1))
  have hseed (p : ℝ × ℝ) (hp1 : filledDoublingA d ≤ p.1) (hp2 : |p.2 - θ1| ≤ gap / 4) :
      logPolePhysicalPeriodizedSeed t θ0 p = values (U.val 0)
        (halfLineRetraction (filledDoublingA d) p.1, (p.2 : AddCircle (2 * Real.pi))) := by
    rw [logPolePhysicalPeriodizedSeed_eq_smoothed hd0.le hd t hgap0 hgap p hp2, hU0 _ p.2, halfLineRetraction_eq hp1]
  have hK : logPoleCrossConstant hd0 hd hα hα1 hδ hδ1 t θ0 θ1 = values (U.val 0)
      ((⟨filledDoublingA d, le_refl (filledDoublingA d)⟩ : Ici (filledDoublingA d)), (θ1 : AddCircle (2 * Real.pi))) -
      logPoleRegularValue hd0 hd hα hα1 hδ hδ1 t θ0
        ((⟨filledDoublingA d, le_refl (filledDoublingA d)⟩ : Ici (filledDoublingA d)), (θ1 : AddCircle (2 * Real.pi))) := by
    unfold logPoleCrossConstant
    rw [hU0 _ θ1, logPolePhysicalPeriodizedSeed_eq_smoothed hd0.le hd t hgap0 hgap (filledDoublingA d, θ1)
      (by rw [sub_self, abs_zero]; positivity)]
  rw [hK]
  have htr := halfCutTraces_of_neumannJet hd0.le hd hα hα1.le _ t hcentre θ1 hR hR1
    (add_nonneg (by positivity) (mul_nonneg (by positivity) hRY)) (add_nonneg (by positivity) (mul_nonneg (by positivity) hRY))
    hB (logPoleHomogeneousField hd0 hd hα hα1 hδ hδ1 t θ0 hR hR1)
    (fun x r hr hr2 => by
      have hp1 := cut_height_ge (θ1 := θ1) t hk (hR.le.trans hr) x
      have hp2 := cut_angle_near (θ1 := θ1) t hklo (hR.le.trans hr) (by linarith : 8 * r ≤ gap) x
      have hs := hseed _ hp1 hp2
      have hc := filledNativeCorrectionC2Jet_value hd0.le hd hα1.le hδ.le hδ1.le
        (logPoleFilledCorrection hd0 hd hα hα1 hδ hδ1 t θ0 hR hR1).1
        (logPoleFilledCorrection hd0 hd hα hα1 hδ hδ1 t θ0 hR hR1).2 _ hp1
      unfold filledUnitCoordinateLift
      rw [zero_add]
      exact congrArg₂ (fun a b : ℝ => a - b) hs hc.symm)
    hdiff.1 hdiff.2
  refine htr.mono (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have h8 := mul_nonneg hC hRY
  have h9 := mul_nonneg hM hRY
  have h10 := mul_nonneg hP hRY
  nlinarith


end Steklov.Realization.Analytic
