module

public import SteklovLean.Realization.Analytic.FilledFarSourceBound
public import SteklovLean.Realization.Analytic.HalfCorrectionAnnulusSchauder

@[expose] public section

/-! For lem:lift: the `C^{2,α}` estimate for the correction of the canonical lift from a half centre,
around every other point of the sheet. At distance `≥ 2ρ + e^{-a}` from the half centre all bounds are
polynomial in `ρ⁻¹`, in `k(s + 1)` and in the logarithm of `R`. Together with
`halfCorrection_annulus_schauder` this covers the compact part of the sheet. -/

noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set
local instance localInstance_d86144fb_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

section
variable {d : ℝ} {α : ℝ≥0} (hd0 : FilledRange d) (hd : d ≤ 1 / 2) (t0 : Ici (filledDoublingA d))
  (hcentre : t0.val = filledDoublingA d) (θ0 : ℝ)

include hd0 hd hcentre in
/-- The strip bound for the source of the correction around a point away from the half centre. -/
theorem periodizedSource_far_strip_bound (hα1 : (α : ℝ) ≤ 1) {R M ρ : ℝ} (hR : 0 < R) (q : Source ℂ α)
    (hzero : ∀ z : ℂ, 2 ≤ ‖z‖ → values q z = 0)
    (hglob : R ^ 2 * sourceScaledHolderNorm R q ≤ M)
    (hann : ∀ s : Icc R 1, sourceScaledHolderNorm s.val (s.val ^ 2 • sourceRestriction
      {z : ℂ | z ∈ filledDoublingComplexEndDomain d (filledDoublingScale d t0.val) (t0.val, θ0) ∧
        s.val ≤ ‖z‖ ∧ ‖z‖ ≤ 2 * s.val} q) ≤ M)
    (hM : 0 ≤ M) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (g : FilledCylinderSource (filledDoublingA d) α)
    (hg : ∀ p, values g p = filledDoublingScale d p.1.val ^ 2 * filledPhysicalPeriodizedForcing t0 θ0 q p)
    {a : ℝ} (ha : 0 ≤ a) (s : Ici (filledDoublingA d)) (θ : ℝ)
    (hfar : 2 * ρ + Real.exp (-a) ≤ dist ((s, (θ : AddCircle (2 * Real.pi))) :
      FilledCylinder (filledDoublingA d)) (t0, (θ0 : AddCircle (2 * Real.pi)))) (l l' : ℝ) :
    ‖sourceRestriction (filledRadialStrip a l l') (sourceProduct (logPolarSquare ha hα1)
      (centrePull (filledDoublingA d) s.val θ ha g))‖ ≤
      41472 * (filledDoublingScale d (s.val + 1) ^ 2 * (M / (ρ ^ 2 * ρ ^ (α : ℝ)))) := by
  set W := filledDoublingScale d (s.val + 1) with hW
  set C := M / (ρ ^ 2 * ρ ^ (α : ℝ)) with hC
  have hρα : 0 < ρ ^ (α : ℝ) := Real.rpow_pos_of_pos hρ _
  have hC0 : 0 ≤ C := by positivity
  have hMC : M / ρ ^ 2 ≤ C := by
    refine div_le_div_of_nonneg_left hM (by positivity) ?_
    exact mul_le_of_le_one_right (by positivity) (Real.rpow_le_one hρ.le hρ1 α.coe_nonneg)
  have ha1 : Real.exp (-a) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  let c : FilledCylinder (filledDoublingA d) := (s, (θ : AddCircle (2 * Real.pi)))
  let D : Set (FilledCylinder (filledDoublingA d)) := {p | dist p c ≤ Real.exp (-a)}
  have hDt {p : FilledCylinder (filledDoublingA d)} (hp : p ∈ D) : p.1.val ≤ s.val + 1 := by
    have h1 : |p.1.val - s.val| ≤ dist p c := by
      rw [Prod.dist_eq, Subtype.dist_eq, Real.dist_eq]; exact le_max_left _ _
    have h2 : dist p c ≤ Real.exp (-a) := hp
    linarith [le_abs_self (p.1.val - s.val)]
  have hDf {p : FilledCylinder (filledDoublingA d)} (hp : p ∈ D) :
      2 * ρ ≤ dist p (t0, (θ0 : AddCircle (2 * Real.pi))) := by
    have h1 : dist p c ≤ Real.exp (-a) := hp
    have h2 := dist_triangle c p (t0, (θ0 : AddCircle (2 * Real.pi)))
    rw [dist_comm c p] at h2
    linarith
  have hpull : ‖centrePull (filledDoublingA d) s.val θ ha g‖ ≤ 6 * (24 * (W ^ 2 * C)) := by
    refine norm_centrePull_le_on hα1 s.val θ ha g (by positivity) D
      (fun p => dist_centreFoldMap_le s.val θ s.property ha p) (fun p hp => ?_) (fun p hp p' hp' => ?_)
    · obtain ⟨b1, -⟩ := periodizedResidual_far_bounds hd0 hd t0 hcentre θ0 hα1 hR q hzero hglob hann hM hρ
        hρ1 (hDf hp) (hDf hp)
      obtain ⟨k1, -⟩ := filledDoublingScale_sq_bounds hd0 hd p.1.property (hDt hp) p.1.property (hDt hp)
      rw [hg, abs_mul, abs_of_nonneg (sq_nonneg _)]
      calc _ ≤ W ^ 2 * (3 * C) := mul_le_mul k1 (b1.trans (by linarith)) (abs_nonneg _) (sq_nonneg _)
        _ ≤ _ := by nlinarith [mul_nonneg (sq_nonneg W) hC0]
    · obtain ⟨b1, b2⟩ := periodizedResidual_far_bounds hd0 hd t0 hcentre θ0 hα1 hR q hzero hglob hann hM hρ
        hρ1 (hDf hp) (hDf hp')
      obtain ⟨-, k2⟩ := filledDoublingScale_sq_bounds hd0 hd p.1.property (hDt hp) p'.1.property (hDt hp')
      obtain ⟨k1, -⟩ := filledDoublingScale_sq_bounds hd0 hd p'.1.property (hDt hp') p'.1.property (hDt hp')
      set δ := dist p p' with hδ
      have hδ0 : 0 ≤ δ := dist_nonneg
      have hδ2 : δ ≤ 2 := by
        have h1 : dist p c ≤ Real.exp (-a) := hp
        have h2 : dist p' c ≤ Real.exp (-a) := hp'
        have h3 := dist_triangle_right p p' c
        linarith
      have hδα : δ ≤ 2 * δ ^ (α : ℝ) := by
        have h1 : δ / 2 ≤ (δ / 2) ^ (α : ℝ) := by
          simpa only [Real.rpow_one] using
            Real.rpow_le_rpow_of_exponent_ge' (by positivity) (by linarith) α.coe_nonneg hα1
        have h2 : (δ / 2) ^ (α : ℝ) ≤ δ ^ (α : ℝ) :=
          Real.rpow_le_rpow (by positivity) (by linarith) α.coe_nonneg
        linarith
      have ht : |p.1.val - p'.1.val| ≤ δ := by
        rw [hδ, Prod.dist_eq, Subtype.dist_eq, Real.dist_eq]; exact le_max_left _ _
      rw [hg, hg]
      set u := filledDoublingScale d p.1.val ^ 2
      set u' := filledDoublingScale d p'.1.val ^ 2 with hu'
      set P := filledPhysicalPeriodizedForcing t0 θ0 q p
      set P' := filledPhysicalPeriodizedForcing t0 θ0 q p'
      have e : u * P - u' * P' = (u - u') * P + u' * (P - P') := by ring
      rw [e]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg _ : 0 ≤ u')]
      have t1 : |u - u'| * |P| ≤ 2 * W ^ 2 * (2 * δ ^ (α : ℝ)) * (3 * C) := by
        refine mul_le_mul (k2.trans ?_) (b1.trans (by linarith)) (abs_nonneg _) (by positivity)
        exact mul_le_mul_of_nonneg_left (ht.trans hδα) (by positivity)
      have t2 : u' * |P - P'| ≤ W ^ 2 * (12 * C * δ ^ (α : ℝ)) :=
        mul_le_mul k1 b2 (abs_nonneg _) (sq_nonneg _)
      calc _ ≤ 2 * W ^ 2 * (2 * δ ^ (α : ℝ)) * (3 * C) + W ^ 2 * (12 * C * δ ^ (α : ℝ)) :=
            add_le_add t1 t2
        _ = _ := by ring
  exact (norm_strip_square_centrePull_le hα1 s.val θ ha g hpull l l').trans_eq (by ring)

end

/-- **The correction of the canonical lift around every point away from its half centre.** `T` bounds the
gradient constant `4P (1 + |log R|)²` at height `s + 1` and the source, which is polynomial in `ρ⁻¹`; `K`
bounds the crude norm. In log-polar coordinates around `(s, θ)` the unit `C^{2,α}` size of the correction
at `-log r ≥ a + 5k`, `α^k log (K/T) ≤ 1`, is at most `Λ T`, and `Λ` depends only on `α`. -/
theorem halfCorrection_far_schauder {α : ℝ≥0} (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) :
    ∃ Λ : ℝ, 1 ≤ Λ ∧ ∀ {d δ R L ρ a : ℝ} (hd0 : FilledPole d) (hd : d ≤ 1 / 2) (t : Ici (filledDoublingA d))
      (θ0 : ℝ) (hcentre : t.val = filledDoublingA d) (hR : 0 < R) (hR1 : R ≤ 1) (hδ : 0 < δ)
      (hδ1 : δ < 1), t.val ≤ filledDoublingT d + L → 0 < ρ → ρ ≤ 1 → ∀ (ha : 0 ≤ a)
      (s : Ici (filledDoublingA d)) (θ : ℝ),
      2 * ρ + Real.exp (-a) ≤ dist ((s, (θ : AddCircle (2 * Real.pi))) :
        FilledCylinder (filledDoublingA d)) (t, (θ0 : AddCircle (2 * Real.pi))) →
      ∀ (f : CircleMeanZeroC2Jet α) {T K : ℝ},
      let J := halfCorrectionJet hd0 hd t θ0 hcentre hR hR1 hα hα1 hδ hδ1 f
      let hB := halfCorrectionJet_neumann hd0 hd t θ0 hcentre hR hR1 hα hα1 hδ hδ1 f
      0 < T → T ≤ K →
      4 * holeGlobalNativeStripLogRateConstant α δ L d t.val (s.val + 1) ‖f‖ *
        (1 + |Real.log R|) ^ 2 ≤ T →
      41472 * (filledDoublingScale d (s.val + 1) ^ 2 *
        ((holeResidualSharpCompactConstant α + holeGlobalMetricResidualConstant α) * R * ‖f‖ /
          (ρ ^ 2 * ρ ^ (α : ℝ)))) ≤ T →
      129600 * (128 * filledOmegaC2JetBound * (filledCorrectionPolynomialConstant α δ L * (1 / |d|) ^ 41 *
        ((holeResidualSharpCompactConstant α / R) * ‖f‖) / R ^ (α : ℝ))) ≤ K →
      ∀ k : ℕ, (α : ℝ) ^ k * Real.log (K / T) ≤ 1 →
      ∀ x : Ici a, a + 5 * (k : ℝ) ≤ x.val → ∀ φ : ℝ,
        filledUnitC2Size ((reflectedDiskJet hα J hB s.val θ a).jet ha hα1.le) x φ ≤ Λ * T := by
  obtain ⟨Λ, hΛ, h⟩ := nativeCorrection_centre_schauder hα hα1
  refine ⟨Λ, hΛ, ?_⟩
  intro d δ R L ρ a hd0 hd t θ0 hcentre hR hR1 hδ hδ1 ht hρ hρ1 ha s θ hfar f T K J hB hT hTK hP hS hK
    k hk x hx φ
  have hb := halfCorrectionJet_first_bounds hd0 hd t θ0 hcentre hR hR1 hα hα1 hδ hδ1 ht f (s.val + 1)
  have hP0 := holeGlobalNativeStripLogRateConstant_nonneg α δ L d t.val (s.val + 1) ‖f‖
  set P := holeGlobalNativeStripLogRateConstant α δ L d t.val (s.val + 1) ‖f‖ with hPdef
  have h0 : P * R * (1 + |Real.log R|) ^ 2 ≤ T := by
    refine le_trans ?_ hP
    have h1 : 0 ≤ P * (1 + |Real.log R|) ^ 2 := by positivity
    nlinarith
  have hq := halfBoundaryResidualCLM_spec hd0.le hd t θ0 hcentre hR hR1 hα hα1 f
  have hc := halfBoundaryCorrectionCLM_spec hd0 hd t θ0 hcentre hR hR1 hα hα1 hδ hδ1 f
  have hcut := cut_scale_arithmetic hR (holeResidualSharpCompactConstant_nonneg hα)
    (holeGlobalMetricResidualConstant_nonneg hα) (norm_nonneg f) hq.2.2.2.2.2.1
  have hM0 : 0 ≤ (holeResidualSharpCompactConstant α + holeGlobalMetricResidualConstant α) * R * ‖f‖ :=
    mul_nonneg (mul_nonneg (add_nonneg (holeResidualSharpCompactConstant_nonneg hα)
      (holeGlobalMetricResidualConstant_nonneg hα)) hR.le) (norm_nonneg f)
  refine h hd0.le hd hδ.le hδ1.le _ _ hc.2.1 s.val θ s.property ha hT hTK
    ((mul_le_mul_of_nonneg_left (norm_halfCorrectionJet_le hd0 hd t θ0 hcentre hR hR1 hα hα1 hδ hδ1 ht f)
      (by norm_num)).trans hK)
    (fun p hp => (hb p hp).1.trans h0) (fun p hp => (hb p hp).2.1.trans hP)
    (fun p hp => (hb p hp).2.2.trans hP) (fun x _ => ?_) k hk x hx φ
  exact (periodizedSource_far_strip_bound hd0.le hd t hcentre θ0 hα1.le hR
    (halfBoundaryCompactResidualCLM hd0 hd t θ0 hcentre hR hR1 hα hα1 f).val hq.2.2.2.2.2.2.2.2 hcut.1
    (fun s => (hq.2.2.2.2.2.2.2.1 s).trans hcut.2) hM0 hρ hρ1 _
    (nativeCorrectionSource_values hd0.le hd hα1.le hδ.le hδ1.le _ _ _ hc.1) ha s θ hfar _ _).trans hS


end Steklov.Realization.Analytic
