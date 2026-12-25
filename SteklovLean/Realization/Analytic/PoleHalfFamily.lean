module

public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import SteklovLean.Realization.Analytic.PoleIdentify

@[expose] public section

/-! The monopoles of a half centre form a pole family with one side. They are built with a hole of radius `R`; as `R → 0` they
converge to the logarithmic seed minus its regular part. -/

noncomputable section
open Filter Set Topology MeasureTheory
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Interface

local instance localInstance_aa1700e5_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- `conormal_eq_sideRadial` at the two end points of a half circle; only the angular derivative is used. -/
theorem conormal_eq_sideRadial_edge {d k a t c σ S φ : ℝ} (hk : 0 < k) (hS : 0 < S) (hσ : σ = 1 ∨ σ = -1) {u : ℝ × ℝ → ℝ}
    (hφ : Real.cos φ = 0) (hu : DifferentiableAt ℝ (fun θ => u (t, θ)) (c + S * Real.sin φ)) :
    filledPhysicalCutScaledConormalTrace d k (t, c) (sideAngle σ φ : AddCircle (2 * Real.pi)) (S * k) u =
      -(k / filledDoublingScale d (sidePoint t c σ (arcPoint S φ)).1 * (S * sideRadial a t c σ u (arcPoint S φ))) := by
  have hc (r : ℝ) : filledPhysicalRadialCurve k (t, c) (sideAngle σ φ : AddCircle (2 * Real.pi)) r = (t, c + r / k * Real.sin φ) := by
    rw [curve_sideAngle k t c r hσ φ, hφ]
    simp [sidePoint]
  have hpt : sidePoint t c σ (arcPoint S φ) = (t, c + S * Real.sin φ) := by simp [sidePoint, arcPoint, hφ]
  have e0 : S * k / k = S := by field_simp
  have hin : HasDerivAt (fun r : ℝ => c + r / k * Real.sin φ) (1 / k * Real.sin φ) (S * k) :=
    (((hasDerivAt_id (S * k)).div_const k).mul_const (Real.sin φ)).const_add c
  have hu' : HasDerivAt (fun θ => u (t, θ)) (deriv (fun θ => u (t, θ)) (c + S * Real.sin φ)) (c + S * k / k * Real.sin φ) := by
    rw [e0]; exact hu.hasDerivAt
  have h2 := HasDerivAt.comp (S * k) hu' hin
  have h3 : derivWithin (fun r => u (filledPhysicalRadialCurve k (t, c) (sideAngle σ φ : AddCircle (2 * Real.pi)) r)) (Ici (S * k))
      (S * k) = deriv (fun θ => u (t, θ)) (c + S * Real.sin φ) * (1 / k * Real.sin φ) := by
    simp only [hc]
    exact h2.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici _)
  unfold filledPhysicalCutScaledConormalTrace sideRadial
  rw [hc, e0, h3, arcPoint_radius hS.le, hpt]
  change _ = -(k / _ * (S * ((σ * (S * Real.cos φ) * _ + S * Real.sin φ * deriv (fun θ => u (t, θ)) (c + S * Real.sin φ)) / S)))
  rw [hφ]
  simp only [mul_zero, zero_mul, zero_add]
  field_simp

section
variable {d δ : ℝ} (hd0 : FilledPole d) (hd : d ≤ 1 / 2) {α : ℝ≥0} (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) (hδ : 0 < δ)
  (hδ1 : δ < 1) (c : ℝ)

/-- The monopole of the half centre `(a, c)` with a hole of flat radius `S`; zero when the radius is not admissible. -/
def halfMonopoleFamily (S : ℝ) : ℝ × ℝ → ℝ := by
  classical
  exact if h : 0 < S * filledDoublingScale d (filledDoublingA d) ∧ S * filledDoublingScale d (filledDoublingA d) < 1 then
    boundaryMonopole hd0 hd hα hα1 hδ hδ1 c h.1 h.2 else 0

theorem halfMonopoleFamily_of_mem {S : ℝ} (h1 : 0 < S * filledDoublingScale d (filledDoublingA d))
    (h2 : S * filledDoublingScale d (filledDoublingA d) < 1) :
    halfMonopoleFamily hd0 hd hα hα1 hδ hδ1 c S = boundaryMonopole hd0 hd hα hα1 hδ hδ1 c h1 h2 := by
  unfold halfMonopoleFamily
  rw [dif_pos ⟨h1, h2⟩]

/-- Its limit as the hole closes. -/
def halfMonopoleLimit (p : ℝ × ℝ) : ℝ :=
  logPolePhysicalPeriodizedSeed (boundaryHeight d) c p -
    logPoleRegularValue hd0 hd hα hα1 hδ hδ1 (boundaryHeight d) c
      (halfLineRetraction (filledDoublingA d) p.1, (p.2 : AddCircle (2 * Real.pi)))

theorem tendsto_scaled_radius {k : ℝ} (hk : 0 < k) : Tendsto (fun S : ℝ => S * k) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · have h1 : Tendsto (fun S : ℝ => S * k) (𝓝 0) (𝓝 (0 * k)) := (continuous_id.mul continuous_const).tendsto 0
    rw [zero_mul] at h1
    exact h1.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with S hS using mul_pos hS hk

theorem eventually_admissible {k : ℝ} (hk : 0 < k) : ∀ᶠ S in 𝓝[>] (0 : ℝ), 0 < S ∧ 0 < S * k ∧ S * k < 1 := by
  filter_upwards [self_mem_nhdsWithin, (tendsto_scaled_radius hk).eventually (Ioo_mem_nhdsGT one_pos)] with S h1 h2
  exact ⟨h1, h2.1, h2.2⟩

theorem boundaryMonopole_sub_limit {T : ℝ} : ∃ C : ℝ, ∀ (R : ℝ) (hR : 0 < R) (hR1 : R < 1) (p : ℝ × ℝ), filledDoublingA d ≤ p.1 →
    p.1 ≤ T → |boundaryMonopole hd0 hd hα hα1 hδ hδ1 c hR hR1 p - halfMonopoleLimit hd0 hd hα hα1 hδ hδ1 c p| ≤
      C * (R * (1 + |Real.log R|) ^ 2) := by
  have hL : (boundaryHeight d).val ≤ filledDoublingT d + (filledDoublingA d - filledDoublingT d) := by
    change filledDoublingA d ≤ _
    linarith
  refine ⟨12 * logPoleRegularRate δ (filledDoublingA d - filledDoublingT d) d (boundaryHeight d).val T hα1.le, fun R hR hR1 p hp hpT => ?_⟩
  · have hv := filledNativeCorrectionC2Jet_value hd0.le hd hα1.le hδ.le hδ1.le
      (logPoleFilledCorrection hd0 hd hα hα1 hδ hδ1 (boundaryHeight d) c hR hR1.le).1
      (logPoleFilledCorrection hd0 hd hα hα1 hδ hδ1 (boundaryHeight d) c hR hR1.le).2 p hp
    rw [← logPoleCorrectionJet_of_mem hd0 hd hα hα1 hδ hδ1 (boundaryHeight d) c hR hR1.le] at hv
    have h := abs_logPoleCorrectionJet_sub_regularValue_le hd0 hd hα hα1 hδ hδ1 (boundaryHeight d) c rfl hL (b := T)
      (halfLineRetraction (filledDoublingA d) p.1, (p.2 : AddCircle (2 * Real.pi)))
      ((halfLineRetraction_eq hp).trans_le hpT) hR hR1.le
    rw [hv, abs_sub_comm] at h
    refine le_trans (le_of_eq (congrArg abs ?_)) h
    change logPolePhysicalPeriodizedSeed (boundaryHeight d) c p - _ - (logPolePhysicalPeriodizedSeed (boundaryHeight d) c p - _) = _
    exact sub_sub_sub_cancel_left _ _ _

theorem halfMonopoleFamily_limit (T ε : ℝ) (hε : 0 < ε) : ∀ᶠ S in 𝓝[>] (0 : ℝ), ∀ p : ℝ × ℝ, filledDoublingA d ≤ p.1 → p.1 ≤ T →
    |halfMonopoleFamily hd0 hd hα hα1 hδ hδ1 c S p - halfMonopoleLimit hd0 hd hα hα1 hδ hδ1 c p| ≤ ε := by
  have hk := boundaryScale_pos hd0 hd
  obtain ⟨C, hC⟩ := boundaryMonopole_sub_limit hd0 hd hα hα1 hδ hδ1 c (T := T)
  have h1 := ((tendsto_radius_mul_log_pow 2).comp (tendsto_scaled_radius hk)).const_mul C
  rw [mul_zero] at h1
  filter_upwards [eventually_admissible hk, h1.eventually (gt_mem_nhds hε)] with S h2 h3 p hp hpT
  rw [halfMonopoleFamily_of_mem hd0 hd hα hα1 hδ hδ1 c h2.2.1 h2.2.2]
  exact (hC _ h2.2.1 h2.2.2 p hp hpT).trans h3.le

theorem outside_of_holeDist {S : ℝ} {p : ℝ × ℝ} (h : S ≤ holeDist (filledDoublingA d) c p) (hk : 0 < filledDoublingScale d (filledDoublingA d))
    (n : ℤ) : S * filledDoublingScale d (filledDoublingA d) ≤ ‖(⟨filledDoublingScale d (filledDoublingA d) * (p.1 - filledDoublingA d),
      filledDoublingScale d (filledDoublingA d) * (p.2 - c)⟩ : ℂ) +
      (((n : ℝ) * (2 * Real.pi * filledDoublingScale d (filledDoublingA d)) : ℝ) : ℂ) * Complex.I‖ := by
  refine le_trans ?_ (image_norm_ge hk p n)
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left h hk.le

theorem halfMonopoleFamily_regular : ∀ᶠ S in 𝓝[>] (0 : ℝ), ∀ p : ℝ × ℝ, filledDoublingA d ≤ p.1 →
    S ≤ holeDist (filledDoublingA d) c p → RegularAt (filledDoublingA d) (halfMonopoleFamily hd0 hd hα hα1 hδ hδ1 c S) p := by
  have hk := boundaryScale_pos hd0 hd
  filter_upwards [eventually_admissible hk] with S h2 p hp h
  rw [halfMonopoleFamily_of_mem hd0 hd hα hα1 hδ hδ1 c h2.2.1 h2.2.2]
  exact logPoleHomogeneousField_regularAt hd0 hd hα hα1 hδ hδ1 (boundaryHeight d) rfl c h2.2.1 h2.2.2.le hp
    (outside_of_holeDist c h hk)

theorem halfMonopoleFamily_own_points {ε : ℝ} (hε : 0 < ε) : ∀ᶠ S in 𝓝[>] (0 : ℝ), ∀ φ ∈ Icc (-(Real.pi / 2)) (Real.pi / 2),
    |halfMonopoleFamily hd0 hd hα hα1 hδ hδ1 c S (sidePoint (filledDoublingA d) c 1 (arcPoint S φ)) -
      (Real.log (S * filledDoublingScale d (filledDoublingA d)) + logPoleOwnConstant hd0 hd hα hα1 hδ hδ1 (boundaryHeight d) c)| ≤ ε ∧
    |S * sideRadial (filledDoublingA d) (filledDoublingA d) c 1 (halfMonopoleFamily hd0 hd hα hα1 hδ hδ1 c S) (arcPoint S φ) - 1| ≤ ε := by
  let a := filledDoublingA d
  let k := filledDoublingScale d a
  have hk : 0 < k := boundaryScale_pos hd0 hd
  have hkc : Continuous (filledDoublingScale d) := by
    unfold filledDoublingScale
    fun_prop
  let e := min (1 / 2) (ε / 4)
  have he : 0 < e := lt_min (by norm_num) (by positivity)
  have he1 : e ≤ 1 / 2 := min_le_left _ _
  have he2 : e ≤ ε / 4 := min_le_right _ _
  have hL : (boundaryHeight d).val ≤ filledDoublingT d + (filledDoublingA d - filledDoublingT d) := by
    change filledDoublingA d ≤ _
    linarith
  let M (R : ℝ) := (256 * (1 + 2 * Real.exp 2) + 1) *
    (logPoleTraceConstant δ (filledDoublingA d - filledDoublingT d) d (boundaryHeight d).val hα1.le * (R * (1 + |Real.log R|) ^ 3)) +
      64 * (1 + 2 * Real.exp 2) * R
  have hM : ∀ᶠ S in 𝓝[>] (0 : ℝ), M (S * k) < e := by
    have h1 := (((tendsto_radius_mul_log_pow 3).comp (tendsto_scaled_radius hk)).const_mul
      (logPoleTraceConstant δ (filledDoublingA d - filledDoublingT d) d (boundaryHeight d).val hα1.le)).const_mul
        (256 * (1 + 2 * Real.exp 2) + 1)
    have h2 := ((tendsto_scaled_radius hk).mono_right nhdsWithin_le_nhds).const_mul (64 * (1 + 2 * Real.exp 2))
    have h3 := h1.add h2
    rw [mul_zero, mul_zero, mul_zero, add_zero] at h3
    exact h3.eventually (gt_mem_nhds he)
  obtain ⟨η, hη, hηb⟩ := Metric.continuousAt_iff.mp (hkc.continuousAt (x := a)) (e * k) (by positivity)
  filter_upwards [hM, eventually_admissible hk, Ioo_mem_nhdsGT hη, Ioo_mem_nhdsGT one_pos,
    halfMonopoleFamily_regular hd0 hd hα hα1 hδ hδ1 c] with S b1 b2 b3 b4 b5 φ hφ
  have hS : 0 < S := b2.1
  have hSk : S * k / k = S := by field_simp
  have htr := logPoleHomogeneousField_own_traces hd0 hd hα hα1 hδ hδ1 (boundaryHeight d) c rfl hL b2.2.1 b2.2.2
  change HalfCutNeumannTraces α d a c (S * k) (boundaryMonopole hd0 hd hα hα1 hδ hδ1 c b2.2.1 b2.2.2) _ _ (M (S * k)) at htr
  rw [← halfMonopoleFamily_of_mem hd0 hd hα hα1 hδ hδ1 c b2.2.1 b2.2.2] at htr
  obtain ⟨V, W, -, hVW, h⟩ := htr
  obtain ⟨h1, h2⟩ := h ⟨φ, hφ⟩
  have hVW' : ‖V‖ + ‖W‖ < e := hVW.trans_lt b1
  have hV : |V.val.1 ⟨φ, hφ⟩| ≤ e :=
    ((V.val.1.norm_coe_le_norm ⟨φ, hφ⟩).trans (norm_fst_le V.val)).trans (by change ‖V‖ ≤ e; linarith [norm_nonneg W])
  have hW : |W.val.1 ⟨φ, hφ⟩| ≤ e :=
    ((W.val.1.norm_coe_le_norm ⟨φ, hφ⟩).trans (norm_fst_le W.val)).trans (by change ‖W‖ ≤ e; linarith [norm_nonneg V])
  have eφ : sideAngle 1 φ = φ := by simp [sideAngle]
  have hcos := Real.cos_nonneg_of_mem_Icc hφ
  have hpa : a ≤ (sidePoint a c 1 (arcPoint S φ)).1 := by
    change a ≤ a + 1 * (S * Real.cos φ)
    linarith [mul_nonneg hS.le hcos]
  have hdist : holeDist a c (sidePoint a c 1 (arcPoint S φ)) = S := by
    have hs : IsHoleSides a a S ({1} : Finset ℝ) := Or.inl ⟨rfl, rfl⟩
    have hz : arcPoint S φ ∈ halfAnnulus S S :=
      ⟨mul_nonneg hS.le hcos, (arcPoint_radius hS.le φ).ge, (arcPoint_radius hS.le φ).le⟩
    have h3 := (hs.point (c := c) (by linarith [b4.2, Real.pi_gt_three]) (Finset.mem_singleton_self 1) hz).2
    rwa [arcPoint_radius hS.le] at h3
  have hreg := b5 _ hpa hdist.ge
  refine ⟨?_, ?_⟩
  · have hq : filledPhysicalRadialCurve k (a, c) (φ : AddCircle (2 * Real.pi)) (S * k) = sidePoint a c 1 (arcPoint S φ) := by
      have := curve_sideAngle k a c (S * k) (Or.inl rfl : (1 : ℝ) = 1 ∨ (1 : ℝ) = -1) φ
      rw [eφ, hSk] at this
      exact this
    have h1' := (congrArg (halfMonopoleFamily hd0 hd hα hα1 hδ hδ1 c S) hq).symm.trans h1
    rw [h1', add_sub_cancel_left]
    exact hV.trans (he2.trans (by linarith))
  · have hcon : filledPhysicalCutScaledConormalTrace d k (a, c) (sideAngle 1 φ : AddCircle (2 * Real.pi)) (S * k)
        (halfMonopoleFamily hd0 hd hα hα1 hδ hδ1 c S) = -(k / filledDoublingScale d (sidePoint a c 1 (arcPoint S φ)).1 *
          (S * sideRadial a a c 1 (halfMonopoleFamily hd0 hd hα hα1 hδ hδ1 c S) (arcPoint S φ))) := by
      rcases hcos.eq_or_lt with h0 | h0
      · refine conormal_eq_sideRadial_edge hk hS (Or.inl rfl) h0.symm ?_
        have h3 := (hreg.lines.self_of_nhdsWithin hpa).2
        have e3 : sidePoint a c 1 (arcPoint S φ) = (a, c + S * Real.sin φ) := by simp [sidePoint, arcPoint, ← h0]
        rw [e3] at h3
        exact h3
      · refine conormal_eq_sideRadial hk hS (Or.inl rfl) hpa (hreg.interior ?_)
        change a < a + 1 * (S * Real.cos φ)
        linarith [mul_pos hS h0]
    rw [eφ] at hcon
    have h2' := hcon.symm.trans h2
    have hl : |filledDoublingScale d (sidePoint a c 1 (arcPoint S φ)).1 - k| ≤ e * k := by
      refine (hηb ?_).le
      rw [Real.dist_eq]
      change |a + 1 * (S * Real.cos φ) - a| < η
      rw [add_sub_cancel_left, one_mul, abs_of_nonneg (mul_nonneg hS.le hcos)]
      exact (mul_le_of_le_one_right hS.le (Real.cos_le_one φ)).trans_lt b3.2
    have hlp : 0 < filledDoublingScale d (sidePoint a c 1 (arcPoint S φ)).1 := filledDoublingScale_pos hd0.le hd hpa
    exact (radial_close hk hlp he.le he1 hl hW (by linarith [h2'])).trans (by linarith)

theorem halfMonopoleFamily_neumann : ∀ᶠ S in 𝓝[>] (0 : ℝ), ∀ θ, S ≤ holeDist (filledDoublingA d) c (filledDoublingA d, θ) →
    radialD (filledDoublingA d) (halfMonopoleFamily hd0 hd hα hα1 hδ hδ1 c S) (filledDoublingA d, θ) = 0 := by
  have hk := boundaryScale_pos hd0 hd
  filter_upwards [eventually_admissible hk] with S b θ hθ
  rw [halfMonopoleFamily_of_mem hd0 hd hα hα1 hδ hδ1 c b.2.1 b.2.2]
  have hc : 0 < filledDoublingC d := filledDoublingC_pos hd
  have h := logPoleHomogeneousField_physical_neumann_closed hd0 hd hα hα1 hδ hδ1 b.2.1 b.2.2.le c θ (fun n => by
    refine (outside_of_holeDist c hθ hk n).trans (le_of_eq ?_)
    have he : (⟨filledDoublingScale d (filledDoublingA d) * (filledDoublingA d - filledDoublingA d),
        filledDoublingScale d (filledDoublingA d) * (θ - c)⟩ : ℂ) +
        (((n : ℝ) * (2 * Real.pi * filledDoublingScale d (filledDoublingA d)) : ℝ) : ℂ) * Complex.I =
        ((filledDoublingScale d (filledDoublingA d) * (θ + n * (2 * Real.pi) - c) : ℝ) : ℂ) * Complex.I := by
      apply Complex.ext
      · simp
      · simp
        ring
    refine (congrArg norm he).trans ?_
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs])
  have hl : HasDerivAt (fun s : ℝ => filledDoublingC d * (s - filledDoublingA d)) (filledDoublingC d) (filledDoublingA d) := by
    simpa using ((hasDerivAt_id (filledDoublingA d)).sub_const (filledDoublingA d)).const_mul (filledDoublingC d)
  have h' : HasDerivWithinAt (fun s => logPoleHomogeneousField hd0 hd hα hα1 hδ hδ1 (boundaryHeight d) c b.2.1 b.2.2.le
      (filledDoublingA d + s / filledDoublingC d, θ)) 0 (Ici 0) (filledDoublingC d * (filledDoublingA d - filledDoublingA d)) := by
    rw [sub_self, mul_zero]
    exact h
  have h2 := h'.comp (filledDoublingA d) hl.hasDerivWithinAt
    (fun s (hs : filledDoublingA d ≤ s) => mul_nonneg hc.le (sub_nonneg.mpr hs))
  rw [zero_mul] at h2
  have h3 : HasDerivWithinAt (fun s => boundaryMonopole hd0 hd hα hα1 hδ hδ1 c b.2.1 b.2.2 (s, θ)) 0 (Ici (filledDoublingA d))
      (filledDoublingA d) := by
    refine h2.congr (fun s _ => ?_) ?_ <;>
    · change _ = logPoleHomogeneousField hd0 hd hα hα1 hδ hδ1 (boundaryHeight d) c b.2.1 b.2.2.le
        (filledDoublingA d + filledDoublingC d * (_ - filledDoublingA d) / filledDoublingC d, θ)
      rw [mul_div_cancel_left₀ _ hc.ne', add_sub_cancel]
  exact h3.derivWithin (uniqueDiffOn_Ici _ _ self_mem_Ici)

/-- **The monopoles of a half centre form a pole family with one side.** -/
theorem halfMonopoleFamily_isPoleFamily : IsPoleFamily hd0.le hd (filledDoublingA d) c {1}
    (halfMonopoleFamily hd0 hd hα hα1 hδ hδ1 c) (halfMonopoleLimit hd0 hd hα hα1 hδ hδ1 c) := by
  have hk := boundaryScale_pos hd0 hd
  have hadm := eventually_admissible hk
  have hper (S t θ : ℝ) : halfMonopoleFamily hd0 hd hα hα1 hδ hδ1 c S (t, θ + 2 * Real.pi) =
      halfMonopoleFamily hd0 hd hα hα1 hδ hδ1 c S (t, θ) := by
    by_cases h : 0 < S * filledDoublingScale d (filledDoublingA d) ∧ S * filledDoublingScale d (filledDoublingA d) < 1
    · rw [halfMonopoleFamily_of_mem hd0 hd hα hα1 hδ hδ1 c h.1 h.2]
      exact logPoleHomogeneousField_periodic hd0 hd hα hα1 hδ hδ1 (boundaryHeight d) c h.1 h.2.le t θ
    · unfold halfMonopoleFamily
      rw [dif_neg h]
      rfl
  have hreg := halfMonopoleFamily_regular hd0 hd hα hα1 hδ hδ1 c
  refine ⟨hreg, ?_, halfMonopoleFamily_neumann hd0 hd hα hα1 hδ hδ1 c, Eventually.of_forall hper, ⟨filledDoublingA d + 4, ?_⟩, ?_,
    fun r T ε _ hε => (halfMonopoleFamily_limit hd0 hd hα hα1 hδ hδ1 c T ε hε).mono fun S h p hp hpT _ => h p hp hpT, ?_, ?_⟩
  · filter_upwards [hadm] with S b p hp h
    rw [halfMonopoleFamily_of_mem hd0 hd hα hα1 hδ hδ1 c b.2.1 b.2.2]
    exact (logPoleHomogeneousField_boundaryCentre_native hd0 hd hα hα1 hδ hδ1 (boundaryHeight d) ⟨p.1, hp.le⟩ c p.2 b.2.1 b.2.2.le
      rfl hp (outside_of_holeDist c h hk)).2
  · filter_upwards [hadm] with S b
    rw [halfMonopoleFamily_of_mem hd0 hd hα hα1 hδ hδ1 c b.2.1 b.2.2]
    exact boundaryMonopole_bound hd0 hd hα hα1 hδ hδ1 c b.2.1 b.2.2
  · intro σ hσ ε hε
    rw [Finset.mem_singleton] at hσ
    subst hσ
    let K := logPoleOwnConstant hd0 hd hα hα1 hδ hδ1 (boundaryHeight d) c
    have hsmall : Tendsto (fun S : ℝ => S * (1 + |Real.log S|) ^ 1 +
        S * (|Real.log (filledDoublingScale d (filledDoublingA d))| + |K| + 1)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have h1 : Tendsto (fun S : ℝ => S * (|Real.log (filledDoublingScale d (filledDoublingA d))| + |K| + 1)) (𝓝[>] (0 : ℝ))
          (𝓝 (0 * _)) := ((continuous_id.mul continuous_const).tendsto 0).mono_left nhdsWithin_le_nhds
      rw [zero_mul] at h1
      simpa using (tendsto_radius_mul_log_pow 1).add h1
    filter_upwards [halfMonopoleFamily_own_points hd0 hd hα hα1 hδ hδ1 c (lt_min one_pos hε), hsmall.eventually (gt_mem_nhds hε),
      self_mem_nhdsWithin] with S h1 h2 hS φ hφ
    have hS : 0 < S := hS
    obtain ⟨g1, g2⟩ := h1 φ hφ
    refine ⟨?_, g2.trans (min_le_right _ _)⟩
    have g3 := g1.trans (min_le_left _ _)
    rw [Real.log_mul hS.ne' hk.ne'] at g3
    have g4 : |halfMonopoleFamily hd0 hd hα hα1 hδ hδ1 c S (sidePoint (filledDoublingA d) c 1 (arcPoint S φ))| ≤
        1 + (|Real.log S| + |Real.log (filledDoublingScale d (filledDoublingA d))| + |K|) := by
      have t1 := abs_sub_abs_le_abs_sub (halfMonopoleFamily hd0 hd hα hα1 hδ hδ1 c S (sidePoint (filledDoublingA d) c 1 (arcPoint S φ)))
        (Real.log S + Real.log (filledDoublingScale d (filledDoublingA d)) + K)
      have t2 := abs_add_three (Real.log S) (Real.log (filledDoublingScale d (filledDoublingA d))) K
      linarith
    rw [abs_mul, abs_of_pos hS]
    refine (mul_le_mul_of_nonneg_left g4 hS.le).trans (le_trans ?_ h2.le)
    nlinarith
  · intro t θ
    unfold halfMonopoleLimit
    refine congrArg₂ (· - ·) (physicalCentrePeriodization_angular_periodic _ _ _ t θ) ?_
    simp only [AddCircle.coe_add_period]
  · intro p hp hpc
    refine continuousWithinAt_of_locally_uniform_approx_of_continuousWithinAt hp fun U hU => ?_
    obtain ⟨ε, hε, hεU⟩ := Metric.mem_uniformity_dist.mp hU
    have hsm : ∀ᶠ S in 𝓝[>] (0 : ℝ), S ∈ Ioo 0 (holeDist (filledDoublingA d) c p) := Ioo_mem_nhdsGT hpc
    obtain ⟨S, h1, h2, h3⟩ := ((halfMonopoleFamily_limit hd0 hd hα hα1 hδ hδ1 c (p.1 + 1) (ε / 2) (by positivity)).and
      (hreg.and hsm)).exists
    refine ⟨{q | filledDoublingA d ≤ q.1 ∧ q.1 < p.1 + 1}, ?_, halfMonopoleFamily hd0 hd hα hα1 hδ hδ1 c S,
      (h2 p hp h3.2.le).value, fun q hq => hεU ?_⟩
    · exact inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds
        (continuous_fst.continuousAt.eventually (gt_mem_nhds (by linarith : p.1 < p.1 + 1))))
    · rw [dist_comm, Real.dist_eq]
      exact (h1 q hq.1 hq.2.le).trans_lt (by linarith)

end

end Steklov.Realization.Analytic
