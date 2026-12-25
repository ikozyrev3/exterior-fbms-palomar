module

public import SteklovLean.Realization.Analytic.FullPoleTraces

@[expose] public section

/-! **(eq:monopole) for a full centre at the half cuts**: the monopole is its value at the half centre, and its conormal
derivative is zero, up to `O(R)` times the size of the source. -/

noncomputable section
open scoped NNReal Topology
namespace Steklov.Realization.Analytic
open Holder Neck Set Filter
local instance localInstance_30d15b68_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

theorem HalfCutNeumannTraces.smul_congr {α : ℝ≥0} {d t1 θ1 S M b : ℝ} {u p : ℝ × ℝ → ℝ} {v w : NeckHalfAngle → ℝ}
    (h : HalfCutNeumannTraces α d t1 θ1 S u v w M) (he : ∀ x : NeckHalfAngle, ∀ᶠ q in 𝓝 (filledPhysicalRadialCurve
      (filledDoublingScale d t1) (t1, θ1) (x.val : AddCircle (2 * Real.pi)) S), p q = b * u q) :
    HalfCutNeumannTraces α d t1 θ1 S p (fun x => b * v x) (fun x => b * w x) (|b| * M) := by
  obtain ⟨V, W, h0, h1, h2⟩ := h
  refine ⟨b • V, b • W, Submodule.smul_mem _ b h0, ?_, fun x => ⟨?_, ?_⟩⟩
  · rw [norm_smul, norm_smul, Real.norm_eq_abs, ← mul_add]
    exact mul_le_mul_of_nonneg_left h1 (abs_nonneg b)
  · refine (he x).self_of_nhds.trans ?_
    rw [(h2 x).1]
    change _ = b * v x + b * V.val.1 x
    ring
  · have hc : Continuous (filledPhysicalRadialCurve (filledDoublingScale d t1) (t1, θ1) (x.val : AddCircle (2 * Real.pi))) :=
      (contDiff_filledPhysicalRadialCurve _ _ _).continuous
    have h3 : (fun r => p (filledPhysicalRadialCurve (filledDoublingScale d t1) (t1, θ1) (x.val : AddCircle (2 * Real.pi)) r))
        =ᶠ[𝓝 S] fun r => b * u (filledPhysicalRadialCurve (filledDoublingScale d t1) (t1, θ1)
          (x.val : AddCircle (2 * Real.pi)) r) := hc.continuousAt.eventually (he x)
    have h4 := (h2 x).2
    unfold filledPhysicalCutScaledConormalTrace at h4 ⊢
    rw [(h3.filter_mono nhdsWithin_le_nhds).derivWithin_eq h3.self_of_nhds, derivWithin_const_mul_field]
    change _ = b * w x + b * W.val.1 x
    rw [← mul_add, ← h4]
    ring

/-- The constant in the errors at the half cuts. -/
def halfCutJetConstant : ℝ := (256 * (1 + 2 * Real.exp 2) + 1) * (320 * (512 * 410))

theorem halfCutJetConstant_pos : 0 < halfCutJetConstant := by unfold halfCutJetConstant; positivity

section
variable {d δ : ℝ} {α : ℝ≥0}

/-- On a half cut the traces of the solution of lem:filled are its value at the centre and zero, up to `O(R)`. -/
theorem farSourceField_half_traces (hd0 : FilledPole d) (hd : d ≤ 1 / 2) (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) (hδ : 0 < δ)
    (hδ1 : δ < 1) (G : FilledCylinderSource (filledDoublingA d) α) (t1 : Ici (filledDoublingA d))
    (ht1 : t1.val = filledDoublingA d) (θ1 : ℝ) {R : ℝ} (hR : 0 < R) (hR1 : R ≤ 1) :
    HalfCutNeumannTraces α d t1.val θ1 R (farSourceField hd0 hd hα hα1 hδ hδ1 G)
      (fun _ => farSourceField hd0 hd hα hα1 hδ hδ1 G (t1.val, θ1)) (fun _ => 0)
      (halfCutJetConstant * (R * farJetNorm hd0 hd hα hα1 hδ hδ1 G)) := by
  have hk := filledDoublingScale_pos hd0.le hd t1.property
  have hc := filledDoublingInverseCLM_spec hd0 hd hα hα1 hδ hδ1 G
  have hN0 : 0 ≤ farJetNorm hd0 hd hα hα1 hδ hδ1 G := norm_nonneg _
  have hz : filledCylinderConstantC2Jet (filledDoublingA d) α 0 = 0 := by
    apply norm_le_zero_iff.mp
    exact (norm_filledCylinderConstantC2Jet_le _ _ _).trans_eq abs_zero
  have hest := jet_difference_estimates (filledNativeCorrectionC2Jet hd0.le hd hα1.le hδ.le hδ1.le
      (filledDoublingInverseCLM hd0 hd hα hα1 hδ hδ1 G).1 (filledDoublingInverseCLM hd0 hd hα hα1 hδ hδ1 G).2)
    (0 : FilledC2HolderJet (filledDoublingA d) α) (le_refl (filledDoublingA d)) (C := farJetNorm hd0 hd hα hα1 hδ hδ1 G)
    (X := R) (Kr := 0) (A1 := 0) (J1 := 0) (θ1 := θ1) le_rfl hR hR1 le_rfl
    (fun s _ y _ => by change |(0 : ℝ) - 0| ≤ 0; simp) (fun h _ _ => by rw [hz, sub_zero, norm_zero, zero_mul, zero_mul])
  have hK : values ((filledNativeCorrectionC2Jet hd0.le hd hα1.le hδ.le hδ1.le (filledDoublingInverseCLM hd0 hd hα hα1 hδ hδ1 G).1
      (filledDoublingInverseCLM hd0 hd hα hα1 hδ hδ1 G).2).val 0)
        ((⟨filledDoublingA d, le_refl (filledDoublingA d)⟩ : Ici (filledDoublingA d)), (θ1 : AddCircle (2 * Real.pi))) =
      farSourceField hd0 hd hα hα1 hδ hδ1 G (t1.val, θ1) := by
    have h1 := filledNativeCorrectionC2Jet_value hd0.le hd hα1.le hδ.le hδ1.le (filledDoublingInverseCLM hd0 hd hα hα1 hδ hδ1 G).1
      (filledDoublingInverseCLM hd0 hd hα hα1 hδ hδ1 G).2 (t1.val, θ1) t1.property
    have e : halfLineRetraction (filledDoublingA d) t1.val =
        (⟨filledDoublingA d, le_refl (filledDoublingA d)⟩ : Ici (filledDoublingA d)) :=
      Subtype.ext ((halfLineRetraction_eq t1.property).trans ht1)
    rw [← e]
    exact h1
  simp only [sub_zero, add_zero] at hest
  rw [hK] at hest
  refine (halfCutTraces_of_neumannJet hd0.le hd hα hα1.le _ t1 ht1 θ1 hR hR1 (by positivity) (by positivity)
    (filledNativeCorrectionC2Jet_neumann hd0.le hd hα1.le hδ.le hδ1.le _ _ hc.2.2.1) (farSourceField hd0 hd hα hα1 hδ hδ1 G)
    (fun x r hr _ => ?_) hest.1 hest.2).mono (le_of_eq ?_)
  · have h1 := filledNativeCorrectionC2Jet_value hd0.le hd hα1.le hδ.le hδ1.le (filledDoublingInverseCLM hd0 hd hα hα1 hδ hδ1 G).1
      (filledDoublingInverseCLM hd0 hd hα hα1 hδ hδ1 G).2 _ (cut_height_ge (θ1 := θ1) t1 hk (hR.le.trans hr) x)
    unfold filledUnitCoordinateLift
    rw [zero_add]
    exact h1.symm
  · unfold halfCutJetConstant
    ring

variable (hd0 : FilledPole d) (hd : d ≤ 1 / 2) (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) (hδ : 0 < δ) (hδ1 : δ < 1)
  {r0 t0 c : ℝ} {G : FilledCylinderSource (filledDoublingA d) α}

/-- **(eq:monopole) for a full centre at a half cut.** -/
theorem fullPoleField_half_traces (hr0 : 0 < r0) (ht0 : filledDoublingA d ≤ t0) (t1 : Ici (filledDoublingA d))
    (ht1 : t1.val = filledDoublingA d) (θ1 : ℝ) {R : ℝ} (hR : 0 < R) (hR1 : R ≤ 1)
    (hcentre : 2 * r0 < holeDist t0 c (t1.val, θ1))
    (hsep : ∀ x : NeckHalfAngle, 2 * r0 < holeDist t0 c (filledPhysicalRadialCurve (filledDoublingScale d t1.val) (t1.val, θ1)
      (x.val : AddCircle (2 * Real.pi)) R)) :
    HalfCutNeumannTraces α d t1.val θ1 R (fullPoleField hd0 hd hα hα1 hδ hδ1 r0 t0 c G)
      (fun _ => fullPoleField hd0 hd hα hα1 hδ hδ1 r0 t0 c G (t1.val, θ1)) (fun _ => 0)
      (3 * halfCutJetConstant * (R * farJetNorm hd0 hd hα hα1 hδ hδ1 G)) := by
  have hb := inv_omega_mem hd0 hd ht0
  have hp {q : ℝ × ℝ} (hq : 2 * r0 < holeDist t0 c q) : ∀ᶠ x in 𝓝 q, fullPoleField hd0 hd hα hα1 hδ hδ1 r0 t0 c G x =
      -(filledDoublingArticleOmega d (t0, 0))⁻¹ * farSourceField hd0 hd hα hα1 hδ hδ1 G x := by
    filter_upwards [poleSeed_zero hr0 hq] with x hx
    unfold fullPoleField
    rw [hx]
    ring
  have h1 := (farSourceField_half_traces hd0 hd hα hα1 hδ hδ1 G t1 ht1 θ1 hR hR1).smul_congr
    (p := fullPoleField hd0 hd hα hα1 hδ hδ1 r0 t0 c G) fun x => hp (hsep x)
  have h2 := h1.mono (M' := 3 * halfCutJetConstant * (R * farJetNorm hd0 hd hα hα1 hδ hδ1 G)) (by
    rw [abs_neg, abs_of_pos hb.1, mul_assoc]
    exact mul_le_mul_of_nonneg_right hb.2 (mul_nonneg halfCutJetConstant_pos.le (mul_nonneg hR.le (norm_nonneg _))))
  simp only [mul_zero] at h2
  rw [(hp hcentre).self_of_nhds]
  exact h2

end


end Steklov.Realization.Analytic
