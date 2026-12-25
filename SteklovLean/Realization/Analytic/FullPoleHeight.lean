module

public import SteklovLean.Realization.Analytic.CutLogSeed
public import SteklovLean.Realization.Analytic.MixedPoles
public import SteklovLean.Realization.Analytic.PatchPeriodization
public import SteklovLean.Realization.Analytic.SheetSourceNear

@[expose] public section

/-! For lem:sheet: the height norm of the monopole of a full centre on the sheet with all holes. -/

noncomputable section
open scoped NNReal Topology ContDiff
namespace Steklov.Realization.Analytic
open Holder Neck Set Filter
local instance localInstance_885d286d_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

theorem PatchC2Full.translate {α : ℝ≥0} {D D' : Set (ℝ × ℝ)} {g : ℝ × ℝ → ℝ} {M : ℝ} (h : PatchC2Full α D g M) (v : ℝ × ℝ)
    (hD : MapsTo (fun z => z - v) D' D) : PatchC2Full α D' (fun z => g (z - v)) M := by
  obtain ⟨G, ⟨g0, g1, g2, g3⟩, h1, h2⟩ := h
  have e {k : ℝ × ℝ → ℝ} {T : ℝ × ℝ →L[ℝ] ℝ} {z} (hk : HasFDerivWithinAt k T D (z - v)) :
      HasFDerivWithinAt (fun z => k (z - v)) T D' z :=
    (hk.comp z ((hasFDerivAt_id z).sub_const v).hasFDerivWithinAt hD).congr_fderiv (by ext <;> simp)
  exact ⟨fun i z => G i (z - v), ⟨fun z hz => g0 _ (hD hz), fun z hz => e (g1 _ (hD hz)), fun z hz => e (g2 _ (hD hz)),
    fun z hz => e (g3 _ (hD hz))⟩, fun z hz i => h1 _ (hD hz) i, fun i z hz w hw => by
      have := h2 i _ (hD hz) _ (hD hw)
      rwa [dist_sub_right] at this⟩

/-- The periodized logarithm with the cutoff `χ(|z|²)`. -/
def cutSeed (χ : ℝ → ℝ) (t0 c : ℝ) (p : ℝ × ℝ) : ℝ :=
  ∑' m : ℤ, (fun z : ℝ × ℝ => χ (z.1 ^ 2 + z.2 ^ 2) * (Real.log (z.1 ^ 2 + z.2 ^ 2) / 2)) (periodShift (2 * Real.pi) m (p - (t0, c)))

theorem planeNorm_periodShift (t0 c : ℝ) (p : ℝ × ℝ) (m : ℤ) : planeNorm (periodShift (2 * Real.pi) m (p - (t0, c))) =
    ‖(⟨p.1 - t0, p.2 - c + (m : ℝ) * (2 * Real.pi)⟩ : ℂ)‖ := rfl

theorem cutSeed_eq {χ : ℝ → ℝ} (hχ : ∀ q, 1 < q → χ q = 0) (t0 c : ℝ) (p : ℝ × ℝ) :
    cutSeed χ t0 c p = χ (holeDist t0 c p ^ 2) * (Real.log (holeDist t0 c p ^ 2) / 2) := by
  unfold cutSeed
  rw [tsum_eq_single (-round ((p.2 - c) / (2 * Real.pi)))]
  · beta_reduce
    rw [← planeNorm_sq, planeNorm_periodShift, ← holeDist_eq_image]
  · intro m hm
    beta_reduce
    rw [← planeNorm_sq, hχ _ ?_, zero_mul]
    have h1 := abs_wrap_le_pi (p.2 - c)
    have h2 : (1 : ℝ) ≤ |(m : ℝ) + round ((p.2 - c) / (2 * Real.pi))| := by
      have h3 : 1 ≤ |m + round ((p.2 - c) / (2 * Real.pi))| := Int.one_le_abs fun h => hm (by omega)
      exact_mod_cast h3
    have hπ := Real.pi_gt_three
    have h4 : 2 * Real.pi ≤ |((m : ℝ) + round ((p.2 - c) / (2 * Real.pi))) * (2 * Real.pi)| := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
      exact le_mul_of_one_le_left (by positivity) h2
    have e : (periodShift (2 * Real.pi) m (p - (t0, c))).2 =
        ((m : ℝ) + round ((p.2 - c) / (2 * Real.pi))) * (2 * Real.pi) + wrap (p.2 - c) := by
      change p.2 - c + (m : ℝ) * (2 * Real.pi) = _
      unfold wrap
      ring
    have h5 := abs_snd_le_planeNorm (periodShift (2 * Real.pi) m (p - (t0, c)))
    rw [e] at h5
    have h6 := abs_sub_abs_le_abs_sub (((m : ℝ) + round ((p.2 - c) / (2 * Real.pi))) * (2 * Real.pi)) (-wrap (p.2 - c))
    rw [abs_neg, sub_neg_eq_add] at h6
    have h7 : 1 < planeNorm (periodShift (2 * Real.pi) m (p - (t0, c))) := by linarith
    nlinarith

/-- The periodized logarithm at distance at least `κ` from its centre. -/
theorem cutSeed_away {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1) {χ : ℝ → ℝ} (hχs : ContDiff ℝ ∞ χ) (hχ : ∀ q, 1 < q → χ q = 0) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (t0 c : ℝ) {κ : ℝ}, 0 < κ → κ ≤ 1 →
      PatchC2Full α {p | κ ≤ holeDist t0 c p} (cutSeed χ t0 c) (A * (κ⁻¹) ^ 3) := by
  have h1 : ContDiff ℝ ∞ fun z : ℝ × ℝ => χ (z.1 ^ 2 + z.2 ^ 2) := hχs.comp (by fun_prop)
  obtain ⟨A, hA, h⟩ := cutLog_full hα1 h1 (X := 1) le_rfl fun z hz => hχ _ (by
    rw [← planeNorm_sq]; nlinarith)
  refine ⟨6 * A, by positivity, fun t0 c {κ} hκ hκ1 => ?_⟩
  obtain ⟨J, hJ, hb, hz⟩ := h hκ hκ1
  have hp := PatchC2Full.periodization (by linarith [Real.pi_gt_three] : 3 ≤ 2 * Real.pi) hJ hb (by positivity)
    fun i z _ hz2 => hz i z (by linarith [abs_snd_le_planeNorm z])
  refine (hp.translate (t0, c) (D' := {p | κ ≤ holeDist t0 c p}) fun p hp m => ?_).mono (le_of_eq (by ring))
  change κ ≤ planeNorm (periodShift (2 * Real.pi) m (p - (t0, c)))
  rw [planeNorm_periodShift]
  exact le_trans hp (holeDist_le_image t0 c p m)

/-- The conformal weight on the sheet. -/
theorem omega_full {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1) {d : ℝ} (hd0 : FilledRange d) (hd : d ≤ 1 / 2) :
    PatchC2Full α {p : ℝ × ℝ | filledDoublingA d ≤ p.1} (filledDoublingArticleOmega d) (2 * filledOmegaC2JetBound) := by
  have hΩ := filledOmegaC2JetBound_nonneg
  refine ((patchC2Bound_of_norm (filledOmegaC2Jet hd0 hd hα1) (fun _ hp => hp) (norm_filledOmegaC2Jet_le hd0 hd hα1)).congr
    (g' := filledDoublingArticleOmega d) fun p hp => ?_).full hα1 ((convex_Ici _).linear_preimage (LinearMap.fst ℝ ℝ ℝ)) hΩ
  rw [filledOmegaC2Jet_value hd0 hd hα1 _ p.2]
  change filledDoublingArticleOmega d ((halfLineRetraction (filledDoublingA d) p.1).val, p.2) = _
  rw [halfLineRetraction_eq hp]

/-- `-x F` on an annulus around a centre, in log-polar coordinates. -/
theorem ownAnnulus_bound {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1) {a t0 c s κ M : ℝ} {F : ℝ × ℝ → ℝ}
    (hF : PatchC2Bound α {p : ℝ × ℝ | a ≤ p.1} F M) (hM : 0 ≤ M) (hs : 0 < s) (hκ0 : 0 < κ) (hκ : κ ≤ t0 - a) (hκ1 : κ ≤ 1) :
    PatchC2Bound α {z | s ≤ Real.exp (-z.1) ∧ Real.exp (-z.1) ≤ κ} (fun z => (0 - z.1) * F (centrePolar t0 c z))
      (3840 * M * (|Real.log s| + 1)) := by
  have hl := abs_nonneg (Real.log s)
  have hlog : Real.log κ ≤ 0 := Real.log_nonpos hκ0.le hκ1
  set D : Set (ℝ × ℝ) := {z | z.1 ∈ Icc (-Real.log κ) (-Real.log s)} with hD
  have hconv : Convex ℝ D := (convex_Icc _ _).linear_preimage (LinearMap.fst ℝ ℝ ℝ)
  have hz0 (z : ℝ × ℝ) (hz : z ∈ D) : 0 ≤ z.1 := by linarith [hz.1]
  have h1 : PatchC2Bound α D (fun z => 0 - z.1) (|Real.log s| + 1) :=
    (patchC2Bound_affine (b := 0) hl fun z hz => by
      rw [abs_of_nonneg (hz0 z hz)]
      linarith [hz.2, neg_abs_le (Real.log s)]).mono (by rw [abs_zero, zero_add])
  have h2 := hF.comp_centrePolar (D' := D) (a := t0) (θ := c) hα1 hM ((convex_Ici _).linear_preimage (LinearMap.fst ℝ ℝ ℝ)) hz0
    fun z hz => by
      have h3 : Real.exp (-z.1) ≤ κ := by
        rw [← Real.exp_log hκ0]
        exact Real.exp_le_exp.mpr (by linarith [hz.1])
      have h4 := Real.exp_pos (-z.1)
      have h5 : -Real.exp (-z.1) ≤ Real.exp (-z.1) * Real.cos z.2 := by nlinarith [Real.neg_one_le_cos z.2]
      change a ≤ t0 + Real.exp (-z.1) * Real.cos z.2
      linarith
  refine (((h1.full hα1 hconv (by linarith)).mul (h2.full hα1 hconv (by linarith)) (by linarith) (by linarith)).bound.restrict
    fun z hz => ⟨?_, ?_⟩).mono (le_of_eq (by ring))
  · have := Real.log_le_log (Real.exp_pos _) hz.2
    rw [Real.log_exp] at this
    linarith
  · have := Real.log_le_log hs hz.1
    rw [Real.log_exp] at this
    linarith

/-- The two cutoffs of the seed. -/
def poleCutA (r0 q : ℝ) : ℝ := poleCut r0 0 q

def poleCutB (r0 q : ℝ) : ℝ := q * poleCut r0 0 q

section
variable {r0 : ℝ} (hr0 : 0 < r0) (hr1 : r0 < 1 / 2)
include hr0 hr1

theorem poleCutA_zero (q : ℝ) (hq : 1 < q) : poleCutA r0 q = 0 := poleCut_outer hr0 0 (by nlinarith)

theorem poleCutB_zero (q : ℝ) (hq : 1 < q) : poleCutB r0 q = 0 := by
  unfold poleCutB
  rw [poleCut_outer hr0 0 (by nlinarith), mul_zero]

theorem poleSeed_eq_cutSeed (t0 c : ℝ) (p : ℝ × ℝ) :
    poleSeed r0 t0 c p = cutSeed (poleCutA r0) t0 c p - polePotential t0 / 4 * cutSeed (poleCutB r0) t0 c p := by
  rw [cutSeed_eq (poleCutA_zero hr0 hr1), cutSeed_eq (poleCutB_zero hr0 hr1)]
  unfold poleSeed poleProfile poleCutA poleCutB
  ring

omit hr1 in
/-- The seed near its centre in log-polar coordinates. -/
theorem poleSeed_centrePolar (t0 c : ℝ) {z : ℝ × ℝ} (hz : Real.exp (-z.1) ≤ r0) (hr : r0 ≤ 1) :
    poleSeed r0 t0 c (centrePolar t0 c z) = (0 - z.1) - polePotential t0 / 4 * ((0 - z.1) *
      ((centrePolar t0 c z - (t0, c)).1 ^ 2 + (centrePolar t0 c z - (t0, c)).2 ^ 2)) := by
  have he := Real.exp_pos (-z.1)
  have e1 : (centrePolar t0 c z).1 - t0 = Real.exp (-z.1) * Real.cos z.2 := add_sub_cancel_left _ _
  have e2 : (centrePolar t0 c z).2 - c = Real.exp (-z.1) * Real.sin z.2 := add_sub_cancel_left _ _
  have hsq : (Real.exp (-z.1) * Real.cos z.2) ^ 2 + (Real.exp (-z.1) * Real.sin z.2) ^ 2 = Real.exp (-z.1) ^ 2 := by
    linear_combination Real.exp (-z.1) ^ 2 * Real.sin_sq_add_cos_sq z.2
  have hd : holeDist t0 c (centrePolar t0 c z) ^ 2 = Real.exp (-z.1) ^ 2 := by
    rw [holeDist_of_abs_lt, Real.sq_sqrt (by positivity), e1, e2, hsq]
    rw [e2, abs_mul, abs_of_pos he]
    calc _ ≤ Real.exp (-z.1) * 1 := mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) he.le
      _ < Real.pi := by linarith [Real.pi_gt_three]
  unfold poleSeed poleProfile
  rw [hd, poleCut_one hr0 (sq_nonneg _) (pow_le_pow_left₀ he.le hz 2), Real.log_pow, Real.log_exp]
  change _ = (0 - z.1) - polePotential t0 / 4 * ((0 - z.1) * (((centrePolar t0 c z).1 - t0) ^ 2 + ((centrePolar t0 c z).2 - c) ^ 2))
  rw [e1, e2, hsq]
  push_cast
  ring

end

/-- **The weighted seed of a full centre in the height norm.** -/
theorem fullSeed_sheet_height {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1) {r0 g : ℝ} (hr0 : 0 < r0) (hr1 : r0 < 1 / 2) (hg1 : g ≤ 1)
    (hrg : 4 * r0 ≤ g) : ∃ A : ℝ, 0 ≤ A ∧
    ∀ {ι : Type*} {δ d S : ℝ} (_ : FilledRange d) (_ : d ≤ 1 / 2) (τ c Sh κ : ι → ℝ), (∀ j, filledDoublingA d ≤ τ j) →
      (∀ i j, i ≠ j → ∀ p, g ≤ holeDist (τ i) (c i) p + holeDist (τ j) (c j) p) → (∀ j, κ j ≤ g / 4) →
      ∀ i, 2 * r0 < τ i - filledDoublingA d → 0 < κ i → κ i ≤ r0 → 0 < Sh i → τ i + 1 ≤ S →
        SheetHeightBound α δ (filledDoublingA d) τ c Sh κ S
          (fun p => filledDoublingArticleOmega d p * poleSeed r0 (τ i) (c i) p)
          (A * (((κ i)⁻¹) ^ 3 + |Real.log (Sh i)|)) := by
  have hsA : ContDiff ℝ ∞ (poleCutA r0) := poleCut_contDiff 0
  have hsB : ContDiff ℝ ∞ (poleCutB r0) := contDiff_id.mul (poleCut_contDiff 0)
  obtain ⟨A1, hA1, h1⟩ := cutSeed_away hα1 hsA (poleCutA_zero hr0 hr1)
  obtain ⟨A2, hA2, h2⟩ := cutSeed_away hα1 hsB (poleCutB_zero hr0 hr1)
  have hsB' : ContDiff ℝ ∞ fun z : ℝ × ℝ => poleCutB r0 (z.1 ^ 2 + z.2 ^ 2) := hsB.comp (by fun_prop)
  obtain ⟨A3, hA3, h3⟩ := exists_smoothJet_bound hsB' (hasCompactSupport_of_planeNorm (X := 1) fun z hz =>
    poleCutB_zero hr0 hr1 _ (by rw [← planeNorm_sq]; nlinarith)) hα1
  have hΩ := filledOmegaC2JetBound_nonneg
  obtain ⟨W, hW⟩ : ∃ W, W = 2 * filledOmegaC2JetBound := ⟨_, rfl⟩
  have hW0 : 0 ≤ W := by rw [hW]; positivity
  refine ⟨8 * (W * A1) + 8 * (W * A2) + 3840 * W + 3840 * (8 * (W * A3)), by positivity, ?_⟩
  intro ι δ d S hd0 hd τ c Sh κ hτ hgap hκ i hi hκi hκr hSh hS
  have hω : PatchC2Full α {p : ℝ × ℝ | filledDoublingA d ≤ p.1} (filledDoublingArticleOmega d) W := hW ▸ omega_full hα1 hd0 hd
  have hi1 : 1 ≤ ((κ i)⁻¹) ^ 3 := one_le_pow₀ ((one_le_inv₀ hκi).mpr (by linarith))
  have hl := abs_nonneg (Real.log (Sh i))
  have hP := polePotential_mem (τ i)
  have hP1 : |polePotential (τ i) / 4| ≤ 1 := by rw [abs_of_nonneg (by linarith)]; linarith
  set Q := ((κ i)⁻¹) ^ 3 with hQ
  set l := |Real.log (Sh i)| with hld
  have a1 : 0 ≤ 8 * (W * A1) := by positivity
  have a2 : 0 ≤ 8 * (W * A2) := by positivity
  have a3 : 0 ≤ 3840 * W := by positivity
  have a4 : 0 ≤ 3840 * (8 * (W * A3)) := by positivity
  have hQl : 0 ≤ Q + l := by linarith
  have hall : 0 ≤ (8 * (W * A1) + 8 * (W * A2) + 3840 * W + 3840 * (8 * (W * A3))) * (Q + l) := by positivity
  have hzero {p : ℝ × ℝ} (hp : 2 * r0 < holeDist (τ i) (c i) p) : poleSeed r0 (τ i) (c i) p = 0 :=
    (poleSeed_zero hr0 hp).self_of_nhds
  refine ⟨fun j => ?_, ?_, 0, fun _ => 0, by rwa [abs_zero], fun p hp => ?_, patchC2Bound_zero.mono hall⟩
  · by_cases hij : i = j
    · subst hij
      have k1 := ownAnnulus_bound (c := c i) hα1 hω.bound hW0 hSh hκi (by linarith : κ i ≤ τ i - filledDoublingA d) (by linarith)
      have hψ : PatchC2Full α {p : ℝ × ℝ | filledDoublingA d ≤ p.1} (fun p => poleCutB r0 ((p - (τ i, c i)).1 ^ 2 +
          (p - (τ i, c i)).2 ^ 2)) A3 :=
        PatchC2Full.translate (D := univ) (g := fun z => poleCutB r0 (z.1 ^ 2 + z.2 ^ 2))
          ⟨_, smoothJet_isPatchJet hsB' univ, h3 univ⟩ (τ i, c i) (mapsTo_univ _ _)
      have k2 := ownAnnulus_bound (c := c i) hα1 (hω.mul hψ hW0 hA3).bound (by positivity) hSh hκi
        (by linarith : κ i ≤ τ i - filledDoublingA d) (by linarith)
      refine (((k1.sub (k2.smul (polePotential (τ i) / 4))).restrict fun z hz => hz.2).mono ?_).congr fun z hz => ?_
      · have q1 : |polePotential (τ i) / 4| * (3840 * (8 * (W * A3)) * (l + 1)) ≤ 1 * (3840 * (8 * (W * A3)) * (l + 1)) :=
          mul_le_mul_of_nonneg_right hP1 (by positivity)
        have q2 : (3840 * W + 3840 * (8 * (W * A3))) * (l + 1) ≤ (3840 * W + 3840 * (8 * (W * A3))) * (Q + l) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        have q3 : 0 ≤ (8 * (W * A1) + 8 * (W * A2)) * (Q + l) := by positivity
        linarith
      · have he := Real.exp_pos (-z.1)
        have hzr : Real.exp (-z.1) ≤ r0 := hz.2.2.trans hκr
        have hq : (centrePolar (τ i) (c i) z - (τ i, c i)).1 ^ 2 + (centrePolar (τ i) (c i) z - (τ i, c i)).2 ^ 2 =
            Real.exp (-z.1) ^ 2 := by
          change ((centrePolar (τ i) (c i) z).1 - τ i) ^ 2 + ((centrePolar (τ i) (c i) z).2 - c i) ^ 2 = _
          have e1 : (centrePolar (τ i) (c i) z).1 - τ i = Real.exp (-z.1) * Real.cos z.2 := add_sub_cancel_left _ _
          have e2 : (centrePolar (τ i) (c i) z).2 - c i = Real.exp (-z.1) * Real.sin z.2 := add_sub_cancel_left _ _
          rw [e1, e2]
          linear_combination Real.exp (-z.1) ^ 2 * Real.sin_sq_add_cos_sq z.2
        beta_reduce
        rw [poleSeed_centrePolar hr0 _ _ hzr (by linarith), hq]
        unfold poleCutB
        rw [poleCut_one hr0 (sq_nonneg _) (pow_le_pow_left₀ he.le hzr 2)]
        ring
    · refine (patchC2Bound_zero.mono hall).congr fun z hz => ?_
      have h7 := holeDist_le_plane (c := c j) (hτ j) hz.1
      have h8 := hgap i j hij (centrePolar (τ j) (c j) z)
      have h9 := (mapsTo_halfDisk hz.1 (hz.2.2.trans (hκ j))).2
      beta_reduce
      rw [hzero (by linarith), mul_zero]
  · have hD (p : ℝ × ℝ) (hp : p ∈ {p : ℝ × ℝ | filledDoublingA d ≤ p.1 ∧ p.1 ≤ S ∧ ∀ j, κ j ≤ holeDist (τ j) (c j) p}) :
        κ i ≤ holeDist (τ i) (c i) p := hp.2.2 i
    have k1 := ((hω.restrict fun p hp => hp.1).mul ((h1 (τ i) (c i) hκi (by linarith)).restrict hD) hW0 (by positivity)).bound
    have k2 := ((hω.restrict fun p hp => hp.1).mul ((h2 (τ i) (c i) hκi (by linarith)).restrict hD) hW0 (by positivity)).bound
    refine ((k1.sub (k2.smul (polePotential (τ i) / 4))).mono ?_).congr fun p _ => ?_
    · have q1 : |polePotential (τ i) / 4| * (8 * (W * (A2 * Q))) ≤ 1 * (8 * (W * (A2 * Q))) :=
        mul_le_mul_of_nonneg_right hP1 (by positivity)
      have q2 : (8 * (W * A1) + 8 * (W * A2)) * Q ≤ (8 * (W * A1) + 8 * (W * A2)) * (Q + l) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have q3 : 0 ≤ (3840 * W + 3840 * (8 * (W * A3))) * (Q + l) := by positivity
      linarith
    · rw [poleSeed_eq_cutSeed hr0 hr1]
      ring
  · have hp' : S ≤ p.1 := hp
    have h5 := abs_height_le_holeDist (τ i) (c i) p
    have h6 := le_abs_self (p.1 - τ i)
    beta_reduce
    rw [hzero (by linarith)]
    simp

/-- **Height norm of the monopole of a full centre.** `B` depends only on `α`, `δ`, `r0`, `g`, `D` and `B0`. -/
theorem fullPoleField_sheet_height {α : ℝ≥0} (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1)
    {r0 g D B0 : ℝ} (hr0 : 0 < r0) (hr1 : r0 < 1 / 2) (hg1 : g ≤ 1) (hrg : 4 * r0 ≤ g) (hD : 0 ≤ D) (hB0 : 0 ≤ B0) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {ι : Type*} {d R : ℝ} (hd0 : FilledPole d) (hd : d ≤ 1 / 2) (τ c Sh κ : ι → ℝ),
      (∀ j, filledDoublingA d ≤ τ j) → (∀ j, τ j ≤ filledDoublingT d + 1) →
      (∀ i j, i ≠ j → ∀ p, g ≤ holeDist (τ i) (c i) p + holeDist (τ j) (c j) p) → (∀ j, κ j ≤ g / 4) →
      1 / |d| ≤ D * (1 + |Real.log R|) → ∀ i, 2 * r0 < τ i - filledDoublingA d → 0 < κ i → κ i ≤ r0 → 0 < Sh i →
      ∀ G : FilledCylinderSource (filledDoublingA d) α, ‖G‖ ≤ B0 * Real.exp (δ * τ i) →
        SheetHeightBound α δ (filledDoublingA d) τ c Sh κ (filledDoublingT d + 12)
          (fullPoleField hd0 hd hα hα1 hδ hδ1 r0 (τ i) (c i) G)
          (B * (((κ i)⁻¹) ^ 3 + |Real.log (Sh i)| + (1 + |Real.log R|) ^ 11)) := by
  obtain ⟨A, hA, h1⟩ := fullSeed_sheet_height (α := α) hα1.le hr0 hr1 hg1 hrg
  obtain ⟨A', hA', h2⟩ := farSourceField_sheet_height hα hα1 hδ hδ1
  obtain ⟨C1, hC1⟩ : ∃ C1, C1 = A' * (B0 * (3 * Real.exp 1)) * (1 + D) ^ 11 := ⟨_, rfl⟩
  have hC10 : 0 ≤ C1 := by rw [hC1]; positivity
  refine ⟨3 * (A + C1), by positivity, ?_⟩
  intro ι d R hd0 hd τ c Sh κ hτ hT hgap hκ hdY i hi hκi hκr hSh G hG
  have hY : 1 ≤ 1 + |Real.log R| := le_add_of_nonneg_right (abs_nonneg _)
  have hl := abs_nonneg (Real.log (Sh i))
  have hQ : 0 ≤ ((κ i)⁻¹) ^ 3 := by positivity
  have k1 := h1 (δ := δ) hd0.le hd τ c Sh κ hτ hgap hκ i hi hκi hκr hSh (by linarith [hT i] : τ i + 1 ≤ filledDoublingT d + 12)
  have k2 := (h2 hd0 hd τ c Sh κ (fun j => (hκ j).trans (by linarith)) G).mono
    (fullPole_size_rate hd0 hd hδ.le hδ1.le (hτ i) (hT i) hD hY hdY hA' hB0 hG le_rfl)
  rw [← hC1] at k2
  have hb := inv_omega_mem hd0 hd (hτ i)
  have k3 := (k1.sub k2).smul (filledDoublingArticleOmega d (τ i, 0))⁻¹
  have e : (fun p => (filledDoublingArticleOmega d (τ i, 0))⁻¹ * (filledDoublingArticleOmega d p * poleSeed r0 (τ i) (c i) p -
      farSourceField hd0 hd hα hα1 hδ hδ1 G p)) = fullPoleField hd0 hd hα hα1 hδ hδ1 r0 (τ i) (c i) G :=
    funext fun p => (add_zero _).symm
  rw [e, abs_of_pos hb.1] at k3
  have hYn : 0 ≤ (1 + |Real.log R|) ^ 11 := by positivity
  set Y := (1 + |Real.log R|) ^ 11 with hYd
  set Q := ((κ i)⁻¹) ^ 3 with hQd
  set l := |Real.log (Sh i)| with hld
  refine k3.mono ?_
  calc _ ≤ 3 * (A * (Q + l) + C1 * Y) := mul_le_mul_of_nonneg_right hb.2 (by positivity)
    _ ≤ 3 * (A * (Q + l) + C1 * Y) + 3 * (A * Y + C1 * (Q + l)) := le_add_of_nonneg_right (by positivity)
    _ = _ := by ring


end Steklov.Realization.Analytic
