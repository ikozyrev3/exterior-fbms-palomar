module

public import SteklovLean.Realization.Analytic.ArticleDoublingCentreSeparation
public import SteklovLean.Realization.Analytic.FilledCorrectionArticleCutRadius
public import SteklovLean.Realization.Analytic.FullLiftHeightNorm
public import SteklovLean.Realization.Analytic.PatchPolar

@[expose] public section

/-! For lem:lift, doubling, one full cut as the source: the lift satisfies the Neumann condition on `t = a`; its norm at
scale `r` around every other centre is polynomially bounded; both bounds hold at the cut radius `R = (5/2)√τ` of the
doubling. The last statements assume the finite-doubling data `ExactDoublingCentreOffsets`. The hypothesis `ExactDoublingCentreOffsets` is proved for the balanced data in `Analytic.DoublingInstance` (`pathOffsets`). -/

noncomputable section
open scoped NNReal Topology
namespace Steklov.Realization.Analytic
open Holder Neck Set Filter Interface
local instance localInstance_15180748_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- The Neumann condition of a jet as a one-sided derivative. -/
theorem neumannJet_hasDerivWithinAt {a : ℝ} {α : ℝ≥0} (J : FilledC2HolderJet a α)
    (hJ : ∀ θ, filledJetRobinValue 0 J θ = 0) (θ : ℝ) :
    HasDerivWithinAt (fun s => values (J.val 0) (cylinderPoint a (s, θ))) 0 (Ici a) a := by
  have hN : values (J.val 1) (cylinderPoint a (a, θ)) = 0 := by
    have h := hJ (θ : AddCircle (2 * Real.pi))
    unfold filledJetRobinValue at h
    rw [zero_mul, sub_zero] at h
    have e : cylinderPoint a (a, θ) = ((⟨a, show a ≤ a from le_rfl⟩ : Ici a), (θ : AddCircle (2 * Real.pi))) :=
      Prod.ext (Subtype.ext (halfLineRetraction_eq (le_refl a))) rfl
    rw [e]; exact h
  have hv (i : Fin 6) (s : ℝ) : filledUnitCoordinateLift J 0 i (s, θ) =
      values (J.val i) (cylinderPoint a (s, θ)) := by
    unfold filledUnitCoordinateLift cylinderPoint
    rw [zero_add]
  have h1 := hasFDerivWithinAt_filledUnitLowerCoordinate J 0 (a, θ)
  have h2 : HasDerivWithinAt (fun s : ℝ => (s, θ)) (1, 0) (Ici a) a :=
    ((hasDerivAt_id a).prodMk (hasDerivAt_const a θ)).hasDerivWithinAt
  have hm : MapsTo (fun s : ℝ => (s, θ)) (Ici a) (Ici a ×ˢ (univ : Set ℝ)) := fun s hs => ⟨hs, mem_univ _⟩
  have h3 := h1.comp_hasDerivWithinAt a h2 hm
  refine (h3.congr_deriv ?_).congr (fun s _ => (hv 0 s).symm) (hv 0 a).symm
  change realCoordinateDifferential (filledUnitCoordinateLift J 0 1 (a, θ)) _ (1, 0) = 0
  rw [hv 1, hN]
  simp [realCoordinateDifferential]

section
variable {d δ R L : ℝ} {α : ℝ≥0} (hd0 : FilledPole d) (hd : d ≤ 1 / 2)
  (t : Ici (filledDoublingA d)) (θ0 : ℝ) (hfull : 4 ≤ filledDoublingScale d t.val * (t.val - filledDoublingA d))
  (hR : 0 < R) (hR1 : R ≤ 1) (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1)
  (hδ : 0 < δ) (hδ1 : δ < 1)

include hd0 hfull in
/-- The main part vanishes near the boundary `t = a`. -/
theorem full_seed_zero_near_boundary (f : CircleC2Jet α) {s : ℝ} (hs : filledDoublingA d ≤ s)
    (hs1 : filledDoublingScale d t.val * (s - filledDoublingA d) ≤ 1) (θ : ℝ) :
    filledPhysicalPeriodizedSeed t θ0 R f (s, θ) = 0 := by
  have h : filledPhysicalQuotientSeed t θ0 R f ((⟨s, hs⟩ : Ici (filledDoublingA d)), (θ : AddCircle (2 * Real.pi))) = 0 := by
    apply physicalCentreQuotientPeriodization_zero_radial (t.val, θ0) (holeCartesianFixedCutoffComplexValue R f)
      (fun z hz => holeCartesianFixedCutoffComplexValue_zero f z hz)
    change 3 ≤ |filledDoublingScale d t.val * (s - t.val)|
    refine le_trans ?_ (neg_le_abs _)
    linarith
  exact h

/-- **The Neumann condition of the full-centre lift on the boundary `t = a`.** -/
theorem fullBoundaryLiftValue_neumann (f : CircleMeanZeroC2Jet α) (θ : ℝ) :
    HasDerivWithinAt (fun s => fullBoundaryLiftValue hd0 hd t θ0 hfull hR hR1 hα hα1 hδ hδ1 f (s, θ)) 0
      (Ici (filledDoublingA d)) (filledDoublingA d) := by
  have hk := filledDoublingScale_pos hd0.le hd t.property
  have hc := neumannJet_hasDerivWithinAt (fullCorrectionJet hd0 hd t θ0 hfull hR hR1 hα hα1 hδ hδ1 f)
    (fullCorrectionJet_neumann hd0 hd t θ0 hfull hR hR1 hα hα1 hδ hδ1 f) θ
  have hlift (s : ℝ) (hs : filledDoublingA d ≤ s) (hs1 : filledDoublingScale d t.val * (s - filledDoublingA d) ≤ 1) :
      fullBoundaryLiftValue hd0 hd t θ0 hfull hR hR1 hα hα1 hδ hδ1 f (s, θ) =
        -values ((fullCorrectionJet hd0 hd t θ0 hfull hR hR1 hα hα1 hδ hδ1 f).val 0)
          (cylinderPoint (filledDoublingA d) (s, θ)) := by
    rw [fullBoundaryLiftValue_eq, full_seed_zero_near_boundary hd0 t θ0 hfull f.val hs hs1 θ, zero_sub,
      ← fullCorrectionValue_eq hd0 hd t θ0 hfull hR hR1 hα hα1 hδ hδ1 f (s, θ) hs]
  have h4 := hc.neg
  rw [neg_zero] at h4
  refine h4.congr_of_eventuallyEq ?_ (hlift _ le_rfl (by rw [sub_self, mul_zero]; exact zero_le_one))
  have hnear : Iio (filledDoublingA d + 1 / filledDoublingScale d t.val) ∈ 𝓝[Ici (filledDoublingA d)] (filledDoublingA d) :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (lt_add_of_pos_right _ (by positivity)))
  filter_upwards [hnear, self_mem_nhdsWithin] with s h5 h6
  refine hlift s h6 ?_
  have h7 : s - filledDoublingA d ≤ 1 / filledDoublingScale d t.val := by
    have : s < filledDoublingA d + 1 / filledDoublingScale d t.val := h5
    linarith
  rwa [le_div_iff₀ hk, mul_comm] at h7

end

variable {α : ℝ≥0} {M : ℝ}

/-- A small disk or half-disk around a point away from the source and its images lies in the compact part. -/
theorem smallDisk_subset_fullLiftCompact {a s0 θ0 k κ S g ϱ t1 θ1 : ℝ} (hk : 0 < k) (hκ : κ ≤ k * g / 2) (hϱ : ϱ ≤ g / 4)
    (hS : t1 + ϱ ≤ S) (hsep : ∀ m : ℤ, g ≤ ‖(⟨t1 - s0, θ1 - θ0 + m * (2 * Real.pi)⟩ : ℂ)‖) :
    {p : ℝ × ℝ | a ≤ p.1 ∧ dist p (t1, θ1) ≤ ϱ} ⊆ fullLiftCompact a s0 θ0 k κ S := by
  rintro p ⟨hpa, hpd⟩
  rw [Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq] at hpd
  obtain ⟨h1, h2⟩ := hpd
  refine ⟨hpa, by linarith [(abs_le.mp h1).2], fun m => ?_⟩
  have e : Complex.equivRealProdCLM.symm (axisAffine (-(k * s0), -(k * θ0)) (k, k) p + (0, (m : ℝ) * (2 * Real.pi * k))) =
      (k : ℂ) * ((⟨t1 - s0, θ1 - θ0 + m * (2 * Real.pi)⟩ : ℂ) + ⟨p.1 - t1, p.2 - θ1⟩) := by
    apply Complex.ext
    · rw [Complex.re_ofReal_mul]
      change -(k * s0) + k * p.1 + 0 = k * (t1 - s0 + (p.1 - t1)); ring
    · rw [Complex.im_ofReal_mul]
      change -(k * θ0) + k * p.2 + (m : ℝ) * (2 * Real.pi * k) = k * (θ1 - θ0 + m * (2 * Real.pi) + (p.2 - θ1)); ring
  rw [e, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hk]
  have h3 : ‖(⟨p.1 - t1, p.2 - θ1⟩ : ℂ)‖ ≤ 2 * ϱ := (Complex.norm_le_abs_re_add_abs_im _).trans (by
    change |p.1 - t1| + |p.2 - θ1| ≤ _; linarith)
  have h4 := norm_sub_le_norm_add (⟨t1 - s0, θ1 - θ0 + m * (2 * Real.pi)⟩ : ℂ) ⟨p.1 - t1, p.2 - θ1⟩
  have h5 : g / 2 ≤ ‖(⟨t1 - s0, θ1 - θ0 + m * (2 * Real.pi)⟩ : ℂ) + ⟨p.1 - t1, p.2 - θ1⟩‖ := by
    linarith [hsep m]
  calc κ ≤ k * (g / 2) := by linarith
    _ ≤ _ := mul_le_mul_of_nonneg_left h5 hk.le

/-- **The norm at scale `r` around another centre.** Let `(t₁, θ₁)` be a point of the sheet at distance at least `g`
from the source and its images. In log-polar coordinates around it, on `r ≤ g/4` (`r = e^{-x}`, all the way to
`r = 0`), the norm is at most `120 M`. The point may lie on the boundary `t₁ = a` or inside. -/
theorem FullLiftHeightBound.at_other_centre {δ a s0 θ0 k R κ S g t1 θ1 : ℝ} {u : ℝ × ℝ → ℝ} (hα1 : (α : ℝ) ≤ 1)
    (h : FullLiftHeightBound α δ a s0 θ0 k R κ S u M) (hM : 0 ≤ M) (hk : 0 < k) (hκ : κ ≤ k * g / 2) (hg : g ≤ 1)
    (hS : t1 + g / 4 ≤ S) (hsep : ∀ m : ℤ, g ≤ ‖(⟨t1 - s0, θ1 - θ0 + m * (2 * Real.pi)⟩ : ℂ)‖) :
    PatchC2Bound α {z | a ≤ (centrePolar t1 θ1 z).1 ∧ Real.exp (-z.1) ≤ g / 4}
      (fun z => u (centrePolar t1 θ1 z)) (120 * M) := by
  have hE : Convex ℝ {p : ℝ × ℝ | a ≤ p.1 ∧ dist p (t1, θ1) ≤ g / 4} :=
    ((convex_Ici a).linear_preimage (LinearMap.fst ℝ ℝ ℝ)).inter (convex_closedBall (t1, θ1) (g / 4))
  refine (h.2.1.restrict (smallDisk_subset_fullLiftCompact hk hκ le_rfl hS hsep)).comp_centrePolar hα1 hM hE
    (fun z hz => ?_) (fun z hz => ⟨hz.1, ?_⟩)
  · have h1 : Real.exp (-z.1) ≤ 1 := hz.2.trans (by linarith)
    linarith [Real.exp_le_one_iff.mp h1]
  · have he := Real.exp_pos (-z.1)
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    change max |t1 + _ - t1| |θ1 + _ - θ1| ≤ _
    rw [add_sub_cancel_left, add_sub_cancel_left, abs_mul, abs_mul, abs_of_pos he]
    exact max_le ((mul_le_of_le_one_right he.le (Real.abs_cos_le_one _)).trans hz.2)
      ((mul_le_of_le_one_right he.le (Real.abs_sin_le_one _)).trans hz.2)

/-- **Height norm on the sheet with all holes** (lem:lift, doubling, one full cut as the source). Fix also a lower
bound `g ≤ 1` for the distances between the centres. The lift has polynomially bounded height norm, and around every
other centre `(t₁, θ₁)`, half or full, also its norm at scale `r` is polynomially bounded, for `r ≤ g/4`. -/
theorem fullLift_height_norm_all_centres (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) {δ L C g : ℝ} (hδ : 0 < δ)
    (hδ1 : δ < 1) (hL : 0 ≤ L) (hC : 1 ≤ C) (hg0 : 0 < g) (hg : g ≤ 1) :
    ∃ (B : ℝ) (n : ℕ) (R0 : ℝ), 0 < R0 ∧ ∀ {d R : ℝ} (hd0 : FilledPole d) (hd : d ≤ 1 / 2) (t : Ici (filledDoublingA d))
      (θ0 : ℝ) (hfull : 4 ≤ filledDoublingScale d t.val * (t.val - filledDoublingA d)) (hR : 0 < R) (hR1 : R ≤ 1),
      t.val + 11 ≤ filledDoublingT d + L → R ≤ R0 →
      1 / |d| ≤ C * (1 + |Real.log R|) → ∀ f : CircleMeanZeroC2Jet α,
      (∃ κ : ℝ, R < κ ∧ κ ≤ g / 4 ∧ κ⁻¹ ≤ B * (1 + |Real.log R|) ^ n ∧
        FullLiftHeightBound α δ (filledDoublingA d) t.val θ0 (filledDoublingScale d t.val) R κ (filledDoublingT d + L)
          (fullBoundaryLiftValue hd0 hd t θ0 hfull hR hR1 hα hα1 hδ hδ1 f)
          (B * (1 + |Real.log R|) ^ n * ‖f‖)) ∧
      ∀ t1 θ1 : ℝ, t1 + g / 4 ≤ filledDoublingT d + L →
        (∀ m : ℤ, g ≤ ‖(⟨t1 - t.val, θ1 - θ0 + m * (2 * Real.pi)⟩ : ℂ)‖) →
        PatchC2Bound α {z | filledDoublingA d ≤ (centrePolar t1 θ1 z).1 ∧ Real.exp (-z.1) ≤ g / 4}
          (fun z => fullBoundaryLiftValue hd0 hd t θ0 hfull hR hR1 hα hα1 hδ hδ1 f (centrePolar t1 θ1 z))
          (120 * (B * (1 + |Real.log R|) ^ n * ‖f‖)) := by
  have hmain := fullLift_height_norm hα hα1 hδ hδ1 hL hC (κ0 := g / 4) (by linarith)
  obtain ⟨B, n, R0, hR0, hmain⟩ := hmain
  refine ⟨B, n, R0, hR0, ?_⟩
  intro d R hd0 hd t θ0 hfull hR hR1 ht hRR hdY f
  have hf := hmain hd0 hd t θ0 hfull hR hR1 ht hRR hdY f
  refine ⟨hf, fun t1 θ1 hS hsep => ?_⟩
  obtain ⟨κ, hRκ, hκ, hκinv, h⟩ := hf
  have hk0 := filledDoublingScale_ge_half hd0.le hd t.property
  have hB : 0 ≤ B * (1 + |Real.log R|) ^ n := (inv_pos.mpr (hR.trans hRκ)).le.trans hκinv
  exact h.at_other_centre hα1.le (mul_nonneg hB (norm_nonneg _)) (by linarith) (by nlinarith) hg hS hsep

/-- **The height norm of the full-centre lift at the cut radius of the doubling** (lem:lift, one full cut as the
source). Assumes the data `ExactDoublingCentreOffsets`, proved for the balanced data in `Analytic.DoublingInstance`, which give `log τ = -coupling/d + O(log(1/d))`. For all
small `d`, with `R = (5/2)√τ(d)`, the lift of every zero-mean datum `f` has height norm at most
`B (1 + |log R|)^n ‖f‖`, and around every other centre at distance at least `g` its norm at scale `r` has the same
bound up to the factor 120. -/
theorem doubling_fullLift_height_norm {ι : Type*} (data : ExactDoublingCentreOffsets ι) {α : ℝ≥0}
    (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) {δ L g : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) (hL : 0 ≤ L)
    (hg0 : 0 < g) (hg : g ≤ 1) :
    ∃ (B : ℝ) (n : ℕ), ∀ᶠ d : ℝ in 𝓝[>] (0 : ℝ), ∃ (hd0 : 0 < d) (hd : d ≤ 1 / 2)
      (hR : 0 < articleDoublingCutRadius data d) (hR1 : articleDoublingCutRadius data d ≤ 1),
      ∀ (t : Ici (filledDoublingA d)) (θ0 : ℝ) (hfull : 4 ≤ filledDoublingScale d t.val * (t.val - filledDoublingA d))
        (f : CircleMeanZeroC2Jet α),
      t.val + 11 ≤ filledDoublingT d + L →
      (∃ κ : ℝ, articleDoublingCutRadius data d < κ ∧ κ ≤ g / 4 ∧
        κ⁻¹ ≤ B * (1 + |Real.log (articleDoublingCutRadius data d)|) ^ n ∧
        FullLiftHeightBound α δ (filledDoublingA d) t.val θ0 (filledDoublingScale d t.val)
          (articleDoublingCutRadius data d) κ (filledDoublingT d + L) (fullBoundaryLiftValue hd0 hd t θ0 hfull hR hR1 hα hα1 hδ hδ1 f)
          (B * (1 + |Real.log (articleDoublingCutRadius data d)|) ^ n * ‖f‖)) ∧
      ∀ t1 θ1 : ℝ, t1 + g / 4 ≤ filledDoublingT d + L →
        (∀ m : ℤ, g ≤ ‖(⟨t1 - t.val, θ1 - θ0 + m * (2 * Real.pi)⟩ : ℂ)‖) →
        PatchC2Bound α {z | filledDoublingA d ≤ (centrePolar t1 θ1 z).1 ∧ Real.exp (-z.1) ≤ g / 4}
          (fun z => fullBoundaryLiftValue hd0 hd t θ0 hfull hR hR1 hα hα1 hδ hδ1 f (centrePolar t1 θ1 z))
          (120 * (B * (1 + |Real.log (articleDoublingCutRadius data d)|) ^ n * ‖f‖)) := by
  have hC0 : 0 ≤ 2 / data.coupling := (div_pos two_pos data.coupling_pos).le
  have hmain := fullLift_height_norm_all_centres hα hα1 hδ hδ1 hL
    (le_max_left 1 (2 * (2 / data.coupling) * (1 + |Real.log (5 / 2)|))) hg0 hg
  obtain ⟨B, n, R0, hR0, hmain⟩ := hmain
  refine ⟨B, n, ?_⟩
  filter_upwards [exact_doubling_inverse_parameter_le_log_waist data, data.waistScale_pos,
    exact_doubling_cut_radius_eventually_lt data (ε := min R0 1) (lt_min hR0 one_pos),
    Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with d hpole hτ hsmall hd
  have hR : 0 < articleDoublingCutRadius data d := realizationArticleCutRadius_pos hτ
  have hR2 : articleDoublingCutRadius data d ≤ min R0 1 := by linarith
  have hR1 : articleDoublingCutRadius data d ≤ 1 := hR2.trans (min_le_right _ _)
  refine ⟨hd.1, hd.2.le, hR, hR1, fun t θ0 hfull f ht => ?_⟩
  refine hmain hd.1 hd.2.le t θ0 hfull hR hR1 ht (hR2.trans (min_le_left _ _)) ?_ f
  rw [abs_of_pos hd.1]
  rw [one_div] at hpole ⊢
  exact (article_pole_le_cut_log hτ hC0 hpole).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

/-- **The height norm of the full-centre lift of the doubling for every admissible number `k` of excluded strips**,
`B₁ Y^{n₁} ≤ e^{5k} ≤ E Y^e`, `Y = 1 + |log R|`. The radius is explicit. Assumes the data `ExactDoublingCentreOffsets`, proved for the balanced data in `Analytic.DoublingInstance`. -/
theorem doubling_fullLift_height_norm_at {ι : Type*} (data : ExactDoublingCentreOffsets ι) {α : ℝ≥0}
    (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) {δ L κ0 : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) (hL : 0 ≤ L)
    (hκ0 : 0 < κ0) :
    ∃ (B1 : ℝ) (n1 : ℕ), 1 ≤ B1 ∧ ∀ {E : ℝ}, 1 ≤ E → ∀ e : ℕ,
    ∃ (B : ℝ) (n : ℕ), ∀ᶠ d : ℝ in 𝓝[>] (0 : ℝ), ∃ (hd0 : 0 < d) (hd : d ≤ 1 / 2)
      (hR : 0 < articleDoublingCutRadius data d) (hR1 : articleDoublingCutRadius data d ≤ 1),
      ∀ (t : Ici (filledDoublingA d)) (θ0 : ℝ) (hfull : 4 ≤ filledDoublingScale d t.val * (t.val - filledDoublingA d)), t.val + 11 ≤ filledDoublingT d + L →
      ∀ (f : CircleMeanZeroC2Jet α) (k : ℕ),
      B1 * (1 + |Real.log (articleDoublingCutRadius data d)|) ^ n1 ≤ Real.exp (5 * k) →
      Real.exp (5 * k) ≤ E * (1 + |Real.log (articleDoublingCutRadius data d)|) ^ e →
      articleDoublingCutRadius data d < filledDoublingScale d t.val * stripRadius d t.val k ∧ filledDoublingScale d t.val * stripRadius d t.val k ≤ κ0 ∧
        (filledDoublingScale d t.val * stripRadius d t.val k)⁻¹ ≤ B * (1 + |Real.log (articleDoublingCutRadius data d)|) ^ n ∧
        FullLiftHeightBound α δ (filledDoublingA d) t.val θ0 (filledDoublingScale d t.val)
          (articleDoublingCutRadius data d) (filledDoublingScale d t.val * stripRadius d t.val k) (filledDoublingT d + L)
          (fullBoundaryLiftValue hd0 hd t θ0 hfull hR hR1 hα hα1 hδ hδ1 f)
          (B * (1 + |Real.log (articleDoublingCutRadius data d)|) ^ n * ‖f‖) := by
  have hC0 : 0 ≤ 2 / data.coupling := (div_pos two_pos data.coupling_pos).le
  have hmain := fullLift_height_norm_at hα hα1 hδ hδ1 hL
    (le_max_left 1 (2 * (2 / data.coupling) * (1 + |Real.log (5 / 2)|))) hκ0
  obtain ⟨B1, n1, hB1, hmain⟩ := hmain
  refine ⟨B1, n1, hB1, fun {E} hE e => ?_⟩
  have hmain := hmain hE e
  obtain ⟨B, n, R0, hR0, hmain⟩ := hmain
  refine ⟨B, n, ?_⟩
  filter_upwards [exact_doubling_inverse_parameter_le_log_waist data, data.waistScale_pos,
    exact_doubling_cut_radius_eventually_lt data (ε := min R0 1) (lt_min hR0 one_pos),
    Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with d hpole hτ hsmall hd
  have hR : 0 < articleDoublingCutRadius data d := realizationArticleCutRadius_pos hτ
  have hR2 : articleDoublingCutRadius data d ≤ min R0 1 := by linarith
  have hR1 : articleDoublingCutRadius data d ≤ 1 := hR2.trans (min_le_right _ _)
  refine ⟨hd.1, hd.2.le, hR, hR1, fun t θ0 hfull ht f => ?_⟩
  refine hmain hd.1 hd.2.le t θ0 hfull hR hR1 ht (hR2.trans (min_le_left _ _)) ?_ f
  rw [abs_of_pos hd.1]
  rw [one_div] at hpole ⊢
  exact (article_pole_le_cut_log hτ hC0 hpole).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

/-- The full centres of the doubling, at heights `T_d + x`, `|x| ≤ 1`, lie far from the boundary. -/
theorem full_centre_far {d x : ℝ} (hd0 : 0 < d) (hd : d ≤ 1 / 2) (hx : |x| ≤ 1) :
    filledDoublingA d ≤ filledDoublingT d + x ∧
      4 ≤ filledDoublingScale d (filledDoublingT d + x) * (filledDoublingT d + x - filledDoublingA d) := by
  have hx1 := (abs_le.mp hx).1
  have h2 : (2 : ℝ) ≤ 1 / d := by rw [le_div_iff₀ hd0]; linarith
  have hlog : 0.6931471803 < Real.log (1 / d) := Real.log_two_gt_d9.trans_le (Real.log_le_log (by norm_num) h2)
  have hk := filled_doubling_full_centre_scale_polynomial_lower hd0 hd hx1
  have h3 : (1 : ℝ) ≤ (3 / (20 * Real.exp 1)) * (1 / d) ^ 10 := by
    have h4 : (2 : ℝ) ^ 10 ≤ (1 / d) ^ 10 := pow_le_pow_left₀ (by norm_num) h2 10
    have h5 : (1 : ℝ) / 20 ≤ 3 / (20 * Real.exp 1) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      linarith [Real.exp_one_lt_three]
    calc (1 : ℝ) ≤ 1 / 20 * 2 ^ 10 := by norm_num
      _ ≤ _ := mul_le_mul h5 h4 (by positivity) (by positivity)
  have h6 : 4 ≤ filledDoublingT d + x - filledDoublingA d := by unfold filledDoublingT; linarith
  exact ⟨by linarith, h6.trans (le_mul_of_one_le_left (by linarith) (h3.trans hk))⟩

/-- **The lift from the full cuts of the doubling** (lem:lift, one full cut as the source). Assumes the data `ExactDoublingCentreOffsets`, proved for the balanced data in `Analytic.DoublingInstance`. For all small `d`, with `R = (5/2)√τ(d)`, for every full centre `(T_d + x_i(d), θ₀)` and every
zero-mean datum `f` the lift satisfies the Neumann condition on `t = a`, its height norm is at most
`B (1 + |log R|)^n ‖f‖`, and around every other centre at distance at least `g` its norm at scale `r` has the same bound up
to the factor 120. No assumption on the position of the full centre remains. -/
theorem doubling_fullLift_at_full_centres {ι : Type*} (data : ExactDoublingCentreOffsets ι) {α : ℝ≥0}
    (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) {δ L g : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) (hL : 12 ≤ L)
    (hg0 : 0 < g) (hg : g ≤ 1) :
    ∃ (B : ℝ) (n : ℕ), ∀ᶠ d : ℝ in 𝓝[>] (0 : ℝ), ∃ (hd0 : 0 < d) (hd : d ≤ 1 / 2)
      (hR : 0 < articleDoublingCutRadius data d) (hR1 : articleDoublingCutRadius data d ≤ 1),
      ∀ (i : ι) (t : Ici (filledDoublingA d)), t.val = filledDoublingT d + data.shift d i →
      ∃ hfull : 4 ≤ filledDoublingScale d t.val * (t.val - filledDoublingA d),
      ∀ (θ0 : ℝ) (f : CircleMeanZeroC2Jet α),
      (∀ θ : ℝ, HasDerivWithinAt
        (fun s => fullBoundaryLiftValue hd0 hd t θ0 hfull hR hR1 hα hα1 hδ hδ1 f (s, θ)) 0
        (Ici (filledDoublingA d)) (filledDoublingA d)) ∧
      (∃ κ : ℝ, articleDoublingCutRadius data d < κ ∧ κ ≤ g / 4 ∧
        κ⁻¹ ≤ B * (1 + |Real.log (articleDoublingCutRadius data d)|) ^ n ∧
        FullLiftHeightBound α δ (filledDoublingA d) t.val θ0 (filledDoublingScale d t.val)
          (articleDoublingCutRadius data d) κ
          (filledDoublingT d + L) (fullBoundaryLiftValue hd0 hd t θ0 hfull hR hR1 hα hα1 hδ hδ1 f)
          (B * (1 + |Real.log (articleDoublingCutRadius data d)|) ^ n * ‖f‖)) ∧
      ∀ t1 θ1 : ℝ, t1 + g / 4 ≤ filledDoublingT d + L →
        (∀ m : ℤ, g ≤ ‖(⟨t1 - t.val, θ1 - θ0 + m * (2 * Real.pi)⟩ : ℂ)‖) →
        PatchC2Bound α {z | filledDoublingA d ≤ (centrePolar t1 θ1 z).1 ∧ Real.exp (-z.1) ≤ g / 4}
          (fun z => fullBoundaryLiftValue hd0 hd t θ0 hfull hR hR1 hα hα1 hδ hδ1 f (centrePolar t1 θ1 z))
          (120 * (B * (1 + |Real.log (articleDoublingCutRadius data d)|) ^ n * ‖f‖)) := by
  have hmain := doubling_fullLift_height_norm data hα hα1 hδ hδ1 (by linarith : 0 ≤ L) hg0 hg
  obtain ⟨B, n, hmain⟩ := hmain
  refine ⟨B, n, ?_⟩
  filter_upwards [hmain, exact_doubling_centres_eventually_unit_bounded data] with d hd hshift
  obtain ⟨hd0, hd2, hR, hR1, h⟩ := hd
  refine ⟨hd0, hd2, hR, hR1, fun i t ht => ?_⟩
  have hx := hshift i
  have hfar := (full_centre_far hd0 hd2 hx).2
  rw [← ht] at hfar
  exact ⟨hfar, fun θ0 f => ⟨fullBoundaryLiftValue_neumann hd0 hd2 t θ0 hfar hR hR1 hα hα1 hδ hδ1 f,
    h t θ0 hfar f (by rw [ht]; linarith [(abs_le.mp hx).2])⟩⟩


end Steklov.Realization.Analytic
