module

public import SteklovLean.Realization.Analytic.FullPoleField
public import SteklovLean.Realization.Analytic.MixedHoleSource
public import SteklovLean.Realization.Analytic.SheetSourceFar
public import SteklovLean.Realization.Analytic.SheetSourceNear

/-! This module is a part of a module of the full development: only the declarations needed for the main theorem are kept.
A name mentioned in a comment below and not declared in this repository belongs to the full development. -/
@[expose] public section

/-! For lem:sheet: sources on a sheet with full and half holes, and their parts near one hole and away from the holes. This is
`SheetSource`, `SheetSourceNear` and `SheetSourceFar` for centres at different heights. -/

noncomputable section
open scoped NNReal Topology
namespace Steklov.Realization.Analytic
open Holder Neck Set Filter
local instance localInstance_e126c559_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- A function on the sheet with holes of radii `Sh j` (in `(t, θ)`) around `(τ j, c j)`, of norm at most `M` in the source
space; see `IsSheetSource`, which is the case `τ j = a`. -/
structure IsMixSource {ι : Type*} {a : ℝ} (α : ℝ≥0) (δ : ℝ) (τ c Sh : ι → ℝ) (M : ℝ) (G : FilledCylinder a → ℝ) : Prop where
  size : ∀ (s : ℝ) (p : FilledCylinder a), 0 < s → s ≤ 1 → (∀ j, s ≤ centreDist (τ j) (c j) p) →
    (∀ j, Sh j ≤ centreDist (τ j) (c j) p) → |G p| ≤ M * Real.exp (-δ * p.1.val) / s ^ 2
  holder : ∀ (s : ℝ) (p q : FilledCylinder a), 0 < s → s ≤ 1 → (∀ j, s ≤ centreDist (τ j) (c j) p) →
    (∀ j, Sh j ≤ centreDist (τ j) (c j) p) → (∀ j, Sh j ≤ centreDist (τ j) (c j) q) → dist p q ≤ s / 4 →
    |G p - G q| ≤ M * Real.exp (-δ * p.1.val) / s ^ 2 * (dist p q / s) ^ (α : ℝ)

section
variable {ι : Type*} {a δ M : ℝ} {α : ℝ≥0} {τ c Sh : ι → ℝ} {G : FilledCylinder a → ℝ}

/-- Multiplication by a bounded Lipschitz function. -/
theorem IsMixSource.mul (hα1 : (α : ℝ) ≤ 1) (hM : 0 ≤ M) (h : IsMixSource α δ τ c Sh M G) {m : FilledCylinder a → ℝ} {A0 L : ℝ}
    (hA0 : 0 ≤ A0)
    (hL : 0 ≤ L) (hm : ∀ p, |m p| ≤ A0) (hmL : ∀ p q, |m p - m q| ≤ L * dist p q) :
    IsMixSource α δ τ c Sh ((A0 + L) * M) (fun p => m p * G p) := by
  refine ⟨fun s p hs hs1 hp hp' => ?_, fun s p q hs hs1 hp hp' hq hpq => ?_⟩
  · have h1 := h.size s p hs hs1 hp hp'
    have h2 := mul_le_mul (hm p) h1 (abs_nonneg _) hA0
    rw [abs_mul]
    refine h2.trans ?_
    have h3 : 0 ≤ L * (M * Real.exp (-δ * p.1.val) / s ^ 2) := by positivity
    calc _ ≤ A0 * (M * Real.exp (-δ * p.1.val) / s ^ 2) + L * (M * Real.exp (-δ * p.1.val) / s ^ 2) := le_add_of_nonneg_right h3
      _ = _ := by ring
  · have h1 := h.size s p hs hs1 hp hp'
    have h2 := h.holder s p q hs hs1 hp hp' hq hpq
    have hd := dist_nonneg (x := p) (y := q)
    have hds : dist p q / s ≤ 1 := (div_le_one hs).mpr (by linarith)
    have h3 : dist p q ≤ (dist p q / s) ^ (α : ℝ) := by
      have h4 : dist p q ≤ dist p q / s := (le_div_iff₀ hs).mpr (mul_le_of_le_one_right hd hs1)
      exact h4.trans (Real.self_le_rpow_of_le_one (by positivity) hds hα1)
    set A := M * Real.exp (-δ * p.1.val) / s ^ 2 with hA
    have hAn : 0 ≤ A := by positivity
    set D := (dist p q / s) ^ (α : ℝ) with hD
    have e : m p * G p - m q * G q = (m p - m q) * G p + m q * (G p - G q) := by ring
    have h5 : |(m p - m q) * G p| ≤ L * D * A := by
      rw [abs_mul]
      exact mul_le_mul ((hmL p q).trans (mul_le_mul_of_nonneg_left h3 hL)) h1 (abs_nonneg _) (by positivity)
    have h6 : |m q * (G p - G q)| ≤ A0 * (A * D) := by
      rw [abs_mul]
      exact mul_le_mul (hm q) h2 (abs_nonneg _) hA0
    rw [e]
    calc _ ≤ L * D * A + A0 * (A * D) := (abs_add_le _ _).trans (add_le_add h5 h6)
      _ = (A0 + L) * M * Real.exp (-δ * p.1.val) / s ^ 2 * D := by rw [hA]; ring

/-- Sources are continuous outside the closed holes. -/
theorem IsMixSource.continuousAt [Finite ι] (hα : 0 < (α : ℝ)) (hSh : ∀ j, 0 < Sh j) (h : IsMixSource α δ τ c Sh M G)
    {p : FilledCylinder a} (hp : ∀ j, Sh j < centreDist (τ j) (c j) p) : ContinuousAt G p := by
  obtain ⟨s, hs0, hs1, hsj⟩ : ∃ s : ℝ, 0 < s ∧ s ≤ 1 ∧ ∀ j, s ≤ Sh j := by
    have h1 : ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ j, s ≤ Sh j := eventually_all.mpr fun j => by
      filter_upwards [Ioo_mem_nhdsGT (hSh j)] with s hs using hs.2.le
    obtain ⟨s, h2, h3⟩ := (h1.and (Ioo_mem_nhdsGT (one_pos : (0 : ℝ) < 1))).exists
    exact ⟨s, h3.1, h3.2.le, h2⟩
  have hc (j : ι) : Continuous (centreDist (a := a) (τ j) (c j)) := by unfold centreDist; fun_prop
  have hev : ∀ᶠ q in 𝓝 p, (∀ j, Sh j < centreDist (τ j) (c j) q) ∧ dist q p < s / 4 :=
    (eventually_all.mpr fun j => (hc j).continuousAt.eventually (lt_mem_nhds (hp j))).and
      (Metric.ball_mem_nhds p (by positivity))
  have hlim : Tendsto (fun q => M * Real.exp (-δ * p.1.val) / s ^ 2 * (dist q p / s) ^ (α : ℝ)) (𝓝 p) (𝓝 0) := by
    have h0 : ContinuousAt (fun q : FilledCylinder a =>
        M * Real.exp (-δ * p.1.val) / s ^ 2 * (dist q p / s) ^ (α : ℝ)) p := by
      refine continuousAt_const.mul (ContinuousAt.rpow_const ?_ (Or.inr hα.le))
      fun_prop
    have h1 := h0.tendsto
    simpa [Real.zero_rpow hα.ne'] using h1
  refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero' (Eventually.of_forall fun q => dist_nonneg) ?_ hlim)
  filter_upwards [hev] with q hq
  have := h.holder s p q hs0 hs1 (fun j => (hsj j).trans (hp j).le) (fun j => (hp j).le)
    (fun j => (hq.1 j).le) (by rw [dist_comm]; exact hq.2.le)
  rwa [dist_comm p q, ← Real.dist_eq, dist_comm (G p)] at this

end

/-- The point of the sheet with scaled coordinate `z` at the centre `(τ, c)`; it is meant for `a ≤ τ + z.re / k`. -/
def holeChart (a τ c k : ℝ) (z : ℂ) : FilledCylinder a :=
  (halfLineRetraction a (τ + z.re / k), ((c + z.im / k : ℝ) : AddCircle (2 * Real.pi)))

section
variable {a τ c k : ℝ} (hk : 0 < k)
include hk

theorem holeChart_dist (z w : ℂ) : dist (holeChart a τ c k z) (holeChart a τ c k w) ≤ dist z w / k := by
  have hd : dist z w = ‖z - w‖ := dist_eq_norm z w
  refine max_le ?_ ?_
  · change |max a (τ + z.re / k) - max a (τ + w.re / k)| ≤ _
    refine (abs_max_sub_max_le_max _ _ _ _).trans ?_
    rw [sub_self, abs_zero, max_eq_right (abs_nonneg _), add_sub_add_left_eq_sub, ← sub_div, abs_div, abs_of_pos hk, hd]
    exact div_le_div_of_nonneg_right (Complex.abs_re_le_norm (z - w)) hk.le
  · change dist ((c + z.im / k : ℝ) : AddCircle (2 * Real.pi)) ((c + w.im / k : ℝ) : AddCircle (2 * Real.pi)) ≤ _
    rw [dist_eq_norm, ← AddCircle.coe_sub, ← abs_wrap_eq_norm]
    refine (abs_wrap_le_shift _ 0).trans ?_
    rw [Int.cast_zero, mul_zero, sub_zero, add_sub_add_left_eq_sub, ← sub_div, abs_div, abs_of_pos hk, hd]
    exact div_le_div_of_nonneg_right (Complex.abs_im_le_norm (z - w)) hk.le

theorem holeChart_centreDist {z : ℂ} (hz : ‖z‖ < k * Real.pi) (ha : a ≤ τ + z.re / k) :
    centreDist τ c (holeChart a τ c k z) = ‖z‖ / k := by
  have h1 : |z.im / k| < Real.pi := by
    rw [abs_div, abs_of_pos hk, div_lt_iff₀ hk, mul_comm]
    exact (Complex.abs_im_le_norm _).trans_lt hz
  have h2 : ‖((c + z.im / k : ℝ) : AddCircle (2 * Real.pi)) - (c : AddCircle (2 * Real.pi))‖ = |z.im / k| := by
    rw [← AddCircle.coe_sub, add_sub_cancel_left, ← abs_wrap_eq_norm, wrap_of_abs_lt h1]
  unfold centreDist holeChart
  simp only
  rw [h2, sq_abs, halfLineRetraction_eq ha, add_sub_cancel_left, Complex.norm_eq_sqrt_sq_add_sq,
    show (z.re / k) ^ 2 + (z.im / k) ^ 2 = (z.re ^ 2 + z.im ^ 2) / k ^ 2 by ring,
    Real.sqrt_div (by positivity), Real.sqrt_sq hk.le]

end

/-- **The part of a source near one hole**, half or full. The set `X` is the exterior of the hole in the scaled coordinate,
and `E` is a linear extension from `X` to the plane (lem:extension). -/
theorem exists_mixNearSource_of_extension {ι : Type*} {d δ : ℝ} {α : ℝ≥0} (hd0 : FilledRange d) (hd : d ≤ 1 / 2)
    (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) ≤ 1) (hδ : 0 ≤ δ) (t : Ici (filledDoublingA d)) (τ c Sh : ι → ℝ) (j : ι)
    (ht : t.val = τ j) {R M r0 : ℝ} (hM : 0 ≤ M) (hR : 0 < R) (hr0 : 0 < r0) (hr1 : r0 ≤ 1 / 2)
    (hkr1 : filledDoublingScale d (τ j) * r0 ≤ 1 / 2) (hSk : Sh j = R / filledDoublingScale d (τ j)) (hSh : ∀ i, Sh i ≤ r0 / 2)
    (hsep : ∀ i, i ≠ j → ∀ p : FilledCylinder (filledDoublingA d), centreDist (τ j) (c j) p ≤ 3 * r0 →
      2 * r0 ≤ centreDist (τ i) (c i) p)
    {G : FilledCylinder (filledDoublingA d) → ℝ} (hG : IsMixSource α δ τ c Sh M G)
    (hz : ∀ p, 2 * r0 ≤ centreDist (τ j) (c j) p → G p = 0) {X : Set ℂ} (hXR : ∀ z ∈ X, R ≤ ‖z‖)
    (hXa : ∀ z ∈ X, ‖z‖ ≤ 3 * (filledDoublingScale d (τ j) * r0) →
      filledDoublingScale d (τ j) * (filledDoublingA d - τ j) ≤ z.re)
    (hX : ∀ z : ℂ, R ≤ ‖z‖ → filledDoublingScale d (τ j) * (filledDoublingA d - τ j) ≤ z.re → z ∈ X)
    (E : Source X α → Source ℂ α) (hE : ∀ F (z : X), values (E F) z.val = values F z)
    (hE0 : ∀ F r, R ≤ r → (∀ z : X, r ≤ ‖z.val‖ → values F z = 0) → ∀ z : ℂ, r ≤ ‖z‖ → values (E F) z = 0)
    (hEn : ∀ F, sourceScaledHolderNorm R (E F) ≤ 4 * sourceScaledHolderNorm R F) :
    ∃ q : CompactFourSource α,
      IsAnnularHoleSource (filledDoublingComplexEndDomain d (filledDoublingScale d t.val) (t.val, c j)) R (40 * M) q ∧
      ∀ y : ℝ × ℝ, filledDoublingA d ≤ y.1 → Sh j ≤ holeDist (τ j) (c j) y →
        filledPhysicalPeriodizedForcing t (c j) q.val (sheetJetPoint (filledDoublingA d) y) =
          G (sheetJetPoint (filledDoublingA d) y) / (filledDoublingScale d (τ j)) ^ 2 := by
  classical
  set k := filledDoublingScale d (τ j) with hkd
  have hk : 0 < k := filledDoublingScale_pos_all hd0 hd _
  have ha0 : 0 ≤ filledDoublingA d := filledDoublingA_nonneg hd
  have hRr : R ≤ k * r0 / 2 := by
    have := (div_le_iff₀ hk).mp (hSk ▸ hSh j)
    linarith
  have hπ := Real.pi_gt_three
  have hkr : 0 < k * r0 := by positivity
  let φ : X → FilledCylinder (filledDoublingA d) := fun z => holeChart (filledDoublingA d) (τ j) (c j) k z.val
  have hD (z : X) (hz3 : ‖z.val‖ ≤ 3 * (k * r0)) : centreDist (τ j) (c j) (φ z) = ‖z.val‖ / k :=
    holeChart_centreDist hk (by nlinarith) (by
      have h := hXa z.val z.property hz3
      have h1 : filledDoublingA d - τ j ≤ z.val.re / k := by rwa [le_div_iff₀ hk, mul_comm]
      linarith)
  have hRz (z : X) : 0 < ‖z.val‖ := hR.trans_le (hXR _ z.property)
  have hout (z : X) (hz3 : ‖z.val‖ ≤ 3 * (k * r0)) (i : ι) : Sh i ≤ centreDist (τ i) (c i) (φ z) := by
    by_cases hij : i = j
    · rw [hij, hD z hz3, hSk]
      exact div_le_div_of_nonneg_right (hXR _ z.property) hk.le
    · refine le_trans ?_ (hsep i hij _ (by rw [hD z hz3, div_le_iff₀ hk]; linarith))
      linarith [hSh i]
  have hs2 (z : X) (hz2 : ‖z.val‖ ≤ 2 * (k * r0)) (i : ι) : ‖z.val‖ / k ≤ centreDist (τ i) (c i) (φ z) := by
    by_cases hij : i = j
    · rw [hij, hD z (by linarith)]
    · refine le_trans ?_ (hsep i hij _ (by rw [hD z (by linarith), div_le_iff₀ hk]; linarith))
      rw [div_le_iff₀ hk]
      linarith
  have hs1 (z : X) (hz2 : ‖z.val‖ ≤ 2 * (k * r0)) : ‖z.val‖ / k ≤ 1 := by
    rw [div_le_iff₀ hk]
    nlinarith
  have hexp (p : FilledCylinder (filledDoublingA d)) : M * Real.exp (-δ * p.1.val) ≤ M := by
    refine mul_le_of_le_one_right hM (Real.exp_le_one_iff.mpr ?_)
    have := mul_nonneg hδ (ha0.trans p.1.property)
    linarith
  let f : X → ℝ := fun z => if ‖z.val‖ ≤ 2 * (k * r0) then G (φ z) / k ^ 2 else 0
  have hfz (z : X) (hz2 : 2 * (k * r0) ≤ ‖z.val‖) : f z = 0 := by
    by_cases h : ‖z.val‖ ≤ 2 * (k * r0)
    · simp only [f, if_pos h]
      rw [hz _ (by rw [hD z (by linarith), le_div_iff₀ hk]; linarith), zero_div]
    · simp only [f, if_neg h]
  have hf3 (z : X) (hz3 : ‖z.val‖ ≤ 3 * (k * r0)) : f z = G (φ z) / k ^ 2 := by
    by_cases h : ‖z.val‖ ≤ 2 * (k * r0)
    · simp only [f, if_pos h]
    · rw [hfz z (not_le.mp h).le, hz _ (by rw [hD z hz3, le_div_iff₀ hk]; linarith [not_le.mp h]), zero_div]
  have hfd (z : X) : |f z| ≤ M / ‖z.val‖ ^ 2 := by
    have hzp := hRz z
    by_cases h : ‖z.val‖ ≤ 2 * (k * r0)
    · have h1 := hG.size (‖z.val‖ / k) (φ z) (by positivity) (hs1 z h) (hs2 z h) (hout z (by linarith))
      rw [hf3 z (by linarith), abs_div, abs_of_pos (pow_pos hk 2), div_le_iff₀ (pow_pos hk 2)]
      refine h1.trans ?_
      calc _ ≤ M / (‖z.val‖ / k) ^ 2 := by gcongr; exact hexp _
        _ = _ := by field_simp
    · rw [hfz z (not_le.mp h).le, abs_zero]
      positivity
  have hfR (z : X) : |f z| ≤ M / R ^ 2 := (hfd z).trans (by gcongr; exact (hXR _ z.property))
  have hlocs (s : ℝ) (hs : 0 < s) (z w : X) (hsz : s ≤ ‖z.val‖) (hzw : dist z w ≤ s / 4) (h : ‖z.val‖ ≤ 2 * (k * r0)) :
      |f z - f w| ≤ M / s ^ 2 * (dist z w / s) ^ (α : ℝ) := by
    have hzp := hRz z
    have hdn := dist_nonneg (x := z) (y := w)
    have hw : ‖w.val‖ ≤ 3 * (k * r0) := by
      have h1 : ‖w.val‖ ≤ ‖z.val‖ + dist z w := by
        rw [dist_comm]
        change _ ≤ _ + dist w.val z.val
        rw [dist_eq_norm]
        have := norm_add_le z.val (w.val - z.val)
        rwa [add_sub_cancel] at this
      linarith
    have hφ : dist (φ z) (φ w) ≤ dist z w / k := holeChart_dist (a := filledDoublingA d) (τ := τ j) (c := c j) hk z.val w.val
    have h1 := hG.holder (‖z.val‖ / k) (φ z) (φ w) (by positivity) (hs1 z h) (hs2 z h) (hout z (by linarith)) (hout w hw)
      (hφ.trans (by
        rw [div_div, mul_comm k 4, ← div_div]
        exact div_le_div_of_nonneg_right (by linarith) hk.le))
    rw [hf3 z (by linarith), hf3 w hw, ← sub_div, abs_div, abs_of_pos (pow_pos hk 2), div_le_iff₀ (pow_pos hk 2)]
    refine h1.trans ?_
    have h2 : dist (φ z) (φ w) / (‖z.val‖ / k) ≤ dist z w / s := by
      calc _ ≤ dist z w / k / (‖z.val‖ / k) := by gcongr
        _ = dist z w / ‖z.val‖ := by field_simp
        _ ≤ _ := by gcongr
    have h3 : M * Real.exp (-δ * (φ z).1.val) / (‖z.val‖ / k) ^ 2 ≤ M / s ^ 2 * k ^ 2 := by
      calc _ ≤ M / (‖z.val‖ / k) ^ 2 := by gcongr; exact hexp _
        _ = M / ‖z.val‖ ^ 2 * k ^ 2 := by field_simp
        _ ≤ _ := by gcongr
    calc _ ≤ M / s ^ 2 * k ^ 2 * (dist z w / s) ^ (α : ℝ) :=
          mul_le_mul h3 (Real.rpow_le_rpow (by positivity) h2 hα.le) (by positivity) (by positivity)
      _ = _ := by ring
  have hloc (z w : X) (hzw : dist z w ≤ R / 4) (h : ‖z.val‖ ≤ 2 * (k * r0)) :
      |f z - f w| ≤ M / R ^ 2 * (dist z w / R) ^ (α : ℝ) := hlocs R hR z w (hXR _ z.property) hzw h
  have hA : 0 ≤ M / R ^ 2 := by positivity
  obtain ⟨F, hF, hF1, hF2⟩ := exists_source_of_local hα hα1 hR hfR hA fun z w hzw => by
    by_cases h : ‖z.val‖ ≤ 2 * (k * r0)
    · exact hloc z w hzw h
    · by_cases h' : ‖w.val‖ ≤ 2 * (k * r0)
      · have := hloc w z (by rwa [dist_comm]) h'
        rwa [abs_sub_comm, dist_comm] at this
      · rw [hfz z (not_le.mp h).le, hfz w (not_le.mp h').le, sub_self, abs_zero]
        positivity
  rw [max_eq_left hA] at hF1 hF2
  let Q := E F
  have hQ0 (z : ℂ) (hz2 : 2 * (k * r0) ≤ ‖z‖) : values Q z = 0 :=
    hE0 F _ (by linarith) (fun w hw => (hF w).trans (hfz w hw)) z hz2
  have hQ (z : X) : values Q z.val = f z := (hE F z).trans (hF z)
  have hdom (z : ℂ) (hz0 : z ∈ filledDoublingComplexEndDomain d (filledDoublingScale d t.val) (t.val, c j)) :
      k * (filledDoublingA d - τ j) ≤ z.re := by
    have h := (mem_filledDoublingComplexEndDomain_iff (filledDoublingScale_pos hd0 hd t.property) _ z).mp hz0
    rw [ht] at h
    exact h
  refine ⟨⟨Q, fun z hz4 => hQ0 z (by linarith)⟩, ⟨⟨fun z hz0 hzR => ?_, ?_, fun z _ hz2 => hQ0 z (by linarith)⟩, fun s => ?_,
    fun z hz2 => hQ0 z (by linarith)⟩, ?_⟩
  · refine (le_of_eq (congrArg abs (hQ ⟨z, hX z hzR (hdom z hz0)⟩))).trans ((hfd _).trans ?_)
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  · refine (hEn F).trans ?_
    rw [sourceScaledHolderNorm_eq]
    have hRα := Real.rpow_pos_of_pos hR (α : ℝ)
    have h1 := mul_le_mul_of_nonneg_left hF2 hRα.le
    rw [mul_div_cancel₀ _ hRα.ne'] at h1
    calc _ ≤ 4 * (M / R ^ 2 + (M / R ^ 2 + 8 * (M / R ^ 2))) := by linarith
      _ = _ := by ring
  · -- the annulus of radius `s`
    have hs0 : 0 < s.val := hR.trans_le s.property.1
    set Z : Set ℂ := {z : ℂ | z ∈ filledDoublingComplexEndDomain d (filledDoublingScale d t.val) (t.val, c j) ∧
      s.val ≤ ‖z‖ ∧ ‖z‖ ≤ 2 * s.val} with hZ
    have hZX (z : Z) : z.val ∈ X := hX z.val (s.property.1.trans z.property.2.1) (hdom z.val z.property.1)
    have hZf (z : Z) : values Q z.val = f ⟨z.val, hZX z⟩ := hQ ⟨z.val, hZX z⟩
    have hA1 (z : Z) : |s.val ^ 2 * values Q z.val| ≤ M := by
      rw [hZf z, abs_mul, abs_of_pos (pow_pos hs0 2)]
      calc _ ≤ s.val ^ 2 * (M / ‖z.val‖ ^ 2) := mul_le_mul_of_nonneg_left (hfd ⟨z.val, hZX z⟩) (by positivity)
        _ ≤ s.val ^ 2 * (M / s.val ^ 2) := by gcongr; exact z.property.2.1
        _ = M := by field_simp
    obtain ⟨F1, hF1v, hF1a, hF1b⟩ := exists_source_of_local hα hα1 hs0 hA1 hM fun z w hzw => by
      have key : |f ⟨z.val, hZX z⟩ - f ⟨w.val, hZX w⟩| ≤ M / s.val ^ 2 * (dist z w / s.val) ^ (α : ℝ) := by
        by_cases h : ‖z.val‖ ≤ 2 * (k * r0)
        · exact hlocs s.val hs0 ⟨z.val, hZX z⟩ ⟨w.val, hZX w⟩ z.property.2.1 hzw h
        · by_cases h' : ‖w.val‖ ≤ 2 * (k * r0)
          · have := hlocs s.val hs0 ⟨w.val, hZX w⟩ ⟨z.val, hZX z⟩ w.property.2.1 (by rw [dist_comm]; exact hzw) h'
            rw [abs_sub_comm, dist_comm] at this
            exact this
          · rw [hfz ⟨z.val, hZX z⟩ (not_le.mp h).le, hfz ⟨w.val, hZX w⟩ (not_le.mp h').le, sub_self, abs_zero]
            positivity
      rw [hZf z, hZf w, ← mul_sub, abs_mul, abs_of_pos (pow_pos hs0 2)]
      calc _ ≤ s.val ^ 2 * (M / s.val ^ 2 * (dist z w / s.val) ^ (α : ℝ)) := mul_le_mul_of_nonneg_left key (by positivity)
        _ = _ := by field_simp
    have hFe : s.val ^ 2 • sourceRestriction Z Q = F1 := source_ext fun z => (hF1v z).symm
    rw [max_eq_left hM] at hF1a hF1b
    change sourceScaledHolderNorm s.val (s.val ^ 2 • sourceRestriction Z Q) ≤ 40 * M
    rw [hFe, sourceScaledHolderNorm_eq]
    have hsα := Real.rpow_pos_of_pos hs0 (α : ℝ)
    have h1 := mul_le_mul_of_nonneg_left hF1b hsα.le
    rw [mul_div_cancel₀ _ hsα.ne'] at h1
    linarith
  · intro y hy hyR
    have hsum := filledPhysicalPeriodizedForcing_real t (halfLineRetraction (filledDoublingA d) y.1) (c j) y.2 Q
    have htk : filledDoublingScale d t.val = k := by rw [ht]
    rw [htk, ht, halfLineRetraction_eq hy] at hsum
    have him (n : ℤ) : (⟨k * (y.1 - τ j), k * (y.2 - c j)⟩ : ℂ) + (((n : ℝ) * (2 * Real.pi * k) : ℝ) : ℂ) * Complex.I =
        ⟨k * (y.1 - τ j), k * (y.2 - c j + 2 * Real.pi * n)⟩ := by
      apply Complex.ext <;> simp
      ring
    obtain ⟨n0, hw0⟩ : ∃ n0 : ℤ, y.2 - c j + 2 * Real.pi * n0 = wrap (y.2 - c j) := by
      refine ⟨-round ((y.2 - c j) / (2 * Real.pi)), ?_⟩
      unfold wrap
      push_cast
      ring
    have hother (n : ℤ) (hn : n ≠ n0) : values Q ((⟨k * (y.1 - τ j), k * (y.2 - c j)⟩ : ℂ) +
        (((n : ℝ) * (2 * Real.pi * k) : ℝ) : ℂ) * Complex.I) = 0 := by
      rw [him]
      refine hQ0 _ (le_trans ?_ (Complex.abs_im_le_norm _))
      change _ ≤ |k * (y.2 - c j + 2 * Real.pi * n)|
      have e : y.2 - c j + 2 * Real.pi * n = 2 * Real.pi * ((n - n0 : ℤ) : ℝ) + wrap (y.2 - c j) := by
        rw [← hw0]
        push_cast
        ring
      have h1 : (1 : ℝ) ≤ |((n - n0 : ℤ) : ℝ)| := by
        exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hn)
      have h2 : Real.pi ≤ |y.2 - c j + 2 * Real.pi * n| := by
        have h3 := abs_sub_abs_le_abs_sub (2 * Real.pi * ((n - n0 : ℤ) : ℝ)) (-wrap (y.2 - c j))
        rw [abs_neg, sub_neg_eq_add, ← e, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)] at h3
        have h4 := abs_wrap_le_pi (y.2 - c j)
        nlinarith
      rw [abs_mul, abs_of_pos hk]
      nlinarith
    have hval := hsum.trans (tsum_eq_single n0 hother)
    refine hval.trans ?_
    rw [him, hw0]
    set z : ℂ := ⟨k * (y.1 - τ j), k * wrap (y.2 - c j)⟩ with hzd
    have hzn : ‖z‖ = k * holeDist (τ j) (c j) y := by
      rw [Complex.norm_eq_sqrt_sq_add_sq, hzd]
      simp only
      rw [show (k * (y.1 - τ j)) ^ 2 + (k * wrap (y.2 - c j)) ^ 2 = k ^ 2 * ((y.1 - τ j) ^ 2 + wrap (y.2 - c j) ^ 2) by ring,
        Real.sqrt_mul (by positivity), Real.sqrt_sq hk.le, holeDist]
    have hzm : z ∈ X := by
      refine hX z ?_ (mul_le_mul_of_nonneg_left (by linarith) hk.le)
      rw [hzn, mul_comm]
      exact (div_le_iff₀ hk).mp (hSk ▸ hyR)
    have hφz : φ ⟨z, hzm⟩ = sheetJetPoint (filledDoublingA d) y := by
      refine Prod.ext ?_ ?_
      · change halfLineRetraction (filledDoublingA d) (τ j + k * (y.1 - τ j) / k) = halfLineRetraction (filledDoublingA d) y.1
        rw [mul_div_cancel_left₀ _ hk.ne', add_sub_cancel]
      · change ((c j + k * wrap (y.2 - c j) / k : ℝ) : AddCircle (2 * Real.pi)) = (y.2 : AddCircle (2 * Real.pi))
        rw [mul_div_cancel_left₀ _ hk.ne', ← hw0, show c j + (y.2 - c j + 2 * Real.pi * n0) = y.2 + n0 • (2 * Real.pi) by
          rw [zsmul_eq_mul]; ring]
        rw [AddCircle.coe_add, AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero, add_zero]
    refine (hQ ⟨z, hzm⟩).trans ?_
    by_cases h : ‖z‖ ≤ 2 * (k * r0)
    · rw [hf3 ⟨z, hzm⟩ (by change ‖z‖ ≤ _; linarith), hφz]
    · rw [hfz ⟨z, hzm⟩ (not_le.mp h).le, hz _ ?_, zero_div]
      rw [centreDist_sheetJetPoint _ _ hy]
      rw [hzn] at h
      by_contra hcon
      nlinarith [not_le.mp hcon, not_le.mp h]

/-- The two cases: a half centre `τ j = a`, or a full centre at distance at least `3 r₀` from the boundary. -/
theorem exists_mixNearSource {ι : Type*} {d δ : ℝ} {α : ℝ≥0} (hd0 : FilledRange d) (hd : d ≤ 1 / 2)
    (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) ≤ 1) (hδ : 0 ≤ δ) (t : Ici (filledDoublingA d)) (τ c Sh : ι → ℝ) (j : ι)
    (ht : t.val = τ j) {R M r0 : ℝ} (hcase : τ j = filledDoublingA d ∨ filledDoublingA d + 3 * r0 ≤ τ j) (hM : 0 ≤ M)
    (hR : 0 < R) (hr0 : 0 < r0) (hr1 : r0 ≤ 1 / 2)
    (hkr1 : filledDoublingScale d (τ j) * r0 ≤ 1 / 2) (hSk : Sh j = R / filledDoublingScale d (τ j)) (hSh : ∀ i, Sh i ≤ r0 / 2)
    (hsep : ∀ i, i ≠ j → ∀ p : FilledCylinder (filledDoublingA d), centreDist (τ j) (c j) p ≤ 3 * r0 →
      2 * r0 ≤ centreDist (τ i) (c i) p)
    {G : FilledCylinder (filledDoublingA d) → ℝ} (hG : IsMixSource α δ τ c Sh M G)
    (hz : ∀ p, 2 * r0 ≤ centreDist (τ j) (c j) p → G p = 0) :
    ∃ q : CompactFourSource α,
      IsAnnularHoleSource (filledDoublingComplexEndDomain d (filledDoublingScale d t.val) (t.val, c j)) R (40 * M) q ∧
      ∀ y : ℝ × ℝ, filledDoublingA d ≤ y.1 → Sh j ≤ holeDist (τ j) (c j) y →
        filledPhysicalPeriodizedForcing t (c j) q.val (sheetJetPoint (filledDoublingA d) y) =
          G (sheetJetPoint (filledDoublingA d) y) / (filledDoublingScale d (τ j)) ^ 2 := by
  have hk : 0 < filledDoublingScale d (τ j) := filledDoublingScale_pos_all hd0 hd _
  rcases hcase with h | h
  · have e : filledDoublingScale d (τ j) * (filledDoublingA d - τ j) = 0 := by rw [h, sub_self, mul_zero]
    exact exists_mixNearSource_of_extension hd0 hd hα hα1 hδ t τ c Sh j ht hM hR hr0 hr1 hkr1 hSk hSh hsep hG hz
      (X := halfClosedExterior R) (fun z hz => hz.2) (fun z hz _ => by rw [e]; exact hz.1)
      (fun z h1 h2 => ⟨by rwa [e] at h2, h1⟩) (halfExteriorSourceExtensionCLM hR α)
      (fun F z => halfExteriorSourceExtension_on_exterior hR F z)
      (fun F r hr h0 z hz => halfExteriorSourceExtension_zero_far hR hr F h0 z hz)
      (fun F => scaledNorm_halfExteriorSourceExtension_le_four hR hα1 F hR.le)
  · exact exists_mixNearSource_of_extension hd0 hd hα hα1 hδ t τ c Sh j ht hM hR hr0 hr1 hkr1 hSk hSh hsep hG hz
      (X := fullClosedExterior R) (fun z hz => hz) (fun z _ h3 => by
        have h1 := (abs_le.mp (Complex.abs_re_le_norm z)).1
        nlinarith)
      (fun z h1 _ => h1) (fullExteriorSourceExtension hR hα hα1)
      (fun F z => fullExteriorSourceExtension_on_exterior hR hα hα1 F z)
      (fun F r hr h0 z hz => fullExteriorSourceExtension_zero_far hR hα hα1 hr F h0 z hz)
      (fun F => scaledNorm_fullExteriorSourceExtension_le hR hα hα1 F)

/-- **The part of a source away from the holes** is a source on the filled sheet. -/
theorem exists_mixFarSource {α : ℝ≥0} (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) ≤ 1) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {ι : Type*} {d δ : ℝ} (hd0 : FilledRange d) (hd : d ≤ 1 / 2) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) (τ c Sh : ι → ℝ)
      {M r0 : ℝ} (hM : 0 ≤ M) (hr0 : 0 < r0) (hr1 : r0 ≤ 1) (hSh : ∀ j, Sh j ≤ r0 / 2) {G : FilledCylinder (filledDoublingA d) → ℝ},
      IsMixSource α δ τ c Sh M G → (∀ p, (∃ j, centreDist (τ j) (c j) p ≤ r0) → G p = 0) →
      ∃ H : FilledCylinderSource (filledDoublingA d) α, (∀ p, values H p = farFactor d δ p.1.val * G p) ∧
        ‖H‖ ≤ K * M / r0 ^ 3 := by
  have hW := articleOmegaLogProfileBound_one_nonneg (d := 1 / 2) (FilledRange.of_nonneg (by norm_num)) le_rfl
  set W := (1 + articleOmegaLogProfileBound 1) * Real.exp (1 + articleOmegaLogProfileBound 1) with hWd
  have hW0 : 0 ≤ W := by positivity
  refine ⟨36 + 12 * W, by positivity, ?_⟩
  intro ι d δ hd0 hd hδ hδ1 τ c Sh M r0 hM hr0 hr1 hSh G hG hz
  have hE (t : ℝ) : 0 < farFactor d δ t := Real.exp_pos _
  have hEe {t : ℝ} (ht : filledDoublingA d ≤ t) : farFactor d δ t * Real.exp (-δ * t) ≤ 3 := by
    unfold farFactor
    rw [← Real.exp_add]
    refine le_trans (le_of_eq (congrArg Real.exp ?_)) (exp_logWeight_le hd0 hd ht)
    ring
  -- the bound at distance `s`
  have hsz (s : ℝ) (p : FilledCylinder (filledDoublingA d)) (hs : 0 < s) (hs1 : s ≤ 1) (hp : ∀ j, s ≤ centreDist (τ j) (c j) p)
      (hp' : ∀ j, Sh j ≤ centreDist (τ j) (c j) p) : farFactor d δ p.1.val * |G p| ≤ 3 * M / s ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left (hG.size s p hs hs1 hp hp') (hE p.1.val).le
    refine h1.trans ?_
    calc _ = farFactor d δ p.1.val * Real.exp (-δ * p.1.val) * (M / s ^ 2) := by ring
      _ ≤ 3 * (M / s ^ 2) := mul_le_mul_of_nonneg_right (hEe p.1.property) (by positivity)
      _ = _ := by ring
  have hsup (p : FilledCylinder (filledDoublingA d)) : |farFactor d δ p.1.val * G p| ≤ 3 * M / r0 ^ 2 := by
    by_cases h : ∃ j, centreDist (τ j) (c j) p ≤ r0
    · rw [hz p h, mul_zero, abs_zero]
      positivity
    · push Not at h
      rw [abs_mul, abs_of_pos (hE _)]
      exact hsz r0 p hr0 hr1 (fun j => (h j).le) fun j => by linarith [h j, hSh j]
  -- points at small distance, one of them away from the holes
  have hloc (p q : FilledCylinder (filledDoublingA d)) (hpq : dist p q ≤ r0 / 4)
      (hp : ∀ j, r0 < centreDist (τ j) (c j) p) :
      |farFactor d δ p.1.val * G p - farFactor d δ q.1.val * G q| ≤ (3 + 12 * W) * M / r0 ^ 2 * (dist p q / r0) ^ (α : ℝ) := by
    have hq (j : ι) : r0 / 2 ≤ centreDist (τ j) (c j) q := by
      have := (abs_le.mp (centreDist_lipschitz (τ j) (c j) p q)).2
      linarith [hp j]
    have hdp := dist_nonneg (x := p) (y := q)
    have h1 := hG.holder r0 p q hr0 hr1 (fun j => (hp j).le) (fun j => by linarith [hp j, hSh j]) (fun j => (hSh j).trans (hq j)) (by linarith)
    have h2 := hsz (r0 / 2) q (by positivity) (by linarith) hq fun j => (hSh j).trans (hq j)
    have ht : |p.1.val - q.1.val| ≤ dist p q := le_max_left (dist p.1 q.1) _
    have h3 := farFactor_sub_le hd0 hd hδ hδ1 p.1.property q.1.property (by linarith)
    have hds : dist p q / r0 ≤ 1 := (div_le_one hr0).mpr (by linarith)
    have h4 : dist p q ≤ (dist p q / r0) ^ (α : ℝ) := by
      have h5 : dist p q ≤ dist p q / r0 := (le_div_iff₀ hr0).mpr (mul_le_of_le_one_right hdp hr1)
      exact h5.trans (Real.self_le_rpow_of_le_one (by positivity) hds hα1)
    set D := (dist p q / r0) ^ (α : ℝ) with hD
    have hD0 : 0 ≤ D := hdp.trans h4
    have e : farFactor d δ p.1.val * G p - farFactor d δ q.1.val * G q =
        farFactor d δ p.1.val * (G p - G q) + (farFactor d δ p.1.val - farFactor d δ q.1.val) * G q := by ring
    have h6 : |farFactor d δ p.1.val * (G p - G q)| ≤ 3 * M / r0 ^ 2 * D := by
      rw [abs_mul, abs_of_pos (hE _)]
      refine (mul_le_mul_of_nonneg_left h1 (hE _).le).trans ?_
      calc _ = farFactor d δ p.1.val * Real.exp (-δ * p.1.val) * (M / r0 ^ 2 * D) := by ring
        _ ≤ 3 * (M / r0 ^ 2 * D) := mul_le_mul_of_nonneg_right (hEe p.1.property) (by positivity)
        _ = _ := by ring
    have h7 : |(farFactor d δ p.1.val - farFactor d δ q.1.val) * G q| ≤ 12 * W * M / r0 ^ 2 * D := by
      rw [abs_mul]
      refine (mul_le_mul_of_nonneg_right h3 (abs_nonneg _)).trans ?_
      calc _ = W * |p.1.val - q.1.val| * (farFactor d δ q.1.val * |G q|) := by ring
        _ ≤ W * D * (3 * M / (r0 / 2) ^ 2) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (ht.trans h4) hW0) h2 (mul_nonneg (hE _).le (abs_nonneg _)) (by positivity)
        _ = _ := by field_simp; ring
    rw [e]
    calc _ ≤ 3 * M / r0 ^ 2 * D + 12 * W * M / r0 ^ 2 * D := (abs_add_le _ _).trans (add_le_add h6 h7)
      _ = _ := by ring
  obtain ⟨H, hH, h1, h2⟩ := exists_source_of_local (X := FilledCylinder (filledDoublingA d)) hα hα1
    (f := fun p => farFactor d δ p.1.val * G p) (A := 3 * M / r0 ^ 2) (H := (3 + 12 * W) * M / r0 ^ 2) hr0 hsup (by positivity)
    fun p q hpq => by
      by_cases hp : ∃ j, centreDist (τ j) (c j) p ≤ r0
      · by_cases hq : ∃ j, centreDist (τ j) (c j) q ≤ r0
        · simp only [hz p hp, hz q hq, mul_zero, sub_self, abs_zero]
          positivity
        · push Not at hq
          have := hloc q p (by rwa [dist_comm]) hq
          rwa [abs_sub_comm, dist_comm] at this
      · push Not at hp
        exact hloc p q hpq hp
  refine ⟨H, hH, ?_⟩
  have hA : (0 : ℝ) ≤ 3 * M / r0 ^ 2 := by positivity
  rw [max_eq_left hA] at h1 h2
  have hα' : r0 ≤ r0 ^ (α : ℝ) := Real.self_le_rpow_of_le_one hr0.le hr1 hα1
  have h3 : r0 ^ 3 ≤ r0 ^ 2 := pow_le_pow_of_le_one hr0.le hr1 (by norm_num)
  rw [norm_source_eq]
  refine max_le (h1.trans ?_) (h2.trans ?_)
  · calc 3 * M / r0 ^ 2 ≤ 3 * M / r0 ^ 3 := by gcongr
      _ ≤ _ := by gcongr; linarith
  · calc _ ≤ ((3 + 12 * W) * M / r0 ^ 2 + 8 * (3 * M / r0 ^ 2)) / r0 := by gcongr
      _ = (27 + 12 * W) * M / r0 ^ 3 := by field_simp; ring
      _ ≤ _ := by gcongr; linarith


end Steklov.Realization.Analytic
