module

public import SteklovLean.Realization.Analytic.DoublingSheetAway
public import SteklovLean.Realization.Nonlinear.SheetRemainder

@[expose] public section

/-! **lem:nonlinear on the sheets with their collars.** The chart of a sheet is `gluedChart`: the collar maps near the centres and the outer sheet elsewhere. `gluedChart_quadratic`: the quadratic
estimates in the collars and on the outer sheet give `SheetQuadratic` on the whole sheet, with the weight constant `μ = s/1000`, where `s` is a lower bound for the sizes of the holes. `doubling_away_quadratic` and
`stacking_away_quadratic` choose the patches away from the collars, as `SheetComparison.away` and `StackSheetComparison.patch` do. -/
noncomputable section
open Set Metric Filter Topology
open scoped ContDiff NNReal
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.AnnulusGraph SteklovLean.Realization.Finite.FreeBoundary
open SteklovLean.Realization.Finite.BridgeScale hiding patchPoint
open SteklovLean.Realization.Finite.StackOuter hiding planeC
open SteklovLean.Realization.Finite.FieldChord
namespace Steklov.Realization.Nonlinear
open Analytic Analytic.Jets Analytic.Holder Analytic.Neck Analytic.Collar
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
local notation "Phase" => ExteriorAmbient × ExteriorAmbient
local notation "T₀" => Real.artanh (4 / 5 : ℝ)
local instance localInstance_ca5b502f_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- **The quadratic estimate under the dilation by `1/2`.** -/
theorem QuadraticOn.dilate {β : Phase × ℝ → Phase} {α R ρ K : ℝ} {D E : Set (ℝ × ℝ)} {X : ℝ × ℝ → ExteriorAmbient} (h : QuadraticOn β α R ρ K D X) (hα : 0 ≤ α) (hα1 : α ≤ 1) (hR : 0 < R) (hK : 0 ≤ K) (hρ : 0 ≤ ρ)
    (hD : ∀ v ∈ D, (2 : ℝ) • v ∈ E) (hE : ∀ w ∈ E, (1 / 2 : ℝ) • w ∈ D) : QuadraticOn β α (R / 2) (ρ / 8) (64 * K) E fun w => X ((1 / 2 : ℝ) • w) := by
  intro w w' m m' e hw hw' hm hm' he a a' b b' jw jw' jd
  have p2 (v : ℝ × ℝ) : patchPoint 0 0 2 v = (2 : ℝ) • v := by simp [patchPoint, Prod.ext_iff]
  have ph (v : ℝ × ℝ) : patchPoint 0 0 (1 / 2) v = (1 / 2 : ℝ) • v := by simp [patchPoint, Prod.ext_iff]
  have o (i : Fin 6) : (0 : ℝ) ≤ 2 ^ jetOrder i ∧ (2 : ℝ) ^ jetOrder i ≤ 4 := by fin_cases i <;> norm_num [jetOrder]
  have hd2 (x y : ℝ × ℝ) : hd α ((2 : ℝ) • x) ((2 : ℝ) • y) ≤ 2 * hd α x y := by
    simp only [hd, dist_smul₀, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    rw [Real.mul_rpow (by norm_num) dist_nonneg]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg dist_nonneg _)
    calc (2 : ℝ) ^ α ≤ 2 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hα1
      _ = 2 := Real.rpow_one _
  have jet (f : ℝ × ℝ → ℝ) (v : ℝ × ℝ) (i : Fin 6) : vjet (fun v => f ((2 : ℝ) • v)) v i = 2 ^ jetOrder i * vjet f ((2 : ℝ) • v) i := by
    have := vjet_patch 0 0 (r := 2) f v i
    simpa only [p2] using this
  have up {g : ℝ × ℝ → Fin 6 → ℝ} {f : ℝ × ℝ → Fin 6 → ℝ} {N : ℝ} (hN : 0 ≤ N) (hf : VB E (hd α) N f) (hg : ∀ v i, g v i = 2 ^ jetOrder i * f ((2 : ℝ) • v) i) : VB D (hd α) (8 * N) g := by
    refine ⟨fun v hv => (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_, fun v hv v' hv' => (pi_norm_le_iff_of_nonneg (mul_nonneg (by positivity) (hd_nonneg α v v'))).mpr fun i => ?_⟩
    · rw [hg, norm_mul, Real.norm_of_nonneg (o i).1]
      have := (norm_le_pi_norm _ i).trans (hf.bound _ (hD v hv))
      nlinarith [mul_le_mul (o i).2 this (norm_nonneg _) (by norm_num)]
    · rw [Pi.sub_apply, hg, hg, ← mul_sub, norm_mul, Real.norm_of_nonneg (o i).1]
      have h1 : ‖f ((2 : ℝ) • v) i - f ((2 : ℝ) • v') i‖ ≤ N * hd α ((2 : ℝ) • v) ((2 : ℝ) • v') := (norm_le_pi_norm (f ((2 : ℝ) • v) - f ((2 : ℝ) • v')) i).trans (hf.incr _ (hD v hv) _ (hD v' hv'))
      have h2 := h1.trans (mul_le_mul_of_nonneg_left (hd2 v v') hN)
      calc _ ≤ 4 * (N * (2 * hd α v v')) := mul_le_mul (o i).2 h2 (norm_nonneg _) (by norm_num)
        _ = _ := by ring
  have cs : ContDiff ℝ 2 fun v : ℝ × ℝ => (2 : ℝ) • v := contDiff_const_smul _
  have q := h (fun v => w ((2 : ℝ) • v)) (fun v => w' ((2 : ℝ) • v)) (8 * m) (8 * m') (8 * e) (fun v hv => (hw _ (hD v hv)).comp v cs.contDiffAt) (fun v hv => (hw' _ (hD v hv)).comp v cs.contDiffAt)
    (by positivity) (by positivity) (by positivity) (by linarith) (by linarith) (by nlinarith) (by nlinarith) (up hm jw (jet w)) (up hm' jw' (jet w'))
    (up he jd fun v i => by rw [Pi.sub_apply, Pi.sub_apply, jet, jet]; ring)
  have e2 (v : ℝ × ℝ) : (2 : ℝ) • (1 / 2 : ℝ) • v = v := by rw [smul_smul]; norm_num
  have key (f : ℝ × ℝ → ℝ) (v : ℝ × ℝ) : Nonlinear.chartRemainder β (fun w => X ((1 / 2 : ℝ) • w)) (R / 2) f v = 1 / 4 * Nonlinear.chartRemainder β X R (fun v => f ((2 : ℝ) • v)) ((1 / 2 : ℝ) • v) := by
    have h1 := chartRemainder_patch 0 0 (r := 1 / 2) (by norm_num) β X (R / 2) (fun v => f ((2 : ℝ) • v)) v
    have h2 := chartRemainder_patch 0 0 (r := 1) (by norm_num) β X R (fun v => f ((2 : ℝ) • v)) ((1 / 2 : ℝ) • v)
    have p1 (v : ℝ × ℝ) : patchPoint 0 0 1 v = v := by simp [patchPoint]
    simp only [ph, e2] at h1
    simp only [p1] at h2
    rw [h1, h2]; ring
  have hdh (x y : ℝ × ℝ) : hd α ((1 / 2 : ℝ) • x) ((1 / 2 : ℝ) • y) ≤ hd α x y := by
    simp only [hd, dist_smul₀, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    exact Real.rpow_le_rpow (by positivity) (by linarith [dist_nonneg (x := x) (y := y)]) hα
  have Q0 : 0 ≤ K / R * ((8 * m + 8 * m') * (8 * e)) := by positivity
  have eK : 64 * K / (R / 2) * ((m + m') * e) = 2 * (K / R * ((8 * m + 8 * m') * (8 * e))) := by field_simp; ring
  rw [eK]
  constructor
  · intro v hv
    have := q.bound _ (hE v hv)
    rw [key, key, ← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
    linarith
  · intro v hv v' hv'
    have h1 := (q.incr _ (hE v hv) _ (hE v' hv')).trans (mul_le_mul_of_nonneg_left (hdh v v') Q0)
    have h0 : 0 ≤ K / R * ((8 * m + 8 * m') * (8 * e)) * hd α v v' := mul_nonneg Q0 (hd_nonneg α v v')
    rw [key, key, key, key, ← mul_sub, ← mul_sub, ← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
    linarith

/-- **The weight on the ends**: `λ(t) r` controls `e^{δ t}`. -/
theorem end_weight {c δ t s r : ℝ} (hc : 1 / 4 ≤ neckScale c) (hδ1 : δ ≤ 1) (ht : 0 ≤ t) (hs : 0 < s) (hr : s / 100 ≤ r) : s / 1000 * Real.exp (δ * t) ≤ annulusRadius c t * r := by
  have h1 : Real.exp (δ * t) ≤ Real.exp t := Real.exp_le_exp.mpr (mul_le_of_le_one_left ht hδ1)
  have h2 : Real.exp t / 8 ≤ annulusRadius c t := by
    have : Real.exp t / 2 ≤ Real.cosh t := by rw [Real.cosh_eq]; linarith [Real.exp_pos (-t)]
    have h3 := mul_le_mul hc this (by positivity) (by linarith : 0 ≤ neckScale c)
    unfold annulusRadius
    linarith
  have h4 := mul_le_mul h2 hr (by positivity) ((by positivity : 0 ≤ Real.exp t / 8).trans h2)
  nlinarith [mul_le_mul_of_nonneg_left h1 hs.le, Real.exp_pos t]

/-- **The quadratic estimate in the collar of a centre**, for the map `Z` and the patches of `ChartPiece`. -/
def ChartPieceQuadratic (β : Phase × ℝ → Phase) (ρ₀ K₀ σ a c t l R : ℝ) (Z : ℂ → ExteriorAmbient) : Prop :=
  ∀ (α s : ℝ) (z₀ : ℂ) (D : Set (ℝ × ℝ)), 0 ≤ α → α ≤ 1 → σ * R ≤ s → s ≤ R / 2 → a ≤ t + z₀.re / l → IsOpen D → Convex ℝ D → D ⊆ ball 0 (1 / 2) →
    (∀ v ∈ D, a < t + (z₀ + s • Jets.planeC v).re / l) →
    (∀ v ∈ ball (0 : ℝ × ℝ) 1, 13 / 20 * R < ‖z₀ + s • Jets.planeC v‖ ∧ ‖z₀ + s • Jets.planeC v‖ < 37 / 20 * R) →
    QuadraticOn β α (annulusRadius c (t + z₀.re / l) * (s / l)) ρ₀ K₀ D fun v => Z (z₀ + s • Jets.planeC v)

section chart
variable {J : Type} {R : ℝ} {t θ l : J → ℝ} {O : ℝ × ℝ → ExteriorAmbient} {Z : J → ℂ → ExteriorAmbient}

/-- **The quadratic estimate on the whole sheet.** -/
theorem gluedChart_quadratic {β : Phase × ℝ → Phase} {α δ a c K ρ₀ K₀ s : ℝ} (hZ : ∀ j, ChartPieceQuadratic β ρ₀ K₀ (1 / 20) a c (t j) (l j) R (Z j)) (hv : CentresApart R t θ l) (hR : 0 < R) (hR1 : R ≤ 1 / 4)
    (hl : ∀ j, 1 / 2 ≤ l j) (hc : 0 < c) (hc1 : c < 1) (hc4 : 1 / 4 ≤ neckScale c) (ha : 0 ≤ a) (hα : 0 ≤ α) (hα1 : α ≤ 1) (hδ1 : δ ≤ 1) (hK : 0 < K) (hρ₀ : 0 < ρ₀) (hK₀ : 0 ≤ K₀)
    (hs : 0 < s) (hsl : ∀ j, s ≤ 7 / 4 * R / l j) {ρ : ℝ × ℝ → ℝ} (hρ : ∀ p ∈ openSheet a t θ (fun j => R / l j), ∀ j, ρ p ≤ K * holeDist (t j) (θ j) p)
    (away : ∀ p ∈ openSheet a t θ (fun j => R / l j), (∀ j, 7 / 4 * R ≤ ‖centreCoord (t j) (θ j) (l j) p‖) → ∃ r, IsScaleAt t θ r p ∧ ρ p ≤ 90 * K * r ∧ s / 40 ≤ r ∧ ∀ E : Set (ℝ × ℝ), IsOpen E → Convex ℝ E →
      E ⊆ ball 0 1 → (∀ v ∈ E, patchPoint p.1 p.2 r v ∈ openSheet a t θ (fun j => R / l j)) →
      QuadraticOn β α (annulusRadius c p.1 * r) ρ₀ K₀ E fun v => gluedChart R t θ l O Z (patchPoint p.1 p.2 r v)) :
    SheetQuadratic β α δ a t θ (fun j => R / l j) (annulusRadius c) ρ (90 * K) (s / 1000) (ρ₀ / 8) (64 * K₀) (gluedChart R t θ l O Z) := by
  intro p hp
  by_cases near : ∃ j, ‖centreCoord (t j) (θ j) (l j) p‖ < 7 / 4 * R
  · obtain ⟨p0, pj⟩ := hp
    obtain ⟨j, hj⟩ := near
    have l0 : 0 < l j := by linarith [hl j]
    have hd := hj
    rw [norm_centreCoord l0] at hd
    set r := R / (40 * l j) with hrd
    have hr : 0 < r := by positivity
    have rl : l j * r = R / 40 := by rw [hrd]; field_simp
    have r2 : r ≤ R / 20 := by rw [hrd]; exact div_le_div_of_nonneg_left hR.le (by norm_num) (by linarith [hl j])
    have hd' : holeDist (t j) (θ j) p ≤ 70 * r := by
      refine le_of_mul_le_mul_left ?_ l0
      linarith
    have pjj := pj j
    have low : R < ‖centreCoord (t j) (θ j) (l j) p‖ := by
      rw [norm_centreCoord l0]
      rw [div_lt_iff₀ l0] at pjj
      linarith
    refine ⟨r, ⟨hr, by linarith, fun k => ?_⟩, ?_, ?_, fun E hE hEc hEb hEp => ?_⟩
    · by_cases h : j = k
      · subst h
        refine le_trans ?_ pjj.le
        rw [hrd]
        exact div_le_div_of_nonneg_left hR.le l0 (by linarith)
      · exact (hv p j k h (hj.trans (by linarith))).2
    · have h1 := mul_le_mul_of_nonneg_left hd' hK.le
      have h2 : 0 ≤ K * r := by positivity
      linarith [hρ p ⟨p0, pj⟩ j]
    · refine end_weight hc4 hδ1 (ha.trans p0.le) (by positivity) ?_
      rw [hrd, div_le_div_iff₀ (by norm_num) (by positivity)]
      have := (le_div_iff₀ l0).mp (hsl j)
      linarith
    · set z₀ := centreCoord (t j) (θ j) (l j) p with hz
      set n : ℤ := round ((p.2 - θ j) / (2 * Real.pi)) with hn
      have hzre : z₀.re = l j * (p.1 - t j) := rfl
      have hzim : z₀.im = l j * wrap (p.2 - θ j) := rfl
      have wd := abs_wrap_le_holeDist (t j) (θ j) p
      have π3 := Real.pi_gt_three
      have pc (x : ℝ × ℝ) : Jets.planeC x = ⟨x.1, x.2⟩ := rfl
      have cre (z : ℂ) : t j + z.re / l j = (centreMark (t j) (θ j) (l j) z).1 := rfl
      -- the patch in the coordinate of the mark
      have coord (w : ℝ × ℝ) (hw : ‖w‖ < 1) : centreCoord (t j) (θ j) (l j) (patchPoint p.1 p.2 r w) = z₀ + (R / 20) • Jets.planeC ((1 / 2 : ℝ) • w) := by
        have w2 : |w.2| ≤ 1 := (norm_snd_le w).trans hw.le
        have k : wrap (p.2 + r * w.2 - θ j) = wrap (p.2 - θ j) + r * w.2 := by
          rw [show p.2 + r * w.2 - θ j = p.2 - θ j + r * w.2 by ring]
          refine wrap_add_of_small ((abs_add_le _ _).trans_lt ?_)
          have : |r * w.2| ≤ r := by rw [abs_mul, abs_of_pos hr]; exact mul_le_of_le_one_right hr.le w2
          linarith
        refine Complex.ext ?_ ?_
        · simp only [centreCoord, patchPoint, Complex.add_re, Complex.smul_re, pc, smul_eq_mul, Prod.smul_fst, hzre]; linear_combination w.1 * rl
        · simp only [centreCoord, patchPoint, Complex.add_im, Complex.smul_im, pc, smul_eq_mul, Prod.smul_snd, hzim]; rw [k]; linear_combination w.2 * rl
      have size (w : ℝ × ℝ) (hw : ‖w‖ < 1) : ‖(R / 20) • Jets.planeC w‖ ≤ R / 10 := by
        have a1 : |w.1| ≤ 1 := (norm_fst_le w).trans hw.le
        have a2 : |w.2| ≤ 1 := (norm_snd_le w).trans hw.le
        have a3 : ‖Jets.planeC w‖ ≤ |w.1| + |w.2| := Complex.norm_le_abs_re_add_abs_im _
        rw [norm_smul, Real.norm_of_nonneg (by positivity)]
        have := mul_le_mul_of_nonneg_left (a3.trans (add_le_add a1 a2)) (by positivity : 0 ≤ R / 20)
        linarith
      have ring' (w : ℝ × ℝ) (hw : ‖w‖ < 1) : 13 / 20 * R < ‖z₀ + (R / 20) • Jets.planeC w‖ ∧ ‖z₀ + (R / 20) • Jets.planeC w‖ < 37 / 20 * R := by
        have b1 := size w hw
        have b2 := norm_add_le z₀ ((R / 20) • Jets.planeC w)
        have b3 := norm_sub_norm_le z₀ (-((R / 20) • Jets.planeC w))
        rw [norm_neg, sub_neg_eq_add] at b3
        constructor <;> linarith
      set D : Set (ℝ × ℝ) := (fun w => (2 : ℝ) • w) ⁻¹' E with hD
      have hDE (w : ℝ × ℝ) : w ∈ E ↔ (1 / 2 : ℝ) • w ∈ D := by
        rw [hD, mem_preimage, smul_smul]; norm_num
      have nE (w : ℝ × ℝ) (hw : w ∈ E) : ‖w‖ < 1 := mem_ball_zero_iff.mp (hEb hw)
      have half (w : ℝ × ℝ) : (1 / 2 : ℝ) • (2 : ℝ) • w = w := by rw [smul_smul]; norm_num
      have col := hZ j α (R / 20) z₀ D hα hα1 (by linarith) (by linarith) (by rw [cre, hz, centreMark_centreCoord l0]; exact p0.le) (hE.preimage (continuous_const_smul _))
        (hEc.linear_preimage ((2 : ℝ) • LinearMap.id)) (fun w hw => by
          have := nE _ hw
          rw [norm_smul, Real.norm_of_nonneg (by norm_num)] at this
          exact mem_ball_zero_iff.mpr (by linarith))
        (fun w hw => by
          have h1 := (hEp _ hw).1
          have h2 := coord _ (nE _ hw)
          rw [half] at h2
          rw [← h2, cre, centreMark_centreCoord l0]
          exact h1)
        fun w hw => ring' w (mem_ball_zero_iff.mp hw)
      have eR : annulusRadius c (t j + z₀.re / l j) * (R / 20 / l j) / 2 = annulusRadius c p.1 * r := by
        rw [cre, hz, centreMark_centreCoord l0, hrd]
        field_simp; ring
      have res := col.dilate hα hα1 (mul_pos (annulusRadius_pos hc hc1 _) (by positivity)) hK₀ hρ₀.le (fun v hv => hv) (fun w hw => (hDE w).mp hw)
      rw [eR] at res
      refine res.congr hE fun w hw => ?_
      have e1 := coord w (nE w hw)
      have hw' : ‖(1 / 2 : ℝ) • w‖ < 1 := by
        rw [norm_smul, Real.norm_of_nonneg (by norm_num)]; linarith [nE w hw]
      rw [gluedChart_near hv (j := j) (by rw [e1]; exact (ring' _ hw').2), e1]
  · push Not at near
    obtain ⟨r, q1, q2, q3, q4⟩ := away p hp near
    exact ⟨r, q1, q2, end_weight hc4 hδ1 (ha.trans hp.1.le) hs (by linarith), fun E hE hEc hEb hEp => (q4 E hE hEc hEb hEp).mono (mul_pos (annulusRadius_pos hc hc1 _) q1.pos) (by linarith) (by linarith)⟩
end chart

/-- **The outer sheets of the doubling away from the collars.** `mid` and `fin` are the estimates of `doubling_sheet_quadratic` and `doubling_end_quadratic`; `ext` is the exterior condition. -/
theorem doubling_away_quadratic {U V J : Type} [Fintype U] [Fintype V] {β : Phase × ℝ → Phase} {d τ α ε₀ ρ₀ K₀ R s K : ℝ} {A : FiniteDoublingData (realizationCriticalParameter d) U V} (i : Fin 2)
    (mid : ∀ (ρ r t θ : ℝ) (D : Set (ℝ × ℝ)), IsOpen D → Convex ℝ D → D ⊆ ball 0 1 → 0 < ρ → ρ ≤ 1 → 0 < r → r ≤ ρ → τ * (d⁻¹ + |Real.log ρ|) ≤ ε₀ * r → Real.artanh (realizationCriticalParameter d) ≤ t →
      (∀ v ∈ D, (t + r * v.1, θ + r * v.2) ∈ chordRegion A ρ) → (annulusRadius (realizationCriticalParameter d) t < 30 → ∀ v ∈ D, 1 ≤ ‖doublingOuter d τ A i (t + r * v.1, θ + r * v.2)‖) →
      QuadraticOn β α (annulusRadius (realizationCriticalParameter d) t * r) ρ₀ K₀ D fun v => doublingOuter d τ A i (t + r * v.1, θ + r * v.2))
    (fin : ∀ (t θ : ℝ) (D : Set (ℝ × ℝ)), IsOpen D → Convex ℝ D → D ⊆ ball 0 1 → realizationCriticalHeight d ≤ t → (∀ v ∈ D, realizationCriticalHeight d + 3 / 2 ≤ t + v.1) →
      QuadraticOn β α (annulusRadius (realizationCriticalParameter d) t) ρ₀ K₀ D fun v => doublingOuter d τ A i (t + v.1, θ + v.2))
    (hd : 0 < d) (hτ : 0 < τ) (hε₀ : 0 < ε₀) (hK : 0 < K) (hR : 0 < R) (hR1 : R ≤ 1 / 8) (hs : 0 < s) (hs1 : s ≤ 1) {t θ l : J → ℝ} (hl2 : ∀ j, 1 / 2 ≤ l j)
    (hW : Real.artanh (realizationCriticalParameter d) ≤ realizationCriticalHeight d)
    (poles : ∀ e, ∃ j, t j = (seamPole A e).1 ∧ ((θ j : ℝ) : Real.Angle) = (seamPole A e).2) (top : ∀ j, t j ≤ realizationCriticalHeight d + 1)
    (hsl : ∀ j, s ≤ 7 / 4 * R / l j) (hsmall : τ * (d⁻¹ + |Real.log (s / 40)|) ≤ ε₀ * (s / 40)) {Y' : ℝ × ℝ → ExteriorAmbient}
    (ext : ∀ q : ℝ × ℝ, Real.artanh (realizationCriticalParameter d) ≤ q.1 → (∀ j, 33 / 20 * R ≤ ‖centreCoord (t j) (θ j) (l j) q‖) → 1 ≤ ‖doublingOuter d τ A i q‖)
    (hY : ∀ q : ℝ × ℝ, Real.artanh (realizationCriticalParameter d) ≤ q.1 → (∀ j, 33 / 20 * R ≤ ‖centreCoord (t j) (θ j) (l j) q‖) → Y' q = doublingOuter d τ A i q) {ρ : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hp : Real.artanh (realizationCriticalParameter d) ≤ p.1) (hρ1 : ρ p ≤ K) (hρ : ∀ j, ρ p ≤ K * holeDist (t j) (θ j) p) (far : ∀ j, 7 / 4 * R ≤ ‖centreCoord (t j) (θ j) (l j) p‖) :
    ∃ r, IsScaleAt t θ r p ∧ ρ p ≤ 90 * K * r ∧ s / 40 ≤ r ∧ ∀ E : Set (ℝ × ℝ), IsOpen E → Convex ℝ E → E ⊆ ball 0 1 → (∀ w ∈ E, Real.artanh (realizationCriticalParameter d) ≤ (patchPoint p.1 p.2 r w).1) →
      QuadraticOn β α (annulusRadius (realizationCriticalParameter d) p.1 * r) ρ₀ K₀ E fun w => Y' (patchPoint p.1 p.2 r w) := by
  have hl (j) : 0 < l j := by linarith [hl2 j]
  have di : 0 < d⁻¹ := inv_pos.mpr hd
  set N := d⁻¹ + |Real.log (s / 40)| with hN
  have N0 : 0 < N := by positivity
  have far' (j) : 7 / 4 * R / l j ≤ holeDist (t j) (θ j) p := by
    have := far j
    rw [norm_centreCoord (hl j)] at this
    rw [div_le_iff₀ (hl j)]
    linarith
  by_cases ht : p.1 ≤ realizationCriticalHeight d + 5 / 2
  · obtain ⟨x, hx1, hx2, hx3, hx4⟩ : ∃ x, s ≤ x ∧ x ≤ 1 ∧ ρ p ≤ K * x ∧ ∀ j, x ≤ holeDist (t j) (θ j) p := by
      have hx (a b : ℝ) (hab : a ≤ K * b) : a / K ≤ b := by rw [div_le_iff₀ hK]; linarith
      refine ⟨max (ρ p / K) s, le_max_right _ _, max_le (hx _ _ (by linarith)) hs1, ?_, fun j => max_le (hx _ _ (hρ j)) ((hsl j).trans (far' j))⟩
      rw [← div_le_iff₀' hK]
      exact le_max_left _ _
    have x0 : 0 < x := hs.trans_le hx1
    have r0 : 0 < x / 40 := by positivity
    have hlog : |Real.log (x / 40)| ≤ |Real.log (s / 40)| := by
      have h1 : Real.log (s / 40) ≤ Real.log (x / 40) := Real.log_le_log (by positivity) (by linarith)
      have h2 : Real.log (x / 40) ≤ 0 := Real.log_nonpos r0.le (by linarith)
      rw [abs_of_nonpos h2, abs_of_nonpos (h1.trans h2)]
      linarith
    have hnum : τ * (d⁻¹ + |Real.log (x / 40)|) ≤ τ * N := mul_le_mul_of_nonneg_left (by linarith) hτ.le
    refine ⟨x / 40, ⟨r0, by linarith, fun j => (by linarith : x / 40 ≤ x).trans (hx4 j)⟩, by nlinarith [mul_pos hK x0], by linarith, fun E hE hEc hEb hEp => ?_⟩
    have dist' (w : ℝ × ℝ) (hw : w ∈ E) (j : J) : 19 / 20 * holeDist (t j) (θ j) p ≤ holeDist (t j) (θ j) (patchPoint p.1 p.2 (x / 40) w) := by
      have h1 := holeDist_sub_le (t j) (θ j) p (patchPoint p.1 p.2 (x / 40) w)
      have h2 : dist p (patchPoint p.1 p.2 (x / 40) w) = x / 40 * dist 0 w := by
        rw [← dist_patchPoint (t := p.1) (θ := p.2) r0.le]; simp [patchPoint]
      have h3 : dist 0 w < 1 := by rw [dist_comm]; exact hEb hw
      rw [h2] at h1
      have h4 : x / 40 * dist 0 w ≤ x / 40 := mul_le_of_le_one_right r0.le h3.le
      linarith [hx4 j]
    have ap (w : ℝ × ℝ) (hw : w ∈ E) (j : J) : 33 / 20 * R ≤ ‖centreCoord (t j) (θ j) (l j) (patchPoint p.1 p.2 (x / 40) w)‖ := by
      rw [norm_centreCoord (hl j)]
      have h1 := mul_le_mul_of_nonneg_left (dist' w hw j) (hl j).le
      have h2 := far j
      rw [norm_centreCoord (hl j)] at h2
      have h3 : l j * (19 / 20 * holeDist (t j) (θ j) p) = 19 / 20 * (l j * holeDist (t j) (θ j) p) := by ring
      rw [h3] at h1
      have h4 := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ 19 / 20 by norm_num)
      have h5 : 33 / 20 * R ≤ 19 / 20 * (7 / 4 * R) := by linarith
      exact h5.trans (h4.trans h1)
    refine (mid (x / 40) (x / 40) p.1 p.2 E hE hEc hEb r0 (by linarith) r0 le_rfl (hnum.trans (hsmall.trans (mul_le_mul_of_nonneg_left (by linarith) hε₀.le))) hp
      (fun w hw => ⟨hEp w hw, ?_, fun e => ?_⟩) fun _ w hw => ext _ (hEp w hw) (ap w hw)).congr hE fun w hw => hY _ (hEp w hw) (ap w hw)
    · have h1 : ‖w‖ < 1 := mem_ball_zero_iff.mp (hEb hw)
      have h2 := (abs_le.mp ((norm_fst_le w).trans h1.le)).2
      change p.1 + x / 40 * w.1 ≤ realizationCriticalHeight d + 3
      nlinarith
    · obtain ⟨j, j1, j2⟩ := poles e
      have h1 := dist' w hw j
      have h2 := holeDist_le_chord (seamPole A e) j1 j2 (hEp w hw)
      change x / 40 ≤ cylinderPoleChordSeparation (seamPole A e) (StackOuter.cylinderPoint (Real.artanh (realizationCriticalParameter d)) (patchPoint p.1 p.2 (x / 40) w))
      linarith [hx4 j]
  · push Not at ht
    have hdist (q : ℝ × ℝ) (hq : realizationCriticalHeight d + 3 / 2 ≤ q.1) (j : J) : q.1 - realizationCriticalHeight d - 1 ≤ holeDist (t j) (θ j) q := by
      refine le_trans ?_ (abs_sub_le_holeDist (t j) (θ j) q)
      rw [abs_of_nonneg (by linarith [top j])]
      linarith [top j]
    refine ⟨1, ⟨one_pos, le_rfl, fun j => le_trans (by linarith) (hdist p (by linarith) j)⟩, by linarith, by linarith, fun E hE hEc hEb hEp => ?_⟩
    have near (w : ℝ × ℝ) (hw : w ∈ E) : |w.1| < 1 := (norm_fst_le w).trans_lt (mem_ball_zero_iff.mp (hEb hw))
    have up (w : ℝ × ℝ) (hw : w ∈ E) : realizationCriticalHeight d + 3 / 2 ≤ p.1 + w.1 := by linarith [(abs_lt.mp (near w hw)).1]
    have res := fin p.1 p.2 E hE hEc hEb (by linarith) up
    have eP (w : ℝ × ℝ) : patchPoint p.1 p.2 1 w = (p.1 + w.1, p.2 + w.2) := by simp [patchPoint]
    simp only [eP, mul_one]
    refine res.congr hE fun w hw => hY _ (by have := up w hw; linarith) fun j => ?_
    · -- the distance to the centres on the patch
      rw [norm_centreCoord (hl j)]
      have h1 := hdist (p.1 + w.1, p.2 + w.2) (up w hw) j
      have h2 := up w hw
      have h3 : 1 / 2 ≤ holeDist (t j) (θ j) (p.1 + w.1, p.2 + w.2) := by dsimp only at h1; linarith
      nlinarith [hl2 j]

/-- **The outer sheets of the stacking away from the collars.** `main` is the estimate of `stacking_sheet_quadratic`; it covers the ends too. -/
theorem stacking_away_quadratic {J : Type} {β : Phase × ℝ → Phase} {τ α ε₀ ρ₀ K₀ s : ℝ} {v : J → ℝ} {u : stackCylinder → ℝ}
    (main : ∀ (ρ r t θ : ℝ) (D : Set (ℝ × ℝ)), IsOpen D → Convex ℝ D → D ⊆ ball 0 1 → 0 < ρ → ρ ≤ 1 → 0 < r → r ≤ ρ → τ * |Real.log τ| * (1 + |Real.log ρ|) ≤ ε₀ * r → T₀ ≤ t →
      (∀ x ∈ D, (t + r * x.1, θ + r * x.2) ∈ wallRegion v ρ) → (annulusRadius (4 / 5) t < 30 → ∀ x ∈ D, 1 ≤ ‖outerSheet (4 / 5) u (StackOuter.cylinderPoint T₀ (t + r * x.1, θ + r * x.2))‖) →
      QuadraticOn β α (annulusRadius (4 / 5) t * r) ρ₀ K₀ D fun x => outerSheet (4 / 5) u (StackOuter.cylinderPoint T₀ (t + r * x.1, θ + r * x.2)))
    (hτ : 0 < τ) (hs : 0 < s) (hsmall : τ * |Real.log τ| * (1 + |Real.log (s / 40)|) ≤ ε₀ * (s / 40)) (hε₀ : 0 < ε₀) {Y' : ℝ × ℝ → ExteriorAmbient}
    (ext : ∀ q : ℝ × ℝ, T₀ ≤ q.1 → (∀ j, 19 / 20 * s ≤ holeDist T₀ (v j) q) → 1 ≤ ‖outerSheet (4 / 5) u (StackOuter.cylinderPoint T₀ q)‖)
    (hY : ∀ q : ℝ × ℝ, T₀ ≤ q.1 → (∀ j, 19 / 20 * s ≤ holeDist T₀ (v j) q) → Y' q = outerSheet (4 / 5) u (StackOuter.cylinderPoint T₀ q)) {p : ℝ × ℝ} (hp : T₀ ≤ p.1) {x : ℝ}
    (hsx : s ≤ x) (hx1 : x ≤ 1) (hx : ∀ j, x ≤ holeDist T₀ (v j) p) :
    ∃ r, IsScaleAt (fun _ : J => T₀) v r p ∧ x ≤ 40 * r ∧ s / 40 ≤ r ∧ ∀ E : Set (ℝ × ℝ), IsOpen E → Convex ℝ E → E ⊆ ball 0 1 → (∀ w ∈ E, T₀ ≤ (patchPoint p.1 p.2 r w).1) →
      QuadraticOn β α (annulusRadius (4 / 5) p.1 * r) ρ₀ K₀ E fun w => Y' (patchPoint p.1 p.2 r w) := by
  have x0 : 0 < x := hs.trans_le hsx
  set L := τ * |Real.log τ| with hL
  have L0 : 0 ≤ L := by positivity
  have hT := stack_wall_le_two
  by_cases ht : p.1 ≤ T₀ + 2
  · have r0 : 0 < x / 40 := by positivity
    have hlog : |Real.log (x / 40)| ≤ |Real.log (s / 40)| := by
      have h1 : Real.log (s / 40) ≤ Real.log (x / 40) := Real.log_le_log (by positivity) (by linarith)
      have h2 : Real.log (x / 40) ≤ 0 := Real.log_nonpos r0.le (by linarith)
      rw [abs_of_nonpos h2, abs_of_nonpos (h1.trans h2)]
      linarith
    have hnum : L * (1 + |Real.log (x / 40)|) ≤ L * (1 + |Real.log (s / 40)|) := mul_le_mul_of_nonneg_left (by linarith) L0
    refine ⟨x / 40, ⟨r0, by linarith, fun j => (by linarith : x / 40 ≤ x).trans (hx j)⟩, by linarith, by linarith, fun E hE hEc hEb hEp => ?_⟩
    have far (w : ℝ × ℝ) (hw : w ∈ E) (j : J) : 19 / 20 * x ≤ holeDist T₀ (v j) (patchPoint p.1 p.2 (x / 40) w) := by
      have h1 := holeDist_sub_le T₀ (v j) p (patchPoint p.1 p.2 (x / 40) w)
      have h2 : dist p (patchPoint p.1 p.2 (x / 40) w) = x / 40 * dist 0 w := by
        rw [← dist_patchPoint (t := p.1) (θ := p.2) r0.le]; simp [patchPoint]
      have h3 : dist 0 w < 1 := by rw [dist_comm]; exact hEb hw
      rw [h2] at h1
      nlinarith [hx j]
    have ap (w : ℝ × ℝ) (hw : w ∈ E) (j : J) : 19 / 20 * s ≤ holeDist T₀ (v j) (patchPoint p.1 p.2 (x / 40) w) := (by linarith : 19 / 20 * s ≤ 19 / 20 * x).trans (far w hw j)
    refine (main (x / 40) (x / 40) p.1 p.2 E hE hEc hEb r0 (by linarith) r0 le_rfl (hnum.trans (hsmall.trans (mul_le_mul_of_nonneg_left (by linarith) hε₀.le))) hp
      (fun w hw => ⟨hEp w hw, fun j => ?_⟩) fun _ w hw => ext _ (hEp w hw) (ap w hw)).congr hE fun w hw => hY _ (hEp w hw) (ap w hw)
    · have h1 := far w hw j
      have h2 := holeDist_le_wall (v j) (hEp w hw)
      change x / 40 ≤ (patchPoint p.1 p.2 (x / 40) w).1 - T₀ + angleChord ((-v j + (patchPoint p.1 p.2 (x / 40) w).2 : ℝ) : Real.Angle)
      linarith
  · push Not at ht
    have hd (q : ℝ × ℝ) (hq : T₀ + 1 ≤ q.1) (j : J) : 1 ≤ holeDist T₀ (v j) q := by
      refine le_trans ?_ (abs_sub_le_holeDist T₀ (v j) q)
      rw [abs_of_nonneg (by linarith)]
      linarith
    refine ⟨1, ⟨one_pos, le_rfl, hd p (by linarith)⟩, by linarith, by linarith, fun E hE hEc hEb hEp => ?_⟩
    have up (w : ℝ × ℝ) (hw : w ∈ E) : T₀ + 1 ≤ p.1 + w.1 := by
      have h1 : ‖w‖ < 1 := mem_ball_zero_iff.mp (hEb hw)
      have h2 := (abs_le.mp ((norm_fst_le w).trans h1.le)).1
      linarith
    have ap (w : ℝ × ℝ) (hw : w ∈ E) (j : J) : 19 / 20 * s ≤ holeDist T₀ (v j) (patchPoint p.1 p.2 1 w) := by
      have := hd (patchPoint p.1 p.2 1 w) (by simpa [patchPoint] using up w hw) j
      linarith
    refine (main 1 1 p.1 p.2 E hE hEc hEb one_pos le_rfl one_pos le_rfl ?_ hp (fun w hw => ⟨hEp w hw, fun j => ?_⟩) fun _ w hw => ext _ (hEp w hw) (ap w hw)).congr hE fun w hw => hY _ (hEp w hw) (ap w hw)
    · rw [Real.log_one, abs_zero, add_zero, mul_one, mul_one]
      have h1 : L ≤ L * (1 + |Real.log (s / 40)|) := le_mul_of_one_le_right L0 (by linarith [abs_nonneg (Real.log (s / 40))])
      have h2 : ε₀ * (s / 40) ≤ ε₀ := mul_le_of_le_one_right hε₀.le (by linarith)
      linarith
    · have h1 := up w hw
      have h2 : 0 ≤ angleChord ((-v j + (p.2 + 1 * w.2) : ℝ) : Real.Angle) := norm_nonneg _
      change 1 ≤ p.1 + 1 * w.1 - T₀ + angleChord ((-v j + (p.2 + 1 * w.2) : ℝ) : Real.Angle)
      linarith


end Steklov.Realization.Nonlinear
