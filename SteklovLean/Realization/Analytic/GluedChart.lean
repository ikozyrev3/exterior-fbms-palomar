module

public import SteklovLean.Realization.Analytic.FullCut
public import SteklovLean.Realization.Analytic.HalfCut

@[expose] public section

/-! **prop:operator, the chart of a sheet with half and full centres.** The marks form one family with heights `t j`, angles `θ j` and scales `l j`: `l = c` at the half centres and `l = λ(t j)` at the
full centres. `gluedChart` is the collar map `Z j` near the mark `j` and the outer sheet elsewhere. `gluedChart_comparison`: the comparisons in the collars and away from them give the comparison
`SheetChartComparison` on the whole sheet. -/
noncomputable section
open scoped NNReal Topology ContDiff
namespace Steklov.Realization.Analytic
open Holder Neck Set Filter Jets Metric Collar SteklovLean.Realization.Finite SteklovLean.Realization.Finite.AnnulusGraph
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local instance localInstance_9857997f_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- The flat coordinate at the centre `(t, θ)` with the scale `l`. -/
def centreCoord (t θ l : ℝ) (q : ℝ × ℝ) : ℂ := ⟨l * (q.1 - t), l * wrap (q.2 - θ)⟩

theorem norm_centreCoord {l : ℝ} (hl : 0 < l) (t θ : ℝ) (q : ℝ × ℝ) : ‖centreCoord t θ l q‖ = l * holeDist t θ q := by
  rw [Complex.norm_eq_sqrt_sq_add_sq, holeDist]
  have e : (l * (q.1 - t)) ^ 2 + (l * wrap (q.2 - θ)) ^ 2 = l ^ 2 * ((q.1 - t) ^ 2 + wrap (q.2 - θ) ^ 2) := by ring
  change √((l * (q.1 - t)) ^ 2 + (l * wrap (q.2 - θ)) ^ 2) = _
  rw [e, Real.sqrt_mul (by positivity), Real.sqrt_sq hl.le]

theorem centreMark_centreCoord {l : ℝ} (hl : 0 < l) (t θ : ℝ) (q : ℝ × ℝ) : centreMark t θ l (centreCoord t θ l q) = (q.1, q.2 - 2 * Real.pi * (round ((q.2 - θ) / (2 * Real.pi)) : ℤ)) := by
  refine Prod.ext ?_ ?_
  · change t + l * (q.1 - t) / l = q.1
    field_simp; ring
  · change θ + l * wrap (q.2 - θ) / l = _
    unfold wrap
    field_simp; ring

/-- **The collar of a centre** on the sheet `{t ≥ a}`: near the outer edge of the collar the map `Z` is the outer sheet `O`, and on patches it is compared with the catenoid. -/
structure ChartPiece (σ ε a c t θ l R : ℝ) (O : ℝ × ℝ → ExteriorAmbient) (Z : ℂ → ExteriorAmbient) : Prop where
  overlap : ∀ y : ℂ, a ≤ t + y.re / l → 33 / 20 * R ≤ ‖y‖ → ‖y‖ < 37 / 20 * R → Z y = O (centreMark t θ l y)
  patches : ∀ (α s : ℝ) (z₀ : ℂ) (D : Set (ℝ × ℝ)), 0 ≤ α → α ≤ 1 → σ * R ≤ s → s ≤ R / 2 → a ≤ t + z₀.re / l → IsOpen D → Convex ℝ D → D ⊆ ball 0 (1 / 2) →
    (∀ v ∈ D, a < t + (z₀ + s • Jets.planeC v).re / l) →
    (∀ v ∈ ball (0 : ℝ × ℝ) 1, 13 / 20 * R < ‖z₀ + s • Jets.planeC v‖ ∧ ‖z₀ + s • Jets.planeC v‖ < 37 / 20 * R) →
    CollarComparison α (annulusRadius c (t + z₀.re / l) * (s / l)) ε D (fun v => (normalPhase c (centreMark t θ l (z₀ + s • Jets.planeC v))).1) fun v => Z (z₀ + s • Jets.planeC v)

theorem HalfPiece.chartPiece {σ ε c θ R : ℝ} (hc : 0 < c) {O : ℝ × ℝ → ExteriorAmbient} {Z : ℂ → ExteriorAmbient} (h : HalfPiece σ ε c θ R Z)
    (ov : ∀ y : ℂ, 0 ≤ y.re → 33 / 20 * R ≤ ‖y‖ → ‖y‖ < 37 / 20 * R → Z y = O (markPoint c θ y)) : ChartPiece σ ε (Real.artanh c) c (Real.artanh c) θ c R O Z := by
  have nn (x : ℝ) (h : Real.artanh c ≤ Real.artanh c + x / c) : 0 ≤ x := by
    have := mul_nonneg (show 0 ≤ x / c by linarith) hc.le
    rwa [div_mul_cancel₀ _ hc.ne'] at this
  have pp (x : ℝ) (h : Real.artanh c < Real.artanh c + x / c) : 0 < x := by
    have := mul_pos (show 0 < x / c by linarith) hc
    rwa [div_mul_cancel₀ _ hc.ne'] at this
  exact ⟨fun y y0 => ov y (nn _ y0), fun α s z₀ D h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 => h.2 α s z₀ D h1 h2 h3 h4 (nn _ h5) h6 h7 h8 (fun v hv => pp _ (h9 v hv)) h10⟩

theorem FullPiece.chartPiece {σ ε a c t θ l R : ℝ} {O : ℝ × ℝ → ExteriorAmbient} {Z : ℂ → ExteriorAmbient} (h : FullPiece σ ε c t θ l R Z)
    (ov : ∀ y : ℂ, 33 / 20 * R ≤ ‖y‖ → ‖y‖ < 37 / 20 * R → Z y = O (centreMark t θ l y)) : ChartPiece σ ε a c t θ l R O Z :=
  ⟨fun y _ => ov y, fun α s z₀ D h1 h2 h3 h4 _ h6 h7 h8 _ h10 => h α s z₀ D h1 h2 h3 h4 h6 h7 h8 h10⟩

section chart
variable {J : Type}
open Classical in
/-- The value of `Z j` at the point `g j` of the disc `j` if there is such a disc, and `o` otherwise. -/
def pickDisc (R : ℝ) (Z : J → ℂ → ExteriorAmbient) (g : J → ℂ) (o : ExteriorAmbient) : ExteriorAmbient :=
  if h : ∃ j, ‖g j‖ < 37 / 20 * R then Z h.choose (g h.choose) else o

/-- **The chart of a sheet**: `Z j` in the disc of radius `37R/20` at the mark `j`, and `O` elsewhere. -/
def gluedChart (R : ℝ) (t θ l : J → ℝ) (O : ℝ × ℝ → ExteriorAmbient) (Z : J → ℂ → ExteriorAmbient) (q : ℝ × ℝ) : ExteriorAmbient :=
  pickDisc R Z (fun j => centreCoord (t j) (θ j) (l j) q) (O q)

/-- **Separated centres**: a point in the collar of `j` is in no other collar, and its distance to the other centres is at least the size of the patches used at `j`. -/
def CentresApart (R : ℝ) (t θ l : J → ℝ) : Prop :=
  ∀ (q : ℝ × ℝ) (j k : J), j ≠ k → ‖centreCoord (t j) (θ j) (l j) q‖ < 37 / 20 * R → 37 / 20 * R ≤ ‖centreCoord (t k) (θ k) (l k) q‖ ∧ R / (40 * l j) ≤ holeDist (t k) (θ k) q

variable {R : ℝ} {t θ l : J → ℝ} {O : ℝ × ℝ → ExteriorAmbient} {Z : J → ℂ → ExteriorAmbient}

theorem gluedChart_near (hv : CentresApart R t θ l) {q : ℝ × ℝ} {j : J} (h : ‖centreCoord (t j) (θ j) (l j) q‖ < 37 / 20 * R) : gluedChart R t θ l O Z q = Z j (centreCoord (t j) (θ j) (l j) q) := by
  have h' : ∃ j, ‖centreCoord (t j) (θ j) (l j) q‖ < 37 / 20 * R := ⟨j, h⟩
  have e : h'.choose = j := by
    by_contra ne
    exact absurd h'.choose_spec (not_lt.mpr (hv q j _ (Ne.symm ne) h).1)
  unfold gluedChart pickDisc
  rw [dite_eq_left h', e]

theorem periodic_int (hO : ∀ a b, O (a, b + 2 * Real.pi) = O (a, b)) (a b : ℝ) (n : ℤ) : O (a, b - 2 * Real.pi * n) = O (a, b) := by
  have h : Function.Periodic (fun b => O (a, b)) (2 * Real.pi) := hO a
  have := h.sub_int_mul_eq (x := b) n
  rwa [mul_comm] at this

theorem gluedChart_away {σ ε a c : ℝ} (hl : ∀ j, 0 < l j) (hO : ∀ a b, O (a, b + 2 * Real.pi) = O (a, b)) (hZ : ∀ j, ChartPiece σ ε a c (t j) (θ j) (l j) R O (Z j)) {q : ℝ × ℝ} (hq : a ≤ q.1)
    (h : ∀ j, 33 / 20 * R ≤ ‖centreCoord (t j) (θ j) (l j) q‖) : gluedChart R t θ l O Z q = O q := by
  unfold gluedChart pickDisc
  split_ifs with h'
  · set j := h'.choose
    have e := centreMark_centreCoord (hl j) (t j) (θ j) q
    have s : a ≤ t j + (centreCoord (t j) (θ j) (l j) q).re / l j := by
      have := congrArg Prod.fst e
      exact hq.trans_eq this.symm
    rw [(hZ j).overlap _ s (h j) h'.choose_spec, e, periodic_int hO]
  · rfl

theorem gluedChart_periodic (hO : ∀ a b, O (a, b + 2 * Real.pi) = O (a, b)) (x y : ℝ) : gluedChart R t θ l O Z (x, y + 2 * Real.pi) = gluedChart R t θ l O Z (x, y) := by
  have e (j : J) : centreCoord (t j) (θ j) (l j) (x, y + 2 * Real.pi) = centreCoord (t j) (θ j) (l j) (x, y) := by
    unfold centreCoord
    dsimp only
    rw [show y + 2 * Real.pi - θ j = y - θ j + 2 * Real.pi by ring, wrap_add]
  unfold gluedChart
  simp only [e, hO]

/-- **The comparison on the whole sheet.** `ρ` is a scale function: at most `K` times the distance to the marks. The hypothesis `away` is the comparison at the points outside the collars; `T` bounds
the heights of the marks. -/
theorem gluedChart_comparison {α δ a c ε e K T : ℝ} (hZ : ∀ j, ChartPiece (1 / 20) ε a c (t j) (θ j) (l j) R O (Z j)) (hv : CentresApart R t θ l) (hR : 0 < R) (hR1 : R ≤ 1 / 4)
    (hl : ∀ j, 1 / 2 ≤ l j) (hT : ∀ j, t j + 1 ≤ T) (ha : 0 ≤ a) (hα : 0 ≤ α) (hα1 : α ≤ 1) (hδ1 : δ ≤ 1) (hε : 0 ≤ ε) (he : 0 ≤ e) (hK : 0 < K) {ρ : ℝ × ℝ → ℝ}
    (hρ : ∀ p ∈ openSheet a t θ (fun j => R / l j), ∀ j, ρ p ≤ K * holeDist (t j) (θ j) p)
    (away : ∀ p ∈ openSheet a t θ (fun j => R / l j), (∀ j, 7 / 4 * R ≤ ‖centreCoord (t j) (θ j) (l j) p‖) → ∃ r, IsScaleAt t θ r p ∧ ρ p ≤ 90 * K * r ∧ ∀ E : Set (ℝ × ℝ), IsOpen E → Convex ℝ E → E ⊆ ball 0 1 →
      (∀ v ∈ E, patchPoint p.1 p.2 r v ∈ openSheet a t θ (fun j => R / l j)) →
      ChartComparison α (annulusRadius c p.1 * r) (e * Real.exp (-δ * p.1)) E (fun v => annulusPosition c (patchPoint p.1 p.2 r v).1 (patchPoint p.1 p.2 r v).2) fun v => gluedChart R t θ l O Z (patchPoint p.1 p.2 r v)) :
    SheetChartComparison α δ a t θ (fun j => R / l j) (annulusRadius c) ρ (90 * K) (e + 4 * Real.exp T * ε) (fun p => annulusPosition c p.1 p.2) (gluedChart R t θ l O Z) := by
  have he2 : 0 ≤ 4 * Real.exp T * ε := by positivity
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
    refine ⟨r, ⟨hr, by linarith, fun k => ?_⟩, ?_, fun E hE hEc hEb hEp => ?_⟩
    · by_cases h : j = k
      · subst h
        refine le_trans ?_ pjj.le
        rw [hrd]
        exact div_le_div_of_nonneg_left hR.le l0 (by linarith)
      · exact (hv p j k h (hj.trans (by linarith))).2
    · have h1 := mul_le_mul_of_nonneg_left hd' hK.le
      have h2 : 0 ≤ K * r := by positivity
      linarith [hρ p ⟨p0, pj⟩ j]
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
      have col := ((hZ j).patches α (R / 20) z₀ D hα hα1 (by linarith) (by linarith) (by rw [cre, hz, centreMark_centreCoord l0]; exact p0.le) (hE.preimage (continuous_const_smul _))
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
        fun w hw => ring' w (mem_ball_zero_iff.mp hw)).2.1
      have res := col.dilate hα hα1 (by positivity) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) hDE
      have eR : annulusRadius c (t j + z₀.re / l j) * (R / 20 / l j) * (1 / 2) = annulusRadius c p.1 * r := by
        rw [cre, hz, centreMark_centreCoord l0, hrd]
        field_simp; ring
      have eY : (fun w : ℝ × ℝ => (normalPhase c (centreMark (t j) (θ j) (l j) (z₀ + (R / 20) • Jets.planeC ((1 / 2 : ℝ) • w)))).1) =
          fun w => annulusPosition c (patchPoint p.1 p.2 r w).1 (patchPoint p.1 p.2 r w).2 := by
        funext w
        have e1 : (centreMark (t j) (θ j) (l j) (z₀ + (R / 20) • Jets.planeC ((1 / 2 : ℝ) • w))) = (p.1 + r * w.1, p.2 + r * w.2 - n * (2 * Real.pi)) := by
          refine Prod.ext ?_ ?_
          · simp only [centreMark, Complex.add_re, Complex.smul_re, pc, smul_eq_mul, Prod.smul_fst, hzre, hrd]
            field_simp; ring
          · simp only [centreMark, Complex.add_im, Complex.smul_im, pc, smul_eq_mul, Prod.smul_snd, hzim, hrd]
            unfold wrap
            rw [← hn]
            field_simp; ring
        rw [e1]
        change annulusPosition c (p.1 + r * w.1) (p.2 + r * w.2 - n * (2 * Real.pi)) = annulusPosition c (p.1 + r * w.1) (p.2 + r * w.2)
        simp only [annulusPosition, annulusCoordinates, Real.cos_sub_int_mul_two_pi, Real.sin_sub_int_mul_two_pi]
      rw [eR] at res
      rw [eY] at res
      refine (res.mono ?_).congr hE fun w hw => ?_
      · have pT : p.1 ≤ T := by
          have := (le_abs_self _).trans (abs_sub_le_holeDist (t j) (θ j) p)
          linarith [hT j]
        have h2 : Real.exp (-T) ≤ Real.exp (-δ * p.1) := Real.exp_le_exp.mpr (by nlinarith [ha.trans p0.le])
        have h3 : Real.exp T * Real.exp (-T) = 1 := by rw [← Real.exp_add]; norm_num
        calc ε * (1 / 2)⁻¹ ^ 2 = 4 * Real.exp T * ε * Real.exp (-T) := by linear_combination (-(4 * ε)) * h3
          _ ≤ 4 * Real.exp T * ε * Real.exp (-δ * p.1) := mul_le_mul_of_nonneg_left h2 he2
          _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
      · have e1 := coord w (nE w hw)
        have hw' : ‖(1 / 2 : ℝ) • w‖ < 1 := by
          rw [norm_smul, Real.norm_of_nonneg (by norm_num)]; linarith [nE w hw]
        rw [gluedChart_near hv (j := j) (by rw [e1]; exact (ring' _ hw').2), e1]
  · push Not at near
    obtain ⟨r, q1, q2, q3⟩ := away p hp near
    exact ⟨r, q1, q2, fun E hE hEc hEb hEp => (q3 E hE hEc hEb hEp).mono (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le)⟩
end chart


end Steklov.Realization.Analytic
