module

public import SteklovLean.Realization.Analytic.ChartDilation
public import SteklovLean.Realization.Analytic.CollarChart
public import SteklovLean.Realization.Analytic.HalfTube
public import SteklovLean.Realization.Analytic.SheetPatchOperator
public import SteklovLean.Realization.Analytic.StackingSheetPatches

@[expose] public section

/-! **prop:operator, the chart of a sheet of the stacking with its collars.** `stackChart` is the outer sheet away from the marks and the graph of the collar composed with the collar map near
them. `stackChart_comparison`: this chart is compared with the critical catenoid on the whole sheet outside the holes `|y| ≤ R` (`SheetChartComparison`). -/
noncomputable section
open scoped NNReal Topology ContDiff
namespace Steklov.Realization.Analytic
open Holder Neck Set Filter Jets Metric Collar SteklovLean.Realization.Finite SteklovLean.Realization.Finite.AnnulusGraph SteklovLean.Realization.Finite.StackOuter
open SteklovLean.Realization.Finite.BridgeScale
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local instance localInstance_d3484235_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
local notation "T₀" => Real.artanh (4 / 5 : ℝ)

/-- What the chart of a sheet uses of a collar: a map `Z` of the coordinate `y` of the half disc that is the outer sheet for `|y| ≥ 33/20 R`, and that is compared with the catenoid. -/
def CollarPiece (σ C τ θ : ℝ) (u : stackCylinder → ℝ) (Z : ℂ → ExteriorAmbient) : Prop :=
  let R := 5 / 2 * Real.sqrt τ
  ((∀ y ∈ side true, 33 / 20 * R ≤ ‖y‖ → ‖y‖ < 37 / 20 * R → Z y = outerSheet (4 / 5) u (StackOuter.cylinderPoint T₀ (markPoint (4 / 5) θ y))) ∧
    ∀ y : ℂ, y.re = 0 → 3 / 4 * R < ‖y‖ → ‖y‖ < 7 / 4 * R → ‖Z y‖ = 1 ∧ ∃ (D : ℂ →L[ℝ] ExteriorAmbient) (m : ℝ), 0 < m ∧ HasFDerivWithinAt Z D (side true) y ∧ D 1 = m • Z y) ∧
  ∀ (α s : ℝ) (z₀ : ℂ) (D : Set (ℝ × ℝ)), 0 ≤ α → α ≤ 1 → σ * R ≤ s → s ≤ R / 2 → 0 ≤ z₀.re → IsOpen D → Convex ℝ D → D ⊆ ball 0 (1 / 2) →
    (∀ v ∈ D, 0 < (z₀ + s • Jets.planeC v).re) →
    (∀ v ∈ ball (0 : ℝ × ℝ) 1, 13 / 20 * R < ‖z₀ + s • Jets.planeC v‖ ∧ ‖z₀ + s • Jets.planeC v‖ < 37 / 20 * R) →
    CollarComparison α (annulusRadius (4 / 5) (T₀ + z₀.re / (4 / 5)) * (s / (4 / 5))) (C * (Real.sqrt τ * |Real.log τ|)) D
      (fun v => (normalPhase (4 / 5) (markPoint (4 / 5) θ (z₀ + s • Jets.planeC v))).1) fun v => Z (z₀ + s • Jets.planeC v)


/-- The coordinate of the half disc at the mark `θ`. -/
def markCoord (θ : ℝ) (q : ℝ × ℝ) : ℂ := ⟨4 / 5 * (q.1 - T₀), 4 / 5 * wrap (q.2 - θ)⟩

theorem norm_markCoord (θ : ℝ) (q : ℝ × ℝ) : ‖markCoord θ q‖ = 4 / 5 * holeDist T₀ θ q := by
  rw [Complex.norm_eq_sqrt_sq_add_sq, holeDist]
  have e : (4 / 5 * (q.1 - T₀)) ^ 2 + (4 / 5 * wrap (q.2 - θ)) ^ 2 = (4 / 5) ^ 2 * ((q.1 - T₀) ^ 2 + wrap (q.2 - θ) ^ 2) := by ring
  change √((4 / 5 * (q.1 - T₀)) ^ 2 + (4 / 5 * wrap (q.2 - θ)) ^ 2) = _
  rw [e, Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]

theorem wrap_add_int (x : ℝ) (n : ℤ) : wrap (x + 2 * Real.pi * n) = wrap x := by
  have h : Function.Periodic wrap (2 * Real.pi) := wrap_add
  have := h.int_mul n x
  rwa [mul_comm] at this

theorem wrap_add_of_small {x h : ℝ} (H : |wrap x + h| < Real.pi) : wrap (x + h) = wrap x + h := by
  have e : x + h = wrap x + h + 2 * Real.pi * (round (x / (2 * Real.pi)) : ℤ) := by unfold wrap; ring
  rw [e, wrap_add_int, wrap_of_abs_lt H]

/-- The angle of a point of the plane in the coordinate of the mark. -/
theorem markPoint_markCoord (θ : ℝ) (q : ℝ × ℝ) : markPoint (4 / 5) θ (markCoord θ q) = (q.1, q.2 - 2 * Real.pi * (round ((q.2 - θ) / (2 * Real.pi)) : ℤ)) := by
  refine Prod.ext ?_ ?_
  · change T₀ + 4 / 5 * (q.1 - T₀) / (4 / 5) = q.1
    field_simp; ring
  · change θ + 4 / 5 * wrap (q.2 - θ) / (4 / 5) = _
    unfold wrap
    field_simp; ring

theorem cylinderPoint_int (t θ : ℝ) (n : ℤ) : StackOuter.cylinderPoint T₀ (t, θ - 2 * Real.pi * n) = StackOuter.cylinderPoint T₀ (t, θ) := by
  refine Prod.ext rfl ?_
  change ((θ - 2 * Real.pi * n : ℝ) : AddCircle (2 * Real.pi)) = (θ : AddCircle (2 * Real.pi))
  have h : ((2 * Real.pi * n : ℝ) : AddCircle (2 * Real.pi)) = 0 := (AddCircle.coe_eq_zero_iff _).mpr ⟨n, by rw [zsmul_eq_mul]; ring⟩
  rw [AddCircle.coe_sub, h, sub_zero]

section chart
variable {J : Type}
open Classical in
/-- The value of the map `Z j` at the point `g j` of the disc `j` if there is such a disc, and `o` otherwise. -/
def pickChart (τ : ℝ) (Z : J → ℂ → ExteriorAmbient) (g : J → ℂ) (o : ExteriorAmbient) : ExteriorAmbient :=
  if h : ∃ j, ‖g j‖ < 37 / 20 * (5 / 2 * Real.sqrt τ) then Z h.choose (g h.choose) else o

/-- **The chart of a sheet of the stacking.** -/
def stackChart (τ : ℝ) (v : J → ℝ) (u : stackCylinder → ℝ) (Z : J → ℂ → ExteriorAmbient) (q : ℝ × ℝ) : ExteriorAmbient :=
  pickChart τ Z (fun j => markCoord (v j) q) (outerSheet (4 / 5) u (StackOuter.cylinderPoint T₀ q))

/-- The marks are separated: no point is in two collars. -/
def MarksApart (τ : ℝ) (v : J → ℝ) : Prop :=
  ∀ (q : ℝ × ℝ) (j k : J), ‖markCoord (v j) q‖ < 37 / 20 * (5 / 2 * Real.sqrt τ) → ‖markCoord (v k) q‖ < 37 / 20 * (5 / 2 * Real.sqrt τ) → j = k

variable {τ : ℝ} {v : J → ℝ} {u : stackCylinder → ℝ} {Z : J → ℂ → ExteriorAmbient}

theorem stackChart_near (hv : MarksApart τ v) {q : ℝ × ℝ} {j : J} (h : ‖markCoord (v j) q‖ < 37 / 20 * (5 / 2 * Real.sqrt τ)) : stackChart τ v u Z q = Z j (markCoord (v j) q) := by
  have h' : ∃ j, ‖markCoord (v j) q‖ < 37 / 20 * (5 / 2 * Real.sqrt τ) := ⟨j, h⟩
  unfold stackChart pickChart
  rw [dite_eq_left h', hv q _ j h'.choose_spec h]

theorem stackChart_away {σ C : ℝ} (hZ : ∀ j, CollarPiece σ C τ (v j) u (Z j)) {q : ℝ × ℝ} (hq : T₀ ≤ q.1)
    (h : ∀ j, 33 / 20 * (5 / 2 * Real.sqrt τ) ≤ ‖markCoord (v j) q‖) : stackChart τ v u Z q = outerSheet (4 / 5) u (StackOuter.cylinderPoint T₀ q) := by
  unfold stackChart pickChart
  split_ifs with h'
  · have s : markCoord (v h'.choose) q ∈ side true := mul_nonneg (by norm_num : (0 : ℝ) ≤ 4 / 5) (sub_nonneg.mpr hq)
    rw [(hZ _).1.1 _ s (h _) h'.choose_spec, markPoint_markCoord, cylinderPoint_int]
  · rfl

theorem stackChart_periodic (t θ : ℝ) : stackChart τ v u Z (t, θ + 2 * Real.pi) = stackChart τ v u Z (t, θ) := by
  have e (φ : ℝ) : markCoord φ (t, θ + 2 * Real.pi) = markCoord φ (t, θ) := by
    unfold markCoord
    dsimp only
    rw [show θ + 2 * Real.pi - φ = θ - φ + 2 * Real.pi by ring, wrap_add]
  have c : StackOuter.cylinderPoint T₀ (t, θ + 2 * Real.pi) = StackOuter.cylinderPoint T₀ (t, θ) := by
    have := cylinderPoint_int t (θ + 2 * Real.pi) 1
    rw [Int.cast_one, mul_one, add_sub_cancel_right] at this
    exact this.symm
  unfold stackChart
  simp only [e, c]

/-- **The comparison on the whole sheet.** `ρ` is a scale function: at most `K` and at most `K` times the distance to the marks. The holes are the half discs `|y| ≤ R`, `R = 5/2 √τ`. -/
theorem stackChart_comparison {α δ ε₀ C C₁ K : ℝ} (h : StackSheetComparison τ α δ ε₀ C v u) (hZ : ∀ j, CollarPiece (1 / 20) C₁ τ (v j) u (Z j)) (hv : MarksApart τ v) (hτ : 0 < τ)
    (hα : 0 ≤ α) (hα1 : α ≤ 1) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) (hC : 0 ≤ C) (hC₁ : 0 ≤ C₁) (hε₀ : 0 < ε₀) (hK : 0 < K) (hR1 : 5 / 2 * Real.sqrt τ ≤ 1 / 4)
    (hsmall : τ * |Real.log τ| * (1 + |Real.log (35 / 16 * (5 / 2 * Real.sqrt τ) / 40)|) ≤ ε₀ * (35 / 16 * (5 / 2 * Real.sqrt τ) / 40)) {ρ : ℝ × ℝ → ℝ}
    (hρ : ∀ p ∈ openSheet T₀ (fun _ : J => T₀) v (fun _ => 5 / 2 * Real.sqrt τ / (4 / 5)), ρ p ≤ K ∧ ∀ j, ρ p ≤ K * holeDist T₀ (v j) p) :
    SheetChartComparison α δ T₀ (fun _ : J => T₀) v (fun _ => 5 / 2 * Real.sqrt τ / (4 / 5)) (annulusRadius (4 / 5)) ρ (90 * K)
      (stackPatchError C τ (35 / 16 * (5 / 2 * Real.sqrt τ)) + 4 * Real.exp 4 * C₁ * (Real.sqrt τ * |Real.log τ|)) (fun p => annulusPosition (4 / 5) p.1 p.2) (stackChart τ v u Z) := by
  set R := 5 / 2 * Real.sqrt τ with hRd
  have hR : 0 < R := by positivity
  have hT := stack_wall_le_two
  set s := 35 / 16 * R with hs
  have hs0 : 0 < s := by positivity
  have he1 : 0 ≤ stackPatchError C τ s := by unfold stackPatchError; positivity
  have he2 : 0 ≤ 4 * Real.exp 4 * C₁ * (Real.sqrt τ * |Real.log τ|) := by positivity
  intro p hp
  obtain ⟨p0, pj⟩ := hp
  obtain ⟨r1, r2⟩ := hρ p ⟨p0, pj⟩
  by_cases near : ∃ j, ‖markCoord (v j) p‖ < 7 / 4 * R
  · obtain ⟨j, hj⟩ := near
    have hd := hj
    rw [norm_markCoord] at hd
    have hr : 0 < R / 32 := by positivity
    have pjj := pj j
    have low : R < ‖markCoord (v j) p‖ := by
      rw [norm_markCoord]
      rw [div_lt_iff₀ (by norm_num)] at pjj
      linarith
    refine ⟨R / 32, ⟨hr, by linarith, fun k => le_trans (by rw [le_div_iff₀ (by norm_num)]; linarith) (pj k).le⟩, ?_, fun E hE hEc hEb hEp => ?_⟩
    · have h1 : K * holeDist T₀ (v j) p ≤ K * (35 / 16 * R) := mul_le_mul_of_nonneg_left (by linarith) hK.le
      have h2 : 0 ≤ K * R := by positivity
      linarith [r2 j]
    · set z₀ := markCoord (v j) p with hz
      set n : ℤ := round ((p.2 - v j) / (2 * Real.pi)) with hn
      have hzre : z₀.re = 4 / 5 * (p.1 - T₀) := rfl
      have hzim : z₀.im = 4 / 5 * wrap (p.2 - v j) := rfl
      have wd := abs_wrap_le_holeDist T₀ (v j) p
      have π3 := Real.pi_gt_three
      have pc (x : ℝ × ℝ) : Jets.planeC x = ⟨x.1, x.2⟩ := rfl
      -- the patch in the coordinate of the mark
      have coord (w : ℝ × ℝ) (hw : ‖w‖ < 1) : markCoord (v j) (patchPoint p.1 p.2 (R / 32) w) = z₀ + (R / 20) • Jets.planeC ((1 / 2 : ℝ) • w) := by
        have w2 : |w.2| ≤ 1 := (norm_snd_le w).trans hw.le
        have k : wrap (p.2 + R / 32 * w.2 - v j) = wrap (p.2 - v j) + R / 32 * w.2 := by
          rw [show p.2 + R / 32 * w.2 - v j = p.2 - v j + R / 32 * w.2 by ring]
          refine wrap_add_of_small ((abs_add_le _ _).trans_lt ?_)
          have : |R / 32 * w.2| ≤ R / 32 := by rw [abs_mul, abs_of_pos hr]; exact mul_le_of_le_one_right hr.le w2
          linarith
        refine Complex.ext ?_ ?_
        · simp only [markCoord, patchPoint, Complex.add_re, Complex.smul_re, pc, smul_eq_mul, Prod.smul_fst, hzre]; ring
        · simp only [markCoord, patchPoint, Complex.add_im, Complex.smul_im, pc, smul_eq_mul, Prod.smul_snd, hzim]; rw [k]; ring
      have size (w : ℝ × ℝ) (hw : ‖w‖ < 1) : ‖(R / 20) • Jets.planeC w‖ ≤ R / 10 := by
        have a1 : |w.1| ≤ 1 := (norm_fst_le w).trans hw.le
        have a2 : |w.2| ≤ 1 := (norm_snd_le w).trans hw.le
        have a3 : ‖Jets.planeC w‖ ≤ |w.1| + |w.2| := Complex.norm_le_abs_re_add_abs_im _
        rw [norm_smul, Real.norm_of_nonneg (by positivity)]
        have := mul_le_mul_of_nonneg_left (a3.trans (add_le_add a1 a2)) (by positivity : 0 ≤ R / 20)
        linarith
      have ring (w : ℝ × ℝ) (hw : ‖w‖ < 1) : 13 / 20 * R < ‖z₀ + (R / 20) • Jets.planeC w‖ ∧ ‖z₀ + (R / 20) • Jets.planeC w‖ < 37 / 20 * R := by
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
      have col := ((hZ j).2 α (R / 20) z₀ D hα hα1 (by linarith) (by linarith) (by rw [hzre]; linarith) (hE.preimage (continuous_const_smul _))
        (hEc.linear_preimage ((2 : ℝ) • LinearMap.id)) (fun w hw => by
          have := nE _ hw
          rw [norm_smul, Real.norm_of_nonneg (by norm_num)] at this
          exact mem_ball_zero_iff.mpr (by linarith))
        (fun w hw => by
          have h1 := (hEp _ hw).1
          have h2 := coord _ (nE _ hw)
          rw [half] at h2
          rw [← h2]
          exact mul_pos (by norm_num : (0 : ℝ) < 4 / 5) (sub_pos.mpr h1))
        fun w hw => ring w (mem_ball_zero_iff.mp hw)).2.1
      have res := col.dilate hα hα1 (by positivity) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) hDE
      have eR : annulusRadius (4 / 5) (T₀ + z₀.re / (4 / 5)) * (R / 20 / (4 / 5)) * (1 / 2) = annulusRadius (4 / 5) p.1 * (R / 32) := by
        rw [hzre, show T₀ + 4 / 5 * (p.1 - T₀) / (4 / 5) = p.1 by field_simp; ring]
        ring
      have eY : (fun w : ℝ × ℝ => (normalPhase (4 / 5) (markPoint (4 / 5) (v j) (z₀ + (R / 20) • Jets.planeC ((1 / 2 : ℝ) • w)))).1) =
          fun w => annulusPosition (4 / 5) (patchPoint p.1 p.2 (R / 32) w).1 (patchPoint p.1 p.2 (R / 32) w).2 := by
        funext w
        have e1 : (markPoint (4 / 5) (v j) (z₀ + (R / 20) • Jets.planeC ((1 / 2 : ℝ) • w))) = (p.1 + R / 32 * w.1, p.2 + R / 32 * w.2 - n * (2 * Real.pi)) := by
          refine Prod.ext ?_ ?_
          · simp only [markPoint, Complex.add_re, Complex.smul_re, pc, smul_eq_mul, Prod.smul_fst, hzre]
            field_simp; ring
          · simp only [markPoint, Complex.add_im, Complex.smul_im, pc, smul_eq_mul, Prod.smul_snd, hzim]
            unfold wrap
            rw [← hn]
            field_simp; ring
        rw [e1]
        change annulusPosition (4 / 5) (p.1 + R / 32 * w.1) (p.2 + R / 32 * w.2 - n * (2 * Real.pi)) = annulusPosition (4 / 5) (p.1 + R / 32 * w.1) (p.2 + R / 32 * w.2)
        simp only [annulusPosition, annulusCoordinates, Real.cos_sub_int_mul_two_pi, Real.sin_sub_int_mul_two_pi]
      rw [eR] at res
      rw [eY] at res
      refine (res.mono ?_).congr hE fun w hw => ?_
      · have p4 : p.1 ≤ 4 := by
          have := (le_abs_self _).trans (abs_sub_le_holeDist T₀ (v j) p)
          linarith
        have h2 : Real.exp (-4) ≤ Real.exp (-δ * p.1) := Real.exp_le_exp.mpr (by nlinarith [wall_pos.trans p0.le])
        have h3 : Real.exp 4 * Real.exp (-4) = 1 := by rw [← Real.exp_add]; norm_num
        calc C₁ * (Real.sqrt τ * |Real.log τ|) * (1 / 2)⁻¹ ^ 2 = 4 * Real.exp 4 * C₁ * (Real.sqrt τ * |Real.log τ|) * Real.exp (-4) := by
              linear_combination (-(4 * C₁ * (Real.sqrt τ * |Real.log τ|))) * h3
          _ ≤ 4 * Real.exp 4 * C₁ * (Real.sqrt τ * |Real.log τ|) * Real.exp (-δ * p.1) := mul_le_mul_of_nonneg_left h2 he2
          _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
      · have e1 := coord w (nE w hw)
        have hw' : ‖(1 / 2 : ℝ) • w‖ < 1 := by
          rw [norm_smul, Real.norm_of_nonneg (by norm_num)]; linarith [nE w hw]
        rw [stackChart_near hv (j := j) (by rw [e1]; exact (ring _ hw').2), e1]
  · push Not at near
    have far (j) : s ≤ holeDist T₀ (v j) p := by
      have := near j
      rw [norm_markCoord] at this
      linarith
    have hx (a b : ℝ) (hab : a ≤ K * b) : a / K ≤ b := by rw [div_le_iff₀ hK]; linarith
    obtain ⟨r, q1, q2, q3⟩ := StackSheetComparison.patch h (s := s) hτ hδ hδ1 hC hs0 hsmall hε₀ (Y' := stackChart τ v u Z) (fun q hq hq' => stackChart_away hZ hq fun j => by
        rw [norm_markCoord]; linarith [hq' j]) p0.le (x := max (ρ p / K) s) (le_max_right _ _) (max_le (hx _ _ (by linarith)) (by linarith))
        fun j => max_le (hx _ _ (r2 j)) (far j)
    refine ⟨r, q1, ?_, fun E hE hEc hEb hEp => (q3 E hE hEc hEb fun w hw => (hEp w hw).1.le).mono (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le)⟩
    have h1 : ρ p / K ≤ 40 * r := (le_max_left _ _).trans q2
    rw [div_le_iff₀ hK] at h1
    have := mul_pos hK q1.pos
    linarith
end chart


end Steklov.Realization.Analytic
