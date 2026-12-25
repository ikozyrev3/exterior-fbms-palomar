module

public import SteklovLean.Realization.Analytic.GluedChart

@[expose] public section

/-! **prop:operator on the sheets of the doubling, away from the collars.** `SheetComparison.away`: the comparison of the outer sheets of the doubling with the critical catenoid gives the hypothesis
`away` of `gluedChart_comparison`, with the error `40 e^{T+3} C τ (d⁻¹ + |log (s/40)|)/s`; `s` is a lower bound for the distances `7R/(4 lⱼ)` and `T` is the critical height. -/
noncomputable section
open scoped NNReal Topology ContDiff
namespace Steklov.Realization.Analytic
open Holder Neck Set Filter Jets Metric Collar SteklovLean.Realization.Finite SteklovLean.Realization.Finite.AnnulusGraph
open SteklovLean.Realization.Finite.BridgeScale
open SteklovLean.FraserSargentProperEmbedding (HalfCylinder)
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local instance localInstance_e0da62c6_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- The outer sheet of the doubling in the coordinates of the strip. -/
def doublingOuter {U V : Type} [Fintype U] [Fintype V] (d τ : ℝ) (A : FiniteDoublingData (realizationCriticalParameter d) U V) (i : Fin 2) (q : ℝ × ℝ) : ExteriorAmbient :=
  outerSheet (realizationCriticalParameter d) (doublingSheets τ d A i) (StackOuter.cylinderPoint (Real.artanh (realizationCriticalParameter d)) q)

/-- The coordinate distance is at most three times the chord distance. -/
theorem holeDist_le_chord {T : ℝ} (P : HalfCylinder T) {t θ : ℝ} (ht : t = P.1) (hθ : (θ : Real.Angle) = P.2) {q : ℝ × ℝ} (hq : T ≤ q.1) :
    holeDist t θ q ≤ 3 * cylinderPoleChordSeparation P (StackOuter.cylinderPoint T q) := by
  have h1 := abs_wrap_le_chord (q.2 - θ)
  have h2 : holeDist t θ q ≤ |q.1 - t| + |wrap (q.2 - θ)| := by
    unfold holeDist
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    nlinarith [sq_abs (q.1 - t), sq_abs (wrap (q.2 - θ)), mul_nonneg (abs_nonneg (q.1 - t)) (abs_nonneg (wrap (q.2 - θ)))]
  have e : cylinderPoleChordSeparation P (StackOuter.cylinderPoint T q) = |q.1 - t| + angleChord ((q.2 - θ : ℝ) : Real.Angle) := by
    rw [StackOuter.cylinderPoint_eq hq, Real.Angle.coe_sub, hθ, ht]
    rfl
  rw [e]
  linarith [abs_nonneg (q.1 - t)]

/-- The error of the operator on the outer sheets of the doubling at the distance `s` from the centres. -/
def doublingPatchError (C d τ s : ℝ) : ℝ := 40 * Real.exp (realizationCriticalHeight d + 3) * C * (τ * (d⁻¹ + |Real.log (s / 40)|) / s)

theorem SheetComparison.away {U V J : Type} [Fintype U] [Fintype V] {d τ α δ ε₀ C R s K : ℝ} {A : FiniteDoublingData (realizationCriticalParameter d) U V} (h : SheetComparison d τ α δ ε₀ C A) (i : Fin 2)
    (hd : 0 < d) (hτ : 0 < τ) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) (hC : 0 ≤ C) (hε₀ : 0 < ε₀) (hK : 0 < K) (hR : 0 < R) (hR1 : R ≤ 1 / 8) (hs : 0 < s) (hs1 : s ≤ 1) {t θ l : J → ℝ} (hl2 : ∀ j, 1 / 2 ≤ l j)
    (hW : Real.artanh (realizationCriticalParameter d) ≤ realizationCriticalHeight d) (hW0 : 0 ≤ Real.artanh (realizationCriticalParameter d))
    (poles : ∀ e, ∃ j, t j = (seamPole A e).1 ∧ ((θ j : ℝ) : Real.Angle) = (seamPole A e).2) (top : ∀ j, t j ≤ realizationCriticalHeight d + 1)
    (hsl : ∀ j, s ≤ 7 / 4 * R / l j) (hsmall : τ * (d⁻¹ + |Real.log (s / 40)|) ≤ ε₀ * (s / 40)) {Y' : ℝ × ℝ → ExteriorAmbient}
    (hY : ∀ q : ℝ × ℝ, Real.artanh (realizationCriticalParameter d) ≤ q.1 → (∀ j, 33 / 20 * R ≤ ‖centreCoord (t j) (θ j) (l j) q‖) → Y' q = doublingOuter d τ A i q) {ρ : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hp : Real.artanh (realizationCriticalParameter d) ≤ p.1) (hρ1 : ρ p ≤ K) (hρ : ∀ j, ρ p ≤ K * holeDist (t j) (θ j) p) (far : ∀ j, 7 / 4 * R ≤ ‖centreCoord (t j) (θ j) (l j) p‖) :
    ∃ r, IsScaleAt t θ r p ∧ ρ p ≤ 90 * K * r ∧ ∀ E : Set (ℝ × ℝ), IsOpen E → Convex ℝ E → E ⊆ ball 0 1 → (∀ w ∈ E, Real.artanh (realizationCriticalParameter d) ≤ (patchPoint p.1 p.2 r w).1) →
      ChartComparison α (annulusRadius (realizationCriticalParameter d) p.1 * r) (doublingPatchError C d τ s * Real.exp (-δ * p.1)) E
        (fun w => annulusPosition (realizationCriticalParameter d) (patchPoint p.1 p.2 r w).1 (patchPoint p.1 p.2 r w).2) fun w => Y' (patchPoint p.1 p.2 r w) := by
  have hl (j) : 0 < l j := by linarith [hl2 j]
  have di : 0 < d⁻¹ := inv_pos.mpr hd
  set N := d⁻¹ + |Real.log (s / 40)| with hN
  have N0 : 0 < N := by positivity
  have far' (j) : 7 / 4 * R / l j ≤ holeDist (t j) (θ j) p := by
    have := far j
    rw [norm_centreCoord (hl j)] at this
    rw [div_le_iff₀ (hl j)]
    linarith
  have key : C * (τ * N / s * 40) ≤ doublingPatchError C d τ s * Real.exp (-(realizationCriticalHeight d + 3)) := by
    unfold doublingPatchError
    refine le_of_eq ?_
    have : Real.exp (realizationCriticalHeight d + 3) * Real.exp (-(realizationCriticalHeight d + 3)) = 1 := by rw [← Real.exp_add]; norm_num
    linear_combination (-(40 * C * (τ * N / s))) * this
  have e0 : 0 ≤ doublingPatchError C d τ s := by unfold doublingPatchError; positivity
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
    refine ⟨x / 40, ⟨r0, by linarith, fun j => (by linarith : x / 40 ≤ x).trans (hx4 j)⟩, by nlinarith [mul_pos hK x0], fun E hE hEc hEb hEp => ?_⟩
    have dist' (w : ℝ × ℝ) (hw : w ∈ E) (j : J) : 19 / 20 * holeDist (t j) (θ j) p ≤ holeDist (t j) (θ j) (patchPoint p.1 p.2 (x / 40) w) := by
      have h1 := holeDist_sub_le (t j) (θ j) p (patchPoint p.1 p.2 (x / 40) w)
      have h2 : dist p (patchPoint p.1 p.2 (x / 40) w) = x / 40 * dist 0 w := by
        rw [← dist_patchPoint (t := p.1) (θ := p.2) r0.le]; simp [patchPoint]
      have h3 : dist 0 w < 1 := by rw [dist_comm]; exact hEb hw
      rw [h2] at h1
      have h4 : x / 40 * dist 0 w ≤ x / 40 := mul_le_of_le_one_right r0.le h3.le
      linarith [hx4 j]
    refine ((h.1 i (x / 40) (x / 40) p.1 p.2 E hE hEc hEb r0 (by linarith) r0 le_rfl (hnum.trans (hsmall.trans (mul_le_mul_of_nonneg_left (by linarith) hε₀.le))) hp
      fun w hw => ⟨hEp w hw, ?_, fun e => ?_⟩).mono ?_).congr hE fun w hw => hY _ (hEp w hw) fun j => ?_
    · have h1 : ‖w‖ < 1 := mem_ball_zero_iff.mp (hEb hw)
      have h2 := (abs_le.mp ((norm_fst_le w).trans h1.le)).2
      change p.1 + x / 40 * w.1 ≤ realizationCriticalHeight d + 3
      nlinarith
    · obtain ⟨j, j1, j2⟩ := poles e
      have h1 := dist' w hw j
      have h2 := holeDist_le_chord (seamPole A e) j1 j2 (hEp w hw)
      change x / 40 ≤ cylinderPoleChordSeparation (seamPole A e) (StackOuter.cylinderPoint (Real.artanh (realizationCriticalParameter d)) (patchPoint p.1 p.2 (x / 40) w))
      linarith [hx4 j]
    · have h1 : τ * (d⁻¹ + |Real.log (x / 40)|) / (x / 40) ≤ τ * N / s * 40 := by
        rw [div_div_eq_mul_div, div_mul_eq_mul_div]
        exact div_le_div₀ (by positivity) (by linarith) hs hx1
      have h2 : Real.exp (-(realizationCriticalHeight d + 3)) ≤ Real.exp (-δ * p.1) := Real.exp_le_exp.mpr (by nlinarith [hW0.trans hp])
      exact (mul_le_mul_of_nonneg_left h1 hC).trans (key.trans (mul_le_mul_of_nonneg_left h2 e0))
    · rw [norm_centreCoord (hl j)]
      have h1 := mul_le_mul_of_nonneg_left (dist' w hw j) (hl j).le
      have h2 := far j
      rw [norm_centreCoord (hl j)] at h2
      have h3 : l j * (19 / 20 * holeDist (t j) (θ j) p) = 19 / 20 * (l j * holeDist (t j) (θ j) p) := by ring
      rw [h3] at h1
      have h4 := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ 19 / 20 by norm_num)
      have h5 : 33 / 20 * R ≤ 19 / 20 * (7 / 4 * R) := by linarith
      exact h5.trans (h4.trans h1)
  · push Not at ht
    have hdist (q : ℝ × ℝ) (hq : realizationCriticalHeight d + 3 / 2 ≤ q.1) (j : J) : q.1 - realizationCriticalHeight d - 1 ≤ holeDist (t j) (θ j) q := by
      refine le_trans ?_ (abs_sub_le_holeDist (t j) (θ j) q)
      rw [abs_of_nonneg (by linarith [top j])]
      linarith [top j]
    refine ⟨1, ⟨one_pos, le_rfl, fun j => le_trans (by linarith) (hdist p (by linarith) j)⟩, by linarith, fun E hE hEc hEb hEp => ?_⟩
    have near (w : ℝ × ℝ) (hw : w ∈ E) : |w.1| < 1 := (norm_fst_le w).trans_lt (mem_ball_zero_iff.mp (hEb hw))
    have up (w : ℝ × ℝ) (hw : w ∈ E) : realizationCriticalHeight d + 3 / 2 ≤ p.1 + w.1 := by linarith [(abs_lt.mp (near w hw)).1]
    have res := h.2 i p.1 p.2 E hE hEc hEb (by linarith) up
    have eP (w : ℝ × ℝ) : patchPoint p.1 p.2 1 w = (p.1 + w.1, p.2 + w.2) := by simp [patchPoint]
    simp only [eP, mul_one]
    refine (res.mono ?_).congr hE fun w hw => hY _ (by have := up w hw; linarith) fun j => ?_
    · rw [neg_mul]
      refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
      have h1 : τ / d ≤ τ * N / s := by
        rw [le_div_iff₀ hs, div_eq_mul_inv]
        have : d⁻¹ ≤ N := by linarith [abs_nonneg (Real.log (s / 40))]
        exact (mul_le_of_le_one_right (by positivity) hs1).trans (mul_le_mul_of_nonneg_left this hτ.le)
      have h2 : (1 : ℝ) ≤ 40 * Real.exp (realizationCriticalHeight d + 3) := by linarith [Real.one_le_exp (by linarith : 0 ≤ realizationCriticalHeight d + 3)]
      unfold doublingPatchError
      calc C * (τ / d) ≤ C * (τ * N / s) := mul_le_mul_of_nonneg_left h1 hC
        _ ≤ 40 * Real.exp (realizationCriticalHeight d + 3) * (C * (τ * N / s)) := le_mul_of_one_le_left (by positivity) h2
        _ = _ := by ring
    · -- the distance to the centres on the patch
      rw [norm_centreCoord (hl j)]
      have h1 := hdist (p.1 + w.1, p.2 + w.2) (up w hw) j
      have h2 := up w hw
      have h3 : 1 / 2 ≤ holeDist (t j) (θ j) (p.1 + w.1, p.2 + w.2) := by dsimp only at h1; linarith
      nlinarith [hl2 j]


end Steklov.Realization.Analytic
