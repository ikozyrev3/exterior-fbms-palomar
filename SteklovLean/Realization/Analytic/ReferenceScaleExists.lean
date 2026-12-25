module

public import SteklovLean.Realization.Analytic.DoublingReferenceTheorem
public import SteklovLean.Realization.Analytic.ReferenceOperatorConstructions

@[expose] public section

/-! **The scale functions required by thm:reference exist**: on sheets whose centres have a fixed angular gap, the function `λ(t) min(1, dist)`
has the constants of `IsReferenceScaleFamily`, with exponent 10. This applies to the stacking and to the doubling. -/
noncomputable section
open scoped NNReal Topology
open Filter
namespace Steklov.Realization.Analytic
open Holder Neck Set Interface
local instance localInstance_cc197f42_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

theorem angle_le_centreDist {a : ℝ} (t0 c : ℝ) (p : FilledCylinder a) : dist p.2 (c : AddCircle (2 * Real.pi)) ≤ centreDist t0 c p := by
  rw [dist_eq_norm]
  exact Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg _))

/-- The centres of one sheet are separated: by the angles for two centres of the same kind, by the heights for a full and a half centre. -/
theorem sheet_centres_separated (T : ReferenceSheet) {g : ℝ} (hg1 : g ≤ 1)
    (hF : ∀ j k, j ≠ k → g ≤ dist (T.θF j : AddCircle (2 * Real.pi)) (T.θF k : AddCircle (2 * Real.pi)))
    (hH : ∀ j k, j ≠ k → g ≤ dist (T.θH j : AddCircle (2 * Real.pi)) (T.θH k : AddCircle (2 * Real.pi)))
    (hfar : ∀ j, filledDoublingA T.d + 1 ≤ (T.tF j).val) (i j : Fin T.γ ⊕ Fin T.β) (hij : i ≠ j) (p : FilledCylinder (filledDoublingA T.d)) :
    g ≤ centreDist (sheetTau T.tF i) (mixAngle T.θF T.θH i) p + centreDist (sheetTau T.tF j) (mixAngle T.θF T.θH j) p := by
  have hang (x y : ℝ) (t s : ℝ) (h : g ≤ dist (x : AddCircle (2 * Real.pi)) (y : AddCircle (2 * Real.pi))) :
      g ≤ centreDist t x p + centreDist s y p :=
    (h.trans (dist_triangle_left _ _ p.2)).trans (add_le_add (angle_le_centreDist t x p) (angle_le_centreDist s y p))
  have hht (x y : ℝ) (k : Fin T.γ) : g ≤ centreDist (T.tF k).val x p + centreDist (filledDoublingA T.d) y p := by
    have h1 := (abs_le.mp (abs_height_le_centreDist (T.tF k).val x p)).1
    have h2 := (abs_le.mp (abs_height_le_centreDist (filledDoublingA T.d) y p)).2
    linarith [hfar k]
  match i, j, hij with
  | .inl i, .inl j, h => exact hang _ _ _ _ (hF i j fun e => h (congrArg _ e))
  | .inr i, .inr j, h => exact hang _ _ _ _ (hH i j fun e => h (congrArg _ e))
  | .inl i, .inr j, _ => exact hht _ _ i
  | .inr i, .inl j, _ => exact (hht _ _ j).trans_eq (add_comm _ _)

/-- The constant of the scale functions for the gap `g` and the bound `1/|d| ≤ D (1 + |log R|)`. -/
def referenceScaleConstant (g D : ℝ) : ℝ := (4 / g + 3 * Real.exp 12) * D ^ 10

theorem one_le_referenceScaleConstant {g D : ℝ} (hg : 0 < g) (hD : 1 ≤ D) : 1 ≤ referenceScaleConstant g D := by
  have h1 : 0 < 4 / g := by positivity
  have h2 : 1 ≤ Real.exp 12 := Real.one_le_exp (by norm_num)
  exact one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ hD)

/-- **Scale functions with polynomial constants exist** on every family of sheets with centres separated by `g`. -/
theorem exists_referenceScaleFamily {g D : ℝ} (hg : 0 < g) (hg1 : g ≤ 1) (hD : 1 ≤ D) {I : Type} (T : I → ReferenceSheet) {R X : ℝ} (hR : 0 < R)
    (hF : ∀ i j k, j ≠ k → g ≤ dist ((T i).θF j : AddCircle (2 * Real.pi)) ((T i).θF k : AddCircle (2 * Real.pi)))
    (hH : ∀ i j k, j ≠ k → g ≤ dist ((T i).θH j : AddCircle (2 * Real.pi)) ((T i).θH k : AddCircle (2 * Real.pi)))
    (hfar : ∀ i j, filledDoublingA (T i).d + 1 ≤ ((T i).tF j).val) (htop : ∀ i j, ((T i).tF j).val + 1 < filledDoublingT (T i).d + 12)
    (hX : ∀ i, 1 / |(T i).d| ≤ X) (hlog : ∀ i, 1 / |(T i).d| ≤ D * (1 + |Real.log R|)) :
    ∃ (K r1 : I → ℝ) (𝔯 : ∀ i, FilledCylinder (filledDoublingA (T i).d) → ℝ),
      (∀ i, ∀ p ∈ sheetClosedDomain (sheetTau (T i).tF) (mixAngle (T i).θF (T i).θH) (sheetHole R (T i).tF), 0 ≤ 𝔯 i p) ∧
      IsReferenceScaleFamily T R 3 3 (referenceScaleConstant g D) X 10 K r1 𝔯 ∧
      ∀ i, ScaleInvariant (sheetTau (T i).tF) (mixAngle (T i).θF (T i).θH) (𝔯 i) := by
  set c := 4 / g + 3 * Real.exp 12 with hc
  have he : 1 ≤ Real.exp 12 := Real.one_le_exp (by norm_num)
  have hg4 : 0 < 4 / g := by positivity
  have hc1 : 1 ≤ c := by linarith
  have hc0 : 0 ≤ c := by linarith
  have hy (i) : 1 ≤ 1 / |(T i).d| := (T i).pole.one_le_inv (T i).le_half
  have hy10 (i) : 1 ≤ (1 / |(T i).d|) ^ 10 := one_le_pow₀ (hy i)
  have hcK (i) : c ≤ c * (1 / |(T i).d|) ^ 10 := le_mul_of_one_le_right hc0 (hy10 i)
  have hD10 : 1 ≤ D ^ 10 := one_le_pow₀ hD
  have hKX (i) : c * (1 / |(T i).d|) ^ 10 ≤ c * D ^ 10 * X ^ 10 := by
    have h1 : (1 / |(T i).d|) ^ 10 ≤ X ^ 10 := pow_le_pow_left₀ (zero_le_one.trans (hy i)) (hX i) 10
    have h2 : X ^ 10 ≤ D ^ 10 * X ^ 10 := le_mul_of_one_le_left (zero_le_one.trans ((hy10 i).trans h1)) hD10
    calc _ ≤ c * (D ^ 10 * X ^ 10) := mul_le_mul_of_nonneg_left (h1.trans h2) hc0
      _ = _ := by ring
  have h2g : (g / 2)⁻¹ ≤ c := by
    rw [inv_div]
    have : 2 / g ≤ 4 / g := div_le_div_of_nonneg_right (by norm_num) hg.le
    linarith
  have key (i) := exists_pregluingSheetScale (d := (T i).d) (S := filledDoublingT (T i).d + 12) (g := g) (r1 := g / 2)
    (K := c * (1 / |(T i).d|) ^ 10) (τ := sheetTau (T i).tF) (c := mixAngle (T i).θF (T i).θH) (Sh := sheetHole R (T i).tF) (T i).pole.le (T i).le_half
    (fun j => by
      match j with
      | .inl j => exact ((T i).tF j).property
      | .inr j => exact le_rfl)
    (fun j => by
      match j with
      | .inl j => exact (htop i j).le
      | .inr j =>
        have := (T i).pole.log_nonneg (T i).le_half
        change filledDoublingA (T i).d + 1 ≤ filledDoublingA (T i).d + 10 * Real.log (1 / (T i).d) + 12
        linarith)
    (by positivity) (by linarith) (by linarith) (sheet_centres_separated (T i) hg1 (hF i) (hH i) (hfar i))
    ((show 2 / (g / 2) ≤ c by
      have : 2 / (g / 2) = 4 / g := by field_simp; norm_num
      linarith).trans (hcK i))
    (fun t h1 h2 => (filledDoublingScale_truncated_bound (T i).pole (T i).le_half h1 h2).2.trans
      (mul_le_mul_of_nonneg_right (by linarith) (zero_le_one.trans (hy10 i))))
  choose 𝔯 h𝔯 h𝔯i using key
  refine ⟨fun i => c * (1 / |(T i).d|) ^ 10, fun _ => g / 2, 𝔯, fun i p hp => ?_, ⟨fun i => hc1.trans (hcK i), fun _ => by positivity,
    fun _ => by linarith, fun i => ?_, hX, hKX, fun i => h2g.trans ((hcK i).trans (hKX i)), h𝔯⟩, h𝔯i⟩
  · exact ((h𝔯 i).pos (T i).pole.le (T i).le_half (by norm_num) (zero_lt_one.trans_le (hc1.trans (hcK i)))
      (fun j => div_pos hR (filledDoublingScale_pos_all (T i).pole.le (T i).le_half _)) hp).le
  · have h1 : (1 / |(T i).d|) ^ 10 ≤ (D * (1 + |Real.log R|)) ^ 10 := pow_le_pow_left₀ (zero_le_one.trans (hy i)) (hlog i) 10
    calc _ ≤ c * (D * (1 + |Real.log R|)) ^ 10 := mul_le_mul_of_nonneg_left h1 hc0
      _ = _ := by rw [mul_pow, referenceScaleConstant]; ring

/-- The sheets of the reference configuration `P` admit scale functions with the constants `C = Λ₀ = 3`, `K1`, `N0 = 10`, for every choice of
the radii `κ` and of the matrix equivalence `G` (they do not enter the scale functions). -/
def HasReferenceScales {I : Type} (P : I → ReferenceSheetData) (R K1 X : ℝ) : Prop :=
  ∀ (κ : ∀ i, Fin (P i).γ ⊕ Fin (P i).β → ℝ) (G : ∀ i, (Fin (P i).γ ⊕ Fin (P i).β → ℝ) ≃L[ℝ] (Fin (P i).γ ⊕ Fin (P i).β → ℝ)),
    ∃ (K r1 : I → ℝ) (𝔯 : ∀ i, FilledCylinder (filledDoublingA (P i).d) → ℝ),
      (∀ i, ∀ p ∈ sheetClosedDomain (sheetTau (P i).tF) (mixAngle (P i).θF (P i).θH) (sheetHole R (P i).tF), 0 ≤ 𝔯 i p) ∧
      IsReferenceScaleFamily (fun i => (P i).toSheet (κ i) (G i)) R 3 3 K1 X 10 K r1 𝔯 ∧
      ∀ i, ScaleInvariant (sheetTau (P i).tF) (mixAngle (P i).θF (P i).θH) (𝔯 i)

/-- **Scale functions on the sheets of the stacking.** -/
theorem stacking_reference_scales {α : ℝ≥0} (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) {δ gap : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) (hgap : 0 < gap)
    {I : Type} (β : I → ℕ) : ∃ K1 : ℝ, 1 ≤ K1 ∧ ∀ (s : ℝ) (θ : ∀ i, Fin (β i) → ℝ),
      (∀ i j k, j ≠ k → gap ≤ dist (θ i j : AddCircle (2 * Real.pi)) (θ i k : AddCircle (2 * Real.pi))) →
      HasReferenceScales (fun i => stackingSheetData hα hα1 hδ hδ1 (stackingRadius s) (β i) (θ i)) (stackingRadius s) K1 (25 / 7) := by
  have hg : 0 < min 1 gap := lt_min one_pos hgap
  refine ⟨referenceScaleConstant (min 1 gap) (25 / 7), one_le_referenceScaleConstant hg (by norm_num), fun s θ hθ κ G => ?_⟩
  have hd : 1 / |(-(7 / 25) : ℝ)| = 25 / 7 := by rw [abs_neg, abs_of_pos (by norm_num)]; norm_num
  exact exists_referenceScaleFamily hg (min_le_left _ _) (by norm_num)
    (fun i => (stackingSheetData hα hα1 hδ hδ1 (stackingRadius s) (β i) (θ i)).toSheet (κ i) (G i)) (mul_pos (by norm_num) (Real.exp_pos _))
    (fun i j => j.elim0) (fun i j k h => (min_le_right _ _).trans (hθ i j k h)) (fun i j => j.elim0) (fun i j => j.elim0) (fun i => hd.le)
    (fun i => hd.le.trans (le_mul_of_one_le_right (by norm_num) (le_add_of_nonneg_right (abs_nonneg _))))

variable {γ β : ℕ}

/-- The common step for both genera of the doubling. -/
theorem doubling_scales_of_gaps (data : ExactDoublingCentreOffsets (Fin γ)) (Q : ExactDoublingHalfCentreAngles β)
    (Cond : ∀ d : ℝ, (Fin γ → Ici (filledDoublingA d)) → (Fin γ → ℝ) → (Fin β → ℝ) → Prop)
    (hfar : ∀ d tF θF θH, Cond d tF θF θH → ∀ j, (tF j).val = articleDoublingFullCentreHeight data d j)
    (hH : ∀ d tF θF θH, Cond d tF θF θH → ∀ j, (θH j : AddCircle (2 * Real.pi)) = Q.angle d j) {g1 : ℝ} (hg1 : 0 < g1)
    (hF : ∀ᶠ d : ℝ in 𝓝[>] (0 : ℝ), ∀ tF θF θH, Cond d tF θF θH →
      ∀ j k, j ≠ k → g1 ≤ dist (θF j : AddCircle (2 * Real.pi)) (θF k : AddCircle (2 * Real.pi)))
    (G : ℝ → Matrix (Fin γ ⊕ Fin β) (Fin γ ⊕ Fin β) ℝ) :
    ∃ K1 : ℝ, 1 ≤ K1 ∧ ∀ᶠ d : ℝ in 𝓝[>] (0 : ℝ), ∀ (hd0 : 0 < d) (hd : d ≤ 1 / 2) tF θF θH, Cond d tF θF θH →
      HasReferenceScales (fun _ : Bool => doublingSheetData hd0 hd tF θF θH (G d)) (articleDoublingCutRadius data d) K1 (1 / d) := by
  obtain ⟨g2, C, hg2, -, hsmall⟩ := half_to_half_small_d data Q
  have hg : 0 < min 1 (min g1 g2) := lt_min one_pos (lt_min hg1 hg2)
  refine ⟨referenceScaleConstant (min 1 (min g1 g2)) (max 1 C), one_le_referenceScaleConstant hg (le_max_left _ _), ?_⟩
  filter_upwards [hsmall, hF, eventually_centre_far data, eventually_centre_top data, data.waistScale_pos] with d h1 h2 h3 h4 hτ
  intro hd0 hd tF θF θH hc κ G'
  have hRe : articleDoublingCutRadius data d = 5 / 2 * Real.exp (-articleDoublingReferenceLogScale data d / 2) :=
    articleDoublingReferenceCutRadius_eq_exp data hτ
  have hR : 0 < articleDoublingCutRadius data d := hRe ▸ mul_pos (by norm_num) (Real.exp_pos _)
  have hda : 1 / |d| = 1 / d := by rw [abs_of_pos hd0]
  exact exists_referenceScaleFamily hg (min_le_left _ _) (le_max_left _ _)
    (fun i => (doublingSheetData hd0 hd tF θF θH (G d)).toSheet (κ i) (G' i)) hR
    (fun _ j k h => ((min_le_right _ _).trans (min_le_left _ _)).trans (h2 tF θF θH hc j k h))
    (fun _ j k h => ((min_le_right _ _).trans (min_le_right _ _)).trans ((h1.2.1 j k h).trans_eq (by
      rw [← hH d tF θF θH hc j, ← hH d tF θF θH hc k]; rfl)))
    (fun _ j => (h3 j).trans_eq (hfar d tF θF θH hc j).symm) (fun _ j => (congrArg (· + 1) (hfar d tF θF θH hc j)).trans_lt (h4 j))
    (fun _ => hda.le) (fun _ => (hda.le.trans h1.2.2.1).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))

/-- **Scale functions on the sheets of the doubling with `γ, b ≥ 1`.** -/
theorem doubling_reference_scales (P : ExactDoublingFullPoleFieldFamily γ) (Q : ExactDoublingHalfBoundaryPoleRegularMatrix β) :
    ∃ K1 : ℝ, 1 ≤ K1 ∧ ∀ᶠ d : ℝ in 𝓝[>] (0 : ℝ), ∀ (hd0 : 0 < d) (hd : d ≤ 1 / 2) tF θF θH,
      ((∀ j, (tF j).val = articleDoublingFullCentreHeight P.centres d j) ∧
        (∀ j, (θF j : AddCircle (2 * Real.pi)) = P.angles.angle d j) ∧ ∀ j, (θH j : AddCircle (2 * Real.pi)) = Q.angle d j) →
      HasReferenceScales (fun _ : Bool => doublingSheetData hd0 hd tF θF θH
        (articleDoublingGreenMatrix P.centres (articleDoublingOmegaConjugatedPoleFieldRegularMatrix P Q) d)) (articleDoublingCutRadius P.centres d) K1 (1 / d) := by
  obtain ⟨g1, hg1, h⟩ := exact_doubling_full_centres_eventually_uniformly_angle_separated P.angles
  exact doubling_scales_of_gaps P.centres Q.toExactDoublingHalfCentreAngles
    (fun d tF θF θH => (∀ j, (tF j).val = articleDoublingFullCentreHeight P.centres d j) ∧
      (∀ j, (θF j : AddCircle (2 * Real.pi)) = P.angles.angle d j) ∧ ∀ j, (θH j : AddCircle (2 * Real.pi)) = Q.angle d j)
    (fun _ _ _ _ h => h.1) (fun _ _ _ _ h => h.2.2) hg1
    (h.mono fun _ h _ _ _ hc j k hjk => (h j k hjk).trans_eq (by rw [hc.2.1 j, hc.2.1 k]))
    (articleDoublingGreenMatrix P.centres (articleDoublingOmegaConjugatedPoleFieldRegularMatrix P Q))

/-- **Scale functions on the sheets of the doubling with `γ = 0`.** -/
theorem doubling_reference_scales_zero (offsets : ExactDoublingCentreOffsets (Fin 0)) (Q : ExactDoublingHalfBoundaryPoleRegularMatrix β) :
    ∃ K1 : ℝ, 1 ≤ K1 ∧ ∀ᶠ d : ℝ in 𝓝[>] (0 : ℝ), ∀ (hd0 : 0 < d) (hd : d ≤ 1 / 2) tF θF θH,
      (∀ j, (θH j : AddCircle (2 * Real.pi)) = Q.angle d j) →
      HasReferenceScales (fun _ : Bool => doublingSheetData hd0 hd tF θF θH (articleDoublingGreenMatrix offsets (halfPoleRegularMatrix Q) d))
        (articleDoublingCutRadius offsets d) K1 (1 / d) :=
  doubling_scales_of_gaps offsets Q.toExactDoublingHalfCentreAngles (fun d _ _ θH => ∀ j, (θH j : AddCircle (2 * Real.pi)) = Q.angle d j)
    (fun _ _ _ _ _ j => j.elim0) (fun _ _ _ _ h => h) one_pos (.of_forall fun _ _ _ _ _ j => j.elim0)
    (articleDoublingGreenMatrix offsets (halfPoleRegularMatrix Q))


end Steklov.Realization.Analytic
