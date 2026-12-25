module

public import SteklovLean.Realization.Analytic.PoleMatrixHalf

@[expose] public section

/-! lem:sheet for the doubling with full and half holes, with the matrix `𝒢 = (log R) Id + 𝒦`. The bound on `𝒢⁻¹`,
a hypothesis of the lemma, is here a conclusion: it comes from the limit of `d 𝒦`. -/

noncomputable section
open scoped NNReal Topology
namespace Steklov.Realization.Analytic
open Holder Neck Set Filter Interface
local instance localInstance_d84f0d85_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

theorem tendsto_cutRadius {ι : Type*} (offsets : ExactDoublingCentreOffsets ι) :
    Tendsto (articleDoublingCutRadius offsets) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
  have hpos : ∀ᶠ d : ℝ in 𝓝[>] (0 : ℝ), 0 < articleDoublingCutRadius offsets d :=
    offsets.waistScale_pos.mono fun d h => realizationArticleCutRadius_pos h
  refine tendsto_nhdsWithin_iff.mpr ⟨Metric.tendsto_nhds.mpr fun ε hε => ?_, hpos⟩
  filter_upwards [hpos, exact_doubling_cut_radius_eventually_lt offsets hε] with d h1 h2
  rw [Real.dist_eq, sub_zero, abs_of_pos h1]
  linarith

/-- From the matrix divided by `|log τ|` to the matrix itself. -/
theorem greenMatrix_equiv_of_normalized {γ β : ℕ} (offsets : ExactDoublingCentreOffsets (Fin γ))
    (K : ℝ → Matrix (DoublingModelIndex γ β) (DoublingModelIndex γ β) ℝ) {C1 C2 : ℝ} (h1 : 0 ≤ C1) (h2 : 1 ≤ C2)
    (h : ∀ᶠ d : ℝ in 𝓝[>] (0 : ℝ), ∃ e : (Fin γ ⊕ Fin β → ℝ) ≃L[ℝ] (Fin γ ⊕ Fin β → ℝ),
      (∀ b, e b = (articleDoublingNormalizedGreenMatrix offsets K d).mulVec b) ∧ (∀ m, ‖e.symm m‖ ≤ C1 * ‖m‖) ∧
        ∀ b, ‖e b‖ ≤ C2 * ‖b‖) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ d : ℝ in 𝓝[>] (0 : ℝ), ∃ G : (Fin γ ⊕ Fin β → ℝ) ≃L[ℝ] (Fin γ ⊕ Fin β → ℝ),
      (∀ b, G b = (articleDoublingGreenMatrix offsets K d).mulVec b) ∧
      1 ≤ |Real.log (offsets.waistScale d)| ∧
      (∀ m, ‖G.symm m‖ ≤ C / |Real.log (offsets.waistScale d)| * ‖m‖) ∧
      ∀ b, ‖G b‖ ≤ C * |Real.log (offsets.waistScale d)| * ‖b‖ := by
  have hc := offsets.coupling_pos
  refine ⟨C1 + C2, by linarith, ?_⟩
  filter_upwards [h,
    exact_doubling_inverse_parameter_le_log_waist offsets,
    Ioo_mem_nhdsGT (show 0 < offsets.coupling / 2 by positivity)] with d h hlog hd
  obtain ⟨e, hee, hinv, hnorm⟩ := h
  set s := |Real.log (offsets.waistScale d)| with hs
  have hs1 : 1 ≤ s := by
    have a1 : 2 / offsets.coupling ≤ 1 / d := by
      rw [div_le_div_iff₀ hc hd.1]
      linarith [hd.2]
    have a2 : 2 / offsets.coupling * 1 ≤ 2 / offsets.coupling * s := by linarith
    exact le_of_mul_le_mul_left a2 (by positivity)
  have hs0 : s ≠ 0 := by linarith
  have hsp : 0 < s := by linarith
  let G := e.trans (ContinuousLinearEquiv.smulLeft (Units.mk0 s hs0))
  have hG (b : Fin γ ⊕ Fin β → ℝ) : G b = s • e b := rfl
  have hGs (m : Fin γ ⊕ Fin β → ℝ) : G.symm m = s⁻¹ • e.symm m := by
    refine G.injective ?_
    rw [G.apply_symm_apply, hG, map_smul, e.apply_symm_apply, smul_smul, mul_inv_cancel₀ hs0, one_smul]
  refine ⟨G, fun b => ?_, hs1, fun m => ?_, fun b => ?_⟩
  · rw [hG, hee, ← Matrix.smul_mulVec]
    congr 1
    ext i j
    change s * (_ / s) = _
    field_simp
  · rw [hGs, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hsp]
    calc s⁻¹ * ‖e.symm m‖ ≤ s⁻¹ * ((C1 + C2) * ‖m‖) :=
          mul_le_mul_of_nonneg_left ((hinv m).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg m))) (by positivity)
      _ = _ := by ring
  · rw [hG, norm_smul, Real.norm_eq_abs, abs_of_pos hsp]
    have h3 : ‖e b‖ ≤ (C1 + C2) * ‖b‖ := (hnorm b).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg b))
    calc s * ‖e b‖ ≤ s * ((C1 + C2) * ‖b‖) := mul_le_mul_of_nonneg_left h3 hsp.le
      _ = _ := by ring

/-- The Green matrix has an inverse bounded uniformly in `d`, even by `C / |log τ|`. -/
theorem exists_greenMatrix_equiv {γ β : ℕ} (hγ : 1 ≤ γ) (hβ : 1 ≤ β) (P : ExactDoublingFullPoleFieldFamily γ)
    (Q : ExactDoublingHalfBoundaryPoleRegularMatrix β) (hΓ : P.centres.coupling = doublingModelGamma γ β) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ d : ℝ in 𝓝[>] (0 : ℝ), ∃ G : (Fin γ ⊕ Fin β → ℝ) ≃L[ℝ] (Fin γ ⊕ Fin β → ℝ),
      (∀ b, G b = (articleDoublingGreenMatrix P.centres (articleDoublingOmegaConjugatedPoleFieldRegularMatrix P Q) d).mulVec b) ∧
      1 ≤ |Real.log (P.centres.waistScale d)| ∧
      (∀ m, ‖G.symm m‖ ≤ C / |Real.log (P.centres.waistScale d)| * ‖m‖) ∧
      ∀ b, ‖G b‖ ≤ C * |Real.log (P.centres.waistScale d)| * ‖b‖ := by
  let C1 := 2 * ‖(positiveGenusDoublingSheetLimitEquiv hγ hβ).symm.toContinuousLinearMap‖
  let C2 := ‖positiveGenusMatrixActionCLM (doublingModelSheetLimit γ β)‖ + 1
  have h1 : 0 ≤ C1 := by positivity
  have h2 : 1 ≤ C2 := by
    change 1 ≤ ‖positiveGenusMatrixActionCLM (doublingModelSheetLimit γ β)‖ + 1
    linarith [norm_nonneg (positiveGenusMatrixActionCLM (doublingModelSheetLimit γ β))]
  refine greenMatrix_equiv_of_normalized P.centres _ h1 h2 ?_
  filter_upwards [eventually_articleDoublingOmegaConjugatedPoleFieldRegularMatrix_normalized_uniform_inverse hγ hβ P Q hΓ] with d h
  obtain ⟨e, he, hinv, hnorm⟩ := h
  have hee (b : Fin γ ⊕ Fin β → ℝ) : e b = (articleDoublingNormalizedGreenMatrix P.centres
      (articleDoublingOmegaConjugatedPoleFieldRegularMatrix P Q) d).mulVec b := by
    have := congrArg (fun f => f b) he
    exact this
  refine ⟨e, hee, hinv, fun b => ?_⟩
  have h4 := (positiveGenusMatrixActionCLM (articleDoublingNormalizedGreenMatrix P.centres
    (articleDoublingOmegaConjugatedPoleFieldRegularMatrix P Q) d)).le_opNorm b
  rw [hee]
  exact h4.trans (mul_le_mul_of_nonneg_right hnorm (norm_nonneg b))

/-- **lem:sheet with a matrix `𝒢 = (log R) Id + 𝒦` given abstractly**: `hC` bounds `𝒢` and `𝒢⁻¹`, and `hM` says that `𝒢` consists
of the regular constants of the monopoles. Any number of full holes is allowed, also none. -/
theorem sheet_matrix_of_green {γ β : ℕ} (offsets : ExactDoublingCentreOffsets (Fin γ))
    (fullAngle : ℝ → Fin γ → AddCircle (2 * Real.pi)) (halfAngles : ExactDoublingHalfCentreAngles β)
    (hA : 0 < γ → ∃ A : ExactDoublingFullCentreAngles γ, A.angle = fullAngle)
    (𝒦 : ℝ → Matrix (DoublingModelIndex γ β) (DoublingModelIndex γ β) ℝ) {α : ℝ≥0}
    (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1)
    (hC : ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ d : ℝ in 𝓝[>] (0 : ℝ), ∃ G : (Fin γ ⊕ Fin β → ℝ) ≃L[ℝ] (Fin γ ⊕ Fin β → ℝ),
      (∀ b, G b = (articleDoublingGreenMatrix offsets 𝒦 d).mulVec b) ∧ 1 ≤ |Real.log (offsets.waistScale d)| ∧
      (∀ m, ‖G.symm m‖ ≤ C / |Real.log (offsets.waistScale d)| * ‖m‖) ∧
      ∀ b, ‖G b‖ ≤ C * |Real.log (offsets.waistScale d)| * ‖b‖)
    (hM : ∀ {d g D B R : ℝ} {hd0 : FilledPole d} {hd : d ≤ 1 / 2}, 0 < d → ∀ {tF : Fin γ → Ici (filledDoublingA d)} {θF : Fin γ → ℝ}
      {θH : Fin β → ℝ} {pF : Fin γ → ℝ × ℝ → ℝ} {K : Fin γ → ℝ},
      (∀ i, IsFullMonopole α hd0 hd (tF i) (θF i) (g / 8) D B (pF i) (K i)) → 0 < g → 0 < D → SheetGeometry g d tF θF θH →
      (∀ j, (tF j).val = articleDoublingFullCentreHeight offsets d j) →
      (∀ j, (θF j : AddCircle (2 * Real.pi)) = fullAngle d j) →
      (∀ j, (θH j : AddCircle (2 * Real.pi)) = halfAngles.angle d j) → (∀ j, filledDoublingA d + 11 ≤ (tF j).val) →
      ∀ j i, mixGreen hd0 hd hα hα1 hδ hδ1 (R := R) tF θF θH pF K j i = (if j = i then Real.log R else 0) + 𝒦 d j i) :
    ∃ (Bs : ℝ) (ns : ℕ), 1 ≤ Bs ∧ ∀ {Es : ℝ}, 1 ≤ Es → ∀ es : ℕ,
    ∃ (B C : ℝ) (n : ℕ), 0 ≤ B ∧ 1 ≤ C ∧ ∀ᶠ d : ℝ in 𝓝[>] (0 : ℝ), ∃ (hd0 : 0 < d) (hd : d ≤ 1 / 2)
      (G : (Fin γ ⊕ Fin β → ℝ) ≃L[ℝ] (Fin γ ⊕ Fin β → ℝ)),
      0 < articleDoublingCutRadius offsets d ∧ articleDoublingCutRadius offsets d < 1 ∧
      (∀ b, G b = (articleDoublingGreenMatrix offsets 𝒦 d).mulVec b) ∧
      (∀ m, ‖G.symm m‖ ≤ C / |Real.log (offsets.waistScale d)| * ‖m‖) ∧
      (∀ m, ‖G.symm m‖ ≤ C * ‖m‖) ∧
      (∀ b, ‖G b‖ ≤ C * |Real.log (offsets.waistScale d)| * ‖b‖) ∧
      ∀ (tF : Fin γ → Ici (filledDoublingA d)) (θF : Fin γ → ℝ) (θH : Fin β → ℝ),
        (∀ j, (tF j).val = articleDoublingFullCentreHeight offsets d j) →
        (∀ j, (θF j : AddCircle (2 * Real.pi)) = fullAngle d j) →
        (∀ j, (θH j : AddCircle (2 * Real.pi)) = halfAngles.angle d j) →
        ∀ Y : ∀ j, MixV (Fin γ) (Fin β) α j, ∃ u N,
          IsMixSheetSolution hα hα1 (FilledPole.of_pos hd0) hd (articleDoublingCutRadius offsets d) (fun j => (tF j).val)
            θF θH G.symm (B * (articleDoublingCutRadius offsets d * cutLog offsets d ^ n)) Y u N ∧
          (∀ k : ℕ, Bs * cutLog offsets d ^ ns ≤ Real.exp (5 * k) → Real.exp (5 * k) ≤ Es * cutLog offsets d ^ es →
            SheetHeightBound α δ (filledDoublingA d) (mixHeight d fun j => (tF j).val) (mixAngle θF θH)
              (fun j => articleDoublingCutRadius offsets d / filledDoublingScale d (mixHeight d (fun j => (tF j).val) j))
              (fun j => stripRadius d (mixHeight d (fun j => (tF j).val) j) k) (filledDoublingT d + 12) u
              (B * cutLog offsets d ^ n * ‖Y‖)) ∧
          ∀ v : ℝ × ℝ → ℝ, IsBoundedPuncturedField (FilledPole.of_pos hd0).le hd (mixHeight d fun j => (tF j).val) (mixAngle θF θH)
            (fun j => articleDoublingCutRadius offsets d / filledDoublingScale d (mixHeight d (fun j => (tF j).val) j)) v →
          (∀ j, ∀ σ ∈ mixSides j, SideTraceable (filledDoublingA d) (mixHeight d (fun j => (tF j).val) j) (mixAngle θF θH j) σ
            (articleDoublingCutRadius offsets d / filledDoublingScale d (mixHeight d (fun j => (tF j).val) j)) v) →
          (∀ j x, v (filledPhysicalRadialCurve (filledDoublingScale d (mixHeight d (fun j => (tF j).val) j))
            (mixHeight d (fun j => (tF j).val) j, mixAngle θF θH j) (mixArg j x) (articleDoublingCutRadius offsets d)) =
              mixV α j (Y j) x) →
          ∀ p : ℝ × ℝ, filledDoublingA d ≤ p.1 →
            (∀ j, articleDoublingCutRadius offsets d / filledDoublingScale d (mixHeight d (fun j => (tF j).val) j) <
              holeDist (mixHeight d (fun j => (tF j).val) j) (mixAngle θF θH j) p) → v p = u p := by
  have hhalf : (0 : ℝ) < 1 / 2 := by norm_num
  refine hC.elim fun C hC => ?_
  refine (doubling_sheet_existsUnique offsets fullAngle halfAngles hA hα hα1 hδ hδ1).elim fun Bs h => h.elim fun ns h => ?_
  refine ⟨Bs, ns, h.1, fun {Es} hEs es => ?_⟩
  refine (h.2 hEs es).elim fun g h => h.elim fun D h => h.elim fun B h => h.elim fun n h => ?_
  have hC1 := hC.1
  have hB := h.2.2.1
  have hsmall : ∀ᶠ d : ℝ in 𝓝[>] (0 : ℝ),
      C * (4 * (((γ + β : ℕ) : ℝ) * (B * (articleDoublingCutRadius offsets d * cutLog offsets d ^ n)))) ≤ 1 / 2 := by
    have h1 := ((tendsto_radius_mul_log_pow n).comp (tendsto_cutRadius offsets)).const_mul (C * (4 * (((γ + β : ℕ) : ℝ) * B)))
    rw [mul_zero] at h1
    filter_upwards [h1.eventually (gt_mem_nhds hhalf)] with d h2
    refine le_trans (le_of_eq ?_) h2.le
    simp only [Function.comp_apply, cutLog]
    ring
  have hCB : 0 ≤ C * B := mul_nonneg (zero_le_one.trans hC1) hB
  refine ⟨|16 * C * ((1 + mixPConstant hα hα1) * C + 1) * (((γ + β : ℕ) : ℝ) * B)| + C * B, C, n, add_nonneg (abs_nonneg _) hCB, hC1, ?_⟩
  refine (h.2.2.2.and (hC.2.and (hsmall.and ((exact_doubling_centres_eventually_unit_bounded offsets).and
    (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 9 by norm_num)))))).mono fun d hev => ?_
  refine hev.1.elim fun hd0 h1 => h1.elim fun hd h1 => h1.elim fun hR h1 => h1.elim fun hR1 h1 => ?_
  refine hev.2.1.elim fun G hG => ?_
  have hsm := hev.2.2.1
  have hx := hev.2.2.2.1
  have hd9 := hev.2.2.2.2
  have hGinv (m : Fin γ ⊕ Fin β → ℝ) : ‖G.symm m‖ ≤ C * ‖m‖ :=
    (hG.2.2.1 m).trans (mul_le_mul_of_nonneg_right (div_le_self (by linarith) hG.2.1) (norm_nonneg m))
  refine ⟨hd0, hd, G, hR, hR1, hG.1, hG.2.2.1, hGinv, hG.2.2.2, fun tF θF θH htF hθF hθH Y => ?_⟩
  have hlog : 2 ≤ Real.log (1 / d) := by
    rw [Real.le_log_iff_exp_le (by positivity), le_div_iff₀ hd0]
    have e2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    have e3 := Real.exp_one_lt_three
    have e4 := Real.exp_pos 1
    have e5 : Real.exp 2 ≤ 9 := by rw [e2]; nlinarith
    calc Real.exp 2 * d ≤ 9 * (1 / 9) := mul_le_mul e5 hd9.2.le hd0.le (by norm_num)
      _ = 1 := by norm_num
  have hgap (j : Fin γ) : filledDoublingA d + 11 ≤ (tF j).val := by
    rw [htF]
    unfold articleDoublingFullCentreHeight filledDoublingT
    linarith [(abs_le.mp (hx j)).1]
  have h2 := h1 tF θF θH htF hθF hθH
  refine h2.2.elim fun pF h3 => h3.elim fun K h3 => ?_
  have hGe (b : Fin γ ⊕ Fin β → ℝ) (j : Fin γ ⊕ Fin β) : G b j = ∑ i, mixGreen (FilledPole.of_pos hd0) hd hα hα1 hδ hδ1
      (R := articleDoublingCutRadius offsets d) tF θF θH pF K j i * b i := by
    rw [hG.1]
    change ∑ i, articleDoublingGreenMatrix offsets 𝒦 d j i * b i = _
    refine Finset.sum_congr rfl fun i _ => congrArg (· * b i) ?_
    rw [hM hd0 h3.1 h.1 h.2.1 h2.1 htF hθF hθH hgap j i]
    simp [articleDoublingGreenMatrix, Matrix.one_apply]
  have hrad : 0 ≤ articleDoublingCutRadius offsets d * cutLog offsets d ^ n :=
    mul_nonneg hR.le (pow_nonneg (zero_le_one.trans (one_le_cutLog offsets d)) n)
  refine (h3.2 G C hC1 hGe hGinv hsm Y).imp fun u => Exists.imp fun N hu => ⟨?_, fun k hk1 hk2 => (hu.2.1 k hk1 hk2).mono ?_, hu.2.2⟩
  rotate_left
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (abs_nonneg _))
      (pow_nonneg (zero_le_one.trans (one_le_cutLog offsets d)) n)) (norm_nonneg Y)
  refine ⟨hu.1.field, hu.1.values, hu.1.differentiable, hu.1.normal, hu.1.bound.trans ?_, hu.1.traces⟩
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg Y)
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right ((le_abs_self _).trans (le_add_of_nonneg_right hCB)) hrad)
  ring

/-- **lem:sheet for the doubling with `γ ≥ 1` full and `β ≥ 1` half holes.** For all small `d` the matrix `𝒢 = (log R) Id + 𝒦` is invertible with `‖𝒢⁻¹‖ ≤ C`, and every value trace `Y` is attained by a homogeneous field, the only one that is
bounded at the end and `C¹` up to the cuts. Its scaled conormal trace is `-𝒢⁻¹(means of Y) + |∂_φ|(zero-mean part of Y) + N`,
`‖N‖ ≤ B R (1 + |log R|)ⁿ ‖Y‖`, and its height norm on the sheet with all holes (`SheetHeightBound`, weight `e^{δt}`, any fixed
`0 < δ < 1`) is at most `B (1 + |log R|)ⁿ ‖Y‖`, with `B`, `n` independent of `d`. The radii of the annuli are
`stripRadius d (τ j) k`, with any `k` such that `Bₛ (1 + |log R|)^{nₛ} ≤ e^{5k} ≤ Eₛ (1 + |log R|)^{eₛ}`. -/
theorem doubling_sheet_matrix {γ β : ℕ} (hγ : 1 ≤ γ) (hβ : 1 ≤ β) (P : ExactDoublingFullPoleFieldFamily γ)
    (Q : ExactDoublingHalfBoundaryPoleRegularMatrix β) (hΓ : P.centres.coupling = doublingModelGamma γ β) {α : ℝ≥0}
    (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) :
    ∃ (Bs : ℝ) (ns : ℕ), 1 ≤ Bs ∧ ∀ {Es : ℝ}, 1 ≤ Es → ∀ es : ℕ,
    ∃ (B C : ℝ) (n : ℕ), 0 ≤ B ∧ 1 ≤ C ∧ ∀ᶠ d : ℝ in 𝓝[>] (0 : ℝ), ∃ (hd0 : 0 < d) (hd : d ≤ 1 / 2)
      (G : (Fin γ ⊕ Fin β → ℝ) ≃L[ℝ] (Fin γ ⊕ Fin β → ℝ)),
      0 < articleDoublingCutRadius P.centres d ∧ articleDoublingCutRadius P.centres d < 1 ∧
      (∀ b, G b = (articleDoublingGreenMatrix P.centres (articleDoublingOmegaConjugatedPoleFieldRegularMatrix P Q) d).mulVec b) ∧
      (∀ m, ‖G.symm m‖ ≤ C / |Real.log (P.centres.waistScale d)| * ‖m‖) ∧
      (∀ m, ‖G.symm m‖ ≤ C * ‖m‖) ∧
      (∀ b, ‖G b‖ ≤ C * |Real.log (P.centres.waistScale d)| * ‖b‖) ∧
      ∀ (tF : Fin γ → Ici (filledDoublingA d)) (θF : Fin γ → ℝ) (θH : Fin β → ℝ),
        (∀ j, (tF j).val = articleDoublingFullCentreHeight P.centres d j) →
        (∀ j, (θF j : AddCircle (2 * Real.pi)) = P.angles.angle d j) →
        (∀ j, (θH j : AddCircle (2 * Real.pi)) = Q.angle d j) →
        ∀ Y : ∀ j, MixV (Fin γ) (Fin β) α j, ∃ u N,
          IsMixSheetSolution hα hα1 (FilledPole.of_pos hd0) hd (articleDoublingCutRadius P.centres d) (fun j => (tF j).val)
            θF θH G.symm (B * (articleDoublingCutRadius P.centres d * cutLog P.centres d ^ n)) Y u N ∧
          (∀ k : ℕ, Bs * cutLog P.centres d ^ ns ≤ Real.exp (5 * k) → Real.exp (5 * k) ≤ Es * cutLog P.centres d ^ es →
            SheetHeightBound α δ (filledDoublingA d) (mixHeight d fun j => (tF j).val) (mixAngle θF θH)
              (fun j => articleDoublingCutRadius P.centres d / filledDoublingScale d (mixHeight d (fun j => (tF j).val) j))
              (fun j => stripRadius d (mixHeight d (fun j => (tF j).val) j) k) (filledDoublingT d + 12) u
              (B * cutLog P.centres d ^ n * ‖Y‖)) ∧
          ∀ v : ℝ × ℝ → ℝ, IsBoundedPuncturedField (FilledPole.of_pos hd0).le hd (mixHeight d fun j => (tF j).val) (mixAngle θF θH)
            (fun j => articleDoublingCutRadius P.centres d / filledDoublingScale d (mixHeight d (fun j => (tF j).val) j)) v →
          (∀ j, ∀ σ ∈ mixSides j, SideTraceable (filledDoublingA d) (mixHeight d (fun j => (tF j).val) j) (mixAngle θF θH j) σ
            (articleDoublingCutRadius P.centres d / filledDoublingScale d (mixHeight d (fun j => (tF j).val) j)) v) →
          (∀ j x, v (filledPhysicalRadialCurve (filledDoublingScale d (mixHeight d (fun j => (tF j).val) j))
            (mixHeight d (fun j => (tF j).val) j, mixAngle θF θH j) (mixArg j x) (articleDoublingCutRadius P.centres d)) =
              mixV α j (Y j) x) →
          ∀ p : ℝ × ℝ, filledDoublingA d ≤ p.1 →
            (∀ j, articleDoublingCutRadius P.centres d / filledDoublingScale d (mixHeight d (fun j => (tF j).val) j) <
              holeDist (mixHeight d (fun j => (tF j).val) j) (mixAngle θF θH j) p) → v p = u p :=
  sheet_matrix_of_green P.centres P.angles.angle Q.toExactDoublingHalfCentreAngles (fun _ => ⟨P.angles, rfl⟩) _ hα hα1 hδ hδ1
    (exists_greenMatrix_equiv hγ hβ P Q hΓ) fun hd1 _ _ _ _ _ hF hg hD hG htF hθF hθH hgap j i =>
      mixGreen_eq P Q hα hα1 hδ hδ1 hd1 hF hg hD hG htF hθF hθH hgap j i


end Steklov.Realization.Analytic
