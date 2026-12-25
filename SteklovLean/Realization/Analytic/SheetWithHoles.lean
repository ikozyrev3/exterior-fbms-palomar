module

public import SteklovLean.Realization.Analytic.HalfSheetMatrix
public import SteklovLean.Realization.Analytic.StackingSheetParticular

@[expose] public section

/-! **lem:sheet in one statement.** `SheetLemma` is the whole conclusion of the lemma for one sheet, with one choice of radii of the
annuli for all fields. It is proved for the doubling with full and half holes, for the doubling with half holes only, and for the
sheets of the stacking. -/

noncomputable section
open scoped NNReal Topology
namespace Steklov.Realization.Analytic
open Holder Neck Set Filter Interface
local instance localInstance_c4beb2e9_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

section defs
variable {γ β : ℕ} {α : ℝ≥0} (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) (δ : ℝ) {d : ℝ} (hd0 : FilledPole d) (hd : d ≤ 1 / 2) (R : ℝ)
  (tF : Fin γ → Ici (filledDoublingA d)) (θF : Fin γ → ℝ) (θH : Fin β → ℝ)

/-- The heights of the centres. -/
abbrev sheetTau : Fin γ ⊕ Fin β → ℝ := mixHeight d fun j => (tF j).val

/-- The radii of the holes in the coordinates `(t, θ)`. -/
abbrev sheetHole : Fin γ ⊕ Fin β → ℝ := fun j => R / filledDoublingScale d (mixHeight d (fun j => (tF j).val) j)

/-- The homogeneous part of lem:sheet: every value trace `Y` is attained by a homogeneous field `u` with derivative trace
`-𝒢⁻¹(means of Y) + |∂_φ|(zero-mean part) + N`, `‖N‖ ≤ ε ‖Y‖`, and height norm at most `H ‖Y‖`; and `u` is the only homogeneous field
with these values that is bounded at the end and `C¹` up to the cuts. -/
def SheetHomogeneousPart (κ : Fin γ ⊕ Fin β → ℝ) (Ginv : (Fin γ ⊕ Fin β → ℝ) → Fin γ ⊕ Fin β → ℝ) (ε H : ℝ) : Prop :=
  ∀ Y : ∀ j, MixV (Fin γ) (Fin β) α j, ∃ u N,
    IsMixSheetSolution hα hα1 hd0 hd R (fun j => (tF j).val) θF θH Ginv ε Y u N ∧
    SheetHeightBound α δ (filledDoublingA d) (sheetTau tF) (mixAngle θF θH) (sheetHole R tF) κ (filledDoublingT d + 12) u (H * ‖Y‖) ∧
    ∀ v : ℝ × ℝ → ℝ, IsBoundedPuncturedField hd0.le hd (sheetTau tF) (mixAngle θF θH) (sheetHole R tF) v →
      (∀ j, ∀ σ ∈ mixSides j, SideTraceable (filledDoublingA d) (sheetTau tF j) (mixAngle θF θH j) σ (sheetHole R tF j) v) →
      (∀ j x, v (filledPhysicalRadialCurve (filledDoublingScale d (sheetTau tF j)) (sheetTau tF j, mixAngle θF θH j)
        (mixArg j x) R) = mixV α j (Y j) x) →
      ∀ p : ℝ × ℝ, filledDoublingA d ≤ p.1 → (∀ j, sheetHole R tF j < holeDist (sheetTau tF j) (mixAngle θF θH j) p) → v p = u p

/-- The inhomogeneous part of lem:sheet: for every scale function `𝔯` with the properties of def:pregluing, with bound `K ≤ Kmax`,
and every normalized source `q` of norm at most `M` there is a field with `𝔯² 𝓛 u = q`, with traces and height norm at most `H M`. -/
def SheetParticularPart (α : ℝ≥0) (κ : Fin γ ⊕ Fin β → ℝ) (C Λ0 c0 Kmax H : ℝ) : Prop :=
  ∀ {r1 K M : ℝ}, r1 ≤ 1 → 1 ≤ K → K ≤ Kmax → 0 ≤ M → ∀ 𝔯 q : FilledCylinder (filledDoublingA d) → ℝ,
    IsPregluingSheetScale d (sheetTau tF) (mixAngle θF θH) (sheetHole R tF) (filledDoublingT d + 12) C K r1 Λ0 𝔯 →
    IsMixNormalizedSource α δ (sheetTau tF) (mixAngle θF θH) (sheetHole R tF) c0 M (fun p => 𝔯 p / filledDoublingScale d p.1.val) q →
    ∃ u : ℝ × ℝ → ℝ,
      IsPuncturedField hd0.le hd (sheetTau tF) (mixAngle θF θH) (sheetHole R tF) u
        (fun y => q (sheetJetPoint (filledDoublingA d) y) / (𝔯 (sheetJetPoint (filledDoublingA d) y) /
          filledDoublingScale d (sheetJetPoint (filledDoublingA d) y).1.val) ^ 2) ∧
      (∀ p : ℝ × ℝ, filledDoublingA d < p.1 → (∀ j, sheetHole R tF j < holeDist (sheetTau tF j) (mixAngle θF θH j) p) →
        𝔯 (sheetJetPoint (filledDoublingA d) p) ^ 2 * filledDoublingNativeGlobalConjugatedJacobi hd0.le hd u p =
          q (sheetJetPoint (filledDoublingA d) p)) ∧
      (∀ j, ∀ σ ∈ mixSides j, SideTraceable (filledDoublingA d) (sheetTau tF j) (mixAngle θF θH j) σ (sheetHole R tF j) u) ∧
      (∀ j x, RayDifferentiable d (sheetTau tF j) (mixAngle θF θH j) R (mixArg j x) u) ∧
      (∀ j, MixTraces α d R (fun j => (tF j).val) θF θH j u (fun _ => 0) (fun _ => 0) (H * M)) ∧
      SheetHeightBound α δ (filledDoublingA d) (sheetTau tF) (mixAngle θF θH) (sheetHole R tF) κ (filledDoublingT d + 12) u (H * M)

/-- **The conclusion of lem:sheet for one sheet**, with `Y = 1 + |log R|`: the matrix `𝒢` is invertible, `‖𝒢⁻¹‖ ≤ B`,
`‖𝒢‖ ≤ B Yⁿ`; the holes lie in disjoint disks whose inverse radii are at most `B Yⁿ`; the homogeneous part holds with error
`B R Yⁿ` and height norm `B Yⁿ`; the inhomogeneous part holds with norm `B Yⁿ` for all scale functions with `K ≤ K₁ Y^{N₀}`. -/
def SheetLemma (𝒢 : Matrix (Fin γ ⊕ Fin β) (Fin γ ⊕ Fin β) ℝ) (C K1 Λ0 c0 : ℝ) (N0 : ℕ) (B : ℝ) (n : ℕ) : Prop :=
  ∃ (G : (Fin γ ⊕ Fin β → ℝ) ≃L[ℝ] (Fin γ ⊕ Fin β → ℝ)) (κ : Fin γ ⊕ Fin β → ℝ),
    (∀ b, G b = 𝒢.mulVec b) ∧ (∀ m, ‖G.symm m‖ ≤ B * ‖m‖) ∧ (∀ b, ‖G b‖ ≤ B * (1 + |Real.log R|) ^ n * ‖b‖) ∧
    SheetHeightRadii (sheetTau tF) (mixAngle θF θH) (sheetHole R tF) κ (B * (1 + |Real.log R|) ^ n) ∧
    SheetHomogeneousPart hα hα1 δ hd0 hd R tF θF θH κ G.symm (B * (R * (1 + |Real.log R|) ^ n)) (B * (1 + |Real.log R|) ^ n) ∧
    SheetParticularPart δ hd0 hd R tF θF θH α κ C Λ0 c0 (K1 * (1 + |Real.log R|) ^ N0) (B * (1 + |Real.log R|) ^ n)

variable {hα hα1 δ hd0 hd R tF θF θH}

theorem SheetHomogeneousPart.mono {κ : Fin γ ⊕ Fin β → ℝ} {Ginv : (Fin γ ⊕ Fin β → ℝ) → Fin γ ⊕ Fin β → ℝ} {ε ε' H H' : ℝ}
    (h : SheetHomogeneousPart hα hα1 δ hd0 hd R tF θF θH κ Ginv ε H) (hε : ε ≤ ε') (hH : H ≤ H') :
    SheetHomogeneousPart hα hα1 δ hd0 hd R tF θF θH κ Ginv ε' H' := fun Y =>
  (h Y).imp fun _ => Exists.imp fun _ hu =>
    ⟨⟨hu.1.field, hu.1.values, hu.1.differentiable, hu.1.normal, hu.1.bound.trans (mul_le_mul_of_nonneg_right hε (norm_nonneg Y)),
      hu.1.traces⟩, hu.2.1.mono (mul_le_mul_of_nonneg_right hH (norm_nonneg Y)), hu.2.2⟩

theorem SheetParticularPart.mono {κ : Fin γ ⊕ Fin β → ℝ} {C Λ0 c0 Kmax H H' : ℝ}
    (h : SheetParticularPart δ hd0 hd R tF θF θH α κ C Λ0 c0 Kmax H) (hH : H ≤ H') :
    SheetParticularPart δ hd0 hd R tF θF θH α κ C Λ0 c0 Kmax H' := fun h1 h2 h3 hM 𝔯 q hr hq =>
  (h h1 h2 h3 hM 𝔯 q hr hq).imp fun _ hu => ⟨hu.1, hu.2.1, hu.2.2.1, hu.2.2.2.1,
    fun j => (hu.2.2.2.2.1 j).mono (mul_le_mul_of_nonneg_right hH hM), hu.2.2.2.2.2.mono (mul_le_mul_of_nonneg_right hH hM)⟩

/-- Assembly from the parts, each with its own constants. -/
theorem SheetLemma.of_parts {𝒢 : Matrix (Fin γ ⊕ Fin β) (Fin γ ⊕ Fin β) ℝ} {C K1 Λ0 c0 : ℝ} {N0 : ℕ}
    (G : (Fin γ ⊕ Fin β → ℝ) ≃L[ℝ] (Fin γ ⊕ Fin β → ℝ)) {κ : Fin γ ⊕ Fin β → ℝ} {Bi Bf Br Bh Bp : ℝ} {nr nh np : ℕ}
    (hR : 0 < R) (hBi : 0 ≤ Bi) (hBf : 0 ≤ Bf) (hBr : 0 ≤ Br) (hBh : 0 ≤ Bh) (hBp : 0 ≤ Bp)
    (hG : ∀ b, G b = 𝒢.mulVec b) (hi : ∀ m, ‖G.symm m‖ ≤ Bi * ‖m‖) (hf : ∀ b, ‖G b‖ ≤ Bf * (1 + |Real.log R|) * ‖b‖)
    (hr : SheetHeightRadii (sheetTau tF) (mixAngle θF θH) (sheetHole R tF) κ (Br * (1 + |Real.log R|) ^ nr))
    (hh : SheetHomogeneousPart hα hα1 δ hd0 hd R tF θF θH κ G.symm (Bh * (R * (1 + |Real.log R|) ^ nh)) (Bh * (1 + |Real.log R|) ^ nh))
    (hp : SheetParticularPart δ hd0 hd R tF θF θH α κ C Λ0 c0 (K1 * (1 + |Real.log R|) ^ N0) (Bp * (1 + |Real.log R|) ^ np)) :
    SheetLemma hα hα1 δ hd0 hd R tF θF θH 𝒢 C K1 Λ0 c0 N0 (Bi + Bf + Br + Bh + Bp) (1 + nr + nh + np) := by
  have hY : 1 ≤ 1 + |Real.log R| := le_add_of_nonneg_right (abs_nonneg _)
  have key {b : ℝ} {m : ℕ} (hb0 : 0 ≤ b) (hb : b ≤ Bi + Bf + Br + Bh + Bp) (hm : m ≤ 1 + nr + nh + np) :
      b * (1 + |Real.log R|) ^ m ≤ (Bi + Bf + Br + Bh + Bp) * (1 + |Real.log R|) ^ (1 + nr + nh + np) :=
    mul_le_mul hb (pow_le_pow_right₀ hY hm) (by positivity) (hb0.trans hb)
  refine ⟨G, κ, hG, fun m => (hi m).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg m)), fun b => (hf b).trans ?_,
    ⟨hr.above, hr.le_one, hr.disjoint, fun j => (hr.inv_le j).trans (key hBr (by linarith) (by omega))⟩,
    hh.mono (rate_raise (by linarith) (by positivity) hR.le hY (by omega)) (key hBh (by linarith) (by omega)),
    hp.mono (key hBp (by linarith) (by omega))⟩
  have h1 := key (m := 1) hBf (by linarith) (by omega)
  rw [pow_one] at h1
  exact mul_le_mul_of_nonneg_right h1 (norm_nonneg b)
end defs

/-- The common radii in the doubling. -/
theorem doubling_sheet_radii {γ β : ℕ} (offsets : ExactDoublingCentreOffsets (Fin γ))
    (fullAngle : ℝ → Fin γ → AddCircle (2 * Real.pi)) (halfAngles : ExactDoublingHalfCentreAngles β)
    (hA : 0 < γ → ∃ A : ExactDoublingFullCentreAngles γ, A.angle = fullAngle) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ {E : ℝ}, 1 ≤ E → ∀ e : ℕ, ∃ W : ℝ, 0 ≤ W ∧ ∀ᶠ d : ℝ in 𝓝[>] (0 : ℝ),
      ∀ (tF : Fin γ → Ici (filledDoublingA d)) (θF : Fin γ → ℝ) (θH : Fin β → ℝ),
        (∀ j, (tF j).val = filledDoublingT d + offsets.shift d j) →
        (∀ j, (θF j : AddCircle (2 * Real.pi)) = fullAngle d j) →
        (∀ j, (θH j : AddCircle (2 * Real.pi)) = halfAngles.angle d j) →
        ∀ k : ℕ, A ≤ Real.exp (5 * k) → Real.exp (5 * k) ≤ E * cutLog offsets d ^ e →
          SheetHeightRadii (sheetTau tF) (mixAngle θF θH) (sheetHole (articleDoublingCutRadius offsets d) tF)
            (fun j => stripRadius d (sheetTau tF j) k) (W * cutLog offsets d ^ (10 + e)) := by
  refine (exists_centreGap offsets fullAngle halfAngles hA).elim fun g hg => ?_
  have hC0 : 0 ≤ 2 / offsets.coupling := (div_pos two_pos offsets.coupling_pos).le
  set C := max 1 (2 * (2 / offsets.coupling) * (1 + |Real.log (5 / 2)|)) with hC
  have hC1 : 1 ≤ C := le_max_left _ _
  refine ⟨4 / g, div_nonneg (by norm_num) hg.1.le, fun {E} hE e => ⟨3 * Real.exp 1 * C ^ 10 * E, by positivity, ?_⟩⟩
  obtain ⟨r2, hr2, habs2⟩ := exists_radius_log_pow_absorb (2 * (3 * Real.exp 1 * C ^ 10 * E)) (10 + e) (ε := 1 / 2) (by norm_num)
  filter_upwards [hg.2.2, exact_doubling_centres_eventually_unit_bounded offsets, offsets.waistScale_pos,
    exact_doubling_cut_radius_eventually_lt offsets hr2, exact_doubling_inverse_parameter_le_log_waist offsets,
    Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 3 by norm_num)] with d hgap hx hτ hsmall hpole hd3
  intro tF θF θH htF hθF hθH k hk1 hk2
  have hR : 0 < articleDoublingCutRadius offsets d := realizationArticleCutRadius_pos hτ
  have hdY : 1 / |d| ≤ C * (1 + |Real.log (articleDoublingCutRadius offsets d)|) := by
    rw [abs_of_pos hd3.1]
    rw [one_div] at hpole ⊢
    exact (article_pole_le_cut_log hτ hC0 hpole).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  exact (sheetGeometry_of_centreGap hgap hd3.1 hd3.2.le hx htF hθF hθH).stripRadii (FilledPole.of_pos hd3.1) (by linarith [hd3.2])
    hg.1 hg.2.1 hC1 hR hdY hk1 hk2 (habs2 _ hR (by linarith))

/-- `|log τ|` is at most a multiple of `1 + |log R|`. -/
theorem abs_log_waist_le_cutLog {ι : Type*} (offsets : ExactDoublingCentreOffsets ι) {d : ℝ} (h : 0 < offsets.waistScale d) :
    |Real.log (offsets.waistScale d)| ≤ 2 * (1 + |Real.log (5 / 2)|) * (1 + |Real.log (articleDoublingCutRadius offsets d)|) := by
  have h1 := article_pole_le_cut_log (d := |Real.log (offsets.waistScale d)|⁻¹) (C := 1) h zero_le_one (by rw [inv_inv, one_mul])
  rw [inv_inv, mul_one] at h1
  exact h1

set_option maxHeartbeats 1600000 in
/-- **lem:sheet for the doubling with `γ ≥ 1` full and `β ≥ 1` half holes.** `B` and `n` are chosen before `d`; since `1 + |log R|` is
comparable to `s`, all bounds are of the form `C s^N`. The theorem assumes the doubling data of the modules `Interface.ExactDoubling*`; they are constructed for the balanced data in `Analytic.DoublingInstance` and, for genus zero, in `Analytic.GenusZeroInstance`. -/
theorem doubling_sheet_lemma {γ β : ℕ} (hγ : 1 ≤ γ) (hβ : 1 ≤ β) (P : ExactDoublingFullPoleFieldFamily γ)
    (Q : ExactDoublingHalfBoundaryPoleRegularMatrix β) (hΓ : P.centres.coupling = doublingModelGamma γ β) {α : ℝ≥0} (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1)
    (N0 : ℕ) {C K1 Λ0 c0 : ℝ} (hC : 1 ≤ C) (hK1 : 1 ≤ K1) (hΛ0 : 0 ≤ Λ0) (hc0 : 0 < c0) :
    ∃ (B : ℝ) (n : ℕ), 0 ≤ B ∧ ∀ᶠ d : ℝ in 𝓝[>] (0 : ℝ), ∃ (hd0 : 0 < d) (hd : d ≤ 1 / 2),
      0 < articleDoublingCutRadius P.centres d ∧ articleDoublingCutRadius P.centres d < 1 ∧
      ∀ (tF : Fin γ → Ici (filledDoublingA d)) (θF : Fin γ → ℝ) (θH : Fin β → ℝ),
        (∀ j, (tF j).val = articleDoublingFullCentreHeight P.centres d j) →
        (∀ j, (θF j : AddCircle (2 * Real.pi)) = P.angles.angle d j) →
        (∀ j, (θH j : AddCircle (2 * Real.pi)) = Q.angle d j) →
        SheetLemma hα hα1 δ (FilledPole.of_pos hd0) hd (articleDoublingCutRadius P.centres d) tF θF θH
          (articleDoublingGreenMatrix P.centres (articleDoublingOmegaConjugatedPoleFieldRegularMatrix P Q) d) C K1 Λ0 c0 N0 B n := by
  obtain ⟨Bs, ns, hBs, hM⟩ := doubling_sheet_matrix hγ hβ P Q hΓ hα hα1 hδ hδ1
  obtain ⟨Bq, nq, hBq, hP⟩ := doubling_sheet_particular_pregluing P.centres P.angles.angle Q.toExactDoublingHalfCentreAngles (fun _ => ⟨P.angles, rfl⟩) hα hα1 hδ hδ1
  obtain ⟨A, hA0, hW⟩ := doubling_sheet_radii P.centres P.angles.angle Q.toExactDoublingHalfCentreAngles (fun _ => ⟨P.angles, rfl⟩)
  have hS1 : 1 ≤ Bs + Bq + A := by linarith
  have hE : 1 ≤ Real.exp 5 * (Bs + Bq + A) := one_le_mul_of_one_le_of_one_le (Real.one_le_exp (by norm_num)) hS1
  have hM := hM hE (ns + nq)
  obtain ⟨Bh, Ci, nh, hBh, hCi, hM⟩ := hM
  have hP := hP hE (ns + nq) N0 hC hK1 hΛ0 hc0
  obtain ⟨Bp, np, hBp, hP⟩ := hP
  have hW := hW hE (ns + nq)
  obtain ⟨W, hW0, hW⟩ := hW
  have hCf : 0 ≤ Ci * (2 * (1 + |Real.log (5 / 2)|)) := by positivity
  refine ⟨Ci + Ci * (2 * (1 + |Real.log (5 / 2)|)) + W + Bh + Bp, 1 + (10 + (ns + nq)) + nh + np, by positivity, ?_⟩
  refine (hM.and (hP.and (hW.and P.centres.waistScale_pos))).mono fun d h => ?_
  obtain ⟨hM, hP, hW, hτ⟩ := h
  refine hM.elim fun hd0 hM => hM.elim fun hd hM => hM.elim fun G hM => ⟨hd0, hd, hM.1, hM.2.1, ?_⟩
  refine hP.elim fun _ hP => hP.elim fun _ hP => ?_
  intro tF θF θH htF hθF hθH
  have hY : 1 ≤ cutLog P.centres d := one_le_cutLog P.centres d
  obtain ⟨k, hk1, hk2⟩ := exists_strip_index hS1 hY (ns + nq)
  have hadm {b : ℝ} {m : ℕ} (hb0 : 0 ≤ b) (hb : b ≤ Bs + Bq + A) (hm : m ≤ ns + nq) : b * cutLog P.centres d ^ m ≤ Real.exp (5 * k) :=
    (mul_le_mul hb (pow_le_pow_right₀ hY hm) (pow_nonneg (zero_le_one.trans hY) _) (hb0.trans hb)).trans hk1
  have hkA : A ≤ Real.exp (5 * k) := by
    have h := hadm (m := 0) hA0 (by linarith) (Nat.zero_le _)
    rwa [pow_zero, mul_one] at h
  have h1 := hW tF θF θH htF hθF hθH k hkA hk2
  have h2 := hM.2.2.2.2.2.2 tF θF θH htF hθF hθH
  refine SheetLemma.of_parts G (κ := fun j => stripRadius d (sheetTau tF j) k) hM.1 (zero_le_one.trans hCi) hCf hW0 hBh hBp
    hM.2.2.1 hM.2.2.2.2.1 (fun b => (hM.2.2.2.2.2.1 b).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg b))) h1 ?_ ?_
  · exact (mul_le_mul_of_nonneg_left (abs_log_waist_le_cutLog P.centres hτ) (zero_le_one.trans hCi)).trans_eq (by ring)
  · intro Y
    exact (h2 Y).imp fun u => Exists.imp fun N hu =>
      ⟨hu.1, hu.2.1 k (hadm (by linarith) (by linarith) (by omega)) hk2, hu.2.2⟩
  · intro r1 K M hr1 hK hKK hM0 𝔯 q hr hq
    exact (hP.2.2 tF θF θH htF hθF hθH hr1 hK hKK hM0 𝔯 q hr hq k (hadm (by linarith) (by linarith) (by omega)) hk2).imp fun u hu =>
      ⟨hu.1, hu.2.1, hu.2.2.1, hu.2.2.2.1, hu.2.2.2.2.1, hu.2.2.2.2.2.2⟩

set_option maxHeartbeats 1600000 in
/-- **lem:sheet for the doubling with `β ≥ 1` half holes and no full hole** (`γ = 0`). -/
theorem doubling_sheet_lemma_zero {β : ℕ} (hβ : 1 ≤ β) (offsets : ExactDoublingCentreOffsets (Fin 0))
    (Q : ExactDoublingHalfBoundaryPoleRegularMatrix β) (hΓ : offsets.coupling = genusZeroModelGamma0 β) {α : ℝ≥0} (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1)
    (N0 : ℕ) {C K1 Λ0 c0 : ℝ} (hC : 1 ≤ C) (hK1 : 1 ≤ K1) (hΛ0 : 0 ≤ Λ0) (hc0 : 0 < c0) :
    ∃ (B : ℝ) (n : ℕ), 0 ≤ B ∧ ∀ᶠ d : ℝ in 𝓝[>] (0 : ℝ), ∃ (hd0 : 0 < d) (hd : d ≤ 1 / 2),
      0 < articleDoublingCutRadius offsets d ∧ articleDoublingCutRadius offsets d < 1 ∧
      ∀ (tF : Fin 0 → Ici (filledDoublingA d)) (θF : Fin 0 → ℝ) (θH : Fin β → ℝ),
        (∀ j, (θH j : AddCircle (2 * Real.pi)) = Q.angle d j) →
        SheetLemma hα hα1 δ (FilledPole.of_pos hd0) hd (articleDoublingCutRadius offsets d) tF θF θH
          (articleDoublingGreenMatrix offsets (halfPoleRegularMatrix Q) d) C K1 Λ0 c0 N0 B n := by
  obtain ⟨Bs, ns, hBs, hM⟩ := doubling_sheet_matrix_zero hβ offsets Q hΓ hα hα1 hδ hδ1
  obtain ⟨Bq, nq, hBq, hP⟩ := doubling_sheet_particular_pregluing offsets (fun _ => Fin.elim0) Q.toExactDoublingHalfCentreAngles (fun h => absurd h (lt_irrefl 0)) hα hα1 hδ hδ1
  obtain ⟨A, hA0, hW⟩ := doubling_sheet_radii offsets (fun _ => Fin.elim0) Q.toExactDoublingHalfCentreAngles (fun h => absurd h (lt_irrefl 0))
  have hS1 : 1 ≤ Bs + Bq + A := by linarith
  have hE : 1 ≤ Real.exp 5 * (Bs + Bq + A) := one_le_mul_of_one_le_of_one_le (Real.one_le_exp (by norm_num)) hS1
  have hM := hM hE (ns + nq)
  obtain ⟨Bh, Ci, nh, hBh, hCi, hM⟩ := hM
  have hP := hP hE (ns + nq) N0 hC hK1 hΛ0 hc0
  obtain ⟨Bp, np, hBp, hP⟩ := hP
  have hW := hW hE (ns + nq)
  obtain ⟨W, hW0, hW⟩ := hW
  have hCf : 0 ≤ Ci * (2 * (1 + |Real.log (5 / 2)|)) := by positivity
  refine ⟨Ci + Ci * (2 * (1 + |Real.log (5 / 2)|)) + W + Bh + Bp, 1 + (10 + (ns + nq)) + nh + np, by positivity, ?_⟩
  refine (hM.and (hP.and (hW.and offsets.waistScale_pos))).mono fun d h => ?_
  obtain ⟨hM, hP, hW, hτ⟩ := h
  refine hM.elim fun hd0 hM => hM.elim fun hd hM => hM.elim fun G hM => ⟨hd0, hd, hM.1, hM.2.1, ?_⟩
  refine hP.elim fun _ hP => hP.elim fun _ hP => ?_
  intro tF θF θH hθH
  have hY : 1 ≤ cutLog offsets d := one_le_cutLog offsets d
  obtain ⟨k, hk1, hk2⟩ := exists_strip_index hS1 hY (ns + nq)
  have hadm {b : ℝ} {m : ℕ} (hb0 : 0 ≤ b) (hb : b ≤ Bs + Bq + A) (hm : m ≤ ns + nq) : b * cutLog offsets d ^ m ≤ Real.exp (5 * k) :=
    (mul_le_mul hb (pow_le_pow_right₀ hY hm) (pow_nonneg (zero_le_one.trans hY) _) (hb0.trans hb)).trans hk1
  have hkA : A ≤ Real.exp (5 * k) := by
    have h := hadm (m := 0) hA0 (by linarith) (Nat.zero_le _)
    rwa [pow_zero, mul_one] at h
  have h1 := hW tF θF θH (fun j => j.elim0) (fun j => j.elim0) hθH k hkA hk2
  have h2 := hM.2.2.2.2.2.2 tF θF θH hθH
  refine SheetLemma.of_parts G (κ := fun j => stripRadius d (sheetTau tF j) k) hM.1 (zero_le_one.trans hCi) hCf hW0 hBh hBp
    hM.2.2.1 hM.2.2.2.2.1 (fun b => (hM.2.2.2.2.2.1 b).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg b))) h1 ?_ ?_
  · exact (mul_le_mul_of_nonneg_left (abs_log_waist_le_cutLog offsets hτ) (zero_le_one.trans hCi)).trans_eq (by ring)
  · intro Y
    exact (h2 Y).imp fun u => Exists.imp fun N hu =>
      ⟨hu.1, hu.2.1 k (hadm (by linarith) (by linarith) (by omega)) hk2, hu.2.2⟩
  · intro r1 K M hr1 hK hKK hM0 𝔯 q hr hq
    exact (hP.2.2 tF θF θH (fun j => j.elim0) (fun j => j.elim0) hθH hr1 hK hKK hM0 𝔯 q hr hq k (hadm (by linarith) (by linarith) (by omega)) hk2).imp fun u hu =>
      ⟨hu.1, hu.2.1, hu.2.2.1, hu.2.2.2.1, hu.2.2.2.2.1, hu.2.2.2.2.2.2⟩

set_option maxHeartbeats 1600000 in
/-- **lem:sheet for the sheets of the stacking** (`d = -7/25`, `β` half holes with gap at least `gap`), for all `R ≤ R₀`. The matrix
is that of the regular constants of the monopoles. No interface `ExactDoubling*` is used. -/
theorem stacking_sheet_lemma {α : ℝ≥0} (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) {δ gap : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1)
    (hgap : 0 < gap) (β N0 : ℕ) {C K1 Λ0 c0 : ℝ} (hC : 1 ≤ C) (hK1 : 1 ≤ K1) (hΛ0 : 0 ≤ Λ0) (hc0 : 0 < c0) :
    ∃ (B : ℝ) (n : ℕ) (R0 : ℝ), 0 ≤ B ∧ 0 < R0 ∧ R0 < 1 ∧
      ∀ θH : Fin β → ℝ, (∀ i j, i ≠ j → gap ≤ dist (θH i : AddCircle (2 * Real.pi)) (θH j : AddCircle (2 * Real.pi))) →
      ∀ {R : ℝ}, 0 < R → R ≤ R0 → ∀ (tF : Fin 0 → Ici (filledDoublingA (-(7 / 25)))) (θF : Fin 0 → ℝ),
        SheetLemma hα hα1 δ filledPole_stacking (by norm_num) R tF θF θH
          ((Matrix.of (halfSheetGreenEntry filledPole_stacking (by norm_num) hα hα1 hδ hδ1 θH R)).submatrix
            (Equiv.emptySum (Fin 0) (Fin β)) (Equiv.emptySum (Fin 0) (Fin β))) C K1 Λ0 c0 N0 B n := by
  have hd : (-(7 / 25) : ℝ) ≤ 1 / 2 := by norm_num
  have hp := filledPole_stacking
  have hg : 0 < min 1 gap := lt_min one_pos hgap
  have hg1 : min 1 gap ≤ 1 := min_le_left _ _
  obtain ⟨Bs, ns, hBs, hM⟩ := stacking_sheet_matrix hα hα1 hδ hδ1 hgap β
  obtain ⟨Bq, nq, hBq, hP⟩ := stacking_sheet_particular hα hα1 hδ hδ1 hgap β
  obtain ⟨A, hA⟩ : ∃ A, A = 4 / min 1 gap := ⟨_, rfl⟩
  have hA0 : 0 ≤ A := by rw [hA]; positivity
  have hS1 : 1 ≤ Bs + Bq + A := by linarith
  have hE : 1 ≤ Real.exp 5 * (Bs + Bq + A) := one_le_mul_of_one_le_of_one_le (Real.one_le_exp (by norm_num)) hS1
  have hM := hM hE (ns + nq)
  obtain ⟨Bh, nh, R1, hBh, hR1, -, hM⟩ := hM
  have hP := hP hE (ns + nq) N0 hC hK1 hΛ0 hc0
  obtain ⟨Bp, np, R2, hBp, hR2, hR21, hP⟩ := hP
  obtain ⟨W, hW⟩ : ∃ W, W = 3 * Real.exp 1 * 4 ^ 10 * (Real.exp 5 * (Bs + Bq + A)) := ⟨_, rfl⟩
  have hW0 : 0 ≤ W := by rw [hW]; positivity
  obtain ⟨r3, hr3, habs⟩ := exists_radius_log_pow_absorb (2 * W) (10 + (ns + nq)) (ε := 1 / 2) (by norm_num)
  refine ⟨2 + 2 + W + Bh + Bp, 1 + (10 + (ns + nq)) + nh + np, min R1 (min R2 (r3 / 2)), by positivity, by positivity,
    ((min_le_right _ _).trans (min_le_left _ _)).trans_lt hR21, ?_⟩
  intro θH hang R hR hRR tF θF
  have s1 : R ≤ R1 := hRR.trans (min_le_left _ _)
  have s2 : R ≤ R2 := hRR.trans ((min_le_right _ _).trans (min_le_left _ _))
  have s3 : R < r3 := by linarith [hRR.trans ((min_le_right _ _).trans (min_le_right _ _))]
  have hY : 1 ≤ 1 + |Real.log R| := le_add_of_nonneg_right (abs_nonneg _)
  have hdY : 1 / |(-(7 / 25) : ℝ)| ≤ 4 * (1 + |Real.log R|) := by
    rw [abs_neg, abs_of_pos (by norm_num)]
    linarith
  obtain ⟨k, hk1, hk2⟩ := exists_strip_index hS1 hY (ns + nq)
  have hadm {b : ℝ} {m : ℕ} (hb0 : 0 ≤ b) (hb : b ≤ Bs + Bq + A) (hm : m ≤ ns + nq) :
      b * (1 + |Real.log R|) ^ m ≤ Real.exp (5 * k) :=
    (mul_le_mul hb (pow_le_pow_right₀ hY hm) (pow_nonneg (zero_le_one.trans hY) _) (hb0.trans hb)).trans hk1
  have hkA : 4 / min 1 gap ≤ Real.exp (5 * k) := by
    have h := hadm (m := 0) hA0 (by linarith) (Nat.zero_le _)
    rwa [pow_zero, mul_one, hA] at h
  have h1 := (halfSheetGeometry (tF := tF) (θF := θF) hgap hang).stripRadii hp hd hg hg1 (by norm_num) hR hdY hkA hk2
    (by rw [← hW]; exact habs R hR s3)
  rw [← hW] at h1
  have hM := hM θH hang hR s1
  refine hM.elim fun G hM => ?_
  have h2 := hM.2.2.2.2 tF θF
  refine SheetLemma.of_parts G (κ := fun j => stripRadius (-(7 / 25)) (sheetTau tF j) k) hR zero_le_two zero_le_two hW0 hBh hBp
    (fun b => funext fun j => ?_)
    (fun m => (hM.2.2.1 m).trans (mul_le_mul_of_nonneg_right (div_le_self zero_le_two hM.2.1) (norm_nonneg m)))
    (fun b => (hM.2.2.2.1 b).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg b))) h1 ?_ ?_
  · match j with
    | .inl j => exact j.elim0
    | .inr j =>
      rw [hM.1]
      change _ = ∑ i, _ * b i
      rw [Fintype.sum_sum_type, Fintype.sum_empty (ι := Fin 0), zero_add]
      rfl
  · intro Y
    exact (h2 Y).imp fun u => Exists.imp fun N hu =>
      ⟨hu.1, hu.2.1 k (hadm (by linarith) (by linarith) (by omega)) hk2, hu.2.2⟩
  · intro r1 K M hr1 hK hKK hM0 𝔯 q hr hq
    exact (hP θH hang hR s2 tF θF hr1 hK hKK hM0 𝔯 q hr hq k (hadm (by linarith) (by linarith) (by omega)) hk2).imp fun u hu =>
      ⟨hu.1, hu.2.1, hu.2.2.1, hu.2.2.2.1, hu.2.2.2.2.1, hu.2.2.2.2.2.2⟩


end Steklov.Realization.Analytic
