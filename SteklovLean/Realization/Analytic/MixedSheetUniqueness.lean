module

public import SteklovLean.Realization.Analytic.MixedSheetExistence
public import SteklovLean.Realization.Analytic.MixedUniqueness

/-! This module is a part of a module of the full development: only the declarations needed for the main theorem are kept.
A name mentioned in a comment below and not declared in this repository belongs to the full development. -/
@[expose] public section

/-! lem:sheet, existence and uniqueness for prescribed value traces on the sheets of the doubling with full and half holes. -/

noncomputable section
open scoped NNReal Topology ContDiff
open Set Filter
namespace Steklov.Realization.Analytic
open Holder Neck Interface
local instance localInstance_e59c8c10_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

theorem curve_sideAngle (k t c R : ℝ) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (φ : ℝ) :
    filledPhysicalRadialCurve k (t, c) (sideAngle σ φ : AddCircle (2 * Real.pi)) R =
      sidePoint t c σ (R / k * Real.cos φ, R / k * Real.sin φ) := by
  change (t + R * 1 * circleCosine (2 * Real.pi) 1 (sideAngle σ φ : AddCircle (2 * Real.pi)) / k,
    c + R * 1 * circleSine (2 * Real.pi) 1 (sideAngle σ φ : AddCircle (2 * Real.pi)) / k) = _
  rw [circleFirstCosine_real, circleFirstSine_real, sideAngle_cos hσ, sideAngle_sin hσ]
  refine Prod.ext ?_ ?_
  · change _ + _ = _ + _
    ring
  · change _ + _ = _ + _
    ring

section
variable {κF κH : Type}

/-- The point with angle `x` on the side `σ` of a cut. -/
def sideArg : ∀ j : κF ⊕ κH, ℝ → NeckHalfAngle → MixA κF κH j
  | .inl _ => fun σ x => (sideAngle σ x.val : AddCircle (2 * Real.pi))
  | .inr _ => fun _ x => x

theorem mixSides_mem {j : κF ⊕ κH} {σ : ℝ} (hσ : σ ∈ mixSides j) : σ = 1 ∨ σ = -1 := by
  match j with
  | .inl _ => simpa [mixSides] using hσ
  | .inr _ => exact Or.inl (Finset.mem_singleton.mp hσ)

theorem mixArg_sideArg (j : κF ⊕ κH) {σ : ℝ} (hσ : σ ∈ mixSides j) (x : NeckHalfAngle) :
    mixArg j (sideArg j σ x) = (sideAngle σ x.val : AddCircle (2 * Real.pi)) := by
  match j with
  | .inl _ => rfl
  | .inr _ =>
    have e : σ = 1 := Finset.mem_singleton.mp hσ
    subst e
    change ((x.val : ℝ) : AddCircle (2 * Real.pi)) = _
    unfold sideAngle
    congr 1
    ring

/-- Smooth data supported in one open half arc of the cut `j`. -/
theorem exists_mixV_side {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1) (j : κF ⊕ κH) {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (hs : tsupport g ⊆ Ioo (-(Real.pi / 2)) (Real.pi / 2)) {σ : ℝ} (hσ : σ ∈ mixSides j) :
    ∃ V : MixV κF κH α j, ∀ σ' ∈ mixSides j, ∀ x : NeckHalfAngle,
      mixV α j V (sideArg j σ' x) = if σ' = σ then g x.val else 0 := by
  match j with
  | .inl j =>
    obtain ⟨Y, hY⟩ := exists_circleJet_side hα1 hg hs (mixSides_mem hσ)
    exact ⟨Y, fun σ' h x => hY σ' (mixSides_mem h) x.val x.property⟩
  | .inr j =>
    obtain ⟨Y, hY⟩ := exists_neumannJet_of_smooth hα1 hg hs
    refine ⟨Y, fun σ' h x => ?_⟩
    rw [if_pos ((Finset.mem_singleton.mp h).trans (Finset.mem_singleton.mp hσ).symm)]
    exact hY x

end

section
variable {γ β : ℕ} {α : ℝ≥0} {hα : 0 < (α : ℝ)} {hα1 : (α : ℝ) < 1} {g d R E : ℝ} {hd0 : FilledPole d} {hd : d ≤ 1 / 2}
  {tF : Fin γ → Ici (filledDoublingA d)} {θF : Fin γ → ℝ} {θH : Fin β → ℝ} {Ginv : (Fin γ ⊕ Fin β → ℝ) → Fin γ ⊕ Fin β → ℝ}

/-- **Uniqueness**, when all value traces are attained: a homogeneous field which is `C¹` up to the cuts and vanishes on them is
zero. -/
theorem mix_sheet_zero (hG : SheetGeometry g d tF θF θH) (hg : 0 < g) (hg1 : g ≤ 1) (hR : 0 < R) (hR1 : R < 1)
    (hRg : R ≤ g / 32) (hex : ∀ Y : ∀ j, MixV (Fin γ) (Fin β) α j, ∃ u N,
      IsMixSheetSolution hα hα1 hd0 hd R (fun j => (tF j).val) θF θH Ginv E Y u N) {u : ℝ × ℝ → ℝ}
    (hu : IsBoundedPuncturedField hd0.le hd (mixHeight d fun j => (tF j).val) (mixAngle θF θH)
      (fun j => R / filledDoublingScale d (mixHeight d (fun j => (tF j).val) j)) u)
    (hut : ∀ j, ∀ σ ∈ mixSides j, SideTraceable (filledDoublingA d) (mixHeight d (fun j => (tF j).val) j) (mixAngle θF θH j) σ
      (R / filledDoublingScale d (mixHeight d (fun j => (tF j).val) j)) u)
    (hu0 : ∀ j x, u (filledPhysicalRadialCurve (filledDoublingScale d (mixHeight d (fun j => (tF j).val) j))
      (mixHeight d (fun j => (tF j).val) j, mixAngle θF θH j) (mixArg j x) R) = 0)
    (p : ℝ × ℝ) (hp : filledDoublingA d ≤ p.1)
    (hout : ∀ j, R / filledDoublingScale d (mixHeight d (fun j => (tF j).val) j) <
      holeDist (mixHeight d (fun j => (tF j).val) j) (mixAngle θF θH j) p) : u p = 0 := by
  have hpt (j : Fin γ ⊕ Fin β) {σ : ℝ} (hσ : σ ∈ mixSides j) (x : NeckHalfAngle) :=
    (congrArg (fun ψ => filledPhysicalRadialCurve (filledDoublingScale d (mixHeight d (fun j => (tF j).val) j))
      (mixHeight d (fun j => (tF j).val) j, mixAngle θF θH j) ψ R) (mixArg_sideArg j hσ x)).trans
      (curve_sideAngle _ _ _ R (mixSides_mem hσ) x.val)
  refine mixed_unique_of_existence hd0 hd (S0 := fun _ => g / 4) (hG.holeSides hg1) (mix_radius_pos hd0 hd hR)
    (mix_radius_lt hd0 hd hR hR1 hg hRg) (fun _ => by linarith [Real.pi_gt_three]) (hG.separated hg)
    (fun j σ hσ g hg hs => ?_) hu hut (fun j σ hσ φ hφ => ?_) p hp hout
  · obtain ⟨V, hV⟩ := exists_mixV_side (α := α) hα1.le j hg hs hσ
    obtain ⟨v, N, hv⟩ := hex (Pi.single j V)
    refine ⟨v, hv.field, fun i σ' hi => ⟨hv.traces i σ' hi, fun φ hφ => ?_⟩⟩
    refine (congrArg v (hpt i hi ⟨φ, hφ⟩)).symm.trans ((hv.values i _).trans ?_)
    by_cases hij : i = j
    · subst hij
      rw [Pi.single_eq_same, hV σ' hi]
      simp only [true_and]
    · rw [Pi.single_eq_of_ne hij, map_zero, if_neg fun h => hij h.1]
      rfl
  · exact (congrArg u (hpt j hσ ⟨φ, hφ⟩)).symm.trans (hu0 j _)

/-- Two fields with the same value traces coincide. -/
theorem mix_sheet_unique (hG : SheetGeometry g d tF θF θH) (hg : 0 < g) (hg1 : g ≤ 1) (hR : 0 < R) (hR1 : R < 1)
    (hRg : R ≤ g / 32) (hex : ∀ Y : ∀ j, MixV (Fin γ) (Fin β) α j, ∃ u N,
      IsMixSheetSolution hα hα1 hd0 hd R (fun j => (tF j).val) θF θH Ginv E Y u N) {u v : ℝ × ℝ → ℝ}
    (hu : IsBoundedPuncturedField hd0.le hd (mixHeight d fun j => (tF j).val) (mixAngle θF θH)
      (fun j => R / filledDoublingScale d (mixHeight d (fun j => (tF j).val) j)) u)
    (hv : IsBoundedPuncturedField hd0.le hd (mixHeight d fun j => (tF j).val) (mixAngle θF θH)
      (fun j => R / filledDoublingScale d (mixHeight d (fun j => (tF j).val) j)) v)
    (hut : ∀ j, ∀ σ ∈ mixSides j, SideTraceable (filledDoublingA d) (mixHeight d (fun j => (tF j).val) j) (mixAngle θF θH j) σ
      (R / filledDoublingScale d (mixHeight d (fun j => (tF j).val) j)) u)
    (hvt : ∀ j, ∀ σ ∈ mixSides j, SideTraceable (filledDoublingA d) (mixHeight d (fun j => (tF j).val) j) (mixAngle θF θH j) σ
      (R / filledDoublingScale d (mixHeight d (fun j => (tF j).val) j)) v)
    (huv : ∀ j x, u (filledPhysicalRadialCurve (filledDoublingScale d (mixHeight d (fun j => (tF j).val) j))
      (mixHeight d (fun j => (tF j).val) j, mixAngle θF θH j) (mixArg j x) R) =
      v (filledPhysicalRadialCurve (filledDoublingScale d (mixHeight d (fun j => (tF j).val) j))
      (mixHeight d (fun j => (tF j).val) j, mixAngle θF θH j) (mixArg j x) R))
    (p : ℝ × ℝ) (hp : filledDoublingA d ≤ p.1)
    (hout : ∀ j, R / filledDoublingScale d (mixHeight d (fun j => (tF j).val) j) <
      holeDist (mixHeight d (fun j => (tF j).val) j) (mixAngle θF θH j) p) : u p = v p := by
  have h1 := hv.combination (-1) hu
  have h2 (j : Fin γ ⊕ Fin β) (σ : ℝ) (hσ : σ ∈ mixSides j) :=
    (hvt j σ hσ).combination (-1) (hut j σ hσ) (mix_radius_lt hd0 hd hR hR1 hg hRg j) fun z hz hzr => by
      have h := hG.outside hd0 hd hR hR1 hg hg1 hRg j hσ hz hzr
      exact ⟨h.1, hv.regular _ h.1 h.2, hu.regular _ h.1 h.2⟩
  have h := mix_sheet_zero hG hg hg1 hR hR1 hRg hex h1 h2 (fun j x => by rw [huv]; ring) p hp hout
  linarith

end

/-- **lem:sheet, existence and uniqueness for the doubling with full and half holes.** The constants and the hypotheses are
those of `doubling_sheet_existence`. The solution `u` with value traces `Y` is the only homogeneous field in the class
`IsBoundedPuncturedField` (regular off the holes, Neumann on `t = a`, periodic, bounded at the end; no condition on `u_t` there)
which is `C¹` up to the cuts and has the value traces `Y`. Its height norm is at most `C B Y₀^n ‖Y‖`, `Y₀ = 1 + |log R|`, for the
common radii `stripRadius d (τ j) k`, `Bₛ Y₀^{nₛ} ≤ e^{5k} ≤ Eₛ Y₀^{eₛ}`. -/
theorem doubling_sheet_existsUnique {γ β : ℕ} (offsets : ExactDoublingCentreOffsets (Fin γ))
    (fullAngle : ℝ → Fin γ → AddCircle (2 * Real.pi)) (halfAngles : ExactDoublingHalfCentreAngles β)
    (hA : 0 < γ → ∃ A : ExactDoublingFullCentreAngles γ, A.angle = fullAngle) {α : ℝ≥0} (hα : 0 < (α : ℝ))
    (hα1 : (α : ℝ) < 1) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) :
    ∃ (Bs : ℝ) (ns : ℕ), 1 ≤ Bs ∧ ∀ {Es : ℝ}, 1 ≤ Es → ∀ es : ℕ,
    ∃ (g D B : ℝ) (n : ℕ), 0 < g ∧ 0 < D ∧ 0 ≤ B ∧ ∀ᶠ d : ℝ in 𝓝[>] (0 : ℝ), ∃ (hd0 : 0 < d) (hd : d ≤ 1 / 2)
      (hR : 0 < articleDoublingCutRadius offsets d) (hR1 : articleDoublingCutRadius offsets d < 1),
      ∀ (tF : Fin γ → Ici (filledDoublingA d)) (θF : Fin γ → ℝ) (θH : Fin β → ℝ),
        (∀ j, (tF j).val = filledDoublingT d + offsets.shift d j) →
        (∀ j, (θF j : AddCircle (2 * Real.pi)) = fullAngle d j) →
        (∀ j, (θH j : AddCircle (2 * Real.pi)) = halfAngles.angle d j) →
        SheetGeometry g d tF θF θH ∧ ∃ (pF : Fin γ → ℝ × ℝ → ℝ) (K : Fin γ → ℝ),
          (∀ i, IsFullMonopole α (FilledPole.of_pos hd0) hd (tF i) (θF i) (g / 8) D B (pF i) (K i)) ∧
          ∀ (G : (Fin γ ⊕ Fin β → ℝ) ≃L[ℝ] (Fin γ ⊕ Fin β → ℝ)) (C : ℝ), 1 ≤ C →
            (∀ b j, G b j = ∑ i, mixGreen (FilledPole.of_pos hd0) hd hα hα1 hδ hδ1 (R := articleDoublingCutRadius offsets d)
              tF θF θH pF K j i * b i) → (∀ m, ‖G.symm m‖ ≤ C * ‖m‖) →
            C * (4 * (((γ + β : ℕ) : ℝ) * (B * (articleDoublingCutRadius offsets d * cutLog offsets d ^ n)))) ≤ 1 / 2 →
            ∀ Y : ∀ j, MixV (Fin γ) (Fin β) α j, ∃ u N,
              IsMixSheetSolution hα hα1 (FilledPole.of_pos hd0) hd (articleDoublingCutRadius offsets d) (fun j => (tF j).val)
                θF θH G.symm (16 * C * ((1 + mixPConstant hα hα1) * C + 1) *
                  (((γ + β : ℕ) : ℝ) * (B * (articleDoublingCutRadius offsets d * cutLog offsets d ^ n)))) Y u N ∧
              (∀ k : ℕ, Bs * cutLog offsets d ^ ns ≤ Real.exp (5 * k) → Real.exp (5 * k) ≤ Es * cutLog offsets d ^ es →
                SheetHeightBound α δ (filledDoublingA d) (mixHeight d fun j => (tF j).val) (mixAngle θF θH)
                  (fun j => articleDoublingCutRadius offsets d / filledDoublingScale d (mixHeight d (fun j => (tF j).val) j))
                  (fun j => stripRadius d (mixHeight d (fun j => (tF j).val) j) k) (filledDoublingT d + 12) u
                  (C * B * cutLog offsets d ^ n * ‖Y‖)) ∧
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
  refine (exists_centreGap offsets fullAngle halfAngles hA).elim fun g1 hg => ?_
  refine (doubling_sheet_existence_height offsets fullAngle halfAngles hA hα hα1 hδ hδ1).imp fun Bs => Exists.imp fun ns h =>
    ⟨h.1, fun {Es} hEs es => ?_⟩
  refine (h.2 hEs es).imp fun g => Exists.imp fun D =>
    Exists.imp fun B => Exists.imp fun n h => ⟨h.1, h.2.1, h.2.2.1, ?_⟩
  refine (h.2.2.2.and (hg.2.2.and ((exact_doubling_centres_eventually_unit_bounded offsets).and
    ((exact_doubling_cut_radius_eventually_lt offsets (ε := g1 / 32) (by linarith [hg.1])).and
      (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 3 by norm_num)))))).mono fun d hev => ?_
  have hgap := hev.2.1
  have hx := hev.2.2.1
  have hRg := hev.2.2.2.1
  have hd3 := hev.2.2.2.2
  refine hev.1.imp fun hd0 => Exists.imp fun hd => Exists.imp fun hR => Exists.imp fun hR1 h tF θF θH htF hθF hθH => ?_
  have hG := sheetGeometry_of_centreGap hgap hd0 hd3.2.le hx htF hθF hθH
  refine (h tF θF θH htF hθF hθH).imp_right <| Exists.imp fun pF => Exists.imp fun K h => ⟨h.1, fun G C hC hGe hGinv hsmall Y => ?_⟩
  have hex := h.2 G C hC hGe hGinv hsmall
  refine (hex Y).imp fun u => Exists.imp fun N hu => ⟨hu.1, hu.2, fun v hv hvt hvY p hp hout => ?_⟩
  exact mix_sheet_unique hG hg.1 hg.2.1 hR hR1 (by linarith) (fun Y => (hex Y).imp fun u => Exists.imp fun N hu => hu.1) hv
    hu.1.field.toBounded hvt hu.1.traces (fun j x => (hvY j x).trans (hu.1.values j x).symm) p hp hout


end Steklov.Realization.Analytic
