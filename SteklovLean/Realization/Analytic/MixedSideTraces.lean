module

public import SteklovLean.Realization.Analytic.MixedPoles
public import SteklovLean.Realization.Analytic.SideTraceable

@[expose] public section

/-! The monopoles and the lifts of the doubling are `C¹` up to all the cuts. -/

noncomputable section
open scoped NNReal Topology
open Set Filter
namespace Steklov.Realization.Analytic
open Holder Neck Interface
local instance localInstance_da0cbb7d_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

theorem holeDist_triangle (a c t1 c1 : ℝ) (p : ℝ × ℝ) : holeDist a c (t1, c1) ≤ holeDist a c p + holeDist t1 c1 p := by
  have h := holeDist_le_add a c (t1, c1) (p.1, p.2 + ((-round ((p.2 - c1) / (2 * Real.pi)) : ℤ) : ℝ) * (2 * Real.pi))
  rw [holeDist_shift] at h
  refine h.trans (add_le_add le_rfl (le_of_eq ?_))
  rw [holeDist_eq_image]
  refine congrArg norm (Complex.ext rfl ?_)
  dsimp only
  ring

/-- The sides of the cuts: both sides for a full cut, the upper one for a half cut. -/
def mixSides {κF κH : Type} : κF ⊕ κH → Finset ℝ := Sum.elim (fun _ => {1, -1}) fun _ => {1}

section geometry
variable {γ β : ℕ} {g d : ℝ} {tF : Fin γ → Ici (filledDoublingA d)} {θF : Fin γ → ℝ} {θH : Fin β → ℝ}

theorem SheetGeometry.centre_gap (hG : SheetGeometry g d tF θF θH) {i j : Fin γ ⊕ Fin β} (hij : i ≠ j) (p : ℝ × ℝ) :
    g ≤ holeDist (mixHeight d (fun j => (tF j).val) i) (mixAngle θF θH i) p +
      holeDist (mixHeight d (fun j => (tF j).val) j) (mixAngle θF θH j) p := by
  match i, j with
  | .inl i, .inl j => exact (hG.full_full i j fun h => hij (congrArg _ h)).trans (holeDist_triangle _ _ _ _ p)
  | .inl i, .inr j => exact (hG.full_half i j).trans (holeDist_triangle _ _ _ _ p)
  | .inr i, .inl j => exact ((hG.full_half j i).trans (holeDist_triangle _ _ _ _ p)).trans_eq (add_comm _ _)
  | .inr i, .inr j =>
    refine ((hG.half_half i j fun h => hij (congrArg _ h)).trans (le_of_eq ?_)).trans (holeDist_triangle _ (θH i) _ (θH j) p)
    rw [dist_comm, dist_eq_norm, ← AddCircle.coe_sub, ← abs_wrap_eq_norm]
    unfold holeDist
    dsimp only [mixHeight, Sum.elim_inr]
    rw [sub_self, zero_pow two_ne_zero, zero_add, Real.sqrt_sq_eq_abs]

theorem SheetGeometry.separated (hG : SheetGeometry g d tF θF θH) (hg : 0 < g) (i j : Fin γ ⊕ Fin β) (hij : i ≠ j) (p : ℝ × ℝ)
    (hp : holeDist (mixHeight d (fun j => (tF j).val) i) (mixAngle θF θH i) p ≤ g / 4) :
    g / 4 ≤ holeDist (mixHeight d (fun j => (tF j).val) j) (mixAngle θF θH j) p := by
  linarith [hG.centre_gap hij p]

theorem SheetGeometry.holeSides (hG : SheetGeometry g d tF θF θH) (hg1 : g ≤ 1) (j : Fin γ ⊕ Fin β) :
    IsHoleSides (filledDoublingA d) (mixHeight d (fun j => (tF j).val) j) (g / 4) (mixSides j) := by
  match j with
  | .inl j => exact Or.inr ⟨rfl, by change _ ≤ (tF j).val; linarith [hG.far j]⟩
  | .inr j => exact Or.inl ⟨rfl, rfl⟩

variable {R : ℝ}

theorem mix_radius_pos (hd0 : FilledPole d) (hd : d ≤ 1 / 2) (hR : 0 < R) (j : Fin γ ⊕ Fin β) :
    0 < R / filledDoublingScale d (mixHeight d (fun j => (tF j).val) j) :=
  div_pos hR (filledDoublingScale_pos_all hd0.le hd _)

theorem mix_radius_lt (hd0 : FilledPole d) (hd : d ≤ 1 / 2) (hR : 0 < R) (hR1 : R < 1) (hg : 0 < g) (hRg : R ≤ g / 32)
    (j : Fin γ ⊕ Fin β) : R / filledDoublingScale d (mixHeight d (fun j => (tF j).val) j) < g / 4 := by
  have h : filledDoublingA d ≤ mixHeight d (fun j => (tF j).val) j := by
    match j with
    | .inl j => exact (tF j).property
    | .inr j => exact le_rfl
  linarith [radius_div_le hR hR1 hd0 hd h]

/-- A field with the hole `i` only is `C¹` up to the other cuts. -/
theorem SheetGeometry.traceable_other (hG : SheetGeometry g d tF θF θH) (hd0 : FilledPole d) (hd : d ≤ 1 / 2) (hR : 0 < R)
    (hR1 : R < 1) (hg : 0 < g) (hg1 : g ≤ 1) (hRg : R ≤ g / 32) {i j : Fin γ ⊕ Fin β} (hij : i ≠ j) {S1 : ℝ} {u : ℝ × ℝ → ℝ}
    (hS : S1 ≤ R / filledDoublingScale d (mixHeight d (fun j => (tF j).val) i))
    (h : IsPuncturedField hd0.le hd (fun _ : Unit => mixHeight d (fun j => (tF j).val) i) (fun _ => mixAngle θF θH i)
      (fun _ => S1) u (fun _ => 0)) {σ : ℝ} (hσ : σ ∈ mixSides j) :
    SideTraceable (filledDoublingA d) (mixHeight d (fun j => (tF j).val) j) (mixAngle θF θH j) σ
      (R / filledDoublingScale d (mixHeight d (fun j => (tF j).val) j)) u :=
  h.sideTraceable (hG.holeSides hg1 j) (by linarith [Real.pi_gt_three]) (mix_radius_pos hd0 hd hR j)
    (mix_radius_lt hd0 hd hR hR1 hg hRg j)
    (fun p _ hp => (hS.trans_lt (mix_radius_lt hd0 hd hR hR1 hg hRg i)).trans_le (hG.separated hg j i hij.symm p hp)) hσ

/-- The points near the cut `j`, off its hole, lie off all the holes. -/
theorem SheetGeometry.outside (hG : SheetGeometry g d tF θF θH) (hd0 : FilledPole d) (hd : d ≤ 1 / 2) (hR : 0 < R) (hR1 : R < 1)
    (hg : 0 < g) (hg1 : g ≤ 1) (hRg : R ≤ g / 32) (j : Fin γ ⊕ Fin β) {σ : ℝ} (hσ : σ ∈ mixSides j) {S1 : ℝ} {z : ℝ × ℝ}
    (hz : z ∈ halfAnnulus S1 (g / 4))
    (hzr : R / filledDoublingScale d (mixHeight d (fun j => (tF j).val) j) < √(z.1 ^ 2 + z.2 ^ 2)) :
    filledDoublingA d ≤ (sidePoint (mixHeight d (fun j => (tF j).val) j) (mixAngle θF θH j) σ z).1 ∧
      ∀ i, R / filledDoublingScale d (mixHeight d (fun j => (tF j).val) i) <
        holeDist (mixHeight d (fun j => (tF j).val) i) (mixAngle θF θH i)
          (sidePoint (mixHeight d (fun j => (tF j).val) j) (mixAngle θF θH j) σ z) := by
  obtain ⟨h1, h2⟩ := (hG.holeSides hg1 j).point (c := mixAngle θF θH j) (by linarith [Real.pi_gt_three]) hσ hz
  refine ⟨h1, fun i => ?_⟩
  by_cases hij : j = i
  · subst hij
    rw [h2]
    exact hzr
  · exact (mix_radius_lt hd0 hd hR hR1 hg hRg i).trans_le (hG.separated hg j i hij _ (by rw [h2]; exact hz.2.2))

/-- Finite superpositions of fields that are `C¹` up to a cut. -/
theorem SheetGeometry.traceable_superposition (hG : SheetGeometry g d tF θF θH) (hd0 : FilledPole d) (hd : d ≤ 1 / 2) (hR : 0 < R)
    (hR1 : R < 1) (hg : 0 < g) (hg1 : g ≤ 1) (hRg : R ≤ g / 32) {κ : Type*} [Fintype κ] (b : κ → ℝ) (p e : κ → ℝ × ℝ → ℝ)
    (hp : ∀ i, IsPuncturedField hd0.le hd (mixHeight d fun j => (tF j).val) (mixAngle θF θH)
      (fun j => R / filledDoublingScale d (mixHeight d (fun j => (tF j).val) j)) (p i) (fun _ => 0))
    (he : ∀ i, IsPuncturedField hd0.le hd (mixHeight d fun j => (tF j).val) (mixAngle θF θH)
      (fun j => R / filledDoublingScale d (mixHeight d (fun j => (tF j).val) j)) (e i) (fun _ => 0)) (j : Fin γ ⊕ Fin β) {σ : ℝ}
    (hσ : σ ∈ mixSides j)
    (hpt : ∀ i, SideTraceable (filledDoublingA d) (mixHeight d (fun j => (tF j).val) j) (mixAngle θF θH j) σ
      (R / filledDoublingScale d (mixHeight d (fun j => (tF j).val) j)) (p i))
    (het : ∀ i, SideTraceable (filledDoublingA d) (mixHeight d (fun j => (tF j).val) j) (mixAngle θF θH j) σ
      (R / filledDoublingScale d (mixHeight d (fun j => (tF j).val) j)) (e i)) :
    SideTraceable (filledDoublingA d) (mixHeight d (fun j => (tF j).val) j) (mixAngle θF θH j) σ
      (R / filledDoublingScale d (mixHeight d (fun j => (tF j).val) j)) fun q => ∑ i, b i * p i q + ∑ i, e i q := by
  classical
  let P : (ℝ × ℝ → ℝ) → Prop := fun w => IsPuncturedField hd0.le hd (mixHeight d fun j => (tF j).val) (mixAngle θF θH)
      (fun j => R / filledDoublingScale d (mixHeight d (fun j => (tF j).val) j)) w (fun _ => 0) ∧
    SideTraceable (filledDoublingA d) (mixHeight d (fun j => (tF j).val) j) (mixAngle θF θH j) σ
      (R / filledDoublingScale d (mixHeight d (fun j => (tF j).val) j)) w
  have hlt := mix_radius_lt (g := g) (tF := tF) (β := β) hd0 hd hR hR1 hg hRg
  have step (b : ℝ) (v w : ℝ × ℝ → ℝ) (hv : P v) (hw : P w) : P fun q => b * v q + w q := by
    refine ⟨hv.1.combination b hw.1, hv.2.combination b hw.2 (hlt j) fun z hz hzr => ?_⟩
    obtain ⟨h1, h3⟩ := hG.outside hd0 hd hR hR1 hg hg1 hRg j hσ hz hzr
    exact ⟨h1, hv.1.regular _ h1 h3, hw.1.regular _ h1 h3⟩
  have hs (s : Finset κ) (b : κ → ℝ) (w : κ → ℝ × ℝ → ℝ) (hw : ∀ i, P (w i)) (r : ℝ × ℝ → ℝ) (hr : P r) :
      P fun q => ∑ i ∈ s, b i * w i q + r q := by
    induction s using Finset.induction_on with
    | empty => simpa using hr
    | insert i s hi ih =>
      have h := step (b i) _ _ (hw i) ih
      simpa only [Finset.sum_insert hi, add_assoc] using h
  have h1 := hs Finset.univ (fun _ => 1) e (fun i => ⟨he i, het i⟩) _ ⟨isPuncturedField_zero hd0.le hd _ _ _, sideTraceable_zero⟩
  simp only [one_mul, add_zero] at h1
  exact (hs Finset.univ b p (fun i => ⟨hp i, hpt i⟩) _ h1).2

/-- **The monopoles are `C¹` up to all the cuts.** -/
theorem mixPole_sideTraceable {α : ℝ≥0} {δ : ℝ} (hd0 : FilledPole d) (hd : d ≤ 1 / 2) (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1)
    (hδ : 0 < δ) (hδ1 : δ < 1) (hR : 0 < R) (hR1 : R < 1) {pF : Fin γ → ℝ × ℝ → ℝ} {K : Fin γ → ℝ}
    (hG : SheetGeometry g d tF θF θH) (hg : 0 < g) (hg1 : g ≤ 1) (hRg : R ≤ g / 32) {D B1 : ℝ}
    (hF : ∀ i, IsFullMonopole α hd0 hd (tF i) (θF i) (g / 8) D B1 (pF i) (K i)) (i j : Fin γ ⊕ Fin β) {σ : ℝ}
    (hσ : σ ∈ mixSides j) :
    SideTraceable (filledDoublingA d) (mixHeight d (fun j => (tF j).val) j) (mixAngle θF θH j) σ
      (R / filledDoublingScale d (mixHeight d (fun j => (tF j).val) j)) (mixPole hd0 hd hα hα1 hδ hδ1 hR hR1 θH pF i) := by
  match i with
  | .inl i =>
    by_cases hij : Sum.inl i = j
    · subst hij
      have h := mix_radius_pos (tF := tF) (β := β) hd0 hd hR (.inl i)
      exact (hF i).field.sideTraceable (hG.holeSides hg1 (.inl i)) (by linarith [Real.pi_gt_three]) h
        (mix_radius_lt hd0 hd hR hR1 hg hRg _) (fun p hp _ => h.trans_le hp) hσ
    · exact hG.traceable_other hd0 hd hR hR1 hg hg1 hRg hij (mix_radius_pos (tF := tF) (β := β) hd0 hd hR (.inl i)).le (hF i).field hσ
  | .inr i =>
    have h1 : flatHoleRadius d R < g / 4 := mix_radius_lt (tF := tF) (β := β) hd0 hd hR hR1 hg hRg (.inr i)
    have h := boundaryMonopole_isSheetSolution hd0 hd hα hα1 hδ hδ1 hR hR1 (fun _ : Unit => θH i) () h1
      (by linarith [Real.pi_gt_three]) (fun i j hij => absurd rfl hij)
    by_cases hij : Sum.inr i = j
    · subst hij
      obtain ⟨E, hE⟩ := h.traces ()
      have e : σ = 1 := Finset.mem_singleton.mp hσ
      subst e
      refine HasSideTraces.traceable (D := E) (S0 := g / 4) ?_ h1
      have h2 := hE.side
      refine ⟨h2.value_cont.congr fun z _ => ?_, h2.radial_cont, fun _ _ _ => rfl, h2.radial_eq⟩
      simp only [sidePoint, one_mul]
      rfl
    · exact hG.traceable_other hd0 hd hR hR1 hg hg1 hRg hij (S1 := flatHoleRadius d R) le_rfl
        ⟨h.field.regular, h.field.source, h.field.equation, h.field.neumann, h.field.periodic, ⟨_, h.field.bounded⟩, h.decay⟩ hσ

end geometry

section lifts
variable {γ β : ℕ} {offsets : ExactDoublingCentreOffsets (Fin γ)} {fullAngle : ℝ → Fin γ → AddCircle (2 * Real.pi)}
  {halfAngles : ExactDoublingHalfCentreAngles β} {α : ℝ≥0} {hα : 0 < (α : ℝ)} {hα1 : (α : ℝ) < 1} {δ g B : ℝ} {n : ℕ}
  {d : ℝ} {hd0 : 0 < d} {hd : d ≤ 1 / 2} {tF : Fin γ → Ici (filledDoublingA d)} {θF : Fin γ → ℝ} {θH : Fin β → ℝ}

/-- **The lifts from the full cuts are `C¹` up to all the cuts.** -/
theorem FullCutLift.sideTraceable {i : Fin γ} {E : CircleMeanZeroC2Jet α → ℝ × ℝ → ℝ}
    (h : FullCutLift offsets fullAngle halfAngles hα hα1 δ g B n hd0 hd i (θF i) E) (hδ : 0 < δ) (hδ1 : δ < 1)
    (htF : ∀ j, (tF j).val = fullHeight offsets d j) (hG : SheetGeometry g d tF θF θH) (hg : 0 < g) (hg1 : g ≤ 1)
    (hR : 0 < articleDoublingCutRadius offsets d) (hR1 : articleDoublingCutRadius offsets d < 1)
    (hRg : articleDoublingCutRadius offsets d ≤ g / 32) (f : CircleMeanZeroC2Jet α) (j : Fin γ ⊕ Fin β) {σ : ℝ}
    (hσ : σ ∈ mixSides j) :
    SideTraceable (filledDoublingA d) (mixHeight d (fun j => (tF j).val) j) (mixAngle θF θH j) σ
      (articleDoublingCutRadius offsets d / filledDoublingScale d (mixHeight d (fun j => (tF j).val) j)) (E f) := by
  have hp := FilledPole.of_pos hd0
  have et : filledDoublingT d + offsets.shift d i = (tF i).val := (htF i).symm
  obtain ⟨κ, h1, h2, -, h3, -, c, w, -, hu, hw⟩ := h.height f
  have hfield := isPuncturedField_of_lift hp hd hδ hδ1.le (h.homogeneous f) (h.regular f) (h.periodic f) hu hw
  rw [et] at h3 hfield
  by_cases hij : Sum.inl i = j
  · subst hij
    have hk2 := filledDoublingScale_ge_half hp.le hd (tF i).property
    have hk : 0 < filledDoublingScale d (tF i).val := by linarith
    have hκ : κ / filledDoublingScale d (tF i).val ≤ 1 / 2 := by
      rw [div_le_iff₀ hk]
      linarith
    have ha : filledDoublingA d + κ / filledDoublingScale d (tF i).val ≤ (tF i).val := by linarith [hG.far i]
    refine sideTraceable_of_polar hα1.le hk hR h1 ha h3 (fun x hx1 hx2 => ?_)
      (by simpa [mixSides] using hσ)
    have b1 : |x.1| ≤ 1 / 2 := ((Real.abs_le_sqrt (by nlinarith [sq_nonneg x.2])).trans hx2).trans hκ
    have b2 : |x.2| ≤ 1 / 2 := ((Real.abs_le_sqrt (by nlinarith [sq_nonneg x.1])).trans hx2).trans hκ
    have hin : filledDoublingA d < (tF i).val + x.1 := by linarith [hG.far i, (abs_le.mp b1).1]
    refine (hfield.regular ((tF i).val + x.1, θF i + x.2) hin.le fun _ => ?_).interior hin
    rw [holeDist_of_abs_lt (by dsimp only; rw [add_sub_cancel_left]; linarith [Real.pi_gt_three])]
    dsimp only
    rw [add_sub_cancel_left, add_sub_cancel_left]
    exact hx1
  · exact hG.traceable_other hp hd hR hR1 hg hg1 hRg hij le_rfl hfield hσ

/-- **The lifts from the half cuts are `C¹` up to all the cuts.** -/
theorem HalfCutLift.sideTraceable {i : Fin β} {E : HalfMeanZeroC2Jet α → ℝ × ℝ → ℝ}
    (h : HalfCutLift offsets fullAngle halfAngles hα hα1 δ g B n hd0 hd i (θH i) E) (hδ : 0 < δ) (hδ1 : δ < 1)
    (hG : SheetGeometry g d tF θF θH) (hg : 0 < g) (hg1 : g ≤ 1)
    (hR : 0 < articleDoublingCutRadius offsets d) (hR1 : articleDoublingCutRadius offsets d < 1)
    (hRg : articleDoublingCutRadius offsets d ≤ g / 32) (f : HalfMeanZeroC2Jet α) (j : Fin γ ⊕ Fin β) {σ : ℝ}
    (hσ : σ ∈ mixSides j) :
    SideTraceable (filledDoublingA d) (mixHeight d (fun j => (tF j).val) j) (mixAngle θF θH j) σ
      (articleDoublingCutRadius offsets d / filledDoublingScale d (mixHeight d (fun j => (tF j).val) j)) (E f) := by
  have hp := FilledPole.of_pos hd0
  obtain ⟨κ, h1, h2, -, h3, -, c, w, -, hu, hw⟩ := h.height f
  have hfield := isPuncturedField_of_lift hp hd hδ hδ1.le (h.homogeneous f) (h.regular f) (h.periodic f) hu hw
  by_cases hij : Sum.inr i = j
  · subst hij
    have e : σ = 1 := Finset.mem_singleton.mp hσ
    subst e
    have hk2 := filledDoublingScale_ge_half hp.le hd (le_refl (filledDoublingA d))
    have hk : 0 < filledDoublingScale d (filledDoublingA d) := by linarith
    have hκ : κ / filledDoublingScale d (filledDoublingA d) < Real.pi := by
      rw [div_lt_iff₀ hk]
      nlinarith [Real.pi_gt_three]
    obtain ⟨S1, s1, s2⟩ := exists_between (div_lt_div_of_pos_right h1 hk)
    obtain ⟨D, hD⟩ := hasCutTraces_of_polar hk hR s2 h3 fun z hz hzr =>
      hfield.regular _ (by change _ ≤ filledDoublingA d + z.1; linarith [hz.1]) fun _ => by
        rw [holeDist_flat hκ hz]
        exact hzr
    refine HasSideTraces.traceable (D := D) (S0 := S1) ?_ s1
    have h2 := hD.side
    refine ⟨h2.value_cont.congr fun z _ => ?_, h2.radial_cont, fun _ _ _ => rfl, h2.radial_eq⟩
    simp only [sidePoint, one_mul]
    rfl
  · exact hG.traceable_other hp hd hR hR1 hg hg1 hRg hij le_rfl hfield hσ

end lifts

end Steklov.Realization.Analytic
