module

public import SteklovLean.Realization.Analytic.DoublingNeckTransport

@[expose] public section

/-! **lem:continuity, the cuts of the moving sheets.** Near a hole a link `Φ` of two sheets carries the polar coordinate of one centre to that of the other, so a height `w = v ∘ Φ` has near the cut the same values as `v`
(`SheetLink.height_cut`). Hence the differences of the conormals at the cuts of the two sheets correspond under the composition with `Φ` (`IsFullFlatDifference.transport`, `IsHalfFlatDifference.transport`), and the traces of
`v ∘ Φ` are those of `v`. -/
noncomputable section
open scoped NNReal Topology ContDiff
namespace Steklov.Realization.Analytic
open Holder Neck Set Filter Metric Function Jets Interface Collar
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.ForceBallField SteklovLean.Realization.Finite.InitialError
open SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.AnnulusGraph
open SteklovLean.Realization.Finite.BridgeTail hiding jetOf
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000
local instance localInstance_433e38f8_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- The point at the distance `h e^ρ` from the centre `(t, θ)` in the direction `φ`. -/
def rayPoint (t θ h : ℝ) (x : ℝ × ℝ) : ℝ × ℝ := (t + h * Real.exp x.1 * Real.cos x.2, θ + h * Real.exp x.1 * Real.sin x.2)

theorem rayPoint_eq_centrePolar {h : ℝ} (hh : 0 < h) (t θ : ℝ) (x : ℝ × ℝ) : rayPoint t θ h x = centrePolar t θ (-Real.log h - x.1, x.2) := by
  have e : Real.exp (-(-Real.log h - x.1)) = h * Real.exp x.1 := by
    rw [show -(-Real.log h - x.1) = Real.log h + x.1 by ring, Real.exp_add, Real.exp_log hh]
  unfold rayPoint centrePolar
  dsimp only
  rw [e]

theorem polar_point (R : ℝ) (x : ℝ × ℝ) : (R : ℂ) * Complex.exp (Jets.planeC x) = ((R * Real.exp x.1 * Real.cos x.2 : ℝ) : ℂ) + ((R * Real.exp x.1 * Real.sin x.2 : ℝ) : ℂ) * Complex.I := by
  rw [Jets.planeC_apply, Complex.mk_eq_add_mul_I, Complex.exp_add, Complex.exp_mul_I]
  push_cast
  ring

theorem centreHeight_eq (t θ l R : ℝ) (u : ℝ × ℝ → ℝ) (x : ℝ × ℝ) : centreHeight t θ l R u x = u (rayPoint t θ (R / l) x) := by
  unfold centreHeight centreMark rayPoint
  rw [polar_point, re_ofReal_add_mul_I, im_ofReal_add_mul_I]
  congr 2 <;> ring

theorem chartHeight_eq {d : ℝ} (hd0 : FilledRange d) (hd : d ≤ 1 / 2) (R θ : ℝ) (u : ℝ × ℝ → ℝ) (x : ℝ × ℝ) :
    chartHeight (filledDoublingC d) R θ u x = u (rayPoint (filledDoublingA d) θ (R / filledDoublingScale d (filledDoublingA d)) x) := by
  rw [filledDoublingScale_side hd0 hd]
  unfold chartHeight markPoint rayPoint
  rw [polar_point, re_ofReal_add_mul_I, im_ofReal_add_mul_I]
  change u (filledDoublingA d + _, _) = _
  congr 2 <;> ring

section
variable {γ β : ℕ} {d : ℝ} {B : SheetBase d} {C K : ℝ} {m m' : SheetMarks γ β d} {Φ : ℝ × ℝ → ℝ × ℝ}

theorem SheetHeightData.periodic_int (H : SheetHeightData) (v : H.Space) (p : ℝ × ℝ) (n : ℤ) : H.toFun v (p + (0, 2 * Real.pi * n)) = H.toFun v p := by
  have h : Function.Periodic (fun θ => H.toFun v (p.1, θ)) (2 * Real.pi) := fun θ => (H.isHeight v).periodic p.1 θ
  have := h.int_mul n p.2
  rw [show p + (0, 2 * Real.pi * n) = (p.1, p.2 + n * (2 * Real.pi)) from Prod.ext (add_zero _) (by simp; ring)]
  exact this

/-- **Near the holes the heights `w = v ∘ Φ` and `v` agree in the polar coordinates** of the two centres. -/
theorem SheetLink.height_cut (L : SheetLink B C K m m' Φ) {w : (B.sheet m).Space} {v : (B.sheet m').Space} (h : ∀ p ∈ (B.sheet m).closed, (B.sheet m).toFun w p = (B.sheet m').toFun v (Φ p))
    (j : Fin γ ⊕ Fin β) {x : ℝ × ℝ} (h0 : 0 ≤ x.1) (h2 : Real.exp x.1 ≤ 2) (hs : sheetTau m.tF j = filledDoublingA d → 0 ≤ Real.cos x.2) :
    (B.sheet m).toFun w (rayPoint (sheetTau m.tF j) (mixAngle m.θF m.θH j) (sheetHole B.R m.tF j) x) =
      (B.sheet m').toFun v (rayPoint (sheetTau m'.tF j) (mixAngle m'.θF m'.θH j) (sheetHole B.R m'.tF j) x) := by
  obtain ⟨r, f, H, hSh, -, hr⟩ := L.exists_map
  have P := L.pieces
  have p0 := P.hole_pos j
  have f0 : 0 < f j := by linarith [(H.factor j).1]
  have p0' : 0 < sheetHole B.R m'.tF j := by rw [hSh]; exact mul_pos f0 p0
  set q := rayPoint (sheetTau m.tF j) (mixAngle m.θF m.θH j) (sheetHole B.R m.tF j) x with hq
  have x1 : 1 ≤ Real.exp x.1 := Real.one_le_exp h0
  have ex : Real.exp (-(-Real.log (sheetHole B.R m.tF j) - x.1)) = sheetHole B.R m.tF j * Real.exp x.1 := by
    rw [show -(-Real.log (sheetHole B.R m.tF j) - x.1) = Real.log (sheetHole B.R m.tF j) + x.1 by ring, Real.exp_add, Real.exp_log p0]
  have le2 : sheetHole B.R m.tF j * Real.exp x.1 ≤ 2 * sheetHole B.R m.tF j := by nlinarith
  have leκ : sheetHole B.R m.tF j * Real.exp x.1 ≤ m.κ j := le2.trans (P.gap j)
  have qd : holeDist (sheetTau m.tF j) (mixAngle m.θF m.θH j) q = sheetHole B.R m.tF j * Real.exp x.1 := by
    rw [hq, rayPoint_eq_centrePolar p0, holeDist_centrePolar (by rw [ex]; exact leκ.trans (P.le_one j)), ex]
  have mem : q ∈ (B.sheet m).closed := by
    refine ⟨?_, fun i => ?_⟩
    · change filledDoublingA d ≤ sheetTau m.tF j + sheetHole B.R m.tF j * Real.exp x.1 * Real.cos x.2
      have pos : 0 ≤ sheetHole B.R m.tF j * Real.exp x.1 := by positivity
      rcases P.side j with e | e
      · rw [e]
        exact le_add_of_nonneg_right (mul_nonneg pos (hs e))
      · nlinarith [Real.neg_one_le_cos x.2, P.le_one j]
    · change sheetHole B.R m.tF i ≤ holeDist _ _ q
      by_cases hi : i = j
      · subst hi
        rw [qd]
        exact le_mul_of_one_le_right p0.le x1
      · have := P.disjoint j i (Ne.symm hi) q (by rw [qd]; exact leκ)
        linarith [P.gap i, P.hole_pos i]
  rw [h q mem]
  obtain ⟨n, hn⟩ := H.polar j
  have es : ((-Real.log (sheetHole B.R m.tF j) - x.1, x.2) : ℝ × ℝ) - (Real.log (f j), 0) = (-Real.log (sheetHole B.R m'.tF j) - x.1, x.2) := by
    refine Prod.ext ?_ (sub_zero x.2)
    change -Real.log (sheetHole B.R m.tF j) - x.1 - Real.log (f j) = -Real.log (sheetHole B.R m'.tF j) - x.1
    rw [hSh, Real.log_mul f0.ne' p0.ne']
    ring
  rw [hq, rayPoint_eq_centrePolar p0, hn _ (by rw [ex]; exact le2.trans (hr j)), rayPoint_eq_centrePolar p0', SheetHeightData.periodic_int, es]

theorem eventually_ray : ∀ᶠ ρ : ℝ in 𝓝[Ici 0] 0, 0 ≤ ρ ∧ Real.exp ρ ≤ 2 := by
  have h : ∀ᶠ ρ : ℝ in 𝓝 0, Real.exp ρ < 2 := Real.continuous_exp.continuousAt.eventually (gt_mem_nhds (by simp))
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds h] with ρ h1 h2 using ⟨h1, h2.le⟩

/-- The same on the rays from the centres. -/
theorem SheetLink.height_ray (L : SheetLink B C K m m' Φ) {w : (B.sheet m).Space} {v : (B.sheet m').Space} (h : ∀ p ∈ (B.sheet m).closed, (B.sheet m).toFun w p = (B.sheet m').toFun v (Φ p))
    (far : ∀ j, filledDoublingA d + 1 ≤ (m.tF j).val) (j : Fin γ ⊕ Fin β) (x : MixA (Fin γ) (Fin β) j) {r : ℝ} (h1 : B.R ≤ r) (h2 : r ≤ 2 * B.R) :
    (B.sheet m).toFun w (filledPhysicalRadialCurve (filledDoublingScale d (sheetTau m.tF j)) (sheetTau m.tF j, mixAngle m.θF m.θH j) (mixArg j x) r) =
      (B.sheet m').toFun v (filledPhysicalRadialCurve (filledDoublingScale d (sheetTau m'.tF j)) (sheetTau m'.tF j, mixAngle m'.θF m'.θH j) (mixArg j x) r) := by
  have R0 := B.pos
  have ang : ∃ φ : ℝ, (φ : AddCircle (2 * Real.pi)) = mixArg j x ∧ (sheetTau m.tF j = filledDoublingA d → 0 ≤ Real.cos φ) := by
    match j, x with
    | .inl j, x =>
      obtain ⟨φ, hφ⟩ := QuotientAddGroup.mk_surjective x
      exact ⟨φ, hφ, fun e => absurd (far j) (by change (m.tF j).val = _ at e; linarith)⟩
    | .inr j, x => exact ⟨(show NeckHalfAngle from x).val, rfl, fun _ => Real.cos_nonneg_of_mem_Icc (show NeckHalfAngle from x).2⟩
  obtain ⟨φ, e, hs⟩ := ang
  have q0 : 0 < r / B.R := div_pos (R0.trans_le h1) R0
  have ex : Real.exp (Real.log (r / B.R)) = r / B.R := Real.exp_log q0
  have ray (t θ l : ℝ) : filledPhysicalRadialCurve l (t, θ) (φ : AddCircle (2 * Real.pi)) r = rayPoint t θ (B.R / l) (Real.log (r / B.R), φ) := by
    rw [ray_eq_centreMark, polar_point]
    unfold centreMark rayPoint
    rw [re_ofReal_add_mul_I, im_ofReal_add_mul_I]
    dsimp only
    rw [ex, Real.exp_zero, mul_one]
    have : B.R / l * (r / B.R) = r / l := by field_simp
    rw [this]
    refine Prod.ext ?_ ?_ <;> simp only [] <;> ring
  rw [← e, ray, ray]
  exact L.height_cut h j (x := (Real.log (r / B.R), φ)) (Real.log_nonneg ((one_le_div R0).mpr h1)) (by change Real.exp (Real.log _) ≤ 2; rw [ex, div_le_iff₀ R0]; exact h2) hs


variable (L : SheetLink B C K m m' Φ) (eU : (B.sheet m').Space ≃L[ℝ] (B.sheet m).Space) (hU : ∀ u, ∀ p ∈ (B.sheet m).closed, (B.sheet m).toFun (eU u) p = (B.sheet m').toFun u (Φ p))
include hU

theorem SheetHeightData.symm_reads (w : (B.sheet m).Space) : ∀ p ∈ (B.sheet m).closed, (B.sheet m).toFun w p = (B.sheet m').toFun (eU.symm w) (Φ p) := fun p hp => by
  have := hU (eU.symm w) p hp
  rwa [eU.apply_symm_apply] at this

include L
/-- **The difference at a full cut**, moved by the composition with `Φ`. -/
theorem IsFullFlatDifference.transport (far : ∀ j, filledDoublingA d + 1 ≤ (m.tF j).val) (j : Fin γ) {Z : ℝ × ℝ → ExteriorAmbient} {N : (B.sheet m').Space →L[ℝ] CircleC1Jet B.α}
    (h : IsFullFlatDifference (B.sheet m') (m'.tF j).val (m'.θF j) (filledDoublingScale d (m'.tF j).val) B.R Z N) :
    IsFullFlatDifference (B.sheet m) (m.tF j).val (m.θF j) (filledDoublingScale d (m.tF j).val) B.R Z (N.comp (eU.symm : (B.sheet m).Space →L[ℝ] (B.sheet m').Space)) := by
  intro w x p q hp hq
  have e {y : ℝ × ℝ} (h0 : 0 ≤ y.1) (h2 : Real.exp y.1 ≤ 2) : centreHeight (m'.tF j).val (m'.θF j) (filledDoublingScale d (m'.tF j).val) B.R ((B.sheet m').toFun (eU.symm w)) y =
      centreHeight (m.tF j).val (m.θF j) (filledDoublingScale d (m.tF j).val) B.R ((B.sheet m).toFun w) y := by
    rw [centreHeight_eq, centreHeight_eq]
    exact (L.height_cut (SheetHeightData.symm_reads eU hU w) (.inl j) h0 h2 fun e => absurd (far j) (by change (m.tF j).val = _ at e; linarith)).symm
  refine h (eU.symm w) x p q (hp.congr_of_eventuallyEq (eventually_ray.mono fun ρ hρ => e hρ.1 hρ.2) (e le_rfl (by simp))) (hq.congr_of_eventuallyEq (Eventually.of_forall fun φ => e le_rfl (by simp)))

/-- **The difference at a half cut**, moved by the composition with `Φ`. -/
theorem IsHalfFlatDifference.transport (j : Fin β) {Z : ℝ × ℝ → ExteriorAmbient} {N : (B.sheet m').Space →L[ℝ] HalfNeumannC1Jet B.α}
    (h : IsHalfFlatDifference (B.sheet m') (filledDoublingC d) B.R (m'.θH j) Z N) :
    IsHalfFlatDifference (B.sheet m) (filledDoublingC d) B.R (m.θH j) Z (N.comp (eU.symm : (B.sheet m).Space →L[ℝ] (B.sheet m').Space)) := by
  intro w x hx p q hp hq
  have e {y : ℝ × ℝ} (h0 : 0 ≤ y.1) (h2 : Real.exp y.1 ≤ 2) (hy : y.2 ∈ HalfAngle) : chartHeight (filledDoublingC d) B.R (m'.θH j) ((B.sheet m').toFun (eU.symm w)) y =
      chartHeight (filledDoublingC d) B.R (m.θH j) ((B.sheet m).toFun w) y := by
    rw [chartHeight_eq B.pole.le B.le_half, chartHeight_eq B.pole.le B.le_half]
    exact (L.height_cut (SheetHeightData.symm_reads eU hU w) (.inr j) h0 h2 fun _ => Real.cos_nonneg_of_mem_Icc hy).symm
  refine h (eU.symm w) x hx p q (hp.congr_of_eventuallyEq (eventually_ray.mono fun ρ hρ => e hρ.1 hρ.2 x.2) (e le_rfl (by simp) x.2)) (hq.congr (fun φ hφ => e le_rfl (by simp) hφ) (e le_rfl (by simp) x.2))
end

/-- A family on a set that agrees with a continuous one is continuous. -/
theorem continuous_of_continuousOn_eq {P E : Type*} [TopologicalSpace P] [TopologicalSpace E] {s : Set P} {L : P → E} {T : s → E} (h : ContinuousOn L s) (e : ∀ F : s, L F.1 = T F) : Continuous T :=
  (continuousOn_iff_continuous_domRestrict.mp h).congr e

/-- **The conormals at the full cuts of the sheets of the doubling, moved to the sheet of the force `0`, are continuous in the force.** `N F` are the differences of prop:operator at the cut for any charts `Y F` of the glued sheets with the
collars `Z F`, and `eU F` the compositions with `moveMap_F`. -/
theorem doubling_full_cut_transported_continuous (γ b : ℕ) [NeZero γ] [NeZero b] {α : ℝ≥0} (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) ≤ 1) {δ : ℝ} (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) {C₁ : ℝ} (hC₁ : 0 < C₁) (k : ℕ) :
    ∀ᶠ d : ℝ in 𝓝[>] 0, ∃ (hd : 0 < d) (hd1 : d ≤ 1 / 2) (hu : 0 < realizationCriticalParameter d) (hu1 : realizationCriticalParameter d < 1),
      ∀ (z₀ : AdmissibleCriticalDoublingCoordinates γ b d) (z : ForceBall γ b d → AdmissibleCriticalDoublingCoordinates γ b d), z₀.val = input γ b (branchRadius γ b) d 0 → (∀ F, (z F).val = input γ b (branchRadius γ b) d F.1) →
      let B := doublingSheetBase γ b hd hd1 α δ
      ∀ (κ₀ : Fin γ ⊕ Fin b → ℝ) (κ : ForceBall γ b d → Fin γ ⊕ Fin b → ℝ) (G₀) (G : ForceBall γ b d → (Fin γ ⊕ Fin b → ℝ) ≃L[ℝ] (Fin γ ⊕ Fin b → ℝ)),
        let m₀ := doublingSheetMarks z₀ κ₀ G₀
        let m := fun F => doublingSheetMarks (z F) (κ F) (G F)
        let Φ := fun F : ForceBall γ b d => moveMap (moveRadius γ b) (sheetTau m₀.tF) (mixAngle m₀.θF m₀.θH) (forceShift γ b d F.1) (heightDilation (sheetTau m₀.tF) (forceShift γ b d F.1))
        SheetHeightRadii (sheetTau m₀.tF) (mixAngle m₀.θF m₀.θH) (sheetHole B.R m₀.tF) κ₀ (k * (1 + |Real.log B.R|) ^ k) →
        (∀ F, SheetHeightRadii (sheetTau (m F).tF) (mixAngle (m F).θF (m F).θH) (sheetHole B.R (m F).tF) (κ F) (k * (1 + |Real.log B.R|) ^ k)) →
        ∀ (r : Bool) (Y : IndependentDoublingForces γ b → ℝ × ℝ → ExteriorAmbient) (Z : IndependentDoublingForces γ b → Fin γ ⊕ Fin b → ℂ → ExteriorAmbient),
          (∀ F ∈ closedBall 0 (d ^ 2), IsGluedSheet hu hu1 r C₁ F (Y F)) → (∀ F ∈ closedBall 0 (d ^ 2), HasCollars d (sideSheet (endSign r)) F (Y F) (Z F)) →
          ∀ (eU : ∀ F, (B.sheet (m F)).Space ≃L[ℝ] (B.sheet m₀).Space), (∀ F u, ∀ p ∈ (B.sheet m₀).closed, (B.sheet m₀).toFun (eU F u) p = (B.sheet (m F)).toFun u (Φ F p)) →
          ∀ (j : Fin γ) (N : ∀ F, (B.sheet (m F)).Space →L[ℝ] CircleC1Jet α),
            (∀ F, IsFullFlatDifference (B.sheet (m F)) ((m F).tF j).val ((m F).θF j) (filledDoublingScale d ((m F).tF j).val) B.R (cutChart B.R (Z F.1 (.inl j))) (N F)) →
              Continuous fun F => (N F).comp ((eU F).symm : (B.sheet m₀).Space →L[ℝ] (B.sheet (m F)).Space) := by
  obtain ⟨C₀, l, links⟩ := doubling_sheet_links γ b hα hα1 hδ hδ1 k
  filter_upwards [links, doubling_full_cut_continuous γ b hα hα1 δ hC₁ (moveRadius_pos γ b) (moveRadius_le γ b), doubling_forceMoves γ b, eventually_small_holes γ b (moveRadius_pos γ b)]
    with d ⟨hd, hd1, links⟩ ⟨_, _, hu, hu1, cont⟩ moves ⟨_, _, _, geo⟩
  refine ⟨hd, hd1, hu, hu1, fun z₀ z hz₀ hz => ?_⟩
  intro B κ₀ κ G₀ G m₀ m Φ rad₀ rad r Y Z hY hZ eU hU j N hN
  have far : ∀ j, filledDoublingA d + 1 ≤ (m₀.tF j).val := (geo 0 (by rw [norm_zero]; positivity) z₀ hz₀).1
  have reads (F : ForceBall γ b d) : IsFullFlatDifference (B.sheet m₀) (m₀.tF j).val (m₀.θF j) (filledDoublingScale d (m₀.tF j).val) B.R (cutChart B.R (Z F.1 (.inl j)))
      ((N F).comp ((eU F).symm : (B.sheet m₀).Space →L[ℝ] (B.sheet (m F)).Space)) :=
    IsFullFlatDifference.transport (links F.1 (mem_closedBall_zero_iff.mp F.2) z₀ (z F) hz₀ (hz F) κ₀ (κ F) G₀ (G F) rad₀ (rad F)).2.1 (eU F) (hU F) far j (hN F)
  let o : ForceBall γ b d := ⟨0, mem_closedBall_self (by positivity)⟩
  obtain ⟨L, -, Lc, hL⟩ := cont z₀ hz₀ κ₀ G₀ (moves z₀ hz₀) rad₀ r Y Z hY hZ j _ (reads o)
  exact continuous_of_continuousOn_eq Lc fun F => SheetHeightData.fullFlatDifference_unique (H := B.sheet m₀) hα hα1 far rad₀ j (hL F.1 F.2) (reads F)

/-- **The conormals at the half cuts of the sheets of the doubling, moved to the sheet of the force `0`, are continuous in the force.** The collars satisfy the conditions at the ends of the cuts (`CutEndsFlat`). -/
theorem doubling_half_cut_transported_continuous (γ b : ℕ) [NeZero γ] [NeZero b] {α : ℝ≥0} (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) ≤ 1) {δ : ℝ} (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) {C₁ : ℝ} (hC₁ : 0 < C₁) (k : ℕ) :
    ∀ᶠ d : ℝ in 𝓝[>] 0, ∃ (hd : 0 < d) (hd1 : d ≤ 1 / 2) (hu : 0 < realizationCriticalParameter d) (hu1 : realizationCriticalParameter d < 1),
      ∀ (z₀ : AdmissibleCriticalDoublingCoordinates γ b d) (z : ForceBall γ b d → AdmissibleCriticalDoublingCoordinates γ b d), z₀.val = input γ b (branchRadius γ b) d 0 → (∀ F, (z F).val = input γ b (branchRadius γ b) d F.1) →
      let B := doublingSheetBase γ b hd hd1 α δ
      ∀ (κ₀ : Fin γ ⊕ Fin b → ℝ) (κ : ForceBall γ b d → Fin γ ⊕ Fin b → ℝ) (G₀) (G : ForceBall γ b d → (Fin γ ⊕ Fin b → ℝ) ≃L[ℝ] (Fin γ ⊕ Fin b → ℝ)),
        let m₀ := doublingSheetMarks z₀ κ₀ G₀
        let m := fun F => doublingSheetMarks (z F) (κ F) (G F)
        let Φ := fun F : ForceBall γ b d => moveMap (moveRadius γ b) (sheetTau m₀.tF) (mixAngle m₀.θF m₀.θH) (forceShift γ b d F.1) (heightDilation (sheetTau m₀.tF) (forceShift γ b d F.1))
        SheetHeightRadii (sheetTau m₀.tF) (mixAngle m₀.θF m₀.θH) (sheetHole B.R m₀.tF) κ₀ (k * (1 + |Real.log B.R|) ^ k) →
        (∀ F, SheetHeightRadii (sheetTau (m F).tF) (mixAngle (m F).θF (m F).θH) (sheetHole B.R (m F).tF) (κ F) (k * (1 + |Real.log B.R|) ^ k)) →
        ∀ (r : Bool) (Y : IndependentDoublingForces γ b → ℝ × ℝ → ExteriorAmbient) (Z : IndependentDoublingForces γ b → Fin γ ⊕ Fin b → ℂ → ExteriorAmbient),
          (∀ F ∈ closedBall 0 (d ^ 2), IsGluedSheet hu hu1 r C₁ F (Y F)) → (∀ F ∈ closedBall 0 (d ^ 2), HasCollars d (sideSheet (endSign r)) F (Y F) (Z F)) →
          ∀ (eU : ∀ F, (B.sheet (m F)).Space ≃L[ℝ] (B.sheet m₀).Space), (∀ F u, ∀ p ∈ (B.sheet m₀).closed, (B.sheet m₀).toFun (eU F u) p = (B.sheet (m F)).toFun u (Φ F p)) →
          ∀ (j : Fin b), (∀ F ∈ closedBall 0 (d ^ 2), CutEndsFlat (cutChart B.R (Z F (.inr j)))) → ∀ (N : ∀ F, (B.sheet (m F)).Space →L[ℝ] HalfNeumannC1Jet α),
            (∀ F, IsHalfFlatDifference (B.sheet (m F)) (filledDoublingC d) B.R ((m F).θH j) (cutChart B.R (Z F.1 (.inr j))) (N F)) →
              Continuous fun F => (N F).comp ((eU F).symm : (B.sheet m₀).Space →L[ℝ] (B.sheet (m F)).Space) := by
  obtain ⟨C₀, l, links⟩ := doubling_sheet_links γ b hα hα1 hδ hδ1 k
  refine ((links.and (doubling_half_cut_continuous γ b hα hα1 δ hC₁ (moveRadius_pos γ b) (moveRadius_le γ b))).and ((doubling_forceMoves γ b).and (eventually_small_holes γ b (moveRadius_pos γ b)))).mono fun d hh => ?_
  refine hh.1.1.elim fun hd h1 => h1.elim fun hd1 links => hh.1.2.elim fun _ h2 => h2.elim fun _ h3 => h3.elim fun hu h4 => h4.elim fun hu1 cont => ⟨hd, hd1, hu, hu1, fun z₀ z hz₀ hz => ?_⟩
  have moves := hh.2.1
  have geo := hh.2.2.2.2.2
  intro B κ₀ κ G₀ G m₀ m Φ rad₀ rad r Y Z hY hZ eU hU j ends N hN
  have far : ∀ j, filledDoublingA d + 1 ≤ (m₀.tF j).val := (geo 0 (by rw [norm_zero]; positivity) z₀ hz₀).1
  have reads (F : ForceBall γ b d) : IsHalfFlatDifference (B.sheet m₀) (filledDoublingC d) B.R (m₀.θH j) (cutChart B.R (Z F.1 (.inr j)))
      ((N F).comp ((eU F).symm : (B.sheet m₀).Space →L[ℝ] (B.sheet (m F)).Space)) :=
    IsHalfFlatDifference.transport (links F.1 (mem_closedBall_zero_iff.mp F.2) z₀ (z F) hz₀ (hz F) κ₀ (κ F) G₀ (G F) rad₀ (rad F)).2.1 (eU F) (hU F) j (hN F)
  let o : ForceBall γ b d := ⟨0, mem_closedBall_self (by positivity)⟩
  obtain ⟨L, -, Lc, hL⟩ := cont z₀ hz₀ κ₀ G₀ (moves z₀ hz₀) rad₀ r Y Z hY hZ j ends _ (reads o)
  exact continuous_of_continuousOn_eq Lc fun F => SheetHeightData.halfFlatDifference_unique (H := B.sheet m₀) hα hα1 far rad₀ j (hL F.1 F.2) (reads F)


end Steklov.Realization.Analytic
