module

public import SteklovLean.Realization.Analytic.FullPoleHeight
public import SteklovLean.Realization.Analytic.HalfPoleHeight
public import SteklovLean.Realization.Analytic.LiftSheetHeight
public import SteklovLean.Realization.Analytic.MixedSideTraces

/-! This module is a part of a module of the full development: only the declarations needed for the main theorem are kept.
A name mentioned in a comment below and not declared in this repository belongs to the full development. -/
@[expose] public section

/-! lem:sheet, existence for the sheets of the doubling with full and half holes: every value trace on the cuts is attained,
and the conormal trace is `-𝒢⁻¹(means) + |∂_φ|(zero-mean part)` up to an error with constants uniform in `d`. -/

noncomputable section
open scoped NNReal Topology
namespace Steklov.Realization.Analytic
open Holder Neck Set Filter Interface
local instance localInstance_3f201740_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- The solution of the trace problem of lem:sheet with value traces `Y`: a homogeneous field on the sheet with the holes of
scaled radius `R` removed, Neumann on `t = a`, bounded and with `u_t → 0` at the end, radially differentiable at the cuts, and
with `u` and its radial derivative continuous up to the cuts (`traces`). Its scaled conormal trace is
`-𝒢⁻¹(means of Y) + |∂_φ|(zero-mean part of Y) + N` with `‖N‖ ≤ E ‖Y‖`. -/
structure IsMixSheetSolution {γ β : ℕ} {α : ℝ≥0} (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) {d : ℝ} (hd0 : FilledPole d)
    (hd : d ≤ 1 / 2) (R : ℝ) (τ θF : Fin γ → ℝ) (θH : Fin β → ℝ) (Ginv : (Fin γ ⊕ Fin β → ℝ) → Fin γ ⊕ Fin β → ℝ) (E : ℝ)
    (Y : ∀ j, MixV (Fin γ) (Fin β) α j) (u : ℝ × ℝ → ℝ) (N : ∀ j, MixW (Fin γ) (Fin β) α j) : Prop where
  field : IsPuncturedField hd0.le hd (mixHeight d τ) (mixAngle θF θH)
    (fun j => R / filledDoublingScale d (mixHeight d τ j)) u (fun _ => 0)
  values : ∀ j x, u (filledPhysicalRadialCurve (filledDoublingScale d (mixHeight d τ j))
    (mixHeight d τ j, mixAngle θF θH j) (mixArg j x) R) = mixV α j (Y j) x
  differentiable : ∀ j x, RayDifferentiable d (mixHeight d τ j) (mixAngle θF θH j) R (mixArg j x) u
  normal : ∀ j x, rayConormal d (mixHeight d τ j) (mixAngle θF θH j) R (mixArg j x) u =
    -(Ginv (fun j => mixMean α j (Y j)) j) + mixW α j (mixP hα hα1 j (mixPr hα1.le j (Y j))) x + mixW α j (N j) x
  bound : ‖N‖ ≤ E * ‖Y‖
  traces : ∀ j, ∀ σ ∈ mixSides j, SideTraceable (filledDoublingA d) (mixHeight d τ j) (mixAngle θF θH j) σ
    (R / filledDoublingScale d (mixHeight d τ j)) u

theorem MixTraces.mono {κF κH : Type} {α : ℝ≥0} {d R M M' : ℝ} {τ θF : κF → ℝ} {θH : κH → ℝ} {j : κF ⊕ κH} {u : ℝ × ℝ → ℝ}
    {v w : MixA κF κH j → ℝ} (h : MixTraces α d R τ θF θH j u v w M) (hM : M ≤ M') : MixTraces α d R τ θF θH j u v w M' :=
  ⟨h.1.imp fun _ h => ⟨h.1.trans hM, h.2⟩, h.2.imp fun _ h => ⟨h.1.trans hM, h.2⟩⟩

section
variable {γ β : ℕ} {offsets : ExactDoublingCentreOffsets (Fin γ)} {fullAngle : ℝ → Fin γ → AddCircle (2 * Real.pi)}
  {halfAngles : ExactDoublingHalfCentreAngles β} {α : ℝ≥0} {hα : 0 < (α : ℝ)} {hα1 : (α : ℝ) < 1} {δ g B : ℝ} {n : ℕ}
  {d : ℝ} {hd0 : 0 < d} {hd : d ≤ 1 / 2}

theorem FullCutLift.isPuncturedField {i : Fin γ} {θF : Fin γ → ℝ} {θH : Fin β → ℝ} {E : CircleMeanZeroC2Jet α → ℝ × ℝ → ℝ}
    (h : FullCutLift offsets fullAngle halfAngles hα hα1 δ g B n hd0 hd i (θF i) E) (hδ : 0 < δ) (hδ1 : δ < 1)
    (f : CircleMeanZeroC2Jet α) :
    IsPuncturedField (FilledPole.of_pos hd0).le hd (mixHeight d (fullHeight offsets d)) (mixAngle θF θH)
      (fun j => articleDoublingCutRadius offsets d / filledDoublingScale d (mixHeight d (fullHeight offsets d) j)) (E f)
      (fun _ => 0) := by
  obtain ⟨κ, -, -, -, -, -, c, w, -, hu, hw⟩ := h.height f
  exact (isPuncturedField_of_lift (FilledPole.of_pos hd0) hd hδ hδ1.le (h.homogeneous f) (h.regular f) (h.periodic f) hu hw).of_unit
    (.inl i) rfl rfl le_rfl

theorem HalfCutLift.isPuncturedField {i : Fin β} {θF : Fin γ → ℝ} {θH : Fin β → ℝ} {E : HalfMeanZeroC2Jet α → ℝ × ℝ → ℝ}
    (h : HalfCutLift offsets fullAngle halfAngles hα hα1 δ g B n hd0 hd i (θH i) E) (hδ : 0 < δ) (hδ1 : δ < 1)
    (f : HalfMeanZeroC2Jet α) :
    IsPuncturedField (FilledPole.of_pos hd0).le hd (mixHeight d (fullHeight offsets d)) (mixAngle θF θH)
      (fun j => articleDoublingCutRadius offsets d / filledDoublingScale d (mixHeight d (fullHeight offsets d) j)) (E f)
      (fun _ => 0) := by
  obtain ⟨κ, -, -, -, -, -, c, w, -, hu, hw⟩ := h.height f
  exact (isPuncturedField_of_lift (FilledPole.of_pos hd0) hd hδ hδ1.le (h.homogeneous f) (h.regular f) (h.periodic f) hu hw).of_unit
    (.inr i) rfl rfl le_rfl

/-- The points of the cuts lie on the sheet, also for slightly larger radii. -/
theorem mix_curve_mem {R : ℝ} (hd0 : FilledPole d) (hd : d ≤ 1 / 2) (hR : 0 < R) (hR1 : R < 1) {tF : Fin γ → Ici (filledDoublingA d)}
    {θF : Fin γ → ℝ} {θH : Fin β → ℝ} (hfar : ∀ j, filledDoublingA d + 7 ≤ (tF j).val) (j : Fin γ ⊕ Fin β)
    (x : MixA (Fin γ) (Fin β) j) :
    ∀ᶠ r in 𝓝[Ici R] R, filledDoublingA d ≤ (filledPhysicalRadialCurve
      (filledDoublingScale d (mixHeight d (fun j => (tF j).val) j)) (mixHeight d (fun j => (tF j).val) j, mixAngle θF θH j)
      (mixArg j x) r).1 := by
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hR1)] with r hr hr1
  have hr0 : 0 < r := hR.trans_le hr
  match j with
  | .inl j =>
    have h1 := (abs_le.mp (cut_height_abs_le (filledDoublingScale_pos hd0.le hd (tF j).property) hr0.le (tF j).val (θF j) x)).1
    have h2 := radius_div_le hr0 hr1 hd0 hd (tF j).property
    have h3 : filledDoublingA d - (tF j).val ≤ (filledPhysicalRadialCurve (filledDoublingScale d (tF j).val)
      ((tF j).val, θF j) x r).1 - (tF j).val := le_trans (by linarith [hfar j, mem_Iio.mp hr1]) h1
    exact (sub_le_sub_iff_right _).mp h3
  | .inr j => exact cutPoint_mem (filledDoublingScale_pos hd0.le hd le_rfl) hr0.le x

theorem FullCutLift.sheet_height {i : Fin γ} {θF : Fin γ → ℝ} {θH : Fin β → ℝ} {E : CircleMeanZeroC2Jet α → ℝ × ℝ → ℝ}
    (h : FullCutLift offsets fullAngle halfAngles hα hα1 δ g B n hd0 hd i (θF i) E) {k : ℕ} {f : CircleMeanZeroC2Jet α}
    (hθF : ∀ j, (θF j : AddCircle (2 * Real.pi)) = fullAngle d j)
    (hθH : ∀ j, (θH j : AddCircle (2 * Real.pi)) = halfAngles.angle d j)
    (hk : FullLiftHeightBound α δ (filledDoublingA d) (fullHeight offsets d i) (θF i)
      (filledDoublingScale d (fullHeight offsets d i)) (articleDoublingCutRadius offsets d)
      (filledDoublingScale d (fullHeight offsets d i) * stripRadius d (fullHeight offsets d i) k)
      (filledDoublingT d + 12) (E f) (B * cutLog offsets d ^ n * ‖f‖))
    (hκ : ∀ j, stripRadius d (mixHeight d (fullHeight offsets d) (κH := Fin β) j) k ≤ g / 4) :
    SheetHeightBound α δ (filledDoublingA d) (mixHeight d (fullHeight offsets d)) (mixAngle θF θH)
      (fun j => articleDoublingCutRadius offsets d / filledDoublingScale d (mixHeight d (fullHeight offsets d) j))
      (fun j => stripRadius d (mixHeight d (fullHeight offsets d) j) k) (filledDoublingT d + 12) (E f)
      (B * cutLog offsets d ^ n * ‖f‖) :=
  FullLiftHeightBound.sheet (i := .inl i) hk (filledDoublingScale_pos_all (FilledPole.of_pos hd0).le hd _) rfl hκ fun j hj =>
    match j with
    | .inl j => h.at_full_centres f j (fun e => hj (congrArg _ e.symm)) (θF j) (hθF j)
    | .inr j => h.at_half_centres f j (θH j) (hθH j)

theorem HalfCutLift.sheet_height {i : Fin β} {θF : Fin γ → ℝ} {θH : Fin β → ℝ} {E : HalfMeanZeroC2Jet α → ℝ × ℝ → ℝ}
    (h : HalfCutLift offsets fullAngle halfAngles hα hα1 δ g B n hd0 hd i (θH i) E) {k : ℕ} {f : HalfMeanZeroC2Jet α}
    (hθF : ∀ j, (θF j : AddCircle (2 * Real.pi)) = fullAngle d j)
    (hθH : ∀ j, (θH j : AddCircle (2 * Real.pi)) = halfAngles.angle d j)
    (hk : LiftHeightBound α δ (filledDoublingA d) (θH i) (filledDoublingScale d (filledDoublingA d))
      (articleDoublingCutRadius offsets d) (filledDoublingScale d (filledDoublingA d) * stripRadius d (filledDoublingA d) k)
      (filledDoublingT d + 12) (E f) (B * cutLog offsets d ^ n * ‖f‖))
    (hκ : ∀ j, stripRadius d (mixHeight d (fullHeight offsets d) (κH := Fin β) j) k ≤ g / 4) :
    SheetHeightBound α δ (filledDoublingA d) (mixHeight d (fullHeight offsets d)) (mixAngle θF θH)
      (fun j => articleDoublingCutRadius offsets d / filledDoublingScale d (mixHeight d (fullHeight offsets d) j))
      (fun j => stripRadius d (mixHeight d (fullHeight offsets d) j) k) (filledDoublingT d + 12) (E f)
      (B * cutLog offsets d ^ n * ‖f‖) :=
  LiftHeightBound.sheet (i := .inr i) hk (filledDoublingScale_pos_all (FilledPole.of_pos hd0).le hd _) rfl
    (by linarith [doublingA_le_T (FilledPole.of_pos hd0) hd]) rfl hκ fun j hj =>
    match j with
    | .inl j => h.at_full_centres f j (θF j) (hθF j)
    | .inr j => h.at_half_centres f j (fun e => hj (congrArg _ e.symm)) (θH j) (hθH j)

/-- **Superposition of monopoles and lifts**, on any sheet with full and half holes. The lifts enter only through their traces,
their regularity and the equation. The height norm of the solution is at most `8 C (γ+β) H ‖Y‖` if those of the monopoles and of the
lifts are at most `H` and `H ‖f‖`. -/
theorem mix_sheet_existence_of_lifts {γ β : ℕ} {α : ℝ≥0} {hα : 0 < (α : ℝ)} {hα1 : (α : ℝ) < 1} {δ g d : ℝ} (hp0 : FilledPole d)
    (hd : d ≤ 1 / 2) {θF : Fin γ → ℝ} {θH : Fin β → ℝ} {tF : Fin γ → Ici (filledDoublingA d)} {R D B1 ε : ℝ}
    (hδ : 0 < δ) (hδ1 : δ < 1) (hR : 0 < R) (hR1 : R < 1) (hg : 0 < g) (hg1 : g ≤ 1) (hRg : R ≤ g / 32)
    (hG : SheetGeometry g d tF θF θH) {pF : Fin γ → ℝ × ℝ → ℝ} {K : Fin γ → ℝ}
    (hF : ∀ i, IsFullMonopole α hp0 hd (tF i) (θF i) (g / 8) D B1 (pF i) (K i)) (hε : 0 ≤ ε)
    (hp : ∀ i j, MixTraces α d R (fun j => (tF j).val) θF θH j (mixPole hp0 hd hα hα1 hδ hδ1 hR hR1 θH pF i)
      (fun _ => mixGreen hp0 hd hα hα1 hδ hδ1 (R := R) tF θF θH pF K j i) (fun _ => if i = j then -1 else 0) ε)
    {EF : Fin γ → CircleMeanZeroC2Jet α → ℝ × ℝ → ℝ} {EH : Fin β → HalfMeanZeroC2Jet α → ℝ × ℝ → ℝ}
    (hlF : ∀ i, IsLinearOnSheet (filledDoublingA d) (EF i)) (hlH : ∀ i, IsLinearOnSheet (filledDoublingA d) (EH i))
    (hLT : ∀ i j (f : MixX (Fin γ) (Fin β) α i), MixTraces α d R (fun j => (tF j).val) θF θH j (mixLift EF EH i f) (mixOwn i j f)
      (mixOwnN hα hα1 i j f) (ε * ‖f‖))
    (hLR : ∀ i j (f : MixX (Fin γ) (Fin β) α i) x, RayDifferentiable d (mixHeight d (fun j => (tF j).val) j) (mixAngle θF θH j) R
      (mixArg j x) (mixLift EF EH i f))
    (hLP : ∀ i (f : MixX (Fin γ) (Fin β) α i), IsPuncturedField hp0.le hd (mixHeight d fun j => (tF j).val) (mixAngle θF θH)
      (fun j => R / filledDoublingScale d (mixHeight d (fun j => (tF j).val) j)) (mixLift EF EH i f) (fun _ => 0))
    (hLS : ∀ i (f : MixX (Fin γ) (Fin β) α i) j, ∀ σ ∈ mixSides j, SideTraceable (filledDoublingA d)
      (mixHeight d (fun j => (tF j).val) j) (mixAngle θF θH j) σ (R / filledDoublingScale d (mixHeight d (fun j => (tF j).val) j))
      (mixLift EF EH i f))
    (G : (Fin γ ⊕ Fin β → ℝ) ≃L[ℝ] (Fin γ ⊕ Fin β → ℝ)) {C : ℝ} (hC : 1 ≤ C)
    (hGe : ∀ b j, G b j = ∑ i, mixGreen hp0 hd hα hα1 hδ hδ1 (R := R) tF θF θH pF K j i * b i)
    (hGinv : ∀ m, ‖G.symm m‖ ≤ C * ‖m‖) (hsmall : C * (4 * (((γ + β : ℕ) : ℝ) * ε)) ≤ 1 / 2)
    (Y : ∀ j, MixV (Fin γ) (Fin β) α j) :
    ∃ u N, IsMixSheetSolution hα hα1 hp0 hd R (fun j => (tF j).val) θF θH G.symm
      (16 * C * ((1 + mixPConstant hα hα1) * C + 1) * (((γ + β : ℕ) : ℝ) * ε)) Y u N ∧
      ∀ (τ c Sh κ : Fin γ ⊕ Fin β → ℝ) (S H : ℝ), 0 ≤ H →
        (∀ i, SheetHeightBound α δ (filledDoublingA d) τ c Sh κ S (mixPole hp0 hd hα hα1 hδ hδ1 hR hR1 θH pF i) H) →
        (∀ i f, SheetHeightBound α δ (filledDoublingA d) τ c Sh κ S (mixLift EF EH i f) (H * ‖f‖)) →
        SheetHeightBound α δ (filledDoublingA d) τ c Sh κ S u (((γ + β : ℕ) : ℝ) * (8 * C) * H * ‖Y‖) := by
  have hcard : Fintype.card (Fin γ ⊕ Fin β) = γ + β := by simp
  have h := mixed_sheet_trace_problem hα hα1 (fun j => (tF j).val) θF θH
    (mixPole hp0 hd hα hα1 hδ hδ1 hR hR1 θH pF) EF EH
    (mixGreen hp0 hd hα hα1 hδ hδ1 (R := R) _ θF θH pF K) hε hC hp hLT
    (fun i j x => mixPole_rayDifferentiable _ hd hα hα1 hδ hδ1 hR hR1 hG hg hg1 hRg hF i j x) hLR hlF hlH
    (fun j x => mix_curve_mem hp0 hd hR hR1 hG.far j x) G hGe hGinv (by rw [hcard]; exact hsmall) Y
  refine h.elim fun b h => h.elim fun f h => h.elim fun N h => ⟨_, N, ⟨?_, h.1, fun j x => ?_, h.2.1, ?_, fun j σ hσ => ?_⟩,
    fun τ c Sh κ S H hH hpb hlb => ?_⟩
  · exact IsPuncturedField.superposition b _ (fun i => mixLift EF EH i (f i))
      (fun i => mixPole_isPuncturedField _ hd hα hα1 hδ hδ1 hR hR1 hF i) fun i => hLP i (f i)
  · have d1 := (rayConormal_sum Finset.univ b _ fun i =>
      mixPole_rayDifferentiable _ hd hα hα1 hδ hδ1 hR hR1 hG hg hg1 hRg hF i j x).1
    have d2 := (rayConormal_sum Finset.univ (fun _ => 1) (fun i => mixLift EF EH i (f i)) fun i => hLR i j (f i) x).1
    simp only [one_mul] at d2
    exact d1.add d2
  · have h3 := h.2.2.2.2
    rw [hcard] at h3
    exact h3
  · exact hG.traceable_superposition hp0 hd hR hR1 hg hg1 hRg b _ (fun i => mixLift EF EH i (f i))
      (fun i => mixPole_isPuncturedField _ hd hα hα1 hδ hδ1 hR hR1 hF i) (fun i => hLP i (f i)) j hσ
      (fun i => mixPole_sideTraceable _ hd hα hα1 hδ hδ1 hR hR1 hG hg hg1 hRg hF i j hσ) (fun i => hLS i (f i) j σ hσ)
  · refine ((SheetHeightBound.sum Finset.univ fun i => (hpb i).smul (b i)).add
      (SheetHeightBound.sum Finset.univ fun i => hlb i (f i))).mono ?_
    have hb := h.2.2.1
    have hf := h.2.2.2.1
    have h1 : ∑ i, |b i| * H ≤ ((γ + β : ℕ) : ℝ) * (4 * C * ‖Y‖ * H) := by
      refine (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ((norm_le_pi_norm b i).trans hb) hH).trans_eq ?_
      rw [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul]
    have h2 : ∑ i, H * ‖f i‖ ≤ ((γ + β : ℕ) : ℝ) * (H * (4 * C * ‖Y‖)) := by
      refine (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ((norm_le_pi_norm f i).trans hf) hH).trans_eq ?_
      rw [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul]
    exact (add_le_add h1 h2).trans_eq (by ring)

/-- Existence at one value of `d`, from the monopoles and the lifts. The height norm of the solution is at most
`8 C (γ+β) H ‖Y‖` if those of the monopoles and of the lifts are at most `H` and `H ‖f‖`. -/
theorem mix_sheet_existence_at {θF : Fin γ → ℝ} {θH : Fin β → ℝ} {tF : Fin γ → Ici (filledDoublingA d)} {R D B1 ε : ℝ}
    (hRe : R = articleDoublingCutRadius offsets d) (htF : ∀ j, (tF j).val = fullHeight offsets d j)
    (hδ : 0 < δ) (hδ1 : δ < 1) (hR : 0 < R) (hR1 : R < 1) (hg : 0 < g) (hg1 : g ≤ 1) (hRg : R ≤ g / 32)
    (hG : SheetGeometry g d tF θF θH) (hx : ∀ j, |offsets.shift d j| ≤ 1)
    (hang : ∀ i j : Fin β, i ≠ j → g ≤ dist (halfAngles.angle d i) (halfAngles.angle d j))
    (hθF : ∀ j, (θF j : AddCircle (2 * Real.pi)) = fullAngle d j)
    (hθH : ∀ j, (θH j : AddCircle (2 * Real.pi)) = halfAngles.angle d j)
    {pF : Fin γ → ℝ × ℝ → ℝ} {K : Fin γ → ℝ}
    (hF : ∀ i, IsFullMonopole α (FilledPole.of_pos hd0) hd (tF i) (θF i) (g / 8) D B1 (pF i) (K i)) (hε : 0 ≤ ε)
    (hp : ∀ i j, MixTraces α d R (fun j => (tF j).val) θF θH j (mixPole (FilledPole.of_pos hd0) hd hα hα1 hδ hδ1 hR hR1 θH pF i)
      (fun _ => mixGreen (FilledPole.of_pos hd0) hd hα hα1 hδ hδ1 (R := R) tF θF θH pF K j i) (fun _ => if i = j then -1 else 0) ε)
    {B2 B3 : ℝ} {n2 n3 : ℕ} {EF : Fin γ → CircleMeanZeroC2Jet α → ℝ × ℝ → ℝ} {EH : Fin β → HalfMeanZeroC2Jet α → ℝ × ℝ → ℝ}
    (hEF : ∀ i, FullCutLift offsets fullAngle halfAngles hα hα1 δ g B2 n2 hd0 hd i (θF i) (EF i))
    (hEH : ∀ i, HalfCutLift offsets fullAngle halfAngles hα hα1 δ g B3 n3 hd0 hd i (θH i) (EH i))
    (hB2 : B2 * R * cutLog offsets d ^ n2 ≤ ε) (hB3 : B3 * R * cutLog offsets d ^ n3 ≤ ε)
    (G : (Fin γ ⊕ Fin β → ℝ) ≃L[ℝ] (Fin γ ⊕ Fin β → ℝ)) {C : ℝ} (hC : 1 ≤ C)
    (hGe : ∀ b j, G b j = ∑ i, mixGreen (FilledPole.of_pos hd0) hd hα hα1 hδ hδ1 (R := R) tF θF θH pF K j i * b i)
    (hGinv : ∀ m, ‖G.symm m‖ ≤ C * ‖m‖) (hsmall : C * (4 * (((γ + β : ℕ) : ℝ) * ε)) ≤ 1 / 2)
    (Y : ∀ j, MixV (Fin γ) (Fin β) α j) :
    ∃ u N, IsMixSheetSolution hα hα1 (FilledPole.of_pos hd0) hd R (fun j => (tF j).val) θF θH G.symm
      (16 * C * ((1 + mixPConstant hα hα1) * C + 1) * (((γ + β : ℕ) : ℝ) * ε)) Y u N ∧
      ∀ (τ c Sh κ : Fin γ ⊕ Fin β → ℝ) (S H : ℝ), 0 ≤ H →
        (∀ i, SheetHeightBound α δ (filledDoublingA d) τ c Sh κ S (mixPole (FilledPole.of_pos hd0) hd hα hα1 hδ hδ1 hR hR1 θH pF i) H) →
        (∀ i f, SheetHeightBound α δ (filledDoublingA d) τ c Sh κ S (mixLift EF EH i f) (H * ‖f‖)) →
        SheetHeightBound α δ (filledDoublingA d) τ c Sh κ S u (((γ + β : ℕ) : ℝ) * (8 * C) * H * ‖Y‖) := by
  subst hRe
  have hts (j : Fin γ) : filledDoublingA d ≤ fullHeight offsets d j := (tF j).property.trans_eq (htF j)
  have htE : tF = fun j => ⟨fullHeight offsets d j, hts j⟩ := funext fun j => Subtype.ext (htF j)
  subst htE
  have hR8 : 8 * articleDoublingCutRadius offsets d < g := by linarith
  exact mix_sheet_existence_of_lifts (FilledPole.of_pos hd0) hd hδ hδ1 hR hR1 hg hg1 hRg hG hF hε hp
    (fun i => (hEF i).linear) (fun i => (hEH i).linear)
    (fun i j f => match i with
      | .inl i => (((hEF i).mixTraces hθF hθH hx hR hR1.le hR8 j f).mono
          (mul_le_mul_of_nonneg_right hB2 (norm_nonneg f)))
      | .inr i => (((hEH i).mixTraces (gap := g) hang (le_min hg1 le_rfl) hθF hθH hR hR8 j f).mono
          (mul_le_mul_of_nonneg_right hB3 (norm_nonneg f))))
    (fun i j f x => match i with
      | .inl i => (hEF i).rayDifferentiable hθF hθH hx hg1 hR hR8 j f x
      | .inr i => (hEH i).rayDifferentiable hθF hθH hx hg1 hR hR8 j f x)
    (fun i f => match i with
      | .inl i => (hEF i).isPuncturedField hδ hδ1 f
      | .inr i => (hEH i).isPuncturedField hδ hδ1 f)
    (fun i f j σ hσ => match i with
      | .inl i => (hEF i).sideTraceable hδ hδ1 htF hG hg hg1 hR hR1 hRg f j hσ
      | .inr i => (hEH i).sideTraceable hδ hδ1 hG hg hg1 hR hR1 hRg f j hσ)
    G hC hGe hGinv hsmall Y

end

theorem IsFullMonopole.mono {α : ℝ≥0} {d : ℝ} {hd0 : FilledPole d} {hd : d ≤ 1 / 2} {t : Ici (filledDoublingA d)}
    {c r0 D B B' K : ℝ} {p : ℝ × ℝ → ℝ} (h : IsFullMonopole α hd0 hd t c r0 D B p K) (hB : B ≤ B') :
    IsFullMonopole α hd0 hd t c r0 D B' p K := by
  have hm (S : ℝ) (hS : 0 < S) : B * (S * (1 + |Real.log S|) ^ 21) ≤ B' * (S * (1 + |Real.log S|) ^ 21) :=
    mul_le_mul_of_nonneg_right hB (by positivity)
  exact ⟨h.field, fun S h1 h2 h3 h4 => (h.own S h1 h2 h3 h4).mono (hm S h1),
    fun t1 θ1 S h1 h2 h3 h4 h5 h6 => (h.full t1 θ1 S h1 h2 h3 h4 h5 h6).mono (hm S h1),
    fun t1 θ1 S h1 h2 h3 h4 h5 h6 => (h.half t1 θ1 S h1 h2 h3 h4 h5 h6).mono (hm S h2)⟩

/-- The centres of the doubling have the position required above, for small `d`. -/
theorem sheetGeometry_of_centreGap {γ β : ℕ} {offsets : ExactDoublingCentreOffsets (Fin γ)}
    {fullAngle : ℝ → Fin γ → AddCircle (2 * Real.pi)} {halfAngles : ExactDoublingHalfCentreAngles β} {g d : ℝ}
    (h : CentreGap offsets fullAngle halfAngles g d) (hd0 : 0 < d) (hd3 : d ≤ 1 / 3) (hx : ∀ j, |offsets.shift d j| ≤ 1)
    {tF : Fin γ → Ici (filledDoublingA d)} (htF : ∀ j, (tF j).val = fullHeight offsets d j) {θF : Fin γ → ℝ} {θH : Fin β → ℝ}
    (hθF : ∀ j, (θF j : AddCircle (2 * Real.pi)) = fullAngle d j)
    (hθH : ∀ j, (θH j : AddCircle (2 * Real.pi)) = halfAngles.angle d j) : SheetGeometry g d tF θF θH := by
  have hlog : 1 ≤ Real.log (1 / d) := by
    rw [Real.le_log_iff_exp_le (by positivity), le_div_iff₀ hd0]
    nlinarith [Real.exp_one_lt_three]
  refine ⟨fun j => ?_, fun j => ?_, fun i j hij => ?_, fun i j => ?_, fun i j hij => ?_⟩
  · rw [htF]
    unfold fullHeight filledDoublingT
    linarith [(abs_le.mp (hx j)).1]
  · rw [htF]
    unfold fullHeight
    linarith [(abs_le.mp (hx j)).2]
  · rw [holeDist_eq_image]
    exact h.1 i j hij (θF i) (θF j) (hθF i) (hθF j) _ _
  · rw [holeDist_eq_image, htF]
    exact (h.2.2 i _).2
  · have h1 := h.2.1 i j hij (θH i) (θH j) (hθH i) (hθH j) 0 (-round ((θH j - θH i) / (2 * Real.pi)))
    have h2 := holeDist_eq_image 0 (θH i) (0, θH j)
    dsimp only at h2
    rw [sub_zero] at h2
    rw [← h2] at h1
    refine h1.trans (le_of_eq ?_)
    rw [dist_comm, dist_eq_norm, ← AddCircle.coe_sub, ← abs_wrap_eq_norm]
    unfold holeDist
    dsimp only
    rw [sub_zero, zero_pow two_ne_zero, zero_add, Real.sqrt_sq_eq_abs]

theorem sum_rate {b B R Y : ℝ} {m n : ℕ} (hb : b ≤ B) (hB : 0 ≤ B) (hR : 0 ≤ R) (hY : 1 ≤ Y) (hmn : m ≤ n) :
    b * R * Y ^ m ≤ B * (R * Y ^ n) := by
  rw [mul_assoc]
  exact rate_raise hb hB hR hY hmn

/-- The logarithm of the radius of a hole in the coordinates of the sheet. -/
theorem abs_log_scaled_radius_le {d t D R : ℝ} (hd0 : FilledPole d) (hd : d ≤ 1 / 2) (hR : 0 < R) (hD : 1 ≤ D)
    (hdY : 1 / |d| ≤ D * (1 + |Real.log R|)) (ha : filledDoublingA d ≤ t) (hT : t ≤ filledDoublingT d + 1) :
    |Real.log (R / filledDoublingScale d t)| ≤ (2 + 3 * Real.exp 1 * D ^ 10) * (1 + |Real.log R|) ^ 10 := by
  have hY : 1 ≤ 1 + |Real.log R| := le_add_of_nonneg_right (abs_nonneg _)
  have h1 := filledDoublingScale_ge_half hd0.le hd ha
  have hk : 0 < filledDoublingScale d t := by linarith
  have h2 : filledDoublingScale d t ≤ 3 * Real.exp 1 * (D * (1 + |Real.log R|)) ^ 10 :=
    (scale_le_centreScale d t).trans (centreScale_le hd0 hd zero_le_one hD hY hdY ha hT)
  have h3 := Real.log_le_sub_one_of_pos hk
  have h4 := Real.log_le_sub_one_of_pos (inv_pos.mpr hk)
  rw [Real.log_inv] at h4
  have h5 : (filledDoublingScale d t)⁻¹ ≤ 2 := by rw [inv_le_comm₀ hk (by norm_num)]; linarith
  have h6 : |Real.log (filledDoublingScale d t)| ≤ 1 + filledDoublingScale d t := abs_le.mpr ⟨by linarith, by linarith⟩
  have h7 : 1 + |Real.log R| ≤ (1 + |Real.log R|) ^ 10 := le_self_pow₀ hY (by norm_num)
  rw [Real.log_div hR.ne' hk.ne']
  refine (abs_sub _ _).trans ?_
  rw [mul_pow] at h2
  have e : (2 + 3 * Real.exp 1 * D ^ 10) * (1 + |Real.log R|) ^ 10 =
    2 * (1 + |Real.log R|) ^ 10 + 3 * Real.exp 1 * (D ^ 10 * (1 + |Real.log R|) ^ 10) := by ring
  rw [e]
  linarith

set_option maxHeartbeats 1600000 in
/-- **lem:sheet, existence with the height norm for the doubling.** The solution of `doubling_sheet_existence`; moreover its height
norm on the sheet with all holes is at most `C B Y^n ‖Y‖`, `Y = 1 + |log R|`, for the common radii `stripRadius d (τ j) k`, with
any `k` such that `Bₛ Y^{nₛ} ≤ e^{5k} ≤ Eₛ Y^{eₛ}`. The constants do not depend on `d`. Relative to the interfaces for the centres. -/
theorem doubling_sheet_existence_height {γ β : ℕ} (offsets : ExactDoublingCentreOffsets (Fin γ))
    (fullAngle : ℝ → Fin γ → AddCircle (2 * Real.pi)) (halfAngles : ExactDoublingHalfCentreAngles β)
    (hA : 0 < γ → ∃ A : ExactDoublingFullCentreAngles γ, A.angle = fullAngle) {α : ℝ≥0} (hα : 0 < (α : ℝ))
    (hα1 : (α : ℝ) < 1) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) :
    ∃ (Bs : ℝ) (ns : ℕ), 1 ≤ Bs ∧ ∀ {Es : ℝ}, 1 ≤ Es → ∀ es : ℕ, ∃ (g D B : ℝ) (n : ℕ), 0 < g ∧ 0 < D ∧ 0 ≤ B ∧ ∀ᶠ d : ℝ in 𝓝[>] (0 : ℝ), ∃ (hd0 : 0 < d) (hd : d ≤ 1 / 2)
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
              ∀ k : ℕ, Bs * cutLog offsets d ^ ns ≤ Real.exp (5 * k) → Real.exp (5 * k) ≤ Es * cutLog offsets d ^ es →
                SheetHeightBound α δ (filledDoublingA d) (mixHeight d fun j => (tF j).val) (mixAngle θF θH)
                  (fun j => articleDoublingCutRadius offsets d / filledDoublingScale d (mixHeight d (fun j => (tF j).val) j))
                  (fun j => stripRadius d (mixHeight d (fun j => (tF j).val) j) k) (filledDoublingT d + 12) u
                  (C * B * cutLog offsets d ^ n * ‖Y‖) := by
  refine (exists_centreGap offsets fullAngle halfAngles hA).elim fun g hg => ?_
  refine (half_to_half_small_d offsets halfAngles).elim fun _ h0 => h0.elim fun D0 h0 => ?_
  have hD1 : 1 ≤ max 1 D0 := le_max_left _ _
  have h8g : 0 ≤ 8 / g := div_nonneg (by norm_num) hg.1.le
  refine (halfPole_sheet_height hα hα1 hδ hδ1 hD1 hg.1 hg.2.1).elim fun Bp hp => hp.elim fun np hp => ?_
  refine (doubling_full_lifts_at offsets fullAngle halfAngles hA hα hα1 hδ hδ1 hg.1 hg.2.1 hg.2.2).elim fun Bq hq =>
    hq.elim fun nq hq => ?_
  refine (doubling_half_lifts_at offsets fullAngle halfAngles hA hα hα1 hδ hδ1 hg.1 hg.2.1 hg.2.2).elim fun Br hr =>
    hr.elim fun nr hr => ?_
  have hp0 := hp.1
  have hq0 := hq.1
  have hr0 := hr.1
  refine ⟨Bp + Bq + Br + 8 / g, np + nq + nr, by linarith, fun {Es} hEs es => ?_⟩
  refine (hp.2 hEs es).elim fun B6 h6 => h6.elim fun n6 h6 => ?_
  refine (exists_fullPole_source hα hα1 hδ hδ1 (r0 := g / 8) (by linarith [hg.1]) (by linarith [hg.2.1]) 1
    (zero_le_one.trans hD1)).elim fun B1 h1 => h1.elim fun B0 h1 => ?_
  refine (fullPoleField_sheet_height hα hα1 hδ hδ1 (r0 := g / 8) (g := g) (by linarith [hg.1]) (by linarith [hg.2.1]) hg.2.1
    (by linarith [hg.1]) (zero_le_one.trans hD1) h1.2.1).elim fun B7 h7 => ?_
  refine (boundaryMonopole_full_traces hα hα1 (L := 1) hδ hδ1 hD1 zero_le_one).elim fun B2 h2 => ?_
  refine (monopole_neumannTraces hα hα1 hδ hδ1 hg.1 hD1).elim fun B3 h3 => ?_
  refine (hq.2 hEs es).elim fun B4 h4 =>
    h4.elim fun n4 h4 => ?_
  refine (hr.2 hEs es).elim fun B5 h5 =>
    h5.elim fun n5 h5 => ?_
  have p1 := h1.1
  have p2 := h2.1
  have p3 := h3.1
  have p4 := h4.1
  have p5 := h5.1
  have p6 := h6.1
  have p7 := h7.1
  obtain ⟨P, hPd⟩ : ∃ P, P = 2 + 3 * Real.exp 1 * max 1 D0 ^ 10 := ⟨_, rfl⟩
  obtain ⟨Q, hQd⟩ : ∃ Q, Q = 3 * Real.exp 1 * max 1 D0 ^ 10 * Es := ⟨_, rfl⟩
  have hP0 : 0 ≤ P := by rw [hPd]; positivity
  have hQ0 : 0 ≤ Q := by rw [hQd]; positivity
  obtain ⟨H, hHd⟩ : ∃ H, H = B4 + B5 + B6 * (1 + P) + B7 * (Q ^ 3 + P + 1) := ⟨_, rfl⟩
  have hH0 : 0 ≤ H := by rw [hHd]; positivity
  have hBH : 0 ≤ ((γ + β : ℕ) : ℝ) * 8 * H := by positivity
  refine ⟨g, max 1 D0, B1 + B2 + B3 + B4 + B5 + ((γ + β : ℕ) : ℝ) * 8 * H, n4 + n5 + 47 + n6 + 3 * (10 + es), hg.1,
    zero_lt_one.trans_le hD1, by positivity, ?_⟩
  refine (h4.2.and (h5.2.and (h0.2.2.and (hg.2.2.and ((exact_doubling_centres_eventually_unit_bounded offsets).and
    (offsets.waistScale_pos.and ((exact_doubling_cut_radius_eventually_lt offsets (ε := g / 16) (by linarith [hg.1])).and
      (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 3 by norm_num))))))))).mono fun d hev => ?_
  have e4 := hev.1
  have e5 := hev.2.1
  have hpole := hev.2.2.1.2.2.1
  have hgap := hev.2.2.2.1
  have hx := hev.2.2.2.2.1
  have hR : 0 < articleDoublingCutRadius offsets d := realizationArticleCutRadius_pos hev.2.2.2.2.2.1
  have hRg := hev.2.2.2.2.2.2.1
  have hd3 := hev.2.2.2.2.2.2.2
  have hd0 : 0 < d := hd3.1
  have hd : d ≤ 1 / 2 := by linarith [hd3.2]
  have hg1 := hg.2.1
  have hR1 : articleDoublingCutRadius offsets d < 1 := by linarith
  have hY := one_le_cutLog offsets d
  have hdY : 1 / |d| ≤ max 1 D0 * (1 + |Real.log (articleDoublingCutRadius offsets d)|) := by
    rw [abs_of_pos hd0]
    exact hpole.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (zero_le_one.trans hY))
  have hB : 0 ≤ B1 + B2 + B3 + B4 + B5 + ((γ + β : ℕ) : ℝ) * 8 * H := by positivity
  refine ⟨hd0, hd, hR, hR1, fun tF θF θH htF hθF hθH => ?_⟩
  have hG := sheetGeometry_of_centreGap hgap hd0 hd3.2.le hx htF hθF hθH
  have hang (i j : Fin β) (hij : i ≠ j) : g ≤ dist (halfAngles.angle d i) (halfAngles.angle d j) := by
    rw [← hθH, ← hθH]
    exact hG.half_half i j hij
  have hpF (i : Fin γ) := h1.2.2 (FilledPole.of_pos hd0) hd (tF i) (θF i) (by linarith [hG.far i]) (hG.top i)
  choose Gs K hGs hK using hpF
  let pF (i : Fin γ) : ℝ × ℝ → ℝ :=
    fullPoleField (FilledPole.of_pos hd0) hd hα hα1 hδ hδ1 (g / 8) (tF i).val (θF i) (Gs i)
  have hKB (i : Fin γ) : IsFullMonopole α (FilledPole.of_pos hd0) hd (tF i) (θF i) (g / 8) (max 1 D0)
      (B1 + B2 + B3 + B4 + B5 + ((γ + β : ℕ) : ℝ) * 8 * H) (pF i) (K i) := (hK i).mono (by linarith)
  refine ⟨hG, pF, K, hKB, fun G C hC hGe hGinv hsmall Y => ?_⟩
  refine e4.elim fun _ e4 => e4.elim fun _ e4 => ?_
  refine e5.elim fun _ e5 => e5.elim fun _ e5 => ?_
  choose EF hEF' using fun i => e4 i (θF i) (hθF i)
  have hEF := fun i => (hEF' i).1
  choose EH hEH' using fun i => e5 i (θH i) (hθH i)
  have hEH := fun i => (hEH' i).1
  refine (mix_sheet_existence_at rfl htF hδ hδ1 hR hR1 hg.1 hg1 (by linarith) hG hx hang hθF hθH hKB (by positivity)
    (mixPole_traces _ hd hα hα1 hδ hδ1 hR hR1 hG hg.1 hg1 (by linarith) hdY hKB
      (rate_raise le_rfl hB hR.le hY (by omega))
      (fun i j => (h2.2 _ hd (θH i) (tF j) (θF j) (hG.far j) (hG.top j) hR hR1 hdY).mono
        (rate_raise (by linarith) hB hR.le hY (by omega)))
      (fun i j => (h3.2 _ hd (halfAngles.angle d) hang θH hθH hR hR1 (by linarith) hdY i j).mono
        (rate_raise (by linarith) hB hR.le hY (by omega))))
    hEF hEH (sum_rate (by linarith) hB hR.le hY (by omega)) (sum_rate (by linarith) hB hR.le hY (by omega)) G hC hGe hGinv
    hsmall Y).imp fun u => Exists.imp fun N hu => ⟨hu.1, fun k hk1 hk2 => ?_⟩
  have hY0 : 0 ≤ cutLog offsets d := zero_le_one.trans hY
  have hadm {b : ℝ} {m : ℕ} (hb0 : 0 ≤ b) (hb : b ≤ Bp + Bq + Br + 8 / g) (hm : m ≤ np + nq + nr) :
      b * cutLog offsets d ^ m ≤ Real.exp (5 * k) :=
    (mul_le_mul hb (pow_le_pow_right₀ hY hm) (pow_nonneg hY0 _) (hb0.trans hb)).trans hk1
  have hkg : 8 / g ≤ Real.exp (5 * k) := by
    have h := hadm (m := 0) h8g (by linarith) (Nat.zero_le _)
    rwa [pow_zero, mul_one] at h
  have hκ8 (t : ℝ) : stripRadius d t k ≤ g / 8 :=
    (stripRadius_le (div_pos (by norm_num) hg.1) hkg).trans_eq (inv_div _ _)
  have hκ4 (t : ℝ) : stripRadius d t k ≤ g / 4 := (hκ8 t).trans (by linarith [hg.1])
  have hτa (j) : filledDoublingA d ≤ mixHeight d (fun j => (tF j).val) (κH := Fin β) j := by
    match j with
    | .inl j => exact (tF j).property
    | .inr j => exact le_rfl
  have hτT (j) : mixHeight d (fun j => (tF j).val) (κH := Fin β) j ≤ filledDoublingT d + 1 := by
    match j with
    | .inl j => exact hG.top j
    | .inr j =>
      have := doublingA_le_T (FilledPole.of_pos hd0) hd
      change filledDoublingA d ≤ _
      linarith
  have hSh (j) : 0 < articleDoublingCutRadius offsets d / filledDoublingScale d (mixHeight d (fun j => (tF j).val) (κH := Fin β) j) :=
    div_pos hR (filledDoublingScale_pos_all (FilledPole.of_pos hd0).le hd _)
  have hlogS (j) : |Real.log (articleDoublingCutRadius offsets d /
      filledDoublingScale d (mixHeight d (fun j => (tF j).val) (κH := Fin β) j))| ≤ P * cutLog offsets d ^ 10 :=
    hPd ▸ abs_log_scaled_radius_le (FilledPole.of_pos hd0) hd hR hD1 hdY (hτa j) (hτT j)
  have hinv (j) : (stripRadius d (mixHeight d (fun j => (tF j).val) (κH := Fin β) j) k)⁻¹ ≤ Q * cutLog offsets d ^ (10 + es) :=
    hQd ▸ stripRadius_inv_le (FilledPole.of_pos hd0) hd hD1 hY hdY (hτa j) (hτT j) hk2
  have hup {b x : ℝ} {m : ℕ} (hb0 : 0 ≤ b) (hb : b ≤ H) (hm : m ≤ n4 + n5 + 47 + n6 + 3 * (10 + es))
      (hx : x ≤ b * cutLog offsets d ^ m) : x ≤ H * cutLog offsets d ^ (n4 + n5 + 47 + n6 + 3 * (10 + es)) :=
    hx.trans (mul_le_mul hb (pow_le_pow_right₀ hY hm) (pow_nonneg hY0 _) hH0)
  have q6 : 0 ≤ B6 * (1 + P) := by positivity
  have q7 : 0 ≤ B7 * (Q ^ 3 + P + 1) := by positivity
  have hpw {m m' : ℕ} (hm : m ≤ m') : cutLog offsets d ^ m ≤ cutLog offsets d ^ m' := pow_le_pow_right₀ hY hm
  have hres := hu.2 (mixHeight d fun j => (tF j).val) (mixAngle θF θH)
    (fun j => articleDoublingCutRadius offsets d / filledDoublingScale d (mixHeight d (fun j => (tF j).val) j))
    (fun j => stripRadius d (mixHeight d (fun j => (tF j).val) j) k) (filledDoublingT d + 12)
    (H * cutLog offsets d ^ (n4 + n5 + 47 + n6 + 3 * (10 + es))) (mul_nonneg hH0 (pow_nonneg hY0 _)) (fun i => ?_) (fun i f => ?_)
  · refine hres.mono ?_
    have hCY : 0 ≤ C * cutLog offsets d ^ (n4 + n5 + 47 + n6 + 3 * (10 + es)) * ‖Y‖ := by positivity
    have h9 := mul_le_mul_of_nonneg_right (by linarith : ((γ + β : ℕ) : ℝ) * 8 * H ≤
      B1 + B2 + B3 + B4 + B5 + ((γ + β : ℕ) : ℝ) * 8 * H) hCY
    refine le_trans (le_of_eq ?_) (h9.trans (le_of_eq ?_)) <;> ring
  · match i with
    | .inl i =>
      refine (h7.2 (FilledPole.of_pos hd0) hd (mixHeight d fun j => (tF j).val) (mixAngle θF θH) _ _ hτa hτT
        (fun i j hij p => hG.centre_gap hij p) (fun j => hκ4 _) hdY (.inl i)
        (by have := hG.far i; change 2 * (g / 8) < (tF i).val - _; linarith) (stripRadius_pos _ _ _) (hκ8 _) (hSh _)
        (Gs i) (hGs i)).mono ?_
      refine hup (b := B7 * (Q ^ 3 + P + 1)) (m := 3 * (10 + es) + 11) q7 (by rw [hHd]; linarith) (by omega) ?_
      have s1 : ((stripRadius d (mixHeight d (fun j => (tF j).val) (κH := Fin β) (.inl i)) k)⁻¹) ^ 3 ≤
          Q ^ 3 * cutLog offsets d ^ (3 * (10 + es) + 11) := by
        refine (pow_le_pow_left₀ (inv_pos.mpr (stripRadius_pos _ _ _)).le (hinv (.inl i)) 3).trans ?_
        rw [mul_pow, ← pow_mul]
        exact mul_le_mul_of_nonneg_left (hpw (by omega)) (by positivity)
      have s2 := (hlogS (.inl i)).trans (mul_le_mul_of_nonneg_left (hpw (by omega : 10 ≤ 3 * (10 + es) + 11)) hP0)
      have s3 := hpw (by omega : 11 ≤ 3 * (10 + es) + 11)
      refine (mul_le_mul_of_nonneg_left (add_le_add (add_le_add s1 s2) s3) p7).trans_eq ?_
      ring
    | .inr i =>
      refine (h6.2 (FilledPole.of_pos hd0) hd (mixHeight d fun j => (tF j).val) (mixAngle θF θH) _ hτa hτT
        (fun i j hij p => hG.centre_gap hij p) hR hR1.le hdY (.inr i) rfl (hSh _) k (hadm (by linarith) (by linarith) (by omega)) hk2
        _ rfl (fun j => hκ4 _)).mono ?_
      refine hup (b := B6 * (1 + P)) (m := n6 + 10) q6 (by rw [hHd]; linarith) (by omega) ?_
      have s2 := (hlogS (.inr i)).trans (mul_le_mul_of_nonneg_left (hpw (by omega : 10 ≤ n6 + 10)) hP0)
      refine (mul_le_mul_of_nonneg_left (add_le_add (hpw (by omega : n6 ≤ n6 + 10)) s2) (zero_le_one.trans p6)).trans_eq ?_
      ring
  · have hτe : (fun j => (tF j).val) = fullHeight offsets d := funext htF
    rw [hτe]
    match i with
    | .inl i =>
      refine ((hEF i).sheet_height hθF hθH ((hEF' i).2 f k (hadm (by linarith) (by linarith) (by omega)) hk2)
        (fun j => hκ4 _)).mono (mul_le_mul_of_nonneg_right ?_ (norm_nonneg f))
      exact hup (m := n4) p4 (by rw [hHd]; linarith) (by omega) le_rfl
    | .inr i =>
      refine ((hEH i).sheet_height hθF hθH ((hEH' i).2 f k (hadm (by linarith) (by linarith) (by omega)) hk2)
        (fun j => hκ4 _)).mono (mul_le_mul_of_nonneg_right ?_ (norm_nonneg f))
      exact hup (m := n5) p5 (by rw [hHd]; linarith) (by omega) le_rfl


end Steklov.Realization.Analytic
