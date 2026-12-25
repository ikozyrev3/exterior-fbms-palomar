module

public import SteklovLean.Realization.Analytic.MixedNormalizedSource
public import SteklovLean.Realization.Analytic.StackingSheetMatrix

@[expose] public section

/-! lem:sheet for the sheets of the stacking: all holes are half holes and `c = 4/5`, `d = -7/25` is fixed. The statement holds for
every family of half centres with a given gap and all small `R`. No interface `ExactDoubling*` is used. -/

noncomputable section
open scoped NNReal Topology
namespace Steklov.Realization.Analytic
open Holder Neck Set Filter
local instance localInstance_67f2dbc3_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

section
variable {β : ℕ} {α : ℝ≥0} {hα : 0 < (α : ℝ)} {hα1 : (α : ℝ) < 1} {δ gap B : ℝ} {n : ℕ} {d : ℝ} {hd0 : FilledPole d}
  {hd : d ≤ 1 / 2} {R : ℝ} {i : Fin β} {θH : Fin β → ℝ} {E : HalfMeanZeroC2Jet α → ℝ × ℝ → ℝ}
  {tF : Fin 0 → Ici (filledDoublingA d)} {θF : Fin 0 → ℝ}

theorem halfSheetGeometry (hgap : 0 < gap)
    (hang : ∀ i j, i ≠ j → gap ≤ dist (θH i : AddCircle (2 * Real.pi)) (θH j : AddCircle (2 * Real.pi))) :
    SheetGeometry (min 1 gap) d tF θF θH :=
  ⟨fun j => j.elim0, fun j => j.elim0, fun i => i.elim0, fun i => i.elim0, fun i j hij => (min_le_right _ _).trans (hang i j hij)⟩

theorem HalfCentresCutLift.isPuncturedField
    (h : HalfCentresCutLift (fun j => (θH j : AddCircle (2 * Real.pi))) hα hα1 δ (min 1 gap) B n hd0 hd R i (θH i) E)
    (hδ : 0 < δ) (hδ1 : δ < 1) (f : HalfMeanZeroC2Jet α) :
    IsPuncturedField hd0.le hd (mixHeight d fun j => (tF j).val) (mixAngle θF θH)
      (fun j => R / filledDoublingScale d (mixHeight d (fun j => (tF j).val) j)) (E f) (fun _ => 0) := by
  obtain ⟨κ, -, -, -, -, -, c, w, -, hu, hw⟩ := h.height f
  exact (isPuncturedField_of_lift hd0 hd hδ hδ1.le (h.homogeneous f) (h.regular f) (h.periodic f) hu hw).of_unit
    (.inr i) rfl rfl le_rfl

theorem HalfCentresCutLift.sideTraceable
    (h : HalfCentresCutLift (fun j => (θH j : AddCircle (2 * Real.pi))) hα hα1 δ (min 1 gap) B n hd0 hd R i (θH i) E)
    (hδ : 0 < δ) (hδ1 : δ < 1) (hG : SheetGeometry (min 1 gap) d tF θF θH) (hg : 0 < min 1 gap) (hR : 0 < R) (hR1 : R < 1)
    (hRg : R ≤ min 1 gap / 32) (f : HalfMeanZeroC2Jet α) (j : Fin 0 ⊕ Fin β) {σ : ℝ} (hσ : σ ∈ mixSides j) :
    SideTraceable (filledDoublingA d) (mixHeight d (fun j => (tF j).val) j) (mixAngle θF θH j) σ
      (R / filledDoublingScale d (mixHeight d (fun j => (tF j).val) j)) (E f) := by
  have hg1 : min 1 gap ≤ 1 := min_le_left _ _
  obtain ⟨κ, h1, h2, -, h3, -, c, w, -, hu, hw⟩ := h.height f
  have hfield := isPuncturedField_of_lift hd0 hd hδ hδ1.le (h.homogeneous f) (h.regular f) (h.periodic f) hu hw
  by_cases hij : Sum.inr i = j
  · subst hij
    have e : σ = 1 := Finset.mem_singleton.mp hσ
    subst e
    have hk2 := filledDoublingScale_ge_half hd0.le hd (le_refl (filledDoublingA d))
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
  · exact hG.traceable_other hd0 hd hR hR1 hg hg1 hRg hij le_rfl hfield hσ

theorem HalfCentresCutLift.sheet_height {M : ℝ}
    (h : HalfCentresCutLift (fun j => (θH j : AddCircle (2 * Real.pi))) hα hα1 δ (min 1 gap) B n hd0 hd R i (θH i) E) {k : ℕ}
    {f : HalfMeanZeroC2Jet α} (hM : M = B * (1 + |Real.log R|) ^ n * ‖f‖)
    (hk : LiftHeightBound α δ (filledDoublingA d) (θH i) (filledDoublingScale d (filledDoublingA d)) R
      (filledDoublingScale d (filledDoublingA d) * stripRadius d (filledDoublingA d) k) (filledDoublingT d + 12) (E f) M)
    (hκ : ∀ t, stripRadius d t k ≤ min 1 gap / 4) :
    SheetHeightBound α δ (filledDoublingA d) (mixHeight d fun j => (tF j).val) (mixAngle θF θH)
      (fun j => R / filledDoublingScale d (mixHeight d (fun j => (tF j).val) j))
      (fun j => stripRadius d (mixHeight d (fun j => (tF j).val) j) k) (filledDoublingT d + 12) (E f) M :=
  LiftHeightBound.sheet (i := .inr i) hk (filledDoublingScale_pos_all hd0.le hd _) rfl
    (by linarith [doublingA_le_T hd0 hd]) rfl (fun _ => hκ _) fun j hj =>
    match j with
    | .inl j => j.elim0
    | .inr j => hM ▸ h.at_half_centres f j (fun e => hj (congrArg _ e.symm)) (θH j) rfl
end

set_option maxHeartbeats 1600000 in
/-- **lem:sheet, existence for a sheet with `β` half holes and no full hole**, for all parameters `d` and radii `R ≤ R₀` with
`1/|d| ≤ D (1 + |log R|)` and all centres with gap at least `gap`, if the matrix `𝒢` of the monopoles has inverse at most `C`. -/
theorem half_centres_sheet_existence {α : ℝ≥0} (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) {δ gap D : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1)
    (hgap : 0 < gap) (hD : 1 ≤ D) (β : ℕ) :
    ∃ (Bs : ℝ) (ns : ℕ), 1 ≤ Bs ∧ ∀ {Es : ℝ}, 1 ≤ Es → ∀ es : ℕ,
    ∃ (B : ℝ) (n : ℕ) (R0 : ℝ), 0 ≤ B ∧ 0 < R0 ∧ R0 ≤ min 1 gap / 32 ∧ ∀ {d : ℝ} (hd0 : FilledPole d) (hd : d ≤ 1 / 2)
      (θH : Fin β → ℝ), (∀ i j, i ≠ j → gap ≤ dist (θH i : AddCircle (2 * Real.pi)) (θH j : AddCircle (2 * Real.pi))) →
      ∀ {R : ℝ}, 0 < R → R ≤ R0 → 1 / |d| ≤ D * (1 + |Real.log R|) →
      ∀ (tF : Fin 0 → Ici (filledDoublingA d)) (θF : Fin 0 → ℝ) (pF : Fin 0 → ℝ × ℝ → ℝ) (K : Fin 0 → ℝ)
        (G : (Fin 0 ⊕ Fin β → ℝ) ≃L[ℝ] (Fin 0 ⊕ Fin β → ℝ)) (C : ℝ), 1 ≤ C →
        (∀ b j, G b j = ∑ i, mixGreen hd0 hd hα hα1 hδ hδ1 (R := R) tF θF θH pF K j i * b i) → (∀ m, ‖G.symm m‖ ≤ C * ‖m‖) →
        C * (4 * (((0 + β : ℕ) : ℝ) * (B * (R * (1 + |Real.log R|) ^ n)))) ≤ 1 / 2 →
        ∀ Y : ∀ j, MixV (Fin 0) (Fin β) α j, ∃ u N,
          IsMixSheetSolution hα hα1 hd0 hd R (fun j => (tF j).val) θF θH G.symm
            (16 * C * ((1 + mixPConstant hα hα1) * C + 1) * (((0 + β : ℕ) : ℝ) * (B * (R * (1 + |Real.log R|) ^ n)))) Y u N ∧
          ∀ k : ℕ, Bs * (1 + |Real.log R|) ^ ns ≤ Real.exp (5 * k) → Real.exp (5 * k) ≤ Es * (1 + |Real.log R|) ^ es →
            SheetHeightBound α δ (filledDoublingA d) (mixHeight d fun j => (tF j).val) (mixAngle θF θH)
              (fun j => R / filledDoublingScale d (mixHeight d (fun j => (tF j).val) j))
              (fun j => stripRadius d (mixHeight d (fun j => (tF j).val) j) k) (filledDoublingT d + 12) u
              (C * B * (1 + |Real.log R|) ^ n * ‖Y‖) := by
  have hg : 0 < min 1 gap := lt_min one_pos hgap
  have hg1 : min 1 gap ≤ 1 := min_le_left _ _
  have h8g : 0 ≤ 8 / min 1 gap := (div_pos (by norm_num) hg).le
  refine (halfPole_sheet_height hα hα1 hδ hδ1 hD hg hg1).elim fun Bp hp => hp.elim fun np hp => ?_
  refine (half_centres_lifts_at hα hα1 hδ hδ1 hgap hD).elim fun Br hr => hr.elim fun nr hr => ?_
  have hp0 := hp.1
  have hr0 := hr.1
  refine ⟨Bp + Br + 8 / min 1 gap, np + nr, by linarith, fun {Es} hEs es => ?_⟩
  refine (hp.2 hEs es).elim fun B6 h6 => h6.elim fun n6 h6 => ?_
  refine (hr.2 hEs es).elim fun B5 h5 => h5.elim fun n5 h5 => h5.elim fun R5 h5 => ?_
  refine (monopole_neumannTraces hα hα1 hδ hδ1 hgap hD).elim fun B3 h3 => ?_
  have p3 := h3.1
  have p5 := h5.1
  have p6 := h6.1
  obtain ⟨P, hPd⟩ : ∃ P, P = 2 + 3 * Real.exp 1 * D ^ 10 := ⟨_, rfl⟩
  have hP0 : 0 ≤ P := by rw [hPd]; positivity
  obtain ⟨H, hHd⟩ : ∃ H, H = B5 + B6 * (1 + P) := ⟨_, rfl⟩
  have q6 : 0 ≤ B6 * (1 + P) := by positivity
  have hH0 : 0 ≤ H := by rw [hHd]; positivity
  have hBH : 0 ≤ ((0 + β : ℕ) : ℝ) * 8 * H := by positivity
  refine ⟨B3 + B5 + ((0 + β : ℕ) : ℝ) * 8 * H, n5 + 47 + n6 + 10, min R5 (min 1 gap / 32), by positivity,
    lt_min h5.2.1 (by positivity), min_le_right _ _, ?_⟩
  intro d hd0 hd θH hang R hR hRR hdY tF θF pF K G C hC hGe hGinv hsmall Y
  have hR5 : R ≤ R5 := hRR.trans (min_le_left _ _)
  have hRg : R ≤ min 1 gap / 32 := hRR.trans (min_le_right _ _)
  have hR1 : R < 1 := by linarith
  have hgg : min 1 gap ≤ gap := min_le_right _ _
  have hY : 1 ≤ 1 + |Real.log R| := le_add_of_nonneg_right (abs_nonneg _)
  have hY0 : 0 ≤ 1 + |Real.log R| := zero_le_one.trans hY
  have hB : 0 ≤ B3 + B5 + ((0 + β : ℕ) : ℝ) * 8 * H := by positivity
  have hG : SheetGeometry (min 1 gap) d tF θF θH := halfSheetGeometry hgap hang
  have hlift := h5.2.2 (fun j => (θH j : AddCircle (2 * Real.pi))) hang hd0 hd R hR hR5 hdY
  choose EH hEH' using fun i => hlift i (θH i) rfl
  have hEH := fun i => (hEH' i).1
  let EF : Fin 0 → CircleMeanZeroC2Jet α → ℝ × ℝ → ℝ := fun i => i.elim0
  have hF : ∀ i, IsFullMonopole α hd0 hd (tF i) (θF i) (min 1 gap / 8) 0 0 (pF i) (K i) := fun i => i.elim0
  refine (mix_sheet_existence_of_lifts (EF := EF) (EH := EH) hd0 hd hδ hδ1 hR hR1 hg hg1 hRg hG hF (by positivity)
    (mixPole_traces _ hd hα hα1 hδ hδ1 hR hR1 hG hg hg1 hRg hdY
      (fun i => i.elim0 : ∀ i, IsFullMonopole α hd0 hd (tF i) (θF i) (min 1 gap / 8) D 0 (pF i) (K i))
      (by rw [zero_mul]; positivity) (fun _ j => j.elim0)
      (fun i j => (h3.2 hd0 hd (fun j => (θH j : AddCircle (2 * Real.pi))) hang θH (fun _ => rfl) hR hR1 (by linarith) hdY i j).mono
        (rate_raise (by linarith) hB hR.le hY (by omega))))
    (fun i => i.elim0) (fun i => (hEH i).linear) (fun i j f => ?_) (fun i j f x => ?_) (fun i f => ?_) (fun i f j σ hσ => ?_)
    G hC hGe hGinv hsmall Y).imp fun u => Exists.imp fun N hu => ⟨hu.1, fun k hk1 hk2 => ?_⟩
  · match i, j with
    | .inl i, _ => exact i.elim0
    | _, .inl j => exact j.elim0
    | .inr i, .inr j =>
      refine MixTraces.mono (HalfCutNeumannTraces.mix (lift_neumannTraces (hEH i) hang (fun _ => rfl) hR (by linarith) j f)) ?_
      exact mul_le_mul_of_nonneg_right (sum_rate (by linarith) hB hR.le hY (by omega)) (norm_nonneg f)
  · match i, j with
    | .inl i, _ => exact i.elim0
    | _, .inl j => exact j.elim0
    | .inr i, .inr j => exact lift_cutDifferentiable (hEH i) (fun _ => rfl) hR (by linarith) j f x
  · match i with
    | .inl i => exact i.elim0
    | .inr i => exact (hEH i).isPuncturedField hδ hδ1 f
  · match i with
    | .inl i => exact i.elim0
    | .inr i => exact (hEH i).sideTraceable hδ hδ1 hG hg hR hR1 hRg f j hσ
  have hadm {b : ℝ} {m : ℕ} (hb0 : 0 ≤ b) (hb : b ≤ Bp + Br + 8 / min 1 gap) (hm : m ≤ np + nr) :
      b * (1 + |Real.log R|) ^ m ≤ Real.exp (5 * k) :=
    (mul_le_mul hb (pow_le_pow_right₀ hY hm) (pow_nonneg hY0 _) (hb0.trans hb)).trans hk1
  have hkg : 8 / min 1 gap ≤ Real.exp (5 * k) := by
    have h := hadm (m := 0) h8g (by linarith) (Nat.zero_le _)
    rwa [pow_zero, mul_one] at h
  have hκ4 (t : ℝ) : stripRadius d t k ≤ min 1 gap / 4 :=
    ((stripRadius_le (div_pos (by norm_num) hg) hkg).trans_eq (inv_div _ _)).trans (by linarith)
  have hAT := doublingA_le_T hd0 hd
  have hτa (j) : filledDoublingA d ≤ mixHeight d (fun j => (tF j).val) (κH := Fin β) j := by
    match j with
    | .inl j => exact j.elim0
    | .inr j => exact le_rfl
  have hτT (j) : mixHeight d (fun j => (tF j).val) (κH := Fin β) j ≤ filledDoublingT d + 1 := by
    match j with
    | .inl j => exact j.elim0
    | .inr j =>
      change filledDoublingA d ≤ _
      linarith
  have hSh (j) : 0 < R / filledDoublingScale d (mixHeight d (fun j => (tF j).val) (κH := Fin β) j) :=
    div_pos hR (filledDoublingScale_pos_all hd0.le hd _)
  have hlogS (j) : |Real.log (R / filledDoublingScale d (mixHeight d (fun j => (tF j).val) (κH := Fin β) j))| ≤
      P * (1 + |Real.log R|) ^ 10 := hPd ▸ abs_log_scaled_radius_le hd0 hd hR hD hdY (hτa j) (hτT j)
  have hup {b x : ℝ} {m : ℕ} (hb0 : 0 ≤ b) (hb : b ≤ H) (hm : m ≤ n5 + 47 + n6 + 10)
      (hx : x ≤ b * (1 + |Real.log R|) ^ m) : x ≤ H * (1 + |Real.log R|) ^ (n5 + 47 + n6 + 10) :=
    hx.trans (mul_le_mul hb (pow_le_pow_right₀ hY hm) (pow_nonneg hY0 _) hH0)
  have hpw {m m' : ℕ} (hm : m ≤ m') : (1 + |Real.log R|) ^ m ≤ (1 + |Real.log R|) ^ m' := pow_le_pow_right₀ hY hm
  have hres := hu.2 (mixHeight d fun j => (tF j).val) (mixAngle θF θH)
    (fun j => R / filledDoublingScale d (mixHeight d (fun j => (tF j).val) j))
    (fun j => stripRadius d (mixHeight d (fun j => (tF j).val) j) k) (filledDoublingT d + 12)
    (H * (1 + |Real.log R|) ^ (n5 + 47 + n6 + 10)) (mul_nonneg hH0 (pow_nonneg hY0 _)) (fun i => ?_) (fun i f => ?_)
  · refine hres.mono ?_
    have hCY : 0 ≤ C * (1 + |Real.log R|) ^ (n5 + 47 + n6 + 10) * ‖Y‖ := by positivity
    have h9 := mul_le_mul_of_nonneg_right (by linarith : ((0 + β : ℕ) : ℝ) * 8 * H ≤ B3 + B5 + ((0 + β : ℕ) : ℝ) * 8 * H) hCY
    refine le_trans (le_of_eq ?_) (h9.trans (le_of_eq ?_)) <;> ring
  · match i with
    | .inl i => exact i.elim0
    | .inr i =>
      refine (h6.2 hd0 hd (mixHeight d fun j => (tF j).val) (mixAngle θF θH) _ hτa hτT
        (fun i j hij p => hG.centre_gap hij p) hR hR1.le hdY (.inr i) rfl (hSh _) k (hadm (by linarith) (by linarith) (by omega)) hk2
        _ rfl (fun j => hκ4 _)).mono ?_
      refine hup (b := B6 * (1 + P)) (m := n6 + 10) q6 (by rw [hHd]; linarith) (by omega) ?_
      have s2 := (hlogS (.inr i)).trans (mul_le_mul_of_nonneg_left (hpw (by omega : 10 ≤ n6 + 10)) hP0)
      refine (mul_le_mul_of_nonneg_left (add_le_add (hpw (by omega : n6 ≤ n6 + 10)) s2) (zero_le_one.trans p6)).trans_eq ?_
      ring
  · match i with
    | .inl i => exact i.elim0
    | .inr i =>
      refine ((hEH i).sheet_height rfl ((hEH' i).2 f k (hadm (by linarith) (by linarith) (by omega)) hk2) hκ4).mono
        (mul_le_mul_of_nonneg_right ?_ (norm_nonneg f))
      exact hup (m := n5) p5 (by rw [hHd]; linarith) (by omega) le_rfl

set_option maxHeartbeats 1600000 in
/-- **lem:sheet for the sheets of the stacking** (`d = -7/25`): `β` half holes whose centres have gap at least `gap`. For all
`R ≤ R₀` the matrix `𝒢 = (log R) Id + 𝒦` of the regular constants of the monopoles is invertible with `‖𝒢⁻¹‖ ≤ 2/|log R|`, and
every value trace `Y` is attained by a homogeneous field, the only one that is bounded at the end and `C¹` up to the cuts. Its
conormal trace is `-𝒢⁻¹(means of Y) + |∂_φ|(zero-mean part of Y) + N` with `‖N‖ ≤ B R (1 + |log R|)ⁿ ‖Y‖`, and its height norm is
at most `B (1 + |log R|)ⁿ ‖Y‖`. The constants depend on `α`, `δ`, `gap`, `β` only; no interface `ExactDoubling*` is used. -/
theorem stacking_sheet_matrix {α : ℝ≥0} (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) {δ gap : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1)
    (hgap : 0 < gap) (β : ℕ) :
    ∃ (Bs : ℝ) (ns : ℕ), 1 ≤ Bs ∧ ∀ {Es : ℝ}, 1 ≤ Es → ∀ es : ℕ,
    ∃ (B : ℝ) (n : ℕ) (R0 : ℝ), 0 ≤ B ∧ 0 < R0 ∧ R0 < 1 ∧
      ∀ θH : Fin β → ℝ, (∀ i j, i ≠ j → gap ≤ dist (θH i : AddCircle (2 * Real.pi)) (θH j : AddCircle (2 * Real.pi))) →
      ∀ {R : ℝ}, 0 < R → R ≤ R0 →
      ∃ G : (Fin 0 ⊕ Fin β → ℝ) ≃L[ℝ] (Fin 0 ⊕ Fin β → ℝ),
        (∀ b j, G b (.inr j) = ∑ i, halfSheetGreenEntry filledPole_stacking (by norm_num) hα hα1 hδ hδ1 θH R j i * b (.inr i)) ∧
        1 ≤ |Real.log R| ∧ (∀ m, ‖G.symm m‖ ≤ 2 / |Real.log R| * ‖m‖) ∧ (∀ b, ‖G b‖ ≤ 2 * |Real.log R| * ‖b‖) ∧
        ∀ (tF : Fin 0 → Ici (filledDoublingA (-(7 / 25)))) (θF : Fin 0 → ℝ) (Y : ∀ j, MixV (Fin 0) (Fin β) α j), ∃ u N,
          IsMixSheetSolution hα hα1 filledPole_stacking (by norm_num) R (fun j => (tF j).val) θF θH G.symm
            (B * (R * (1 + |Real.log R|) ^ n)) Y u N ∧
          (∀ k : ℕ, Bs * (1 + |Real.log R|) ^ ns ≤ Real.exp (5 * k) → Real.exp (5 * k) ≤ Es * (1 + |Real.log R|) ^ es →
            SheetHeightBound α δ (filledDoublingA (-(7 / 25))) (mixHeight (-(7 / 25)) fun j => (tF j).val) (mixAngle θF θH)
              (fun j => R / filledDoublingScale (-(7 / 25)) (mixHeight (-(7 / 25)) (fun j => (tF j).val) j))
              (fun j => stripRadius (-(7 / 25)) (mixHeight (-(7 / 25)) (fun j => (tF j).val) j) k)
              (filledDoublingT (-(7 / 25)) + 12) u (B * (1 + |Real.log R|) ^ n * ‖Y‖)) ∧
          ∀ v : ℝ × ℝ → ℝ, IsBoundedPuncturedField filledPole_stacking.le (by norm_num) (mixHeight (-(7 / 25)) fun j => (tF j).val)
            (mixAngle θF θH) (fun j => R / filledDoublingScale (-(7 / 25)) (mixHeight (-(7 / 25)) (fun j => (tF j).val) j)) v →
          (∀ j, ∀ σ ∈ mixSides j, SideTraceable (filledDoublingA (-(7 / 25))) (mixHeight (-(7 / 25)) (fun j => (tF j).val) j)
            (mixAngle θF θH j) σ (R / filledDoublingScale (-(7 / 25)) (mixHeight (-(7 / 25)) (fun j => (tF j).val) j)) v) →
          (∀ j x, v (filledPhysicalRadialCurve (filledDoublingScale (-(7 / 25)) (mixHeight (-(7 / 25)) (fun j => (tF j).val) j))
            (mixHeight (-(7 / 25)) (fun j => (tF j).val) j, mixAngle θF θH j) (mixArg j x) R) = mixV α j (Y j) x) →
          ∀ p : ℝ × ℝ, filledDoublingA (-(7 / 25)) ≤ p.1 →
            (∀ j, R / filledDoublingScale (-(7 / 25)) (mixHeight (-(7 / 25)) (fun j => (tF j).val) j) <
              holeDist (mixHeight (-(7 / 25)) (fun j => (tF j).val) j) (mixAngle θF θH j) p) → v p = u p := by
  have hd : (-(7 / 25) : ℝ) ≤ 1 / 2 := by norm_num
  have hg : 0 < min 1 gap := lt_min one_pos hgap
  have hg1 : min 1 gap ≤ 1 := min_le_left _ _
  refine (exists_halfSheetGreenEntry_bound filledPole_stacking hd hα hα1 hδ hδ1 hgap).elim fun κ hκ => ?_
  have hκ0 := hκ.1
  refine (half_centres_sheet_existence hα hα1 hδ hδ1 hgap (show (1 : ℝ) ≤ 4 by norm_num) β).imp fun Bs => Exists.imp fun ns h =>
    ⟨h.1, fun {Es} hEs es => ?_⟩
  refine (h.2 hEs es).elim fun B h => h.elim fun n h => h.elim fun R1 h => ?_
  have hB := h.1
  have hR1p := h.2.1
  have hR1g := h.2.2.1
  refine (exists_radius_log_pow_absorb (2 * (4 * (((0 + β : ℕ) : ℝ) * B))) n (show (0 : ℝ) < 1 / 2 by norm_num)).elim fun R2 h2 => ?_
  have hR2p := h2.1
  obtain ⟨Λ, hΛ⟩ : ∃ Λ, Λ = 1 + 2 * ((β : ℝ) * κ) := ⟨_, rfl⟩
  have hΛ0 : 0 < Λ := by rw [hΛ]; positivity
  have hR3 : Real.exp (-Λ) < 1 := (Real.exp_lt_exp.mpr (by linarith)).trans_eq Real.exp_zero
  refine ⟨|32 * ((1 + mixPConstant hα hα1) * 2 + 1) * (((0 + β : ℕ) : ℝ) * B)| + 2 * B, n,
    min R1 (min (R2 / 2) (Real.exp (-Λ))), by positivity, by positivity,
    ((min_le_right _ _).trans (min_le_right _ _)).trans_lt hR3, fun θH hang R hR hRR => ?_⟩
  have r1 : R ≤ R1 := hRR.trans (min_le_left _ _)
  have r2 : R < R2 := by linarith [hRR.trans ((min_le_right _ _).trans (min_le_left _ _))]
  have r3 : R ≤ Real.exp (-Λ) := hRR.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hR1 : R < 1 := r3.trans_lt hR3
  have hlog : Λ ≤ |Real.log R| := by
    have h3 := (Real.log_le_iff_le_exp hR).mpr r3
    exact (by linarith : Λ ≤ -Real.log R).trans (neg_le_abs _)
  have hY : 1 ≤ 1 + |Real.log R| := le_add_of_nonneg_right (abs_nonneg _)
  have hβκ : 0 ≤ (β : ℝ) * κ := by positivity
  have hL1 : 1 ≤ |Real.log R| := by linarith
  -- the matrix on all indices, of which those of full holes are absent
  let tF0 : Fin 0 → Ici (filledDoublingA (-(7 / 25))) := fun j => j.elim0
  let pF0 : Fin 0 → ℝ × ℝ → ℝ := fun j => j.elim0
  let z0 : Fin 0 → ℝ := fun j => j.elim0
  let g := mixGreen filledPole_stacking hd hα hα1 hδ hδ1 (R := R) tF0 z0 θH pF0 z0
  have hentry (j i : Fin 0 ⊕ Fin β) : |g j i - if j = i then Real.log R else 0| ≤ κ := by
    match j, i with
    | .inl j, _ => exact j.elim0
    | _, .inl i => exact i.elim0
    | .inr j, .inr i =>
      have h3 := hκ.2 θH hang R j i
      have e : (if (Sum.inr j : Fin 0 ⊕ Fin β) = .inr i then Real.log R else 0) = if j = i then Real.log R else 0 :=
        if_congr Sum.inr_injective.eq_iff rfl rfl
      rw [e]
      exact h3
  have hcard : (Fintype.card (Fin 0 ⊕ Fin β) : ℝ) = β := by simp
  refine (exists_equiv_of_dominant g hκ0 hentry (by rw [hcard]; linarith) hL1).imp fun G hG => ?_
  have hGe := hG.1
  have hGinv (m : Fin 0 ⊕ Fin β → ℝ) : ‖G.symm m‖ ≤ 2 * ‖m‖ :=
    (hG.2.1 m).trans (mul_le_mul_of_nonneg_right (div_le_self zero_le_two hL1) (norm_nonneg m))
  refine ⟨fun b j => ?_, hL1, hG.2.1, hG.2.2, fun tF θF Y => ?_⟩
  · rw [hGe, Fintype.sum_sum_type, Fintype.sum_empty (ι := Fin 0), zero_add]
    rfl
  have etF : tF = tF0 := funext fun j => j.elim0
  have eθF : θF = z0 := funext fun j => j.elim0
  subst etF eθF
  have hdY : 1 / |(-(7 / 25) : ℝ)| ≤ 4 * (1 + |Real.log R|) := by
    rw [abs_neg, abs_of_pos (by norm_num)]
    linarith
  have hsmall : 2 * (4 * (((0 + β : ℕ) : ℝ) * (B * (R * (1 + |Real.log R|) ^ n)))) ≤ 1 / 2 :=
    le_trans (le_of_eq (by ring)) (h2.2 R hR r2)
  have hex := h.2.2.2 filledPole_stacking hd θH hang hR r1 hdY tF0 z0 pF0 z0 G 2 one_le_two hGe hGinv hsmall
  refine (hex Y).imp fun u => Exists.imp fun N hu => ⟨?_, fun k hk1 hk2 => (hu.2 k hk1 hk2).mono ?_, fun v hv hvt hvY p hp hout => ?_⟩
  · refine ⟨hu.1.field, hu.1.values, hu.1.differentiable, hu.1.normal, hu.1.bound.trans ?_, hu.1.traces⟩
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg Y)
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right ((le_abs_self _).trans (le_add_of_nonneg_right (by positivity)))
      (by positivity))
    ring
  · exact mix_sheet_unique (halfSheetGeometry hgap hang) hg hg1 hR hR1 (r1.trans hR1g)
      (fun Y => (hex Y).imp fun u => Exists.imp fun N hu => hu.1) hv hu.1.field.toBounded hvt hu.1.traces
      (fun j x => (hvY j x).trans (hu.1.values j x).symm) p hp hout
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (abs_nonneg _)) (by positivity)) (norm_nonneg Y)


end Steklov.Realization.Analytic
