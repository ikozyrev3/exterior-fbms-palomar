module

public import SteklovLean.Realization.Analytic.HalfSheetParticular
public import SteklovLean.Realization.Analytic.MixedSideTraces
public import SteklovLean.Realization.Analytic.MixedSource
public import SteklovLean.Realization.Analytic.SheetHeightNorm

@[expose] public section

/-! **lem:sheet, particular solutions, for a sheet with full and half holes**: every source on the sheet has a particular
solution whose traces on all cuts are at most `B (1 + |log R|)^74` times the norm of the source, with `B` independent of `d`
and `R`, and whose height norm on the sheet with holes is at most `B (1 + |log R|)^n` times the norm of the source. -/

noncomputable section
open scoped NNReal Topology
namespace Steklov.Realization.Analytic
open Holder Neck Set Filter
local instance localInstance_07431678_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- A field of the filled sheet is differentiable along the rays at a full cut. -/
theorem IsFilledField.ray {d : ℝ} {hd0 : FilledRange d} {hd : d ≤ 1 / 2} {u g : ℝ × ℝ → ℝ} (hu : IsFilledField hd0 hd u g)
    {t1 R : ℝ} (θ1 : ℝ) (h7 : filledDoublingA d + 7 ≤ t1) (hR : 0 < R) (hR1 : R ≤ 1) (φ : AddCircle (2 * Real.pi)) :
    RayDifferentiable d t1 θ1 R φ u := by
  have hk := filledDoublingScale_pos_all hd0 hd t1
  have hp := filled_receiving_circle_strict_interior_of_centre_gap d hk hR.le (far_height_gap hd0 hd hR hR1 h7) θ1 φ
  have h1 := ((hu.regular hp.le).interior hp).differentiableAt (by norm_num)
  exact (h1.comp R (filledPhysicalRadialCurve_hasDerivAt _ (t1, θ1) φ R).differentiableAt).differentiableWithinAt

theorem FullCutTraces.add {α : ℝ≥0} {d t1 θ1 R M N : ℝ} {u v : ℝ × ℝ → ℝ}
    (hu : FullCutTraces α d t1 θ1 R u (fun _ => 0) (fun _ => 0) M) (hv : FullCutTraces α d t1 θ1 R v (fun _ => 0) (fun _ => 0) N)
    (hcu : ∀ φ, RayDifferentiable d t1 θ1 R φ u) (hcv : ∀ φ, RayDifferentiable d t1 θ1 R φ v) :
    FullCutTraces α d t1 θ1 R (fun p => u p + v p) (fun _ => 0) (fun _ => 0) (M + N) := by
  refine hu.elim fun V hu => hu.elim fun W hu => hv.elim fun V' hv => hv.elim fun W' hv => ?_
  refine ⟨V + V', W + W', ?_, fun x => ⟨?_, ?_⟩⟩
  · have h1 := norm_add_le V V'
    have h2 := norm_add_le W W'
    have h3 := hu.1
    have h4 := hv.1
    linarith
  · have h1 := (hu.2 x).1
    have h2 := (hv.2 x).1
    change _ + _ = 0 + (V.val.1 x + V'.val.1 x)
    rw [h1, h2]
    ring
  · have h1 := (hu.2 x).2
    have h2 := (hv.2 x).2
    change _ = 0 + (values W.val.1 x + values W'.val.1 x)
    have e : filledPhysicalCutScaledConormalTrace d (filledDoublingScale d t1) (t1, θ1) x R (fun p => u p + v p) =
        filledPhysicalCutScaledConormalTrace d (filledDoublingScale d t1) (t1, θ1) x R u +
        filledPhysicalCutScaledConormalTrace d (filledDoublingScale d t1) (t1, θ1) x R v := by
      unfold filledPhysicalCutScaledConormalTrace
      rw [← mul_add]
      exact congrArg _ (((hcu x).hasDerivWithinAt.add (hcv x).hasDerivWithinAt).derivWithin (uniqueDiffOn_Ici R R self_mem_Ici))
    rw [e, h1, h2]
    ring

theorem fullCutTraces_zero (α : ℝ≥0) (d t1 θ1 R : ℝ) :
    FullCutTraces α d t1 θ1 R (fun _ => 0) (fun _ => 0) (fun _ => 0) 0 := by
  refine ⟨0, 0, by simp, fun x => ⟨?_, ?_⟩⟩
  · change (0 : ℝ) = 0 + 0
    ring
  · change _ = (0 : ℝ) + 0
    unfold filledPhysicalCutScaledConormalTrace
    simp

/-- All value and conormal traces on the half cuts, and on the full cuts of height between `a + 7` and `T + 1`, are at most
`M`. -/
def SmallCutTraces (α : ℝ≥0) (d R : ℝ) (u : ℝ × ℝ → ℝ) (M : ℝ) : Prop :=
  (∀ θ1, HalfCutNeumannTraces α d (filledDoublingA d) θ1 R u (fun _ => 0) (fun _ => 0) M) ∧
    ∀ t1 θ1, filledDoublingA d + 7 ≤ t1 → t1 ≤ filledDoublingT d + 1 →
      FullCutTraces α d t1 θ1 R u (fun _ => 0) (fun _ => 0) M

theorem SmallCutTraces.add {α : ℝ≥0} {d R M N : ℝ} {hd0 : FilledRange d} {hd : d ≤ 1 / 2} {u v g h : ℝ × ℝ → ℝ} (hR : 0 < R)
    (hR1 : R ≤ 1) (hu : IsFilledField hd0 hd u g) (hv : IsFilledField hd0 hd v h) (hM : SmallCutTraces α d R u M)
    (hN : SmallCutTraces α d R v N) : SmallCutTraces α d R (fun p => u p + v p) (M + N) :=
  ⟨fun θ1 => (hM.1 θ1).add (hN.1 θ1) (hu.cut θ1 R hR hR1) (hv.cut θ1 R hR hR1),
    fun t1 θ1 h7 h1 => (hM.2 t1 θ1 h7 h1).add (hN.2 t1 θ1 h7 h1) (hu.ray θ1 h7 hR hR1) (hv.ray θ1 h7 hR hR1)⟩

theorem IsFilledField.sum_small {ι : Type*} (s : Finset ι) {d : ℝ} {hd0 : FilledRange d} {hd : d ≤ 1 / 2} {α : ℝ≥0} {R : ℝ}
    (hR : 0 < R) (hR1 : R ≤ 1) {N : ι → ℝ} {w f : ι → ℝ × ℝ → ℝ} (hw : ∀ i, IsFilledField hd0 hd (w i) (f i))
    (ht : ∀ i, SmallCutTraces α d R (w i) (N i)) :
    IsFilledField hd0 hd (fun p => ∑ i ∈ s, w i p) (fun p => ∑ i ∈ s, f i p) ∧
      SmallCutTraces α d R (fun p => ∑ i ∈ s, w i p) (∑ i ∈ s, N i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨isFilledField_zero hd0 hd, fun θ1 => halfCutNeumannTraces_zero α d θ1 R, fun t1 θ1 _ _ => fullCutTraces_zero α d t1 θ1 R⟩
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact ⟨(hw i).add ih.1, (ht i).add hR hR1 (hw i) ih.1 ih.2⟩

section
variable {γ β : ℕ} {g d R M : ℝ} {α : ℝ≥0} {tF : Fin γ → Ici (filledDoublingA d)} {θF : Fin γ → ℝ} {θH : Fin β → ℝ}

theorem SmallCutTraces.mix {u : ℝ × ℝ → ℝ} (h : SmallCutTraces α d R u M) (hgeo : SheetGeometry g d tF θF θH) :
    ∀ j, MixTraces α d R (fun j => (tF j).val) θF θH j u (fun _ => 0) (fun _ => 0) M
  | .inl j => FullCutTraces.mix (τ := fun j => (tF j).val) (h.2 (tF j).val (θF j) (hgeo.far j) (hgeo.top j))
  | .inr j => HalfCutNeumannTraces.mix (h.1 (θH j))

theorem IsFilledField.mixRay {hd0 : FilledRange d} {hd : d ≤ 1 / 2} {u v : ℝ × ℝ → ℝ} (hu : IsFilledField hd0 hd u v)
    (hR : 0 < R) (hR1 : R ≤ 1) (hgeo : SheetGeometry g d tF θF θH) :
    ∀ j x, RayDifferentiable d (mixHeight d (fun j => (tF j).val) j) (mixAngle θF θH j) R (mixArg j x) u
  | .inl j, x => hu.ray (θF j) (hgeo.far j) hR hR1 x
  | .inr j, x => hu.cut (θH j) R hR hR1 x

end

/-- The cutoff at distance `r₀` from the centre `(τ, c)`. -/
def centreCut {a : ℝ} (τ c r0 : ℝ) (p : FilledCylinder a) : ℝ := filledRadialCutoffProfile (centreDist τ c p / r0)

section
variable {a τ c r0 : ℝ} (hr0 : 0 < r0)
include hr0

theorem centreCut_one {p : FilledCylinder a} (hp : centreDist τ c p ≤ r0) : centreCut τ c r0 p = 1 :=
  filledRadialCutoffProfile_inner (by
    rw [abs_of_nonneg (div_nonneg (centreDist_nonneg _ _ _) hr0.le)]
    exact (div_le_one hr0).mpr hp)

theorem centreCut_zero {p : FilledCylinder a} (hp : 2 * r0 ≤ centreDist τ c p) : centreCut τ c r0 p = 0 :=
  filledRadialCutoffProfile_outer ((le_div_iff₀ hr0).mpr hp)

omit hr0 in
theorem centreCut_mem (p : FilledCylinder a) : 0 ≤ centreCut τ c r0 p ∧ centreCut τ c r0 p ≤ 1 :=
  ⟨filledRadialCutoffProfile.nonneg, filledRadialCutoffProfile.le_one⟩

theorem centreCut_lipschitz (p q : FilledCylinder a) :
    |centreCut τ c r0 p - centreCut τ c r0 q| ≤ 2 * filledRadialCutoffBound 1 / r0 * dist p q := by
  have hP := filledRadialCutoffBound_nonneg 1
  refine (filledRadialCutoffProfile_real_lipschitz _ _).trans ?_
  rw [← sub_div, abs_div, abs_of_pos hr0]
  calc _ ≤ filledRadialCutoffBound 1 * (2 * dist p q / r0) := by gcongr; exact centreDist_lipschitz τ c p q
    _ = _ := by ring

end

/-- The bookkeeping of the constants: `r₀ = g/(16 Λ)`, `Λ = A Y^10`. -/
theorem mixed_particular_scalar {B1 B2 K P g A C M Y b D h : ℝ} (hB1 : 0 ≤ B1) (hB2 : 0 ≤ B2) (hK : 0 ≤ K) (hP : 0 ≤ P)
    (hg : 0 < g) (hA : 1 ≤ A) (hC : 1 ≤ C) (hM : 0 ≤ M) (hY1 : 1 ≤ Y) (hb : 0 ≤ b) (hD : 1 / D ≤ C * Y) (hh0 : 0 ≤ h)
    (hh : h ≤ K * ((1 + b * (2 * P / (g / (16 * (A * Y ^ 10))))) * M) / (g / (16 * (A * Y ^ 10))) ^ 3) :
    b * (B1 * Y ^ 44 * (40 * ((4 * (A * Y ^ 10) ^ 2 + 4 * (A * Y ^ 10) ^ 2 * (2 + 2 * P / (g / (16 * (A * Y ^ 10))))) * M))) +
        B2 * (1 + D⁻¹) * h ≤
      (B1 * (160 * A ^ 2 * (3 + 32 * P * A / g)) + B2 * (2 * C) * (K * (1 + 32 * P * A / g) * (16 * A / g) ^ 3)) *
        (1 + b) ^ 2 * Y ^ 74 * M := by
  have hA0 : 0 < A := by linarith
  have hY0 : 0 < Y := by linarith
  set l := 32 * P * A / g with hl
  have hl0 : 0 ≤ l := by positivity
  have e1 : 2 * P / (g / (16 * (A * Y ^ 10))) = l * Y ^ 10 := by
    rw [hl]
    field_simp
    ring
  rw [e1] at hh ⊢
  have hp10 : 1 ≤ Y ^ 10 := one_le_pow₀ hY1
  have h8 : 1 + b ≤ (1 + b) ^ 2 := le_self_pow₀ (by linarith) (by norm_num)
  have h7 : b ≤ (1 + b) ^ 2 := by linarith
  have t1 : b * (B1 * Y ^ 44 * (40 * ((4 * (A * Y ^ 10) ^ 2 + 4 * (A * Y ^ 10) ^ 2 * (2 + l * Y ^ 10)) * M))) ≤
      (1 + b) ^ 2 * (B1 * (160 * A ^ 2 * (3 + l)) * Y ^ 74 * M) := by
    have h1 : 3 + l * Y ^ 10 ≤ (3 + l) * Y ^ 10 := by nlinarith
    calc _ = b * (B1 * (160 * A ^ 2 * (3 + l * Y ^ 10)) * Y ^ 64 * M) := by ring
      _ ≤ (1 + b) ^ 2 * (B1 * (160 * A ^ 2 * ((3 + l) * Y ^ 10)) * Y ^ 64 * M) := by gcongr
      _ = _ := by ring
  have hd1 : 1 + D⁻¹ ≤ 2 * C * Y := by
    rw [one_div] at hD
    have := one_le_mul_of_one_le_of_one_le hC hY1
    linarith
  have h2 : 1 + b * (l * Y ^ 10) ≤ (1 + b) * ((1 + l) * Y ^ 10) := by
    have : 0 ≤ l * Y ^ 10 := by positivity
    have h3 : 0 ≤ b * Y ^ 10 := by positivity
    linarith
  have h5 : h ≤ K * ((1 + b) * ((1 + l) * Y ^ 10) * M) * ((16 * A / g) ^ 3 * Y ^ 30) := by
    refine hh.trans ?_
    calc _ ≤ K * ((1 + b) * ((1 + l) * Y ^ 10) * M) / (g / (16 * (A * Y ^ 10))) ^ 3 := by gcongr
      _ = _ := by field_simp
  have hYp : Y ^ 41 ≤ Y ^ 74 := pow_le_pow_right₀ hY1 (by norm_num)
  have t2 : B2 * (1 + D⁻¹) * h ≤ (1 + b) ^ 2 * (B2 * (2 * C) * (K * (1 + l) * (16 * A / g) ^ 3) * Y ^ 74 * M) := by
    calc _ ≤ B2 * (2 * C * Y) * (K * ((1 + b) * ((1 + l) * Y ^ 10) * M) * ((16 * A / g) ^ 3 * Y ^ 30)) := by gcongr
      _ = (1 + b) * (B2 * (2 * C) * (K * (1 + l) * (16 * A / g) ^ 3) * Y ^ 41 * M) := by ring
      _ ≤ _ := by gcongr
  calc _ ≤ _ := add_le_add t1 t2
    _ = _ := by ring

/-- `λ(t) ≤ 3 e (C (1 + |log R|))^10` below the height `T + 1`. -/
theorem scale_le_log_power {d t C Y : ℝ} (hd0 : FilledPole d) (hd : d ≤ 1 / 2) (ht0 : filledDoublingA d ≤ t)
    (ht : t ≤ filledDoublingT d + 1) (hdY : 1 / |d| ≤ C * Y) : filledDoublingScale d t ≤ 3 * Real.exp 1 * C ^ 10 * Y ^ 10 := by
  refine (filledDoublingScale_truncated_bound hd0 hd ht0 ht).2.trans ?_
  rw [mul_assoc (3 * Real.exp 1), ← mul_pow]
  gcongr

/-- **The common radii are admissible**: larger than the holes for small `R`, with disjoint closed disks, and with polynomially
bounded inverses. -/
theorem SheetGeometry.stripRadii {γ β : ℕ} {g d R C E : ℝ} {k e : ℕ} {tF : Fin γ → Ici (filledDoublingA d)} {θF : Fin γ → ℝ}
    {θH : Fin β → ℝ} (hG : SheetGeometry g d tF θF θH) (hd0 : FilledPole d) (hd : d ≤ 1 / 2) (hg : 0 < g) (hg1 : g ≤ 1)
    (hC : 1 ≤ C) (hR : 0 < R) (hdY : 1 / |d| ≤ C * (1 + |Real.log R|)) (hk1 : 4 / g ≤ Real.exp (5 * k))
    (hk2 : Real.exp (5 * k) ≤ E * (1 + |Real.log R|) ^ e)
    (hsmall : 2 * (3 * Real.exp 1 * C ^ 10 * E) * (1 + |Real.log R|) ^ (10 + e) * R ≤ 1 / 2) :
    SheetHeightRadii (mixHeight d fun j => (tF j).val) (mixAngle θF θH)
      (fun j => R / filledDoublingScale d (mixHeight d (fun j => (tF j).val) j))
      (fun j => stripRadius d (mixHeight d (fun j => (tF j).val) j) k)
      (3 * Real.exp 1 * C ^ 10 * E * (1 + |Real.log R|) ^ (10 + e)) := by
  have hY1 : 1 ≤ 1 + |Real.log R| := le_add_of_nonneg_right (abs_nonneg _)
  have hτa (j) : filledDoublingA d ≤ mixHeight d (fun j => (tF j).val) (κH := Fin β) j := by
    match j with
    | .inl j => exact (tF j).property
    | .inr j => exact le_rfl
  have hτT (j) : mixHeight d (fun j => (tF j).val) (κH := Fin β) j ≤ filledDoublingT d + 1 := by
    match j with
    | .inl j => exact hG.top j
    | .inr j =>
      have := doublingA_le_T hd0 hd
      change filledDoublingA d ≤ _
      linarith
  have hκg (t : ℝ) : stripRadius d t k ≤ g / 4 := (stripRadius_le (by positivity) hk1).trans_eq (inv_div _ _)
  have hinv (j) := stripRadius_inv_le hd0 hd hC hY1 hdY (hτa j) (hτT j) hk2
  refine ⟨fun j => ?_, fun j => (hκg _).trans (by linarith), fun i j hij p hpi => ?_, hinv⟩
  · have h1 := stripRadius_pos d (mixHeight d (fun j => (tF j).val) j) k
    have h3 := filledDoublingScale_ge_half hd0.le hd (hτa j)
    have h5 := mul_le_mul_of_nonneg_right (hinv j) h1.le
    rw [inv_mul_cancel₀ h1.ne'] at h5
    rw [div_lt_iff₀ (by linarith)]
    by_contra! hcon
    have h6 : stripRadius d (mixHeight d (fun j => (tF j).val) j) k ≤ 2 * R := by nlinarith
    have h7 := mul_le_mul_of_nonneg_left h6 ((inv_pos.mpr h1).le.trans (hinv j))
    linarith
  · have h1 := hG.centre_gap hij p
    linarith [hκg (mixHeight d (fun j => (tF j).val) i), hκg (mixHeight d (fun j => (tF j).val) j)]

set_option maxHeartbeats 1600000 in
/-- **Particular solutions on a sheet with full and half holes.** For the geometry `SheetGeometry g d` (full centres at heights
between `a + 7` and `T + 1`, distances at least `g`), a scaled cut radius `R` with `3 e C^10 (1+|log R|)^10 R ≤ g/64` and
`1/|d| ≤ C (1 + |log R|)`, every source `G` of norm at most `M` has a solution in the class `IsPuncturedField`, `C¹` up to all
cuts, with value and conormal traces at most `B (1 + number of centres)² (1 + |log R|)^74 M` on all cuts, and with height norm
(`SheetHeightBound`) at most `B (1 + number of centres)² (1 + |log R|)^n M`, for the radii `stripRadius d (τ j) k` with an
arbitrary `k` such that `B₁ Y^{n₁} ≤ e^{5k} ≤ E Y^e`, `Y = 1 + |log R|`. The constants `B₁`, `n₁` depend only on `α`, `δ`, `g` and
`C`, and `B`, `n` in addition on `E` and `e`. -/
theorem mixed_sheet_particular {α : ℝ≥0} (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) {δ g C : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1)
    (hg : 0 < g) (hg1 : g ≤ 1) (hC : 1 ≤ C) :
    ∃ (B1 : ℝ) (n1 : ℕ), 1 ≤ B1 ∧ ∀ {E : ℝ}, 1 ≤ E → ∀ e : ℕ,
    ∃ (B : ℝ) (n : ℕ), 0 ≤ B ∧ ∀ {γ β : ℕ} {d R M : ℝ} (hd0 : FilledPole d) (hd : d ≤ 1 / 2) (tF : Fin γ → Ici (filledDoublingA d))
      (θF : Fin γ → ℝ) (θH : Fin β → ℝ), SheetGeometry g d tF θF θH → 0 < R →
      3 * Real.exp 1 * C ^ 10 * (1 + |Real.log R|) ^ 10 * R ≤ g / 64 → 1 / |d| ≤ C * (1 + |Real.log R|) → 0 ≤ M →
      ∀ G : FilledCylinder (filledDoublingA d) → ℝ,
      IsMixSource α δ (mixHeight d fun j => (tF j).val) (mixAngle θF θH)
        (fun j => R / filledDoublingScale d (mixHeight d (fun j => (tF j).val) j)) M G →
      ∀ k : ℕ, B1 * (1 + |Real.log R|) ^ n1 ≤ Real.exp (5 * k) → Real.exp (5 * k) ≤ E * (1 + |Real.log R|) ^ e →
        ∃ u : ℝ × ℝ → ℝ,
          IsPuncturedField hd0.le hd (mixHeight d fun j => (tF j).val) (mixAngle θF θH)
            (fun j => R / filledDoublingScale d (mixHeight d (fun j => (tF j).val) j)) u
            (fun y => G (sheetJetPoint (filledDoublingA d) y)) ∧
          (∀ j, ∀ σ ∈ mixSides j, SideTraceable (filledDoublingA d) (mixHeight d (fun j => (tF j).val) j) (mixAngle θF θH j) σ
            (R / filledDoublingScale d (mixHeight d (fun j => (tF j).val) j)) u) ∧
          (∀ j x, RayDifferentiable d (mixHeight d (fun j => (tF j).val) j) (mixAngle θF θH j) R (mixArg j x) u) ∧
          (∀ j, MixTraces α d R (fun j => (tF j).val) θF θH j u (fun _ => 0) (fun _ => 0)
            (B * (1 + (γ + β : ℕ)) ^ 2 * (1 + |Real.log R|) ^ 74 * M)) ∧
            SheetHeightBound α δ (filledDoublingA d) (mixHeight d fun j => (tF j).val) (mixAngle θF θH)
              (fun j => R / filledDoublingScale d (mixHeight d (fun j => (tF j).val) j))
              (fun j => stripRadius d (mixHeight d (fun j => (tF j).val) j) k) (filledDoublingT d + 12) u
              (B * (1 + (γ + β : ℕ)) ^ 2 * (1 + |Real.log R|) ^ n * M) := by
  obtain ⟨B1, hB1, hnear⟩ := holeSourceField_mixed_trace_rate hα hα1 hδ hδ1 hC
  obtain ⟨B2, hB2, hfarH⟩ := farSourceField_cut_traces hα hα1 hδ hδ1
  obtain ⟨B3, hB3, hfarF⟩ := farSourceField_full_traces hα hα1 hδ hδ1
  obtain ⟨K, hK, hsrc⟩ := exists_mixFarSource hα hα1.le
  obtain ⟨Bs, ns, hBs, hheight⟩ := holeSourceField_sheet_height hα hα1 hδ hδ1 hC hg hg1
  have h4g : 0 ≤ 4 / g := by positivity
  refine ⟨Bs + 4 / g, ns, by linarith, fun {E} hE e => ?_⟩
  obtain ⟨B4, n4, hB4, hheight⟩ := hheight hE e
  obtain ⟨B5, hB5, hfarN⟩ := farSourceField_sheet_height hα hα1 hδ hδ1
  have hP := filledRadialCutoffBound_nonneg 1
  set P := filledRadialCutoffBound 1 with hPd
  set A : ℝ := 3 * Real.exp 1 * C ^ 10 with hAd
  have hA1 : 1 ≤ A := by
    have h1 : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
    have h2 : 1 ≤ C ^ 10 := one_le_pow₀ hC
    have := one_le_mul_of_one_le_of_one_le h1 h2
    rw [hAd, mul_assoc]
    linarith
  have hB40 : 0 ≤ B4 := by linarith
  set E1 := B1 * (160 * A ^ 2 * (3 + 32 * P * A / g)) + (B2 + B3) * (2 * C) * (K * (1 + 32 * P * A / g) * (16 * A / g) ^ 3)
    with hE1
  set E2 := B4 * (160 * A ^ 2 * (3 + 32 * P * A / g)) with hE2
  set E3 := B5 * (2 * C) * (K * (1 + 32 * P * A / g) * (16 * A / g) ^ 3) with hE3
  have hE10 : 0 ≤ E1 := by positivity
  have hE20 : 0 ≤ E2 := by positivity
  have hE30 : 0 ≤ E3 := by positivity
  refine ⟨E1 + (E2 + E3) + B4 + 4 / g, n4 + 74, by positivity, ?_⟩
  intro γ β d R M hd0 hd tF θF θH hgeo hR hRg hdY hM G hG k hkl hk2
  set Y := 1 + |Real.log R| with hY
  have hY1 : 1 ≤ Y := le_add_of_nonneg_right (abs_nonneg _)
  set Λ := A * Y ^ 10 with hΛ
  have hΛ1 : 1 ≤ Λ := one_le_mul_of_one_le_of_one_le hA1 (one_le_pow₀ hY1)
  have hΛ0 : 0 < Λ := by linarith
  set τ := mixHeight d (fun j => (tF j).val) (κH := Fin β) with hτd
  set c := mixAngle θF θH with hcd
  set Sh : Fin γ ⊕ Fin β → ℝ := fun j => R / filledDoublingScale d (τ j) with hShd
  have hτa (j) : filledDoublingA d ≤ τ j := by
    match j with
    | .inl j => exact (tF j).property
    | .inr j => exact le_rfl
  have hτT (j) : τ j ≤ filledDoublingT d + 1 := by
    match j with
    | .inl j => exact hgeo.top j
    | .inr j =>
      have := doublingA_le_T hd0 hd
      change filledDoublingA d ≤ _
      linarith
  have hk (j) : 0 < filledDoublingScale d (τ j) := filledDoublingScale_pos_all hd0.le hd _
  have hkΛ (j) : filledDoublingScale d (τ j) ≤ Λ := scale_le_log_power hd0 hd (hτa j) (hτT j) hdY
  set r0 := g / (16 * Λ) with hr0d
  have hr0 : 0 < r0 := by positivity
  have hr0Λ : r0 * Λ = g / 16 := by rw [hr0d]; field_simp
  have hr16 : r0 ≤ g / 16 := by rw [← hr0Λ]; exact le_mul_of_one_le_right hr0.le hΛ1
  have hRr : R ≤ r0 / 4 := by
    rw [hr0d, div_div, le_div_iff₀ (by positivity)]
    linarith
  have hR1 : R ≤ 1 := by linarith
  have hSh0 (j) : 0 < Sh j := div_pos hR (hk j)
  have hSh (j) : Sh j ≤ r0 / 2 := by
    refine (div_le_iff₀ (hk j)).mpr ?_
    have := filledDoublingScale_ge_half hd0.le hd (hτa j)
    nlinarith
  have hY0 : 0 ≤ Y ^ ns := by positivity
  have hk1 : Bs * Y ^ ns ≤ Real.exp (5 * k) := le_trans (mul_le_mul_of_nonneg_right (by linarith) hY0) hkl
  have hκg (j) : stripRadius d (τ j) k ≤ g / 4 := by
    have h1 : 4 / g ≤ Real.exp (5 * k) := by
      refine le_trans ?_ hkl
      calc 4 / g ≤ Bs + 4 / g := by linarith
        _ ≤ _ := le_mul_of_one_le_right (by linarith) (one_le_pow₀ hY1)
    exact (stripRadius_le (by positivity) h1).trans_eq (inv_div _ _)
  rcases hM.eq_or_lt with hM0 | hM0
  · -- the zero source
    subst hM0
    have hz := isFilledField_zero hd0.le hd
    have hG0 (p : ℝ × ℝ) (hp : filledDoublingA d ≤ p.1) (hj : ∀ j, Sh j < holeDist (τ j) (c j) p) :
        G (sheetJetPoint (filledDoublingA d) p) = 0 := by
      have h1 (j) : R / Λ ≤ Sh j := div_le_div_of_nonneg_left hR.le (hk j) (hkΛ j)
      have h2 := hG.size (R / Λ) (sheetJetPoint (filledDoublingA d) p) (by positivity)
        ((div_le_self hR.le hΛ1).trans hR1) (fun j => by rw [centreDist_sheetJetPoint _ _ hp]; exact (h1 j).trans (hj j).le)
        (fun j => by rw [centreDist_sheetJetPoint _ _ hp]; exact (hj j).le)
      rw [zero_mul, zero_div] at h2
      exact abs_nonpos_iff.mp h2
    have hzT : SmallCutTraces α d R (fun _ => 0) 0 :=
      ⟨fun θ1 => halfCutNeumannTraces_zero α d θ1 R, fun t1 θ1 _ _ => fullCutTraces_zero α d t1 θ1 R⟩
    refine ⟨fun _ => 0, ⟨fun p hp _ => hz.regular hp, fun p hp hj => ?_, fun p hp hj => ?_,
      fun θ _ => hz.field.neumann θ fun j => j.elim, hz.field.periodic, hz.field.bounded.elim fun B hB =>
        ⟨filledDoublingA d, B, hB⟩, hz.decay⟩, fun j σ hσ => ?_, hz.mixRay hR hR1 hgeo, ?_, ?_⟩
    · refine ((hG.continuousAt hα hSh0 fun j => ?_).comp (continuous_sheetJetPoint _).continuousAt).continuousWithinAt
      rw [centreDist_sheetJetPoint _ _ hp]
      exact hj j
    · exact (hz.field.equation p hp fun j => j.elim).trans (hG0 p hp.le hj).symm
    · refine (hasSideTraces_of_regular (S0 := g / 4) (hSh0 j) fun z hz' => ?_).traceable (by linarith [hSh j])
      have h := ((hgeo.holeSides hg1 j).point (c := c j) (by linarith [Real.pi_gt_three]) hσ hz').1
      exact ⟨h, hz.regular h⟩
    · rw [mul_zero]
      exact SmallCutTraces.mix hzT hgeo
    · rw [mul_zero]
      exact sheetHeightBound_zero
  set L := 2 * P / r0 with hLd
  have hL : 0 ≤ L := by positivity
  have hsep (i j) (hij : i ≠ j) (p : FilledCylinder (filledDoublingA d))
      (hp : centreDist (τ j) (c j) p ≤ 3 * r0) : 2 * r0 ≤ centreDist (τ i) (c i) p := by
    obtain ⟨y, hy⟩ := QuotientAddGroup.mk_surjective p.2
    have e : p = sheetJetPoint (filledDoublingA d) (p.1.val, y) :=
      Prod.ext (Subtype.ext (halfLineRetraction_eq p.1.property).symm) hy.symm
    rw [e, centreDist_sheetJetPoint _ _ p.1.property] at hp ⊢
    have h := hgeo.centre_gap hij (p.1.val, y)
    linarith
  let χ (j) : FilledCylinder (filledDoublingA d) → ℝ := centreCut (τ j) (c j) r0
  have hχm (j) (p) : 0 ≤ χ j p ∧ χ j p ≤ 1 := centreCut_mem p
  have hχL (j) (p q) : |χ j p - χ j q| ≤ L * dist p q := centreCut_lipschitz hr0 p q
  have hχ0 (j) (p) (hp : 2 * r0 ≤ centreDist (τ j) (c j) p) : χ j p = 0 := centreCut_zero hr0 hp
  have hsum (p) : (∃ j, ∑ i, χ i p = χ j p) ∨ ∑ i, χ i p = 0 := by
    by_cases h : ∃ j, χ j p ≠ 0
    · obtain ⟨j, hj⟩ := h
      refine Or.inl ⟨j, Finset.sum_eq_single j (fun i _ hij => hχ0 i p (hsep i j hij p ?_)) fun h => absurd (Finset.mem_univ j) h⟩
      by_contra hcon
      exact hj (hχ0 j p (by linarith [not_le.mp hcon]))
    · push Not at h
      exact Or.inr (Finset.sum_eq_zero fun i _ => h i)
  -- the multiplier `χ (λ(τ)/λ(t))²`
  let κ (j) : ℝ := (filledDoublingScale d (τ j) / filledDoublingScale d (filledDoublingA d)) ^ 2
  have hka := filledDoublingScale_ge_half hd0.le hd (le_refl (filledDoublingA d))
  have hκ0 (j) : 0 ≤ κ j := sq_nonneg _
  have hκ (j) : κ j ≤ 4 * Λ ^ 2 := by
    have h1 : filledDoublingScale d (τ j) / filledDoublingScale d (filledDoublingA d) ≤ 2 * Λ := by
      rw [div_le_iff₀ (by linarith)]
      have := hkΛ j
      nlinarith
    calc κ j ≤ (2 * Λ) ^ 2 := pow_le_pow_left₀ (div_nonneg (hk j).le (by linarith)) h1 2
      _ = _ := by ring
  let m (j) : FilledCylinder (filledDoublingA d) → ℝ := fun p => κ j * (χ j p * scaleRatio d p.1.val)
  have hm1 (j) (p) : |m j p| ≤ 4 * Λ ^ 2 := by
    have h1 := hχm j p
    have h2 := scaleRatio_mem hd0.le hd p.1.property
    have h3 : χ j p * scaleRatio d p.1.val ≤ 1 := mul_le_one₀ h1.2 h2.1 h2.2
    have h4 : 0 ≤ χ j p * scaleRatio d p.1.val := mul_nonneg h1.1 h2.1
    rw [abs_of_nonneg (mul_nonneg (hκ0 j) h4)]
    exact (mul_le_of_le_one_right (hκ0 j) h3).trans (hκ j)
  have hmL (j) (p q) : |m j p - m j q| ≤ 4 * Λ ^ 2 * (2 + L) * dist p q := by
    have h1 := hχm j q
    have h2 := scaleRatio_mem hd0.le hd p.1.property
    have h3 : |scaleRatio d p.1.val - scaleRatio d q.1.val| ≤ 2 * dist p q :=
      (scaleRatio_lipschitz hd0.le hd p.1.property q.1.property).trans
        (mul_le_mul_of_nonneg_left (le_max_left (dist p.1 q.1) _) (by norm_num))
    have e : m j p - m j q = κ j * ((χ j p - χ j q) * scaleRatio d p.1.val +
        χ j q * (scaleRatio d p.1.val - scaleRatio d q.1.val)) := by
      simp only [m]
      ring
    rw [e, abs_mul, abs_of_nonneg (hκ0 j)]
    have h6 : |(χ j p - χ j q) * scaleRatio d p.1.val + χ j q * (scaleRatio d p.1.val - scaleRatio d q.1.val)| ≤
        (2 + L) * dist p q := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg h2.1, abs_of_nonneg h1.1]
      have h4 := mul_le_mul (hχL j p q) h2.2 h2.1 (mul_nonneg hL dist_nonneg)
      have h5 := mul_le_mul h1.2 h3 (abs_nonneg _) zero_le_one
      linarith
    exact (mul_le_mul (hκ j) h6 (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have hGj (j) := hG.mul hα1.le hM (by positivity : 0 ≤ 4 * Λ ^ 2) (by positivity : 0 ≤ 4 * Λ ^ 2 * (2 + L)) (hm1 j) (hmL j)
  have hnearj (j) := exists_mixNearSource hd0.le hd hα hα1.le hδ.le ⟨τ j, hτa j⟩ τ c Sh j rfl (r0 := r0) (by
      match j with
      | .inl j => exact Or.inr (by have := hgeo.far j; change _ ≤ (tF j).val; linarith)
      | .inr j => exact Or.inl rfl) (by positivity) hR hr0
    (by linarith) (by have := mul_le_mul_of_nonneg_right (hkΛ j) hr0.le; linarith) rfl hSh
    (fun i hij p hp => hsep i j hij p hp) (hGj j) (fun p hp => by
      simp only [m]
      rw [hχ0 j p hp, zero_mul, mul_zero, zero_mul])
  choose q hq hqP using hnearj
  -- the source away from the holes
  let mf : FilledCylinder (filledDoublingA d) → ℝ := fun p => 1 - ∑ j, χ j p
  have hmf1 (p) : |mf p| ≤ 1 := by
    simp only [mf]
    rcases hsum p with ⟨j, hj⟩ | h
    · rw [hj, abs_le]
      constructor <;> linarith [(hχm j p).1, (hχm j p).2]
    · rw [h]
      norm_num
  have hmfL (p p') : |mf p - mf p'| ≤ (γ + β : ℕ) * L * dist p p' := by
    have e : mf p - mf p' = ∑ j, (χ j p' - χ j p) := by
      simp only [mf, Finset.sum_sub_distrib]
      ring
    rw [e]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j _ => hχL j p' p).trans (le_of_eq ?_))
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul, dist_comm]
    ring
  have hGf := hG.mul hα1.le hM zero_le_one (by positivity : 0 ≤ (γ + β : ℕ) * L) hmf1 hmfL
  obtain ⟨H, hH, hHn⟩ := hsrc hd0.le hd hδ.le hδ1.le τ c Sh (by positivity) hr0 (by linarith) hSh hGf fun p ⟨j, hj⟩ => by
    have h1 : ∑ i, χ i p = 1 := by
      rw [Finset.sum_eq_single j (fun i _ hij => hχ0 i p (hsep i j hij p (by linarith)))
        fun h => absurd (Finset.mem_univ j) h]
      exact centreCut_one hr0 hj
    simp only [mf]
    rw [h1, sub_self, zero_mul]
  -- the solution
  have hN := IsFilledField.sum_small (hd0 := hd0.le) (hd := hd) Finset.univ hR hR1
    (fun j => holeSourceField_isFilledField hd0 hd hα hα1 hδ hδ1 ⟨τ j, hτa j⟩ (c j) (q j))
    (fun j => hnear hd0 hd ⟨τ j, hτa j⟩ (c j) (hτT j) hR hR1 hdY (by positivity) (q j) (hq j).toIsHoleSource)
  have hF := farSourceField_isFilledField hd0 hd hα hα1 hδ hδ1 H
  have hκ4 (j) := hheight hd0 hd τ c Sh hτa hτT (fun i j hij p => hgeo.centre_gap hij p) hR hR1 hdY
    (by positivity) j (by
      match j with
      | .inl j => exact Or.inr (by have := hgeo.far j; change _ ≤ (tF j).val; linarith)
      | .inr j => exact Or.inl rfl) (q j) (hq j) k hk1 hk2
  have hheightu := (SheetHeightBound.sum Finset.univ fun j => hκ4 j (fun j => stripRadius d (τ j) k) rfl hκg).add
    (hfarN hd0 hd τ c Sh (fun j => stripRadius d (τ j) k) (fun j => (hκg j).trans (by linarith)) H)
  have hbound2 := mixed_particular_scalar (b := ((γ + β : ℕ) : ℝ)) (mul_nonneg hB40 (pow_nonneg (by linarith : 0 ≤ Y) n4)) hB5 hK hP
    hg hA1 hC hM hY1 (Nat.cast_nonneg _) hdY (norm_nonneg H) hHn
  have hd2 : 0 ≤ 1 + |d|⁻¹ := by positivity
  have hFs : SmallCutTraces α d R (farSourceField hd0 hd hα hα1 hδ hδ1 H) ((B2 + B3) * (1 + |d|⁻¹) * ‖H‖) := by
    have hn := mul_nonneg hd2 (norm_nonneg H)
    refine ⟨fun θ1 => (hfarH hd0 hd (boundaryHeight d) θ1 rfl hR hR1 H).mono ?_,
      fun t1 θ1 h7 _ => (hfarF hd0 hd t1 θ1 h7 hR hR1 H).mono ?_⟩
    · linarith [mul_nonneg hB3 hn]
    · linarith [mul_nonneg hB2 hn]
  have hu := hN.1.add hF
  have huT := hN.2.add hR hR1 hN.1 hF hFs
  have hbound := mixed_particular_scalar (b := ((γ + β : ℕ) : ℝ)) hB1 (add_nonneg hB2 hB3) hK hP hg hA1 hC hM hY1
    (Nat.cast_nonneg _) hdY (norm_nonneg H) hHn
  have hM' : ∑ _i : Fin γ ⊕ Fin β, B1 * Y ^ 44 * (40 * ((4 * Λ ^ 2 + 4 * Λ ^ 2 * (2 + L)) * M)) +
      (B2 + B3) * (1 + |d|⁻¹) * ‖H‖ ≤ (B1 * (160 * A ^ 2 * (3 + 32 * P * A / g)) + (B2 + B3) * (2 * C) *
        (K * (1 + 32 * P * A / g) * (16 * A / g) ^ 3)) * (1 + (γ + β : ℕ)) ^ 2 * Y ^ 74 * M := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul]
    exact hbound
  have hb0 : (0 : ℝ) ≤ (1 + (γ + β : ℕ)) ^ 2 := by positivity
  have hY44 : 1 ≤ Y ^ 44 := one_le_pow₀ hY1
  have hM1 : E1 * (1 + (γ + β : ℕ)) ^ 2 * Y ^ 74 * M ≤
      (E1 + (E2 + E3) + B4 + 4 / g) * (1 + (γ + β : ℕ)) ^ 2 * Y ^ 74 * M := by
    gcongr
    linarith
  have hM2 : ∑ _i : Fin γ ⊕ Fin β, B4 * Y ^ n4 * (40 * ((4 * Λ ^ 2 + 4 * Λ ^ 2 * (2 + L)) * M)) +
      B5 * (1 + |d|⁻¹) * ‖H‖ ≤ (E1 + (E2 + E3) + B4 + 4 / g) * (1 + (γ + β : ℕ)) ^ 2 * Y ^ (n4 + 74) * M := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul]
    have h1 : B4 * Y ^ n4 * (40 * ((4 * Λ ^ 2 + 4 * Λ ^ 2 * (2 + L)) * M)) ≤
        B4 * Y ^ n4 * Y ^ 44 * (40 * ((4 * Λ ^ 2 + 4 * Λ ^ 2 * (2 + L)) * M)) :=
      mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) hY44) (by positivity)
    refine ((add_le_add_left (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (γ + β))) _).trans hbound2).trans ?_
    have h2 : B4 * Y ^ n4 * (160 * A ^ 2 * (3 + 32 * P * A / g)) + B5 * (2 * C) * (K * (1 + 32 * P * A / g) * (16 * A / g) ^ 3) ≤
        (E1 + (E2 + E3) + B4 + 4 / g) * Y ^ n4 := by
      have h3 : 1 ≤ Y ^ n4 := one_le_pow₀ hY1
      calc _ = E2 * Y ^ n4 + E3 := by rw [hE2, hE3]; ring
        _ ≤ E2 * Y ^ n4 + E3 * Y ^ n4 := add_le_add_right (le_mul_of_one_le_right hE30 h3) _
        _ = (E2 + E3) * Y ^ n4 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    calc _ ≤ (E1 + (E2 + E3) + B4 + 4 / g) * Y ^ n4 * (1 + (γ + β : ℕ)) ^ 2 * Y ^ 74 * M := by gcongr
      _ = _ := by rw [pow_add]; ring
  refine ⟨_, ⟨fun p hp _ => hu.regular hp, fun p hp hj => ?_, fun p hp hj => ?_, fun θ _ => hu.field.neumann θ fun j => j.elim,
    hu.field.periodic, ?_, hu.decay⟩, fun j σ hσ => ?_, hu.mixRay hR hR1 hgeo,
    SmallCutTraces.mix ⟨fun θ1 => (huT.1 θ1).mono (hM'.trans hM1), fun t1 θ1 h7 h1 => (huT.2 t1 θ1 h7 h1).mono (hM'.trans hM1)⟩ hgeo,
    hheightu.mono hM2⟩
  · refine ((hG.continuousAt hα hSh0 fun j => ?_).comp (continuous_sheetJetPoint _).continuousAt).continuousWithinAt
    rw [centreDist_sheetJetPoint _ _ hp]
    exact hj j
  · refine (hu.field.equation p hp fun j => j.elim).trans ?_
    have ht : (sheetJetPoint (filledDoublingA d) p).1.val = p.1 := halfLineRetraction_eq hp.le
    have h1 (j) : (filledDoublingScale d p.1) ^ 2 * filledPhysicalPeriodizedForcing ⟨τ j, hτa j⟩ (c j) (q j).val
        (sheetJetPoint (filledDoublingA d) p) =
        χ j (sheetJetPoint (filledDoublingA d) p) * G (sheetJetPoint (filledDoublingA d) p) := by
      rw [hqP j p hp.le (hj j).le]
      simp only [m, κ, scaleRatio, ht]
      have h2 := (filledDoublingScale_pos_all hd0.le hd p.1).ne'
      have h3 := (hk j).ne'
      have h4 : filledDoublingScale d (filledDoublingA d) ≠ 0 := by linarith
      field_simp
    have h2 : (filledDoublingScale d p.1) ^ 2 * (Real.exp (-δ * (sheetJetPoint (filledDoublingA d) p).1.val) *
        values H (sheetJetPoint (filledDoublingA d) p) /
          filledNativeToCylinderFactor d (sheetJetPoint (filledDoublingA d) p).1.val) =
        mf (sheetJetPoint (filledDoublingA d) p) * G (sheetJetPoint (filledDoublingA d) p) := by
      rw [hH, ht]
      exact far_source_scalar (filledDoublingScale_pos_all hd0.le hd p.1)
    rw [Finset.sum_congr rfl fun j _ => h1 j, h2, ← Finset.sum_mul, ← add_mul]
    simp only [mf]
    ring
  · exact hu.field.bounded.elim fun B hB => ⟨filledDoublingA d, B, hB⟩
  · refine (hasSideTraces_of_regular (S0 := g / 4) (hSh0 j) fun z hz => ?_).traceable (by linarith [hSh j])
    have h := ((hgeo.holeSides hg1 j).point (c := c j) (by linarith [Real.pi_gt_three]) hσ hz).1
    exact ⟨h, hu.regular h⟩


end Steklov.Realization.Analytic
