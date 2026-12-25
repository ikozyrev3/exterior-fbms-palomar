module

public import SteklovLean.Realization.Analytic.DoublingLiftCollected

@[expose] public section

/-! lem:lift for the stacking, in one statement. In the stacking `c = 4/5`, that is `d = -7/25`, and all the centres of
one sheet are half centres on the edge `t = a`. The statement holds for every finite family of half centres whose angles
are at mutual distance at least `gap > 0`, for all small cut radii `R`; the constants depend on the family only through
`gap`. No interface `ExactDoubling*` is used: the uniform gap of the stacking data (thm:finitestacking, item (4)) is the
hypothesis on the angles. -/

noncomputable section
open scoped NNReal Topology
namespace Steklov.Realization.Analytic
open Holder Neck Set MeasureTheory Filter
local instance localInstance_e09fba71_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- **All the properties required in lem:lift, for the lift `E` from the half cut `i`**, on a sheet all of whose centres
are the half centres with angles `A`; every cut has radius `R`. The derivative trace is the Poisson normal derivative of
the even extension of the datum, and it is the scaled metric conormal derivative at every cut. -/
structure HalfCentresCutLift {β : ℕ} (A : Fin β → AddCircle (2 * Real.pi)) {α : ℝ≥0} (hα : 0 < (α : ℝ))
    (hα1 : (α : ℝ) < 1) (δ g B : ℝ) (n : ℕ) {d : ℝ} (hd0 : FilledPole d) (hd : d ≤ 1 / 2) (R : ℝ) (i : Fin β) (θ0 : ℝ)
    (E : HalfMeanZeroC2Jet α → ℝ × ℝ → ℝ) : Prop where
  linear : IsLinearOnSheet (filledDoublingA d) E
  homogeneous : ∀ f, IsHomogeneousLift hd0 hd (filledDoublingA d) θ0 R (E f)
  regular : ∀ f, ∀ p : ℝ × ℝ, filledDoublingA d ≤ p.1 → OutsideHole d (filledDoublingA d) θ0 R p →
    RegularAt (filledDoublingA d) (E f) p
  periodic : ∀ f, ∀ t θ : ℝ, E f (t, θ + 2 * Real.pi) = E f (t, θ)
  height : ∀ f, ∃ κ : ℝ, R < κ ∧ κ ≤ g / 4 ∧ κ⁻¹ ≤ B * (1 + |Real.log R|) ^ n ∧
    LiftHeightBound α δ (filledDoublingA d) θ0 (filledDoublingScale d (filledDoublingA d)) R κ
      (filledDoublingT d + 12) (E f) (B * (1 + |Real.log R|) ^ n * ‖f‖)
  at_half_centres : ∀ f, ∀ j, i ≠ j → ∀ θ1 : ℝ, (θ1 : AddCircle (2 * Real.pi)) = A j →
    OtherCentreBound α d g (filledDoublingA d) θ1 (E f) (B * (1 + |Real.log R|) ^ n * ‖f‖)
  own_traces : ∀ f, HalfCutTraces α d (filledDoublingA d) θ0 R (E f) (fun x => f.val.val.val.1 x)
    (fun x => values (poissonNormalHolderCLM hα hα1 (halfMeanZeroC2ExtensionCLM α f).val).val.1
      (x.val : AddCircle (2 * Real.pi)))
    (B * R * (1 + |Real.log R|) ^ n * ‖f‖)
  half_traces : ∀ f, ∀ j, i ≠ j → ∀ θ1 : ℝ, (θ1 : AddCircle (2 * Real.pi)) = A j →
    HalfCutTraces α d (filledDoublingA d) θ1 R (E f) 0 0 (B * R * (1 + |Real.log R|) ^ n * ‖f‖)

/-- Half cut to half cut at one fixed `d` and one radius `R`, with the constant `K (1/|d|)^41`. -/
theorem half_centres_cross_traces {β : ℕ} (A : Fin β → AddCircle (2 * Real.pi)) {α : ℝ≥0} (hα : 0 < (α : ℝ))
    (hα1 : (α : ℝ) < 1) {d δ gap R : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) (hd0 : FilledPole d) (hd : d ≤ 1 / 2)
    (hR : 0 < R) (hsmall : 2 * R < 1) (hR1 : R ≤ 1) (hgap : 0 < gap) (hRgap : 4 * R < gap)
    (hang : ∀ i j : Fin β, i ≠ j → gap ≤ dist (A i) (A j))
    (t : Ici (filledDoublingA d)) (hcentre : t.val = filledDoublingA d) (i j : Fin β) (hij : i ≠ j) (θ0 θ1 : ℝ)
    (e0 : (θ0 : AddCircle (2 * Real.pi)) = A i) (e1 : (θ1 : AddCircle (2 * Real.pi)) = A j)
    (f : HalfMeanZeroC2Jet α) :
    HalfCutTraces α d t.val θ1 R (halfDataLiftValue hd0 hd t θ0 hcentre hR hR1 hα hα1 hδ hδ1 f) 0 0
      (max (articleBoundaryReceivingPolynomialConstant α δ 0) (articleBoundaryReceivingPolynomialConstant α δ (gap / 8)) *
        (1 / |d|) ^ 41 * R * (1 + |Real.log R|) ^ 2 * ‖f‖) := by
  have hrep := exists_angle_representatives A hij e0 e1
  obtain ⟨θ, hθ, rfl, rfl⟩ := hrep
  have hk : 1 / 2 ≤ filledDoublingScale d t.val := by
    rw [hcentre, filledDoublingScale_at_boundary_height hd0.le hd]; exact filledDoublingC_lower hd
  have hgeom : ∀ i j : Fin β, i ≠ j → 2 * R < filledDoublingScale d t.val *
      dist (t.val, (θ j : AddCircle (2 * Real.pi))) (t.val, (θ i : AddCircle (2 * Real.pi))) := by
    intro i j hij
    have h1 : gap ≤ dist (t.val, (θ j : AddCircle (2 * Real.pi))) (t.val, (θ i : AddCircle (2 * Real.pi))) := by
      rw [Prod.dist_eq, hθ i, hθ j]
      exact (hang j i hij.symm).trans (le_max_right _ _)
    calc 2 * R < 1 / 2 * gap := by linarith
      _ ≤ _ := mul_le_mul hk h1 hgap.le (by linarith)
  have htrunc : t.val ≤ filledDoublingT d + 0 := by rw [add_zero, hcentre]; exact doublingA_le_T hd0 hd
  have hm := articleFiniteCanonicalCrossTraceMatrix hd0 hd hδ hδ1 hα hα1 t θ hcentre hR hsmall hR1 htrunc hgeom
    (fun _ => f)
  obtain ⟨M, hM, _, hent⟩ := hm
  have hrate := articleHalfCentreCanonicalCrossTraceRateConstant_le_inverse_neck_forty_one hd0 hd hδ hδ1 hα hα1 hgap
    A hang t hcentre θ hθ
  refine (hent i j hij).elim fun V h => h.elim fun N h => ?_
  exact crossTraceEntry_traces hd0 hd hδ hδ1 hα hα1 t θ hcentre hR hR1 (fun _ => f)
    (M := M) ((le_of_eq hM).trans hrate) i j ⟨⟨V, N, h.1, h.2.1, h.2.2⟩⟩

set_option maxHeartbeats 1600000 in
/-- **The lifts from the half cuts of a sheet with half centres only**, for all parameters `d` and radii
`R ≤ R₀` with `1/|d| ≤ D (1 + |log R|)`, and all families of angles with gap at least `gap`. The constants depend on `α`, `δ`, `D` and `gap` only.
The height norm is also bounded for every admissible number `k` of excluded strips, `Bₛ Y^{nₛ} ≤ e^{5k} ≤ Eₛ Y^{eₛ}`,
`Y = 1 + |log R|`, with the radius `λ · stripRadius` common to all lifts. -/
theorem half_centres_lifts_at {α : ℝ≥0} (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) {δ gap D : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1)
    (hgap : 0 < gap) (hD : 1 ≤ D) :
    ∃ (Bs : ℝ) (ns : ℕ), 1 ≤ Bs ∧ ∀ {Es : ℝ}, 1 ≤ Es → ∀ es : ℕ, ∃ (B : ℝ) (n : ℕ) (R0 : ℝ), 0 ≤ B ∧ 0 < R0 ∧ ∀ {β : ℕ} (A : Fin β → AddCircle (2 * Real.pi)),
      (∀ i j : Fin β, i ≠ j → gap ≤ dist (A i) (A j)) →
      ∀ {d : ℝ} (hd0 : FilledPole d) (hd : d ≤ 1 / 2) (R : ℝ), 0 < R → R ≤ R0 →
      1 / |d| ≤ D * (1 + |Real.log R|) → ∀ (i : Fin β) (θ0 : ℝ), (θ0 : AddCircle (2 * Real.pi)) = A i →
        ∃ E : HalfMeanZeroC2Jet α → ℝ × ℝ → ℝ,
          HalfCentresCutLift A hα hα1 δ (min 1 gap) B n hd0 hd R i θ0 E ∧
          ∀ f (k : ℕ), Bs * (1 + |Real.log R|) ^ ns ≤ Real.exp (5 * k) → Real.exp (5 * k) ≤ Es * (1 + |Real.log R|) ^ es →
            LiftHeightBound α δ (filledDoublingA d) θ0 (filledDoublingScale d (filledDoublingA d)) R
              (filledDoublingScale d (filledDoublingA d) * stripRadius d (filledDoublingA d) k)
              (filledDoublingT d + 12) (E f) (B * (1 + |Real.log R|) ^ n * ‖f‖) := by
  have hg0 : 0 < min 1 gap := lt_min one_pos hgap
  have hat := halfLift_height_norm_at hα hα1 (L := 12) hδ hδ1 (by norm_num) hD (κ0 := min 1 gap / 4) (by linarith)
  obtain ⟨Bs, ns, hBs, hat⟩ := hat
  refine ⟨Bs, ns, hBs, fun {Es} hEs es => ?_⟩
  have hat := hat hEs es
  obtain ⟨Bh, nh, Rh, hRh, hat⟩ := hat
  have hBh0 := abs_nonneg Bh
  refine (halfLift_height_norm_all_centres hα hα1 (L := 12) hδ hδ1 (by norm_num) hD hg0 (min_le_left _ _)).elim
    fun B1 h1 => h1.elim fun n1 h1 => h1.elim fun R1 h1 => ?_
  refine (half_own_trace_rate (L := 1) hα hδ hδ1 (zero_le_one.trans hD)).elim fun B3 h4 => ?_
  set P := max (articleBoundaryReceivingPolynomialConstant α δ 0)
    (articleBoundaryReceivingPolynomialConstant α δ (gap / 8))
  refine (half_lift_constants B1 0 B3 (|P| * D ^ 41) one_le_halfExtensionConstant).elim fun B hB => ?_
  have hext : ∀ f : HalfMeanZeroC2Jet α, ‖halfMeanZeroC2ExtensionCLM α f‖ ≤ halfNeumannC2ExtensionConstant * ‖f‖ :=
    fun f => norm_halfMeanZeroC2_even_extension_le f
  have hBhK : 0 ≤ |Bh| * halfNeumannC2ExtensionConstant := mul_nonneg hBh0 (zero_le_one.trans one_le_halfExtensionConstant)
  have hBh : |Bh| * halfNeumannC2ExtensionConstant ≤ B + |Bh| * halfNeumannC2ExtensionConstant := le_add_of_nonneg_left hB.1
  have hB1 := hB.2.1.trans (le_add_of_nonneg_right hBhK)
  have hB1' := hB.2.2.1.trans (le_add_of_nonneg_right hBhK)
  have hB3 := hB.2.2.2.2.1.trans (le_add_of_nonneg_right hBhK)
  have hB4 := hB.2.2.2.2.2.trans (le_add_of_nonneg_right hBhK)
  refine ⟨B + |Bh| * halfNeumannC2ExtensionConstant, n1 + 43 + nh, min Rh (min R1 (min (1 / 4) (gap / 8))), add_nonneg hB.1 hBhK,
    by have := h1.1; positivity, ?_⟩
  intro β A hang d hd0 hd R hR hRR hpole i θ0 hθ0
  have hRh' : R ≤ Rh := hRR.trans (min_le_left _ _)
  replace hRR := hRR.trans (min_le_right _ _)
  have hRR1 : R ≤ R1 := hRR.trans (min_le_left _ _)
  have hR4 : R ≤ 1 / 4 := hRR.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hR8 : R ≤ gap / 8 := hRR.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hR1 : R ≤ 1 := by linarith
  have hY : 1 ≤ 1 + |Real.log R| := le_add_of_nonneg_right (abs_nonneg _)
  have hAT := doublingA_le_T hd0 hd
  let t : Ici (filledDoublingA d) := ⟨filledDoublingA d, le_refl (filledDoublingA d)⟩
  have h1 := h1.2 hd0 hd t θ0 rfl hR hR1 hRR1 hpole
  refine ⟨halfDataLiftValue hd0 hd t θ0 rfl hR hR1 hα hα1 hδ hδ1, ?_, fun f k hk1 hk2 => ?_⟩
  rotate_left
  · rw [stripRadius_boundary hd0 hd]
    exact ((hat hd0 hd t θ0 rfl hR hR1 hRh' hpole (halfMeanZeroC2ExtensionCLM α f) k hk1 hk2).2.2.2).mono
      (rate_mono hBh (by omega) hY (norm_nonneg _) (norm_nonneg f) (hext f))
  refine
    { linear := halfLift_linear hd0 hd t θ0 rfl hR hR1 hα hα1 hδ hδ1
      homogeneous := fun f => ⟨fun s θ hs hout =>
          halfDataLiftValue_homogeneous hd0 hd t θ0 rfl hR hR1 hα hα1 hδ hδ1 f ⟨s, hs.le⟩ θ hs hout,
        fun θ hout => halfDataLiftValue_neumann hd0 hd t θ0 hR hR1 hα hα1 hδ hδ1 rfl f θ hout⟩
      regular := fun f p hp hout => halfDataLiftValue_regularAt hd0 hd t θ0 rfl hR hR1 hα hα1 hδ hδ1 f hp hout
      periodic := fun f => halfDataLiftValue_periodic hd0 hd t θ0 rfl hR hR1 hα hα1 hδ hδ1 f
      height := fun f => ?_
      at_half_centres := fun f j hij θ1 hθ1 => ?_
      own_traces := fun f => ?_
      half_traces := fun f j hij θ1 hθ1 => ?_ }
  · refine (h1 (halfMeanZeroC2ExtensionCLM α f)).1.elim fun κ h => ⟨κ, h.1, h.2.1, ?_, ?_⟩
    · exact rate_mono_inverse hB1' one_le_halfExtensionConstant (by omega : n1 ≤ n1 + 43 + nh) hY h.2.2.1
    · exact h.2.2.2.mono (rate_mono hB1' (by omega : n1 ≤ n1 + 43 + nh) hY (norm_nonneg _) (norm_nonneg f) (hext f))
  · refine ((h1 (halfMeanZeroC2ExtensionCLM α f)).2 (filledDoublingA d) θ1
      (by linarith [min_le_left 1 gap]) (fun m => angle_gap_images ?_ m)).mono ?_
    · rw [hθ0, hθ1]; exact (min_le_right _ _).trans (hang j i hij.symm)
    · have h := rate_mono (m := n1) hB1 (by omega : n1 ≤ n1 + 43 + nh) hY (norm_nonneg _) (norm_nonneg f) (hext f)
      exact (le_of_eq (by ring)).trans h
  · have htT : t.val ≤ filledDoublingT d + 1 := by change filledDoublingA d ≤ _; linarith
    refine HalfCutTraces.mono (halfDataLiftValue_own_conormal (L := 1) hd0 hd t θ0 rfl hR hR1 hα hα1 hδ hδ1 htT f)
      (((h4.2 hd0 hd t.property htT hR hR1 hpole (norm_nonneg _)).1).trans ?_)
    exact rate_mono_radius hB3 (by omega : 43 ≤ n1 + 43 + nh) hY hR.le (norm_nonneg _) (norm_nonneg f) (hext f)
  · refine (half_centres_cross_traces A hα hα1 hδ hδ1 hd0 hd hR (by linarith) hR1 hgap (by linarith) hang t rfl i j hij
      θ0 θ1 hθ0 hθ1 f).mono ((inverse_neck_to_log_rate (le_abs_self P) (abs_nonneg P)
        (one_div_nonneg.mpr (abs_nonneg d)) hpole hR.le (norm_nonneg f)).trans ?_)
    exact rate_mono_radius hB4 (by omega : 43 ≤ n1 + 43 + nh) hY hR.le (norm_nonneg f) (norm_nonneg f) (one_mul _).ge


end Steklov.Realization.Analytic
