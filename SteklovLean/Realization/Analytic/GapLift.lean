module

public import SteklovLean.Realization.Analytic.FieldLift
public import SteklovLean.Realization.Analytic.FullGap

@[expose] public section

/-! **lem:continuity: the gap functions of the full bridges are smooth jointly in the finite data and the point**, on the punctured disc `0 < |x| ≤ 2 R`. -/
noncomputable section
open scoped Topology ContDiff NNReal Manifold
open Set Filter Metric Function Manifold
namespace Steklov.Realization.Analytic
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.ForceBallField
open SteklovLean.Realization.Finite.InitialError SteklovLean.MazetMendesHalfCylinder
open SteklovLean.FraserSargentProperEmbedding (HalfCylinder)
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {U V : Type} [Fintype U] [Fintype V]

/-- The density of the middle graph as a function of the centre and the point. -/
def middleDensity (c δ : ℝ) (y : ℝ × ℝ × ℝ) : ℝ := fullBaseDensity (fun x => fullMiddle c δ (y.1, x)) y.2

/-- The gap function of the bridge `i` as a function of the lifted data and the point. -/
def fullGapLift (c τ d δ : ℝ) (i : U) (y : LiftedData U V × ℝ × ℝ) : ℝ :=
  middleDensity c δ ((y.1.1 i).1, y.2) * (τ * liftedField c d (y.1, y.1.1 i + fullPoint c δ ((y.1.1 i).1, y.2)))

theorem middleDensity_contDiffAt {c δ : ℝ} {y : ℝ × ℝ × ℝ} (h : ContDiffAt ℝ ∞ (fullMiddle c δ) y) : ContDiffAt ℝ ∞ (middleDensity c δ) y := by
  have ev : ∀ᶠ z in 𝓝 y, ContDiffAt ℝ 1 (fullMiddle c δ) z := (h.of_le (by exact_mod_cast le_top)).eventually (by simp)
  have D : ContDiffAt ℝ ∞ (fderiv ℝ (fullMiddle c δ)) y := h.fderiv_right (by simp)
  have g (v : ℝ × ℝ) : ContDiffAt ℝ ∞ (fun z => fderiv ℝ (fullMiddle c δ) z (0, v)) y := D.clm_apply contDiffAt_const
  have m : ContDiffAt ℝ ∞ (fun z => Real.sqrt (1 + fderiv ℝ (fullMiddle c δ) z (0, (1, 0)) ^ 2 + fderiv ℝ (fullMiddle c δ) z (0, (0, 1)) ^ 2)) y :=
    ((contDiffAt_const.add ((g _).pow 2)).add ((g _).pow 2)).sqrt (by positivity)
  refine m.congr_of_eventuallyEq (ev.mono fun z hz => ?_)
  have e : HasFDerivAt (fun x => fullMiddle c δ (z.1, x)) ((fderiv ℝ (fullMiddle c δ) z).comp (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ))) z.2 :=
    HasFDerivAt.comp z.2 (f := fun x => (z.1, x)) (hz.differentiableAt (by simp)).hasFDerivAt (hasFDerivAt_prodMk_right z.1 z.2)
  unfold middleDensity fullBaseDensity
  rw [e.fderiv]
  rfl

/-- A nonzero small increment leaves the pole. -/
theorem offPole_add {p w : ℝ × ℝ} (hw : ‖w‖ < 1) (h0 : w ≠ 0) : OffPole (p + w) p := by
  intro e
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp e
  have re := congrArg Complex.re hn
  have im := congrArg Complex.im hn
  simp at re im
  have b : |w.2| < 1 := (norm_snd_le w).trans_lt hw
  have n0 : n = 0 := by
    by_contra hne
    have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hne
    rw [im, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)] at b
    nlinarith [Real.pi_gt_three]
  rw [n0] at im
  exact h0 (Prod.ext re (by simpa using im))

/-- **Joint smoothness of the gap function.** The hypotheses say that the poles are at height more than `artanh c + 1 + δ`, and that the disc of radius `δ` about the pole `i` contains no other pole. -/
theorem exists_fullGapLift_contDiffAt : ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ {c δ : ℝ} (τ d : ℝ), 1 / 2 ≤ c → c < 1 → criticality c ≠ 0 → 0 < δ → δ ≤ δ₀ → ∀ (P : LiftedData U V) (i : U) (x : ℝ × ℝ),
    (∀ j, Real.artanh c + 1 + δ < (P.1 j).1) → (∀ j, j ≠ i → ∀ w : ℝ × ℝ, ‖w‖ < δ → OffPole (P.1 i + w) (P.1 j)) → x ≠ 0 → ‖x‖ < δ / 4 * annulusRadius c (P.1 i).1 →
      ContDiffAt ℝ ∞ (fullGapLift c τ d δ i) (P, x) ∧
      ∀ A : FiniteDoublingData c U V, IsLift A P → fullGap A τ d δ i x = fullGapLift c τ d δ i (P, x) := by
  obtain ⟨δ₁, h₁, point⟩ := exists_middlePoint_contDiffAt
  obtain ⟨δ₂, h₂, middle⟩ := exists_fullMiddle_contDiffAt
  refine ⟨min 1 (min δ₁ δ₂), by positivity, fun {c δ} τ d hc hc1 hcrit hδ hδ' P i x high sep hx hs => ?_⟩
  have m0 : δ ≤ 1 := hδ'.trans (min_le_left _ _)
  have m1 : δ ≤ δ₁ := hδ'.trans ((min_le_right _ _).trans (min_le_left _ _))
  have m2 : δ ≤ δ₂ := hδ'.trans ((min_le_right _ _).trans (min_le_right _ _))
  have c0 : 0 < c := by linarith
  obtain ⟨sm, mem, sol⟩ := (point c0 hc1 hδ m1).2 ((P.1 i).1, x) hs
  let w := fullPoint c δ ((P.1 i).1, x)
  have hw : ‖w‖ < δ := mem_ball_zero_iff.mp mem
  have w0 : w ≠ 0 := by
    intro e
    change physicalRadiusNormalizedCoordinates (P.1 i).1 w = (annulusRadius c (P.1 i).1)⁻¹ • x at sol
    rw [e, show (0 : ℝ × ℝ) = (0, 0) from rfl, physicalRadiusNormalizedCoordinates_zero] at sol
    exact (smul_ne_zero (inv_pos.mpr (annulusRadius_pos c0 hc1 _)).ne' hx) sol.symm
  have off (j) : OffPole (P.1 i + w) (P.1 j) := by
    by_cases h : j = i
    · rw [h]; exact offPole_add (hw.trans_le m0) w0
    · exact sep j h w hw
  have ht : Real.artanh c + 1 < (P.1 i + w).1 := by
    have := (abs_le.mp ((norm_fst_le w).trans hw.le)).1
    change _ < (P.1 i).1 + w.1
    linarith [high i]
  constructor
  · have q : ContDiffAt ℝ ∞ (fun y : LiftedData U V × ℝ × ℝ => ((y.1.1 i).1, y.2)) (P, x) := (by fun_prop : ContDiff ℝ ∞ _).contDiffAt
    have r : ContDiffAt ℝ ∞ (fun y : LiftedData U V × ℝ × ℝ => (y.1, y.1.1 i + fullPoint c δ ((y.1.1 i).1, y.2))) (P, x) :=
      contDiffAt_fst.prodMk ((by fun_prop : ContDiff ℝ ∞ fun y : LiftedData U V × ℝ × ℝ => y.1.1 i).contDiffAt.add (ContDiffAt.comp (P, x) (g := fullPoint c δ) sm q))
    have f := liftedField_contDiffAt (U := U) (V := V) d hc hc1 hcrit (P, P.1 i + w) ht (fun j => by linarith [high j]) off
    exact (ContDiffAt.comp (P, x) (g := middleDensity c δ) (middleDensity_contDiffAt ((middle c0 hc1 hδ m2).2 _ hs)) q).mul
      (contDiffAt_const.mul (ContDiffAt.comp (P, x) (g := liftedField c d) f r))
  · intro A h
    have e := field_eq_liftedField (d := d) h (z := P.1 i + w) (by linarith) off
    have e1 : ((A.fullPole i).val.1 : ℝ) = (P.1 i).1 := h.height i
    have pt : StackOuter.cylinderPoint (Real.artanh c) ((P.1 i).1 + w.1, Real.Angle.toReal (A.fullPole i).val.2 + w.2) = StackOuter.cylinderPoint (Real.artanh c) (P.1 i + w) := by
      unfold StackOuter.cylinderPoint
      refine Prod.ext rfl ?_
      change ((Real.Angle.toReal (A.fullPole i).val.2 + w.2 : ℝ) : Real.Angle) = (((P.1 i).2 + w.2 : ℝ) : Real.Angle)
      rw [Real.Angle.coe_add, Real.Angle.coe_add, Real.Angle.coe_toReal, h.angle i]
      rfl
    unfold fullGap fullGapLift finiteDoublingField
    simp only [e1]
    change _ * (τ * normalizedFiniteDoublingField d A (StackOuter.cylinderPoint (Real.artanh c) ((P.1 i).1 + w.1, Real.Angle.toReal (A.fullPole i).val.2 + w.2))) = _ * (τ * liftedField c d (P, P.1 i + w))
    rw [pt, e]
    rfl


end Steklov.Realization.Analytic
