module

public import SteklovLean.Realization.Analytic.DoublingNecks
public import SteklovLean.Realization.Analytic.HalfCollarForce

@[expose] public section

/-! **lem:continuity: the placement of the necks and the force.** The frames of the centres which place the necks in space are smooth functions of the lifted finite data and the point. Hence the placed necks of
the doubling are locally functions of the lifted data, the numbers of the bridge, the length of the neck and the point, and these data are continuous in the force. -/
noncomputable section
open scoped Topology ContDiff
open Set Filter Metric Function
namespace Steklov.Realization.Analytic
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.BridgeTail SteklovLean.Realization.Finite.AnnulusGraph
open SteklovLean.Realization.Finite.ForceBallField SteklovLean.Realization.Finite.InitialError
open Collar
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- The frame of the full centre `i` as a function of the lifted data and the point. -/
def fullPlaceLift {U W : Type} [Fintype U] [Fintype W] (c : ℝ) (i : U) (y : LiftedData U W × ExteriorAmbient) : ExteriorAmbient :=
  annulusPosition c (y.1.1 i).1 (y.1.1 i).2 + fullAxes c (y.1.1 i).1 (y.1.1 i).2 y.2

theorem fullPlaceLift_smooth {U W : Type} [Fintype U] [Fintype W] {c : ℝ} (hc : 0 < c) (hc1 : c < 1) (i : U) : ContDiff ℝ ∞ (fullPlaceLift (W := W) c i) := by
  obtain ⟨p1, p2⟩ := annulusVectors_contDiff c
  have t : ContDiff ℝ ∞ fun y : LiftedData U W × ExteriorAmbient => (y.1.1 i).1 := by fun_prop
  have a : ContDiff ℝ ∞ fun y : LiftedData U W × ExteriorAmbient => (y.1.1 i).2 := by fun_prop
  have m := t.prodMk a
  have co (k : Fin 3) : ContDiff ℝ ∞ fun y : LiftedData U W × ExteriorAmbient => y.2 k := (contDiff_euclidean.mp contDiff_snd) k
  have l : ContDiff ℝ ∞ fun y : LiftedData U W × ExteriorAmbient => annulusRadius c (y.1.1 i).1 := (contDiff_const.mul Real.contDiff_cosh : ContDiff ℝ ∞ (annulusRadius c)).comp t
  have l0 (y : LiftedData U W × ExteriorAmbient) : annulusRadius c (y.1.1 i).1 ≠ 0 := (annulusRadius_pos hc hc1 _).ne'
  have v1 : ContDiff ℝ ∞ fun y : ℝ × ℝ => annulusTimeVector c y.1 y.2 := by
    apply (contDiff_piLp 2).2
    intro i
    fin_cases i <;> simp [annulusTimeVector] <;> fun_prop
  have v2 : ContDiff ℝ ∞ fun y : ℝ × ℝ => annulusAngleVector c y.1 y.2 := by
    apply (contDiff_piLp 2).2
    intro i
    fin_cases i <;> simp [annulusAngleVector, annulusRadius] <;> fun_prop
  exact (p1.comp m).add (((((co 0).div l l0).smul (v1.comp m)).add (((co 1).div l l0).smul (v2.comp m))).add ((co 2).smul (p2.comp m)))

theorem fullPlaceLift_eq {U W : Type} [Fintype U] [Fintype W] {c : ℝ} (hc : 0 < c) (hc1 : c < 1) {A : FiniteDoublingData c U W} {P : LiftedData U W} (L : IsLift A P) (i : U) (X : ExteriorAmbient) :
    fullPlace hc hc1 (A.fullPole i).val X = fullPlaceLift c i (P, X) := by
  rw [fullPlace_apply]
  set θ := Real.Angle.toReal (A.fullPole i).val.2 with hθ
  have ang : ((θ : ℝ) : Real.Angle) = ((P.1 i).2 : ℝ) := (Real.Angle.coe_toReal _).trans (L.angle i)
  have ec : Real.cos θ = Real.cos (P.1 i).2 := by rw [← Real.Angle.cos_coe, ← Real.Angle.cos_coe, ang]
  have es : Real.sin θ = Real.sin (P.1 i).2 := by rw [← Real.Angle.sin_coe, ← Real.Angle.sin_coe, ang]
  have e0 : annulusCylinderPosition c (A.fullPole i).val = annulusPosition c (A.fullPole i).val.1 θ := by
    have h := annulusCylinderPosition_coe c (A.fullPole i).val.1 θ
    have e : ((A.fullPole i).val.1, ((θ : ℝ) : AddCircle (2 * Real.pi))) = (A.fullPole i).val := Prod.ext rfl (Real.Angle.coe_toReal _)
    rw [e] at h
    exact h
  rw [e0, L.height i]
  unfold fullPlaceLift
  have e1 : annulusPosition c (P.1 i).1 θ = annulusPosition c (P.1 i).1 (P.1 i).2 := by unfold annulusPosition annulusCoordinates; rw [ec, es]
  have e2 : fullAxes c (P.1 i).1 θ X = fullAxes c (P.1 i).1 (P.1 i).2 X := by
    unfold fullAxes annulusTimeVector annulusAngleVector annulusNormal
    simp only [LinearMap.coe_mk, AddHom.coe_mk, ec, es]
  rw [e1, e2]

/-- The frame of the boundary mark `j` as a function of the lifted data and the point. -/
def halfPlaceLift {U W : Type} [Fintype U] [Fintype W] (c : ℝ) (j : W) (y : LiftedData U W × ExteriorAmbient) : ExteriorAmbient := turn (y.1.2.1 j) (halfFrame c 0 y.2)

theorem halfPlaceLift_smooth {U W : Type} [Fintype U] [Fintype W] (c : ℝ) (j : W) : ContDiff ℝ ∞ (halfPlaceLift (U := U) c j) := by
  have gen (O : ExteriorAmbient ≃ₗᵢ[ℝ] ExteriorAmbient) : ContDiff ℝ ∞ fun y : LiftedData U W × ExteriorAmbient => turn (y.1.2.1 j) (O y.2) := by
    have h1 : ContDiff ℝ ∞ fun y : LiftedData U W × ExteriorAmbient => y.1.2.1 j := by fun_prop
    have h2 : ContDiff ℝ ∞ fun y : LiftedData U W × ExteriorAmbient => O y.2 := O.contDiff.comp contDiff_snd
    exact ContDiff.comp (g := fun v : ℝ × ExteriorAmbient => turn v.1 v.2) (f := fun y : LiftedData U W × ExteriorAmbient => (y.1.2.1 j, O y.2)) turn_smooth (h1.prodMk h2)
  exact gen (halfFrame c 0)

theorem halfPlaceLift_eq {U W : Type} [Fintype U] [Fintype W] {c : ℝ} {A : FiniteDoublingData c U W} {P : LiftedData U W} (L : IsLift A P) (j : W) (X : ExteriorAmbient) :
    halfFrame c (A.boundaryAngle j) X = halfPlaceLift c j (P, X) := by
  have ang : ((Real.Angle.toReal (A.boundaryAngle j) : ℝ) : Real.Angle) = ((P.2.1 j : ℝ) : Real.Angle) := (Real.Angle.coe_toReal _).trans (L.boundary j)
  change articleAnnulusAzimuthRotation _ _ = articleAnnulusAzimuthRotation _ (articleAnnulusAzimuthRotation _ _)
  rw [ang]
  congr 1
  rw [Real.Angle.toReal_zero]
  ext i
  fin_cases i <;> simp [articleAnnulusAzimuthRotation]

/-- **The placed necks of the doubling depend on the force through continuous data only.** As `doubling_necks_and_force`, for the necks in space: the values are taken after the frame of the centre. -/
theorem doubling_placed_necks_and_force (γ b : ℕ) [NeZero γ] [NeZero b] {χ : ℝ → ℝ} (hc : ContDiff ℝ ∞ χ) (he : ∀ x, χ (-x) = χ x) (hs : tsupport χ ⊆ Ioo (-1) 1) (hn : ∀ x, 0 ≤ χ x) (hm : 0 < forceMass χ)
    {ψ : ℝ → ℝ} (cψ : ContDiff ℝ ∞ ψ) (ψ0 : ∀ x ≤ -1, ψ x = 0) (ψ1 : ∀ x, -(1 / 2) ≤ x → ψ x = 1) : ∃ δ r : ℝ, 0 < δ ∧ 0 < r ∧ ∀ᶠ d : ℝ in 𝓝[>] 0,
    let τ := referenceWaist γ b d
    let u := realizationCriticalParameter d
    let nF := fun i F => (fullNumbers γ b d δ i F, cutLength τ (fullNumbers γ b d δ i F).1)
    let nH := fun j F => (halfNumbers' γ b d r j F, cutLength τ (halfNumbers' γ b d r j F).1)
    ContinuousOn (referenceLift γ b d) (closedBall 0 (d ^ 2)) ∧ (∀ i, ContinuousOn (nF i) (closedBall 0 (d ^ 2))) ∧ (∀ j, ContinuousOn (nH j) (closedBall 0 (d ^ 2))) ∧
    ∀ F₀ ∈ closedBall (0 : IndependentDoublingForces γ b) (d ^ 2), ∀ v₀ : ℝ × ℝ,
      (∀ i : ZMod γ, |v₀.1| < (nF i F₀).2 + 1 / 8 → ∃ N : (LiftedData (ZMod γ) (ZMod b) × (ℝ × ℝ × ℝ × ℝ) × ℝ) × ℝ × ℝ → ExteriorAmbient, ContDiffAt ℝ ∞ N ((referenceLift γ b d F₀, nF i F₀), v₀) ∧
        ∀ᶠ y : IndependentDoublingForces γ b × ℝ × ℝ in 𝓝[closedBall 0 (d ^ 2) ×ˢ univ] (F₀, v₀),
          ∀ z : AdmissibleCriticalDoublingCoordinates γ b d, z.val = input γ b (branchRadius γ b) d y.1 →
            let A := ForceBallField.referenceData γ b d z
            ∀ (h0 : 0 < u) (h1 : u < 1) (h : fullGraphs A τ d) (α K S : ℝ) (B gap : ℝ × ℝ → ℝ), fullMatchedData A τ d α K i B gap → 0 < S → τ * A.fullWeight i * Real.cosh S = 5 / 2 * Real.sqrt τ →
              fullPlace h0 h1 (A.fullPole i).val (doublingFullNeck h0 h1 h χ ψ S i B gap y.2) = N ((referenceLift γ b d y.1, nF i y.1), y.2)) ∧
      (|v₀.2| ≤ Real.pi / 2 → ∀ j : ZMod b, |v₀.1| < (nH j F₀).2 + 1 / 8 → ∃ N : (LiftedData (ZMod γ) (ZMod b) × (ℝ × ℝ × ℝ × ℝ) × ℝ) × ℝ × ℝ → ExteriorAmbient,
        ContDiffWithinAt ℝ 6 N {y | |y.2.2| ≤ Real.pi / 2} ((referenceLift γ b d F₀, nH j F₀), v₀) ∧
        ∀ᶠ y : IndependentDoublingForces γ b × ℝ × ℝ in 𝓝[closedBall 0 (d ^ 2) ×ˢ {v | |v.2| ≤ Real.pi / 2}] (F₀, v₀),
          ∀ z : AdmissibleCriticalDoublingCoordinates γ b d, z.val = input γ b (branchRadius γ b) d y.1 →
            let A := ForceBallField.referenceData γ b d z
            ∀ (r₃ : ℝ) (h : collarAtlas A τ d r₃) (α K S : ℝ) (B : ℝ → ℝ → ℝ) (v : ℂ → ℝ), forcedHalfData A τ d α K j B v → 0 < S → τ * A.boundaryWeight j * Real.cosh S = 5 / 2 * Real.sqrt τ →
              halfFrame u (A.boundaryAngle j) (doublingHalfNeck h χ ψ S j B v y.2) = N ((referenceLift γ b d y.1, nH j y.1), y.2)) := by
  obtain ⟨δ, r, hδ, hr, necks⟩ := doubling_necks_and_force γ b hc he hs hn hm cψ ψ0 ψ1
  refine ⟨δ, r, hδ, hr, ?_⟩
  have half2 : ∀ᶠ d : ℝ in 𝓝[>] 0, d < 1 / 2 := nhdsWithin_le_nhds (gt_mem_nhds (by norm_num))
  filter_upwards [necks, half2, self_mem_nhdsWithin] with d necks d2 d0
  change 0 < d at d0
  intro τ u nF nH
  obtain ⟨hu, hu1⟩ := realizationCriticalParameter_mem_Ioo (show d ∈ Ioo (0 : ℝ) 1 from ⟨d0, by linarith⟩)
  obtain ⟨cL, cF, cH, necks⟩ := necks
  refine ⟨cL, cF, cH, fun F₀ hF₀ v₀ => ⟨fun i l => ?_, fun l2 j l => ?_⟩⟩
  · obtain ⟨N, cN, ev⟩ := (necks F₀ hF₀ v₀).1 i l
    refine ⟨fun y => fullPlaceLift u i (y.1.1, N y), ContDiffAt.comp ((referenceLift γ b d F₀, nF i F₀), v₀) (g := fullPlaceLift u i)
      (f := fun y : (LiftedData (ZMod γ) (ZMod b) × (ℝ × ℝ × ℝ × ℝ) × ℝ) × ℝ × ℝ => (y.1.1, N y)) (fullPlaceLift_smooth hu hu1 i).contDiffAt (contDiffAt_fst.fst.prodMk cN), ?_⟩
    filter_upwards [ev] with y h1 z hz _ h0 h1' h α K S B gap data hS hcut
    rw [fullPlaceLift_eq h0 h1' (referenceLift_isLift γ b hz) i, h1 z hz h0 h1' h α K S B gap data hS hcut]
  · obtain ⟨N, cN, ev⟩ := (necks F₀ hF₀ v₀).2 l2 j l
    refine ⟨fun y => halfPlaceLift u j (y.1.1, N y), ContDiffAt.comp_contDiffWithinAt ((referenceLift γ b d F₀, nH j F₀), v₀) (g := halfPlaceLift u j)
      (f := fun y : (LiftedData (ZMod γ) (ZMod b) × (ℝ × ℝ × ℝ × ℝ) × ℝ) × ℝ × ℝ => (y.1.1, N y)) ((halfPlaceLift_smooth u j).contDiffAt.of_le (by simp)) (contDiffWithinAt_fst.fst.prodMk cN), ?_⟩
    filter_upwards [ev] with y h1 z hz _ r₃ h α K S B v data hS hcut
    rw [halfPlaceLift_eq (referenceLift_isLift γ b hz) j, h1 z hz r₃ h α K S B v data hS hcut]


end Steklov.Realization.Analytic
