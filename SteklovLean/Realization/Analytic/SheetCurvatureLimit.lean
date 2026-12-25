module

public import SteklovLean.Realization.Analytic.CurvatureLimit
public import SteklovLean.Realization.Analytic.DoublingNeckTransport

@[expose] public section

/-! **The limit of the curvature on the sheets of the doublings.** For each force of the ball let a chart of the glued sheet and a height `u_F` on it be given. If `u_F ∘ Φ_F` is one height `w` near an inner point `q₀` of the sheet of the force `0`, where `Φ_F` is the map of the sheets, then the
curvature of the graph of `u_F` at `Φ_F q₀` is continuous at `F₀`, provided the graph for `F₀` is an immersion there. -/
noncomputable section
open scoped NNReal Topology ContDiff
namespace Steklov.Realization.Analytic
open Holder Neck Set Filter Metric Function Jets Nonlinear
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.ForceBallField SteklovLean.Realization.Finite.InitialError
open SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.AnnulusGraph Collar
open SteklovLean.Realization.Finite.BridgeTail hiding jetOf
open SteklovLean.Realization.Finite.FreeBoundary
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
local instance localInstance_91470cdd_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
local notation "Phase" => ExteriorAmbient × ExteriorAmbient
local notation "Ω" => articleSectionTwoAuxiliaryAmbientOmega

/-- **A map close to the identity preserves the orientation.** -/
theorem planeJac_pos_of_close {ψ : ℝ × ℝ → ℝ × ℝ} {q : ℝ × ℝ} (hψ : DifferentiableAt ℝ ψ q) (h : ∀ p p', ‖ψ p - ψ p' - (p - p')‖ ≤ 1 / 2 * ‖p - p'‖) : 0 < planeJac ψ q := by
  have d : HasFDerivAt (fun p => ψ p - p) (fderiv ℝ ψ q - ContinuousLinearMap.id ℝ (ℝ × ℝ)) q := hψ.hasFDerivAt.sub (hasFDerivAt_id q)
  have n : ‖fderiv ℝ ψ q - ContinuousLinearMap.id ℝ (ℝ × ℝ)‖ ≤ 1 / 2 := by
    refine d.le_of_lip' (by norm_num) (Eventually.of_forall fun p => ?_)
    refine (congrArg norm (?_ : _ = ψ p - ψ q - (p - q))).trans_le (h p q)
    abel
  have b (v : ℝ × ℝ) (hv : ‖v‖ ≤ 1) : ‖fderiv ℝ ψ q v - v‖ ≤ 1 / 2 := by
    refine ((fderiv ℝ ψ q - ContinuousLinearMap.id ℝ (ℝ × ℝ)).le_opNorm v).trans ?_
    nlinarith [norm_nonneg v, norm_nonneg (fderiv ℝ ψ q - ContinuousLinearMap.id ℝ (ℝ × ℝ))]
  have c (s t : ℝ) (hs : |s| ≤ 1) (ht : |t| ≤ 1) : |s * ((fderiv ℝ ψ q (1, 0)).1 - 1) + t * (fderiv ℝ ψ q (0, 1)).1| ≤ 1 / 2 ∧ |s * (fderiv ℝ ψ q (1, 0)).2 + t * ((fderiv ℝ ψ q (0, 1)).2 - 1)| ≤ 1 / 2 := by
    have h1 := b (s, t) (max_le hs ht)
    have e : fderiv ℝ ψ q (s, t) = s • fderiv ℝ ψ q (1, 0) + t • fderiv ℝ ψ q (0, 1) := by
      rw [← map_smul, ← map_smul, ← map_add]
      congr 1
      ext <;> simp
    rw [e, Prod.norm_def, max_le_iff] at h1
    simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Real.norm_eq_abs] at h1
    refine ⟨(congrArg abs ?_).trans_le h1.1, (congrArg abs ?_).trans_le h1.2⟩ <;> ring
  unfold planeJac
  set x := (fderiv ℝ ψ q (1, 0)).1
  set y := (fderiv ℝ ψ q (0, 1)).1
  set z := (fderiv ℝ ψ q (1, 0)).2
  set t := (fderiv ℝ ψ q (0, 1)).2
  have a1 := c 1 1 (by simp) (by simp)
  have a2 := c 1 (-1) (by simp) (by simp)
  have hx : 1 / 2 + |y| ≤ x := by
    have u1 := (abs_le.mp a1.1).1
    have u2 := (abs_le.mp a2.1).1
    rcases abs_cases y with e | e <;> rw [e.1] <;> linarith
  have ht : 1 / 2 + |z| ≤ t := by
    have u1 := (abs_le.mp a1.2).1
    have u2 := (abs_le.mp a2.2).2
    rcases abs_cases z with e | e <;> rw [e.1] <;> linarith
  have m : (1 / 2 + |y|) * (1 / 2 + |z|) ≤ x * t := mul_le_mul hx ht (by positivity) (le_trans (by positivity) hx)
  have k : y * z ≤ |y| * |z| := (le_abs_self _).trans_eq (abs_mul _ _)
  nlinarith [abs_nonneg y, abs_nonneg z]

/-- **The curvature on the sheets of the doublings is continuous in the force**, for one height near an inner point of the sheet of the force `0`. -/
theorem doubling_sheet_curvature_tendsto (γ b : ℕ) [NeZero γ] [NeZero b] {C : ℝ} (hC : 0 < C) {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1 / 4) : ∀ᶠ d : ℝ in 𝓝[>] 0,
    let R := 5 / 2 * Real.sqrt (referenceWaist γ b d)
    ∃ (hu : 0 < realizationCriticalParameter d) (hu1 : realizationCriticalParameter d < 1), ∀ {η : ℝ} {U : Set Phase} {β : Phase × ℝ → Phase}, auxiliaryFlow η U β → ContDiffOn ℝ ∞ β (U ×ˢ ball (0 : ℝ) η) →
      (∀ x n : ExteriorAmbient, 1 ≤ ‖x‖ → ‖n‖ = 1 → (x, (Ω x)⁻¹ • n) ∈ U) → ∀ z₀ : AdmissibleCriticalDoublingCoordinates γ b d, z₀.val = input γ b (branchRadius γ b) d 0 →
      let τ := sheetTau (β := b) (matchedHeights (referenceData γ b d z₀))
      let c := mixAngle (matchedFullAngles (referenceData γ b d z₀)) (matchedHalfAngles (referenceData γ b d z₀))
      let Φ := fun F : ForceBall γ b d => moveMap ρ τ c (forceShift γ b d F.1) (heightDilation τ (forceShift γ b d F.1))
      ForceMoves γ b d ρ τ c → ∀ (F₀ : ForceBall γ b d) (r : Bool) (q₀ : ℝ × ℝ), Real.artanh (realizationCriticalParameter d) < q₀.1 → q₀ ∈ closedSheet (Real.artanh (realizationCriticalParameter d)) τ c (fun j => R / annulusRadius (realizationCriticalParameter d) (τ j)) →
        ∀ Y : ForceBall γ b d → ℝ × ℝ → ExteriorAmbient, (∀ F, IsGluedSheet hu hu1 r C F.1 (Y F)) → (∀ F, 1 ≤ ‖Y F (Φ F q₀)‖) →
        ∀ (u : ForceBall γ b d → ℝ × ℝ → ℝ) (w : ℝ × ℝ → ℝ), ContDiffAt ℝ 2 w q₀ → (∀ᶠ q in 𝓝 q₀, ∀ F, u F (Φ F q) = w q) → |w q₀| < η →
        Injective (fderiv ℝ (auxiliaryChartGraph β (Y F₀) (chartNormal (Y F₀)) (u F₀)) (Φ F₀ q₀)) →
        Tendsto (fun F => chartCurvature β (Y F) 1 (u F) (Φ F q₀)) (𝓝 F₀) (𝓝 (chartCurvature β (Y F₀) 1 (u F₀) (Φ F₀ q₀))) := by
  filter_upwards [doubling_moved_sheet_local_chart γ b hC hρ hρ1, forceShift_continuousOn γ b, referenceLift_continuousOn γ b] with d loc cs cl
  intro R
  obtain ⟨hu, hu1, loc⟩ := loc
  refine ⟨hu, hu1, ?_⟩
  intro η U β fl hβ hV z₀ hz₀ τ c Φ mv F₀ r q₀ hq hq₀ Y hY ext u w hw huw hs inj
  obtain ⟨𝒴, h𝒴⟩ := loc z₀ hz₀ mv F₀.1 F₀.2 r q₀ hq₀
  classical
  let Y' : IndependentDoublingForces γ b → ℝ × ℝ → ExteriorAmbient := fun F => if h : F ∈ closedBall (0 : IndependentDoublingForces γ b) (d ^ 2) then Y ⟨F, h⟩ else 0
  have eY (F : ForceBall γ b d) : Y' F = Y F := dif_pos F.2
  have h := h𝒴 Y' (fun F hF => (eY ⟨F, hF⟩).symm ▸ hY ⟨F, hF⟩)
  have tv : Tendsto (Subtype.val : ForceBall γ b d → IndependentDoublingForces γ b) (𝓝 F₀) (𝓝[closedBall 0 (d ^ 2)] F₀.1) :=
    tendsto_nhdsWithin_iff.mpr ⟨continuous_subtype_val.continuousAt, Eventually.of_forall fun F => F.2⟩
  have h' : IsLocalChart (𝓝 F₀) (fun F : ForceBall γ b d => (referenceLift γ b d F, forceShift γ b d F, heightDilation τ (forceShift γ b d F))) F₀ {q | Real.artanh (realizationCriticalParameter d) ≤ q.1} (fun F q => Y F (Φ F q)) q₀ 𝒴 := by
    refine ⟨h.1, h.2.1, h.2.2.1, ((tv.prodMap tendsto_id).eventually h.2.2.2).mono fun y hy => ?_⟩
    have hy' : Y' y.1 (Φ y.1 y.2) = _ := hy
    rwa [eY] at hy'
  have cL := (((cl F₀.1 F₀.2).prodMk (cs τ F₀.1 F₀.2)).tendsto).comp tv
  have half : {q : ℝ × ℝ | Real.artanh (realizationCriticalParameter d) ≤ q.1} ∈ 𝓝 q₀ :=
    mem_of_superset ((isOpen_lt continuous_const continuous_fst).mem_nhds hq) fun q (h : Real.artanh (realizationCriticalParameter d) < q.1) => h.le
  refine h'.height_curvature_tendsto (r := fun _ => 1) half (pure_le_nhds F₀) cL fl hβ hV (Eventually.of_forall ext)
    (Eventually.of_forall fun F => ?_) hw (Eventually.of_forall fun F => huw.mono fun q hq => hq F) hs inj tendsto_const_nhds
  have sm : ContDiff ℝ ∞ (Φ F) := moveMap_contDiff_point hρ (by linarith [Real.pi_gt_three]) τ c _ _
  refine ⟨(sm.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt, planeJac_pos_of_close (sm.differentiable (by simp)).differentiableAt fun p p' => ?_⟩
  refine (congrArg norm ?_).trans_le (mv.small F.1 (mem_closedBall_zero_iff.mp F.2) p p')
  change p + _ - (p' + _) - (p - p') = _
  abel


end Steklov.Realization.Analytic
