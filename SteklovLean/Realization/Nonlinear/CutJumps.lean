module

public import SteklovLean.Realization.Analytic.SurfaceDifferences

@[expose] public section

/-! **Zero jumps at a half cut, read on the surface.** In the relation `𝒜_M x = y` of the glued surface the value jump and the derivative jump at an end of a half neck are data. If both are zero then, along the cut, the height of the sheet is the
height of the neck in the upward normal of the sheet, and the two auxiliary conormal derivatives agree. -/
noncomputable section
open scoped NNReal
open Set Filter
namespace Steklov.Realization.Nonlinear
open Analytic Holder Neck Interface Jets
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.BridgeCurvature SteklovLean.Realization.Finite.BridgeTail SteklovLean.Realization.Finite.BridgeScale
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
local instance localInstance_85ce3bb3_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

variable {EF EH I : Type} [Fintype EF] [Fintype EH] [Fintype I] {SF : EF → ℝ} {SH : EH → ℝ} {hF : ∀ e, neckDNThreshold ≤ SF e} {hH : ∀ e, neckDNThreshold ≤ SH e}
  {T : I → ReferenceSheet} {R : ℝ} {hR : 0 < R} {α : ℝ≥0} {δ c0 : ℝ} {𝔯 : ∀ i, FilledCylinder (filledDoublingA (T i).d) → ℝ}
  {h𝔯 : ∀ i, ∀ p ∈ sheetClosedDomain (sheetTau (T i).tF) (mixAngle (T i).θF (T i).θH) (sheetHole R (T i).tF), 0 ≤ 𝔯 i p}
  {eF : EF × Bool ≃ Σ i, Fin (T i).γ} {eH : EH × Bool ≃ Σ i, Fin (T i).β}

theorem endSign_mul_self (r : Bool) : endSign r * endSign r = 1 := by cases r <;> norm_num [endSign]

/-- The outgoing derivative, converted to the upward normal of the sheet, is `∂_σ`. -/
theorem endSign_normalTrace {S : ℝ} (hS : 0 < S) (r : Bool) (U : neckAngularInvariantJetSubmodule hS.le α) :
    endSign r • neckHalfC1NormalTraceCLM hS α r U = neckHalfC1RadialTraceCLM hS.le α (cylinderEndpoint hS r) U := by
  cases r <;> simp [endSign, neckHalfC1NormalTraceCLM]

theorem halfValueAt_sub_sub {κF κH : Type} [Fintype κF] [Fintype κH] (j j' : κH) (hj : j' = j) (A B C : ∀ i, MixV κF κH α i) (hB : halfValueAt j B = 0) (hC : C = 0) : halfValueAt j' (A - (B - C)) = halfValueAt j A := by
  subst hj hC
  rw [sub_zero, map_sub, hB, sub_zero]

theorem halfDerivativeAt_sub_sub {κF κH : Type} [Fintype κF] [Fintype κH] (j j' : κH) (hj : j' = j) (A B C : ∀ i, MixT κF κH α i) (hB : halfDerivativeAt j B = 0) (φ : NeckHalfAngle) :
    (halfDerivativeAt j' (B - C - A)).val.val.1 φ = -(halfDerivativeAt j C).val.val.1 φ - (halfDerivativeAt j A).val.val.1 φ := by
  subst hj
  have h : (halfDerivativeAt j' (B - C - A)).val.val.1 φ = (halfDerivativeAt j' B).val.val.1 φ - (halfDerivativeAt j' C).val.val.1 φ - (halfDerivativeAt j' A).val.val.1 φ := rfl
  have h0 : (halfDerivativeAt j' B).val.val.1 φ = 0 := by rw [hB]; rfl
  rw [h, h0, zero_sub]

theorem heightJet_end {S : ℝ} (hS : 0 ≤ S) (U : NeckC2HolderJet hS α) (t : Icc (-S) S) (m : Fin 6) (φ : ℝ) :
    heightJet hS U m (t.1, φ) = values (neckC2CoordinateLinear S α m U.val) (t, (φ : AddCircle (2 * Real.pi))) := by
  unfold heightJet
  rw [projIcc_val]

theorem half_trace_value {S : ℝ} (hS : 0 ≤ S) (U : neckAngularInvariantJetSubmodule hS α) (t : Icc (-S) S) (s : ℝ) (φ : NeckHalfAngle) :
    (s • neckHalfC2HeightTraceCLM hS α t U).val.val.1 φ = s * heightJet hS U.val 0 (t.1, φ.val) := by
  rw [heightJet_end]
  rfl

theorem jump_algebra {P e h r K : ℝ} (k1 : P = -(-(e - h) - r)) (k3 : h = K - P) : r + e = K := by linarith

theorem add_value {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (A B : X →L[ℝ] HalfNeumannC1Jet α) (U : X) (φ : NeckHalfAngle) : ((A + B) U).val.val.1 φ = (A U).val.val.1 φ + (B U).val.val.1 φ := rfl

omit [Fintype I] in
/-- **Zero jumps at a half cut.** `s = ±1` is the end of the neck, `P` and `Q` are the derivatives of the height of the sheet in the chart `(ρ, φ)` of the cut. -/
theorem glued_half_cut {D : PieceDifferences hF hH T hR α δ c0 𝔯 h𝔯} {G : SurfaceCharts EF EH I T} {hα1 : (α : ℝ) ≤ 1} (hD : D.Reads hα1 G) {χ : ForceProfileCutoff} {x : BrokenHeights hF hH T hR α δ}
    {y : BrokenData T hR α δ c0 𝔯 h𝔯 SF SH} (h : D.IsGluedImage eF eH χ hα1 x y) (p : EH × Bool) (v0 : halfValueAt p y.2.2.1 = 0) (t0 : halfDerivativeAt p y.2.2.2 = 0) (φ : NeckHalfAngle) :
    let i := (eH p).1
    let u := (SheetHeightData.mk (T i) R hR α δ).toFun (x.2 i)
    let v := chartHeight (filledDoublingC (T i).d) R ((T i).θH (eH p).2) u
    let σ := (cylinderEndpoint (neckDN_pos (hH p.1)) p.2).1
    let U := heightJet (neckDN_pos (hH p.1)).le (x.1.2.2.1 p.1).val
    let W := fun Y => articleAuxiliaryRadialOmegaAmbient (0 + G.qH p.1 Y)
    v (0, φ.val) = endSign p.2 * U 0 (σ, φ.val) ∧
      (|φ.val| < Real.pi / 2 → ∀ P Q : ℝ, HasDerivWithinAt (fun ρ => v (ρ, φ.val)) P (Ici 0) 0 → HasDerivWithinAt (fun θ => v (0, θ)) Q HalfAngle φ.val →
        G.aH p.1 * Real.cosh σ * (W (bridgeCentre true) / W (G.YH p.1 (σ, φ.val)) *
          conormal (entries (jetOf (G.YH p.1)) (neckFactor 0 (G.qH p.1) (G.YH p.1)) (σ, φ.val)) fun m => U m (σ, φ.val)) =
        R * (aux1 (chartEntries (G.ZH i (eH p).2) (0, φ.val)) * P + aux2 (chartEntries (G.ZH i (eH p).2) (0, φ.val)) * Q)) := by
  intro i u v σ U W
  have tr := (h.sheet i).traces
  have ep : eH.symm ⟨i, (eH p).2⟩ = p := eH.symm_apply_apply p
  -- the traces of the sheet in terms of the neck
  have eV : halfValueAt (eH p).2 (sheetV eF eH i ((fun j => neckValueAt hF hH j x.1) - (y - D.fn eF eH x).2.2.1)) =
      endSign p.2 • neckHalfC2HeightTraceCLM (neckDN_pos (hH p.1)).le α (cylinderEndpoint (neckDN_pos (hH p.1)) p.2) (x.1.2.2.1 p.1) :=
    halfValueAt_sub_sub p _ ep (fun j => neckValueAt hF hH j x.1) y.2.2.1 0 v0 rfl
  have eW : (halfDerivativeAt (eH p).2 (sheetT eF eH i ((y - D.fn eF eH x).2.2.2 - fun j => neckNormalAt hF hH j x.1))).val.val.1 φ =
      -((D.endH p.1 p.2 (x.1.2.2.1 p.1)).val.val.1 φ - (D.holeH i (eH p).2 (x.2 i)).val.val.1 φ) -
        (neckHalfC1RadialTraceCLM (neckDN_pos (hH p.1)).le α (cylinderEndpoint (neckDN_pos (hH p.1)) p.2) (x.1.2.2.1 p.1)).val.val.1 φ := by
    refine (halfDerivativeAt_sub_sub p _ ep (fun j => neckNormalAt hF hH j x.1) y.2.2.2 (D.jump eF eH x) t0 φ).trans ?_
    have a1 := congrArg (fun q : HalfNeumannC1Jet α => q.val.val.1 φ) (endSign_normalTrace (neckDN_pos (hH p.1)) p.2 (x.1.2.2.1 p.1))
    exact congrArg (fun q : ℝ => -((D.endH p.1 p.2 (x.1.2.2.1 p.1)).val.val.1 φ - (D.holeH i (eH p).2 (x.2 i)).val.val.1 φ) - q) a1
  constructor
  · have h1 : u (filledPhysicalRadialCurve (filledDoublingScale (T i).d (filledDoublingA (T i).d)) (filledDoublingA (T i).d, (T i).θH (eH p).2) (φ.val : AddCircle (2 * Real.pi)) R) =
        (halfValueAt (eH p).2 (sheetV eF eH i ((fun j => neckValueAt hF hH j x.1) - (y - D.fn eF eH x).2.2.1))).val.val.1 φ := tr.values (.inr (eH p).2) φ
    have h2 := congrArg u (ray_eq_markPoint (T i).pole.le (T i).le_half ((T i).θH (eH p).2) φ.val R)
    have h3 := half_trace_value (neckDN_pos (hH p.1)).le (x.1.2.2.1 p.1) (cylinderEndpoint (neckDN_pos (hH p.1)) p.2) (endSign p.2) φ
    exact h2.symm.trans (h1.trans ((congrArg (fun q : HalfNeumannC2Jet α => q.val.val.1 φ) eV).trans h3))
  · intro hφ P Q hP hQ
    have k1 := (uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv _ hP (tr.chart_radial hR (eH p).2 φ)
    have k2 := hD.endH p.1 p.2 (x.1.2.2.1 p.1) φ hφ
    have k3 := hD.holeH i (eH p).2 (x.2 i) φ hφ P Q hP hQ
    have k5 := add_value (neckHalfC1RadialTraceCLM (neckDN_pos (hH p.1)).le α (cylinderEndpoint (neckDN_pos (hH p.1)) p.2)) (D.endH p.1 p.2) (x.1.2.2.1 p.1) φ
    exact k2.symm.trans (k5.trans (jump_algebra (k1.trans (congrArg (fun q : ℝ => -q) eW)) k3))


end Steklov.Realization.Nonlinear
