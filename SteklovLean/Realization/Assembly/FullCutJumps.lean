module

public import SteklovLean.Realization.Nonlinear.CutJumps

@[expose] public section

/-! **Zero jumps at a full cut, read on the surface**, the analogue of `glued_half_cut` for the ends of the full necks. If the value jump and the derivative jump at an end of a full neck are zero then, along the whole circle, the height of
the sheet is the height of the neck in the upward normal of the sheet, and the two auxiliary conormal derivatives agree. -/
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
local instance localInstance_970a7d69_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

variable {EF EH I : Type} [Fintype EF] [Fintype EH] [Fintype I] {SF : EF → ℝ} {SH : EH → ℝ} {hF : ∀ e, neckDNThreshold ≤ SF e} {hH : ∀ e, neckDNThreshold ≤ SH e}
  {T : I → ReferenceSheet} {R : ℝ} {hR : 0 < R} {α : ℝ≥0} {δ c0 : ℝ} {𝔯 : ∀ i, FilledCylinder (filledDoublingA (T i).d) → ℝ}
  {h𝔯 : ∀ i, ∀ p ∈ sheetClosedDomain (sheetTau (T i).tF) (mixAngle (T i).θF (T i).θH) (sheetHole R (T i).tF), 0 ≤ 𝔯 i p}
  {eF : EF × Bool ≃ Σ i, Fin (T i).γ} {eH : EH × Bool ≃ Σ i, Fin (T i).β}

/-- The outgoing derivative at an end of a full neck, converted to the upward normal of the sheet, is `∂_σ`. -/
theorem endSign_fullNormalTrace {S : ℝ} (hS : 0 < S) (r : Bool) (U : NeckC2HolderJet hS.le α) :
    endSign r • neckC2NormalTraceCLM hS α r U = neckC2RadialTraceCLM hS.le α (cylinderEndpoint hS r) U := by
  cases r <;> simp [endSign, neckC2NormalTraceCLM]

theorem fullValueAt_sub_sub {κF κH : Type} [Fintype κF] [Fintype κH] (j j' : κF) (hj : j' = j) (A B C : ∀ i, MixV κF κH α i) (hB : fullValueAt j B = 0) (hC : C = 0) : fullValueAt j' (A - (B - C)) = fullValueAt j A := by
  subst hj hC
  rw [sub_zero, map_sub, hB, sub_zero]

theorem fullDerivativeAt_sub_sub {κF κH : Type} [Fintype κF] [Fintype κH] (j j' : κF) (hj : j' = j) (A B C : ∀ i, MixT κF κH α i) (hB : fullDerivativeAt j B = 0) (φ : AddCircle (2 * Real.pi)) :
    values (fullDerivativeAt j' (B - C - A)).val.1 φ = -values (fullDerivativeAt j C).val.1 φ - values (fullDerivativeAt j A).val.1 φ := by
  subst hj
  have h : values (fullDerivativeAt j' (B - C - A)).val.1 φ = values (fullDerivativeAt j' B).val.1 φ - values (fullDerivativeAt j' C).val.1 φ - values (fullDerivativeAt j' A).val.1 φ := rfl
  have h0 : values (fullDerivativeAt j' B).val.1 φ = 0 := by rw [hB]; rfl
  rw [h, h0, zero_sub]

theorem full_trace_value {S : ℝ} (hS : 0 ≤ S) (U : NeckC2HolderJet hS α) (t : Icc (-S) S) (s : ℝ) (φ : ℝ) :
    (s • neckC2HeightTraceCLM hS α t U).val.1 (φ : AddCircle (2 * Real.pi)) = s * heightJet hS U 0 (t.1, φ) := by
  rw [heightJet_end]
  rfl

omit [Fintype I] in
/-- **Zero jumps at a full cut.** `P` and `Q` are the derivatives of the height of the sheet in the chart `(ρ, φ)` of the cut. -/
theorem glued_full_cut {D : PieceDifferences hF hH T hR α δ c0 𝔯 h𝔯} {G : SurfaceCharts EF EH I T} {hα1 : (α : ℝ) ≤ 1} (hD : D.Reads hα1 G) {χ : ForceProfileCutoff} {x : BrokenHeights hF hH T hR α δ}
    {y : BrokenData T hR α δ c0 𝔯 h𝔯 SF SH} (h : D.IsGluedImage eF eH χ hα1 x y) (p : EF × Bool) (v0 : fullValueAt p y.2.2.1 = 0) (t0 : fullDerivativeAt p y.2.2.2 = 0) (φ : ℝ) :
    let i := (eF p).1
    let u := (SheetHeightData.mk (T i) R hR α δ).toFun (x.2 i)
    let v := centreHeight ((T i).tF (eF p).2).val ((T i).θF (eF p).2) (filledDoublingScale (T i).d ((T i).tF (eF p).2).val) R u
    let σ := (cylinderEndpoint (neckDN_pos (hF p.1)) p.2).1
    let U := heightJet (neckDN_pos (hF p.1)).le (x.1.1 p.1)
    let W := fun Y => articleAuxiliaryRadialOmegaAmbient (G.pF p.1 + G.qF p.1 Y)
    v (0, φ) = endSign p.2 * U 0 (σ, φ) ∧
      ∀ P Q : ℝ, HasDerivWithinAt (fun ρ => v (ρ, φ)) P (Ici 0) 0 → HasDerivAt (fun θ => v (0, θ)) Q φ →
        G.aF p.1 * Real.cosh σ * (W (bridgeCentre false) / W (G.YF p.1 (σ, φ)) *
          conormal (entries (jetOf (G.YF p.1)) (neckFactor (G.pF p.1) (G.qF p.1) (G.YF p.1)) (σ, φ)) fun m => U m (σ, φ)) =
        R * (aux1 (chartEntries (G.ZF i (eF p).2) (0, φ)) * P + aux2 (chartEntries (G.ZF i (eF p).2) (0, φ)) * Q) := by
  intro i u v σ U W
  have tr := (h.sheet i).traces
  have ep : eF.symm ⟨i, (eF p).2⟩ = p := eF.symm_apply_apply p
  have eV : fullValueAt (eF p).2 (sheetV eF eH i ((fun j => neckValueAt hF hH j x.1) - (y - D.fn eF eH x).2.2.1)) =
      endSign p.2 • neckC2HeightTraceCLM (neckDN_pos (hF p.1)).le α (cylinderEndpoint (neckDN_pos (hF p.1)) p.2) (x.1.1 p.1) :=
    fullValueAt_sub_sub p _ ep (fun j => neckValueAt hF hH j x.1) y.2.2.1 0 v0 rfl
  have eW : values (fullDerivativeAt (eF p).2 (sheetT eF eH i ((y - D.fn eF eH x).2.2.2 - fun j => neckNormalAt hF hH j x.1))).val.1 (φ : AddCircle (2 * Real.pi)) =
      -(values (D.endF p.1 p.2 (x.1.1 p.1)).val.1 (φ : AddCircle (2 * Real.pi)) - values (D.holeF i (eF p).2 (x.2 i)).val.1 (φ : AddCircle (2 * Real.pi))) -
        values (neckC2RadialTraceCLM (neckDN_pos (hF p.1)).le α (cylinderEndpoint (neckDN_pos (hF p.1)) p.2) (x.1.1 p.1)).val.1 (φ : AddCircle (2 * Real.pi)) := by
    refine (fullDerivativeAt_sub_sub p _ ep (fun j => neckNormalAt hF hH j x.1) y.2.2.2 (D.jump eF eH x) t0 _).trans ?_
    have a1 := congrArg (fun q : CircleC1Jet α => values q.val.1 (φ : AddCircle (2 * Real.pi))) (endSign_fullNormalTrace (neckDN_pos (hF p.1)) p.2 (x.1.1 p.1))
    exact congrArg (fun q : ℝ => -(values (D.endF p.1 p.2 (x.1.1 p.1)).val.1 (φ : AddCircle (2 * Real.pi)) - values (D.holeF i (eF p).2 (x.2 i)).val.1 (φ : AddCircle (2 * Real.pi))) - q) a1
  constructor
  · have h1 : u (filledPhysicalRadialCurve (filledDoublingScale (T i).d ((T i).tF (eF p).2).val) (((T i).tF (eF p).2).val, (T i).θF (eF p).2) (φ : AddCircle (2 * Real.pi)) R) =
        (fullValueAt (eF p).2 (sheetV eF eH i ((fun j => neckValueAt hF hH j x.1) - (y - D.fn eF eH x).2.2.1))).val.1 (φ : AddCircle (2 * Real.pi)) := tr.values (.inl (eF p).2) (φ : AddCircle (2 * Real.pi))
    have h2 := congrArg u (ray_eq_centreMark (filledDoublingScale (T i).d ((T i).tF (eF p).2).val) ((T i).tF (eF p).2).val ((T i).θF (eF p).2) φ R)
    have h3 := full_trace_value (neckDN_pos (hF p.1)).le (x.1.1 p.1) (cylinderEndpoint (neckDN_pos (hF p.1)) p.2) (endSign p.2) φ
    exact h2.symm.trans (h1.trans ((congrArg (fun q : CircleC2Jet α => q.val.1 (φ : AddCircle (2 * Real.pi))) eV).trans h3))
  · intro P Q hP hQ
    have k1 := (uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv _ hP (tr.full_radial hR (eF p).2 φ)
    have k2 := hD.endF p.1 p.2 (x.1.1 p.1) φ
    have k3 := hD.holeF i (eF p).2 (x.2 i) φ P Q hP hQ
    have k5 : values ((neckC2RadialTraceCLM (neckDN_pos (hF p.1)).le α (cylinderEndpoint (neckDN_pos (hF p.1)) p.2) + D.endF p.1 p.2) (x.1.1 p.1)).val.1 (φ : AddCircle (2 * Real.pi)) =
        values (neckC2RadialTraceCLM (neckDN_pos (hF p.1)).le α (cylinderEndpoint (neckDN_pos (hF p.1)) p.2) (x.1.1 p.1)).val.1 (φ : AddCircle (2 * Real.pi)) + values (D.endF p.1 p.2 (x.1.1 p.1)).val.1 (φ : AddCircle (2 * Real.pi)) := rfl
    exact k2.symm.trans (k5.trans (jump_algebra (k1.trans (congrArg (fun q : ℝ => -q) eW)) k3))


end Steklov.Realization.Nonlinear
