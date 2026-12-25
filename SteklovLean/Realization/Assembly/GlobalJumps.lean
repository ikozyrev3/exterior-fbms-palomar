module

public import SteklovLean.Realization.Assembly.MatchConormal
public import SteklovLean.Realization.Assembly.ProjectedGlobal

@[expose] public section

/-! **A global height has zero jumps.** `full_jumps`, `half_jumps`: the jumps at the cuts in terms of the values and the auxiliary conormal derivatives on both sides. `global_jumps_zero`: if `x` is in `X_M` and `𝒜_M x = y`, the value jumps and the
derivative jumps of `y` vanish. So `X_M` lies in the space of the broken heights with zero jumps, in which the projected equation is solved. -/
noncomputable section
open scoped NNReal ContDiff Topology
open Set Filter Metric Function
namespace Steklov.Realization.Nonlinear
open Analytic Holder Neck Interface Jets Analytic.Collar
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.FreeBoundary SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.BridgeCurvature SteklovLean.Realization.Finite.BridgeTail
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
local instance localInstance_37f9883a_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
local notation "Pl" => ℝ × ℝ
local notation "Wa" => articleAuxiliaryRadialOmegaAmbient

variable {EF EH I : Type} [Fintype EF] [Fintype EH] [Fintype I] {SF : EF → ℝ} {SH : EH → ℝ} {hF : ∀ e, neckDNThreshold ≤ SF e} {hH : ∀ e, neckDNThreshold ≤ SH e}
  {T : I → ReferenceSheet} {R : ℝ} {hR : 0 < R} {α : ℝ≥0} {δ c0 : ℝ} {𝔯 : ∀ i, FilledCylinder (filledDoublingA (T i).d) → ℝ}
  {h𝔯 : ∀ i, ∀ p ∈ sheetClosedDomain (sheetTau (T i).tF) (mixAngle (T i).θF (T i).θH) (sheetHole R (T i).tF), 0 ≤ 𝔯 i p}
  {eF : EF × Bool ≃ Σ i, Fin (T i).γ} {eH : EH × Bool ≃ Σ i, Fin (T i).β}

theorem jump_algebra_general {P e h r K t : ℝ} (k1 : P = -(t - (e - h) - r)) (k3 : h = K - P) : r + e = K + t := by linarith

theorem fullValue_split {κF κH : Type} [Fintype κF] [Fintype κH] (j j' : κF) (hj : j' = j) (A B C : ∀ i, MixV κF κH α i) (hC : C = 0) (φ : AddCircle (2 * Real.pi)) :
    (fullValueAt j' (A - (B - C))).val.1 φ = (fullValueAt j A).val.1 φ - (fullValueAt j B).val.1 φ := by
  subst hj hC
  rw [sub_zero, map_sub]; rfl

theorem fullDerivative_split {κF κH : Type} [Fintype κF] [Fintype κH] (j j' : κF) (hj : j' = j) (A B C : ∀ i, MixT κF κH α i) (φ : AddCircle (2 * Real.pi)) :
    values (fullDerivativeAt j' (B - C - A)).val.1 φ = values (fullDerivativeAt j B).val.1 φ - values (fullDerivativeAt j C).val.1 φ - values (fullDerivativeAt j A).val.1 φ := by
  subst hj; rfl

theorem halfValue_split {κF κH : Type} [Fintype κF] [Fintype κH] (j j' : κH) (hj : j' = j) (A B C : ∀ i, MixV κF κH α i) (hC : C = 0) (φ : NeckHalfAngle) :
    (halfValueAt j' (A - (B - C))).val.val.1 φ = (halfValueAt j A).val.val.1 φ - (halfValueAt j B).val.val.1 φ := by
  subst hj hC
  rw [sub_zero, map_sub]; rfl

theorem halfDerivative_split {κF κH : Type} [Fintype κF] [Fintype κH] (j j' : κH) (hj : j' = j) (A B C : ∀ i, MixT κF κH α i) (φ : NeckHalfAngle) :
    (halfDerivativeAt j' (B - C - A)).val.val.1 φ = (halfDerivativeAt j B).val.val.1 φ - (halfDerivativeAt j C).val.val.1 φ - (halfDerivativeAt j A).val.val.1 φ := by
  subst hj; rfl

omit [Fintype I] in
/-- **The jumps at a full cut.** `P` and `Q` are the derivatives of the height of the sheet in the chart `(ρ, φ)` of the cut. -/
theorem full_jumps {D : PieceDifferences hF hH T hR α δ c0 𝔯 h𝔯} {G : SurfaceCharts EF EH I T} {hα1 : (α : ℝ) ≤ 1} (hD : D.Reads hα1 G) {χ : ForceProfileCutoff} {x : BrokenHeights hF hH T hR α δ}
    {y : BrokenData T hR α δ c0 𝔯 h𝔯 SF SH} (h : D.IsGluedImage eF eH χ hα1 x y) (p : EF × Bool) (φ : ℝ) :
    let i := (eF p).1
    let u := (SheetHeightData.mk (T i) R hR α δ).toFun (x.2 i)
    let v := centreHeight ((T i).tF (eF p).2).val ((T i).θF (eF p).2) (filledDoublingScale (T i).d ((T i).tF (eF p).2).val) R u
    let σ := (cylinderEndpoint (neckDN_pos (hF p.1)) p.2).1
    let U := heightJet (neckDN_pos (hF p.1)).le (x.1.1 p.1)
    let W := fun Y => articleAuxiliaryRadialOmegaAmbient (G.pF p.1 + G.qF p.1 Y)
    v (0, φ) = endSign p.2 * U 0 (σ, φ) - (fullValueAt p y.2.2.1).val.1 (φ : AddCircle (2 * Real.pi)) ∧
      ∀ P Q : ℝ, HasDerivWithinAt (fun ρ => v (ρ, φ)) P (Ici 0) 0 → HasDerivAt (fun θ => v (0, θ)) Q φ →
        G.aF p.1 * Real.cosh σ * (W (bridgeCentre false) / W (G.YF p.1 (σ, φ)) *
          conormal (entries (jetOf (G.YF p.1)) (neckFactor (G.pF p.1) (G.qF p.1) (G.YF p.1)) (σ, φ)) fun m => U m (σ, φ)) =
        R * (aux1 (chartEntries (G.ZF i (eF p).2) (0, φ)) * P + aux2 (chartEntries (G.ZF i (eF p).2) (0, φ)) * Q) + values (fullDerivativeAt p y.2.2.2).val.1 (φ : AddCircle (2 * Real.pi)) := by
  intro i u v σ U W
  have tr := (h.sheet i).traces
  have ep : eF.symm ⟨i, (eF p).2⟩ = p := eF.symm_apply_apply p
  have eV : (fullValueAt (eF p).2 (sheetV eF eH i ((fun j => neckValueAt hF hH j x.1) - (y - D.fn eF eH x).2.2.1))).val.1 (φ : AddCircle (2 * Real.pi)) =
      (endSign p.2 • neckC2HeightTraceCLM (neckDN_pos (hF p.1)).le α (cylinderEndpoint (neckDN_pos (hF p.1)) p.2) (x.1.1 p.1)).val.1 (φ : AddCircle (2 * Real.pi)) - (fullValueAt p y.2.2.1).val.1 (φ : AddCircle (2 * Real.pi)) :=
    fullValue_split p _ ep (fun j => neckValueAt hF hH j x.1) y.2.2.1 0 rfl _
  have eW : values (fullDerivativeAt (eF p).2 (sheetT eF eH i ((y - D.fn eF eH x).2.2.2 - fun j => neckNormalAt hF hH j x.1))).val.1 (φ : AddCircle (2 * Real.pi)) =
      values (fullDerivativeAt p y.2.2.2).val.1 (φ : AddCircle (2 * Real.pi)) - (values (D.endF p.1 p.2 (x.1.1 p.1)).val.1 (φ : AddCircle (2 * Real.pi)) - values (D.holeF i (eF p).2 (x.2 i)).val.1 (φ : AddCircle (2 * Real.pi))) -
        values (neckC2RadialTraceCLM (neckDN_pos (hF p.1)).le α (cylinderEndpoint (neckDN_pos (hF p.1)) p.2) (x.1.1 p.1)).val.1 (φ : AddCircle (2 * Real.pi)) := by
    refine (fullDerivative_split p _ ep (fun j => neckNormalAt hF hH j x.1) y.2.2.2 (D.jump eF eH x) _).trans ?_
    have a1 := congrArg (fun q : CircleC1Jet α => values q.val.1 (φ : AddCircle (2 * Real.pi))) (endSign_fullNormalTrace (neckDN_pos (hF p.1)) p.2 (x.1.1 p.1))
    exact congrArg (fun q : ℝ => values (fullDerivativeAt p y.2.2.2).val.1 (φ : AddCircle (2 * Real.pi)) - (values (D.endF p.1 p.2 (x.1.1 p.1)).val.1 (φ : AddCircle (2 * Real.pi)) - values (D.holeF i (eF p).2 (x.2 i)).val.1 (φ : AddCircle (2 * Real.pi))) - q) a1
  constructor
  · have h1 : u (filledPhysicalRadialCurve (filledDoublingScale (T i).d ((T i).tF (eF p).2).val) (((T i).tF (eF p).2).val, (T i).θF (eF p).2) (φ : AddCircle (2 * Real.pi)) R) =
        (fullValueAt (eF p).2 (sheetV eF eH i ((fun j => neckValueAt hF hH j x.1) - (y - D.fn eF eH x).2.2.1))).val.1 (φ : AddCircle (2 * Real.pi)) := tr.values (.inl (eF p).2) (φ : AddCircle (2 * Real.pi))
    have h2 := congrArg u (ray_eq_centreMark (filledDoublingScale (T i).d ((T i).tF (eF p).2).val) ((T i).tF (eF p).2).val ((T i).θF (eF p).2) φ R)
    have h3 := full_trace_value (neckDN_pos (hF p.1)).le (x.1.1 p.1) (cylinderEndpoint (neckDN_pos (hF p.1)) p.2) (endSign p.2) φ
    exact h2.symm.trans (h1.trans (eV.trans (congrArg (fun q : ℝ => q - (fullValueAt p y.2.2.1).val.1 (φ : AddCircle (2 * Real.pi))) h3)))
  · intro P Q hP hQ
    have k1 := (uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv _ hP (tr.full_radial hR (eF p).2 φ)
    have k2 := hD.endF p.1 p.2 (x.1.1 p.1) φ
    have k3 := hD.holeF i (eF p).2 (x.2 i) φ P Q hP hQ
    have k5 : values ((neckC2RadialTraceCLM (neckDN_pos (hF p.1)).le α (cylinderEndpoint (neckDN_pos (hF p.1)) p.2) + D.endF p.1 p.2) (x.1.1 p.1)).val.1 (φ : AddCircle (2 * Real.pi)) =
        values (neckC2RadialTraceCLM (neckDN_pos (hF p.1)).le α (cylinderEndpoint (neckDN_pos (hF p.1)) p.2) (x.1.1 p.1)).val.1 (φ : AddCircle (2 * Real.pi)) + values (D.endF p.1 p.2 (x.1.1 p.1)).val.1 (φ : AddCircle (2 * Real.pi)) := rfl
    exact k2.symm.trans (k5.trans (jump_algebra_general (k1.trans (congrArg (fun q : ℝ => -q) eW)) k3))

omit [Fintype I] in
/-- **The jumps at a half cut.** `s = ±1` is the end of the neck, `P` and `Q` are the derivatives of the height of the sheet in the chart `(ρ, φ)` of the cut. -/
theorem half_jumps {D : PieceDifferences hF hH T hR α δ c0 𝔯 h𝔯} {G : SurfaceCharts EF EH I T} {hα1 : (α : ℝ) ≤ 1} (hD : D.Reads hα1 G) {χ : ForceProfileCutoff} {x : BrokenHeights hF hH T hR α δ}
    {y : BrokenData T hR α δ c0 𝔯 h𝔯 SF SH} (h : D.IsGluedImage eF eH χ hα1 x y) (p : EH × Bool) (φ : NeckHalfAngle) :
    let i := (eH p).1
    let u := (SheetHeightData.mk (T i) R hR α δ).toFun (x.2 i)
    let v := chartHeight (filledDoublingC (T i).d) R ((T i).θH (eH p).2) u
    let σ := (cylinderEndpoint (neckDN_pos (hH p.1)) p.2).1
    let U := heightJet (neckDN_pos (hH p.1)).le (x.1.2.2.1 p.1).val
    let W := fun Y => articleAuxiliaryRadialOmegaAmbient (0 + G.qH p.1 Y)
    v (0, φ.val) = endSign p.2 * U 0 (σ, φ.val) - (halfValueAt p y.2.2.1).val.val.1 φ ∧
      (|φ.val| < Real.pi / 2 → ∀ P Q : ℝ, HasDerivWithinAt (fun ρ => v (ρ, φ.val)) P (Ici 0) 0 → HasDerivWithinAt (fun θ => v (0, θ)) Q HalfAngle φ.val →
        G.aH p.1 * Real.cosh σ * (W (bridgeCentre true) / W (G.YH p.1 (σ, φ.val)) *
          conormal (entries (jetOf (G.YH p.1)) (neckFactor 0 (G.qH p.1) (G.YH p.1)) (σ, φ.val)) fun m => U m (σ, φ.val)) =
        R * (aux1 (chartEntries (G.ZH i (eH p).2) (0, φ.val)) * P + aux2 (chartEntries (G.ZH i (eH p).2) (0, φ.val)) * Q) + (halfDerivativeAt p y.2.2.2).val.val.1 φ) := by
  intro i u v σ U W
  have tr := (h.sheet i).traces
  have ep : eH.symm ⟨i, (eH p).2⟩ = p := eH.symm_apply_apply p
  -- the traces of the sheet in terms of the neck
  have eV : (halfValueAt (eH p).2 (sheetV eF eH i ((fun j => neckValueAt hF hH j x.1) - (y - D.fn eF eH x).2.2.1))).val.val.1 φ =
      (endSign p.2 • neckHalfC2HeightTraceCLM (neckDN_pos (hH p.1)).le α (cylinderEndpoint (neckDN_pos (hH p.1)) p.2) (x.1.2.2.1 p.1)).val.val.1 φ - (halfValueAt p y.2.2.1).val.val.1 φ :=
    halfValue_split p _ ep (fun j => neckValueAt hF hH j x.1) y.2.2.1 0 rfl φ
  have eW : (halfDerivativeAt (eH p).2 (sheetT eF eH i ((y - D.fn eF eH x).2.2.2 - fun j => neckNormalAt hF hH j x.1))).val.val.1 φ =
      (halfDerivativeAt p y.2.2.2).val.val.1 φ - ((D.endH p.1 p.2 (x.1.2.2.1 p.1)).val.val.1 φ - (D.holeH i (eH p).2 (x.2 i)).val.val.1 φ) -
        (neckHalfC1RadialTraceCLM (neckDN_pos (hH p.1)).le α (cylinderEndpoint (neckDN_pos (hH p.1)) p.2) (x.1.2.2.1 p.1)).val.val.1 φ := by
    refine (halfDerivative_split p _ ep (fun j => neckNormalAt hF hH j x.1) y.2.2.2 (D.jump eF eH x) φ).trans ?_
    have a1 := congrArg (fun q : HalfNeumannC1Jet α => q.val.val.1 φ) (endSign_normalTrace (neckDN_pos (hH p.1)) p.2 (x.1.2.2.1 p.1))
    exact congrArg (fun q : ℝ => (halfDerivativeAt p y.2.2.2).val.val.1 φ - ((D.endH p.1 p.2 (x.1.2.2.1 p.1)).val.val.1 φ - (D.holeH i (eH p).2 (x.2 i)).val.val.1 φ) - q) a1
  constructor
  · have h1 : u (filledPhysicalRadialCurve (filledDoublingScale (T i).d (filledDoublingA (T i).d)) (filledDoublingA (T i).d, (T i).θH (eH p).2) (φ.val : AddCircle (2 * Real.pi)) R) =
        (halfValueAt (eH p).2 (sheetV eF eH i ((fun j => neckValueAt hF hH j x.1) - (y - D.fn eF eH x).2.2.1))).val.val.1 φ := tr.values (.inr (eH p).2) φ
    have h2 := congrArg u (ray_eq_markPoint (T i).pole.le (T i).le_half ((T i).θH (eH p).2) φ.val R)
    have h3 := half_trace_value (neckDN_pos (hH p.1)).le (x.1.2.2.1 p.1) (cylinderEndpoint (neckDN_pos (hH p.1)) p.2) (endSign p.2) φ
    exact h2.symm.trans (h1.trans (eV.trans (congrArg (fun q : ℝ => q - (halfValueAt p y.2.2.1).val.val.1 φ) h3)))
  · intro hφ P Q hP hQ
    have k1 := (uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv _ hP (tr.chart_radial hR (eH p).2 φ)
    have k2 := hD.endH p.1 p.2 (x.1.2.2.1 p.1) φ hφ
    have k3 := hD.holeH i (eH p).2 (x.2 i) φ hφ P Q hP hQ
    have k5 := add_value (neckHalfC1RadialTraceCLM (neckDN_pos (hH p.1)).le α (cylinderEndpoint (neckDN_pos (hH p.1)) p.2)) (D.endH p.1 p.2) (x.1.2.2.1 p.1) φ
    exact k2.symm.trans (k5.trans (jump_algebra_general (k1.trans (congrArg (fun q : ℝ => -q) eW)) k3))

/-- Half jets are determined by the values at the interior points. -/
theorem halfAngle_dense {f : NeckHalfAngle → ℝ} (hf : Continuous f) (h : ∀ x : NeckHalfAngle, |x.val| < Real.pi / 2 → f x = 0) (x : NeckHalfAngle) : f x = 0 := by
  have d := dense_open_interval (a := -(Real.pi / 2)) (b := Real.pi / 2) (by linarith [Real.pi_pos])
  have := hf.ext_on d (continuous_const (y := (0 : ℝ))) fun x hx => h x (abs_lt.mpr hx)
  exact congrFun this x

theorem halfC2_eq_zero (F : HalfNeumannC2Jet α) (h : ∀ x : NeckHalfAngle, |x.val| < Real.pi / 2 → F.val.val.1 x = 0) : F = 0 := by
  have uq := uniqueDiffOn_Icc (a := -(Real.pi / 2)) (b := Real.pi / 2) (by linarith [Real.pi_pos])
  have e0 := halfAngle_dense F.val.val.1.continuous h
  have e1 (x : NeckHalfAngle) : F.val.val.2.1 x = 0 := (uq _ x.2).eq_deriv _ (intervalJet_hasDerivWithinAt F.val x)
    ((hasDerivWithinAt_const x.val _ (0 : ℝ)).congr (fun t ht => e0 _) (e0 _))
  have e2 (x : NeckHalfAngle) : values F.val.val.2.2 x = 0 := (uq _ x.2).eq_deriv _ (intervalJet_first_hasDerivWithinAt F.val x)
    ((hasDerivWithinAt_const x.val _ (0 : ℝ)).congr (fun t ht => e1 _) (e1 _))
  exact Subtype.ext (Subtype.ext (Prod.ext (BoundedContinuousFunction.ext e0) (Prod.ext (BoundedContinuousFunction.ext e1) (source_ext e2))))

theorem halfC1_eq_zero (F : HalfNeumannC1Jet α) (h : ∀ x : NeckHalfAngle, |x.val| < Real.pi / 2 → F.val.val.1 x = 0) : F = 0 := by
  have uq := uniqueDiffOn_Icc (a := -(Real.pi / 2)) (b := Real.pi / 2) (by linarith [Real.pi_pos])
  have e0 := halfAngle_dense F.val.val.1.continuous h
  have e1 (x : NeckHalfAngle) : values F.val.val.2 x = 0 := (uq _ x.2).eq_deriv _ (intervalC1Jet_hasDerivWithinAt F.val x)
    ((hasDerivWithinAt_const x.val _ (0 : ℝ)).congr (fun t ht => e0 _) (e0 _))
  exact Subtype.ext (Subtype.ext (Prod.ext (BoundedContinuousFunction.ext e0) (source_ext e1)))

/-- Equal conormal derivatives leave no derivative jump. -/
theorem conormal_balance {a S s R ψ : ℝ} (hs : |s| = 1) (cut : a * Real.cosh S = R) {Y Zc : Pl → ExteriorAmbient} {P₀ C : ExteriorAmbient} (q : ExteriorAmbient ≃ₗᵢ[ℝ] ExteriorAmbient) (hY : DifferentiableAt ℝ Y (s * S, ψ))
    (eqv : P₀ + q (Y (s * S, ψ)) = Zc (0, ψ)) (wc : Wa (P₀ + q C) = 1) {J : Fin 6 → ℝ} {P Q t : ℝ} (con : conormal (surfaceEntries (fun x => P₀ + q (Y x)) (s * S, ψ)) J = con1 (surfaceEntries Zc (0, ψ)) * P + con2 (surfaceEntries Zc (0, ψ)) * Q)
    (jump : a * Real.cosh (s * S) * (Wa (P₀ + q C) / Wa (P₀ + q (Y (s * S, ψ))) * conormal (entries (jetOf Y) (neckFactor P₀ q Y) (s * S, ψ)) J) = R * (aux1 (chartEntries Zc (0, ψ)) * P + aux2 (chartEntries Zc (0, ψ)) * Q) + t) : t = 0 := by
  have ch : Real.cosh (s * S) = Real.cosh S := by rw [← Real.cosh_abs, abs_mul, hs, one_mul, Real.cosh_abs]
  have w0 : 0 < Wa (Zc (0, ψ)) := articleAuxiliaryRadialOmegaProfile_pos _
  have ew : chartEntries Zc (0, ψ) (.inr 0) = Wa (Zc (0, ψ)) := by simp [chartEntries, entries, scalarJet, Jets.jetOf, scalarEmb]
  have e : surfaceEntries Zc (0, ψ) = chartEntries Zc (0, ψ) := rfl
  rw [e] at con
  rw [ch, cut, wc, eqv, ← conormal_placed hY P₀ q (neckFactor P₀ q Y), con, aux1, aux2, ew] at jump
  have : R * (1 / Wa (Zc (0, ψ)) * (con1 (chartEntries Zc (0, ψ)) * P + con2 (chartEntries Zc (0, ψ)) * Q)) = R * (con1 (chartEntries Zc (0, ψ)) * (Wa (Zc (0, ψ)))⁻¹ * P + con2 (chartEntries Zc (0, ψ)) * (Wa (Zc (0, ψ)))⁻¹ * Q) := by
    rw [one_div]; ring
  linarith

theorem placed_differentiable {Y : Pl → ExteriorAmbient} {P₀ : ExteriorAmbient} (q : ExteriorAmbient ≃ₗᵢ[ℝ] ExteriorAmbient) {z : Pl} (h : DifferentiableAt ℝ (fun x => P₀ + q (Y x)) z) : DifferentiableAt ℝ Y z := by
  have k := q.symm.toContinuousLinearEquiv.differentiableAt.comp z (h.sub_const P₀)
  refine k.congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)
  change Y x = q.symm (P₀ + q (Y x) - P₀)
  rw [add_sub_cancel_left, q.symm_apply_apply]

omit [Fintype I] in
/-- No jumps at a point of a full cut where the jets match. -/
theorem full_jump_zero {D : PieceDifferences hF hH T hR α δ c0 𝔯 h𝔯} {G : SurfaceCharts EF EH I T} {hα1 : (α : ℝ) ≤ 1} (hD : D.Reads hα1 G) {χ : ForceProfileCutoff} {x : BrokenHeights hF hH T hR α δ} {y : BrokenData T hR α δ c0 𝔯 h𝔯 SF SH}
    (h : D.IsGluedImage eF eH χ hα1 x y) (p : EF × Bool) {φ : ℝ} {Zc : Pl → ExteriorAmbient} (hZ : G.ZF (eF p).1 (eF p).2 = Zc) {g : Pl → Pl} {E : Set Pl} (h3 : 3 ≤ ‖G.pF p.1‖) (cut : G.aF p.1 * Real.cosh (SF p.1) = R)
    (C : RegularCut (fun q => G.pF p.1 + G.qF p.1 (G.YF p.1 q)) (G.X (eF p).1) Zc g (fullCutPoint ((T (eF p).1).tF (eF p).2).val ((T (eF p).1).θF (eF p).2) (filledDoublingScale (T (eF p).1).d ((T (eF p).1).tF (eF p).2).val) R) (endSign p.2) (SF p.1) φ E)
    (inner : (SheetHeightData.mk (T (eF p).1) R hR α δ).Inner (.inl (eF p).2) φ)
    (M : (SheetHeightData.mk (T (eF p).1) R hR α δ).CutJetMatch (.inl (eF p).2) (G.X (eF p).1) (endSign p.2) (fun q => G.pF p.1 + G.qF p.1 (G.YF p.1 q)) (endSign p.2 * SF p.1, φ) φ
      (fun m => heightJet (neckDN_pos (hF p.1)).le (x.1.1 p.1) m (endSign p.2 * SF p.1, φ)) (x.2 (eF p).1)) :
    (fullValueAt p y.2.2.1).val.1 (φ : AddCircle (2 * Real.pi)) = 0 ∧ values (fullDerivativeAt p y.2.2.2).val.1 (φ : AddCircle (2 * Real.pi)) = 0 := by
  subst hZ
  have hs : |endSign p.2| = 1 := by cases p.2 <;> simp [endSign]
  have l0 : 0 < filledDoublingScale (T (eF p).1).d ((T (eF p).1).tF (eF p).2).val := filledDoublingScale_pos_all (T (eF p).1).pole.le (T (eF p).1).le_half _
  obtain ⟨v, P, Q, hP, hQ, con⟩ := cutMatch_first (H := SheetHeightData.mk (T (eF p).1) R hR α δ) (j := .inl (eF p).2) C hs (fun z => log_hole_polar hR l0 z) inner M
  obtain ⟨j1, j2⟩ := full_jumps hD h p φ
  simp only [cylinderEndpoint_val] at j1 j2
  have hg : g (0, φ) = (endSign p.2 * SF p.1, φ) := C.coord.cut.self_of_nhds rfl
  have eqv := C.neck.self_of_nhds
  rw [hg] at eqv
  have wc : Wa (G.pF p.1 + G.qF p.1 (bridgeCentre false)) = 1 := by
    have : G.pF p.1 + G.qF p.1 (bridgeCentre false) = G.pF p.1 := by simp [bridgeCentre]
    rw [this]
    exact articleAuxiliaryRadialOmegaProfile_eq_one h3
  refine ⟨?_, conormal_balance hs cut (G.qF p.1) (placed_differentiable (G.qF p.1) (C.neckSmooth.differentiableAt (by norm_num))) eqv wc con (j2 P Q hP hQ)⟩
  have k := j1.symm.trans v
  linarith

omit [Fintype I] in
/-- No jumps at an interior point of a half cut where the jets match. -/
theorem half_jump_zero {D : PieceDifferences hF hH T hR α δ c0 𝔯 h𝔯} {G : SurfaceCharts EF EH I T} {hα1 : (α : ℝ) ≤ 1} (hD : D.Reads hα1 G) {χ : ForceProfileCutoff} {x : BrokenHeights hF hH T hR α δ} {y : BrokenData T hR α δ c0 𝔯 h𝔯 SF SH}
    (h : D.IsGluedImage eF eH χ hα1 x y) (p : EH × Bool) {φ : NeckHalfAngle} (hφ : |φ.val| < Real.pi / 2) {Zc : Pl → ExteriorAmbient} (hZ : G.ZH (eH p).1 (eH p).2 = Zc) {g : Pl → Pl} {E : Set Pl} (cut : G.aH p.1 * Real.cosh (SH p.1) = R) (hd : 0 < filledDoublingC (T (eH p).1).d)
    (C : RegularCut (fun q => 0 + G.qH p.1 (G.YH p.1 q)) (G.X (eH p).1) Zc g (cutPoint (filledDoublingC (T (eH p).1).d) ((T (eH p).1).θH (eH p).2) R) (endSign p.2) (SH p.1) φ.val E)
    (inner : (SheetHeightData.mk (T (eH p).1) R hR α δ).Inner (.inr (eH p).2) φ.val)
    (M : (SheetHeightData.mk (T (eH p).1) R hR α δ).CutJetMatch (.inr (eH p).2) (G.X (eH p).1) (endSign p.2) (fun q => 0 + G.qH p.1 (G.YH p.1 q)) (endSign p.2 * SH p.1, φ.val) φ.val
      (fun m => heightJet (neckDN_pos (hH p.1)).le (x.1.2.2.1 p.1).val m (endSign p.2 * SH p.1, φ.val)) (x.2 (eH p).1)) :
    (halfValueAt p y.2.2.1).val.val.1 φ = 0 ∧ (halfDerivativeAt p y.2.2.2).val.val.1 φ = 0 := by
  subst hZ
  have hs : |endSign p.2| = 1 := by cases p.2 <;> simp [endSign]
  obtain ⟨v, P, Q, hP, hQ, con⟩ := cutMatch_first (H := SheetHeightData.mk (T (eH p).1) R hR α δ) (j := .inr (eH p).2) C hs (fun z => by
    have e := log_hole_polar (t := Real.artanh (filledDoublingC (T (eH p).1).d)) (θ := (T (eH p).1).θH (eH p).2) hR hd z
    have e2 : sheetHole (β := (T (eH p).1).β) R (T (eH p).1).tF (.inr (eH p).2) = R / filledDoublingC (T (eH p).1).d := by rw [← filledDoublingScale_side (T (eH p).1).pole.le (T (eH p).1).le_half]; rfl
    change _ = centrePolar _ _ (-(z.1 + Real.log (sheetHole (β := (T (eH p).1).β) R (T (eH p).1).tF (.inr (eH p).2))), z.2)
    rw [e2]
    exact e) inner M
  obtain ⟨j1, j2⟩ := half_jumps hD h p φ
  simp only [cylinderEndpoint_val] at j1 j2
  have hg : g (0, φ.val) = (endSign p.2 * SH p.1, φ.val) := C.coord.cut.self_of_nhds rfl
  have eqv := C.neck.self_of_nhds
  rw [hg] at eqv
  refine ⟨?_, conormal_balance hs cut (G.qH p.1) (placed_differentiable (G.qH p.1) (C.neckSmooth.differentiableAt (by norm_num))) eqv (omega_centre _) con (j2 hφ P Q hP hQ.hasDerivWithinAt)⟩
  have k := j1.symm.trans v
  linarith

/-- **A global height has zero jumps.** -/
theorem global_jumps_zero {e₁ R₁ e₂ R₂ K₀ m e₀ R₀ : ℝ} (HF : FullCutConstants e₁ R₁) (HH : Wide.HalfCutConstants K₀ e₂ R₂) (he1 : e₀ ≤ e₁) (he2 : e₀ ≤ e₂) (hr1 : R₀ ≤ R₁) (hr2 : R₀ ≤ R₂)
    {D : PieceDifferences hF hH T hR α δ c0 𝔯 h𝔯} {G : SurfaceCharts EF EH I T} {hα1 : (α : ℝ) ≤ 1} (hD : D.Reads hα1 G) (cuts : CutsControlled G SF SH R eF eH m e₀ R₀) (hκ : ∀ i j, sheetHole R (T i).tF j < (T i).κ j) (hκ1 : ∀ i j, (T i).κ j ≤ 1)
    {χ : ForceProfileCutoff} {x : BrokenHeights hF hH T hR α δ} {y : BrokenData T hR α δ c0 𝔯 h𝔯 SF SH} (im : D.IsGluedImage eF eH χ hα1 x y) (hx : x ∈ G.globalHeights hF hH hR δ eF eH) : y.2.2 = 0 := by
  have cutx (H : SheetHeightData) (j : Fin H.T.γ ⊕ Fin H.T.β) (φ : ℝ) : (centrePolar (sheetTau H.T.tF j) (mixAngle H.T.θF H.T.θH j) (H.cut j φ)).1 = sheetTau H.T.tF j + sheetHole H.R H.T.tF j * Real.cos φ := by
    change _ + Real.exp (-(H.cut j φ).1) * Real.cos φ = _
    rw [H.exp_cut]
  have full (p : EF × Bool) (φ : ℝ) : (fullValueAt p y.2.2.1).val.1 (φ : AddCircle (2 * Real.pi)) = 0 ∧ values (fullDerivativeAt p y.2.2.2).val.1 (φ : AddCircle (2 * Real.pi)) = 0 := by
    obtain ⟨h3, ⟨Z, c, c0', c1', hZ, hc⟩, -⟩ := cuts.full p
    have hc' : IsFullCut (T (eF p).1) c0' c1' (fun q => G.pF p.1 + G.qF p.1 (G.YF p.1 q)) (G.X (eF p).1) Z (eF p).2 (G.aF p.1) (SF p.1) (endSign p.2) R e₁ R₁ := by
      obtain ⟨ε, h1, h2, h3⟩ := hc.collar
      exact { hc with small := hc.small.trans hr1, collar := ⟨ε, h1, h2.trans he1, h3⟩ }
    refine full_jump_zero hD im p hZ h3 hc.cut (HF _ c c0' c1' _ _ Z _ _ _ _ R hc' φ).1 ⟨?_, hκ _ _⟩ (hx.full p φ)
    rw [cutx]
    have k0 := (SheetHeightData.mk (T (eF p).1) R hR α δ).hole_pos (.inl (eF p).2)
    have k1 := (hκ (eF p).1 (.inl (eF p).2)).trans_le (hκ1 _ _)
    have k2 := hc.high
    have k3 := Real.neg_one_le_cos φ
    change filledDoublingA (T (eF p).1).d < ((T (eF p).1).tF (eF p).2).val + sheetHole R (T (eF p).1).tF (.inl (eF p).2) * Real.cos φ
    change 0 < sheetHole R (T (eF p).1).tF (.inl (eF p).2) at k0
    nlinarith
  have half (p : EH × Bool) (φ : NeckHalfAngle) (hφ : |φ.val| < Real.pi / 2) : (halfValueAt p y.2.2.1).val.val.1 φ = 0 ∧ (halfDerivativeAt p y.2.2.2).val.val.1 φ = 0 := by
    obtain ⟨⟨Z, θ, L, hZ, hc⟩, -⟩ := cuts.half p
    have hc' := hc.mono he2 hr2
    have M := hx.half p φ.val hφ
    have z0 : (fun q => G.qH p.1 (G.YH p.1 q)) = fun q => 0 + G.qH p.1 (G.YH p.1 q) := funext fun q => (zero_add _).symm
    rw [z0] at M
    refine half_jump_zero hD im p hφ hZ hc.cut (by linarith [hc.lower]) ((HH _ _ _ Z _ θ L _ _ _ R hc').2.1 φ.val hφ).1 ⟨?_, hκ _ _⟩ M
    rw [cutx]
    have k0 := (SheetHeightData.mk (T (eH p).1) R hR α δ).hole_pos (.inr (eH p).2)
    have k3 := Real.cos_pos_of_mem_Ioo (abs_lt.mp hφ)
    have := mul_pos k0 k3
    change filledDoublingA (T (eH p).1).d < filledDoublingA (T (eH p).1).d + _
    linarith
  refine Prod.ext (funext fun j => ?_) (funext fun j => ?_)
  · rcases j with p | p
    · exact circleC2Jet_ext_value _ _ fun θ => by
        obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective θ
        exact (full p t).1
    · exact halfC2_eq_zero _ fun φ hφ => (half p φ hφ).1
  · rcases j with p | p
    · exact circleC1Jet_ext_value _ _ fun θ => by
        obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective θ
        exact (full p t).2
    · exact halfC1_eq_zero _ fun φ hφ => (half p φ hφ).2


end Steklov.Realization.Nonlinear
