module

public import SteklovLean.Realization.Nonlinear.CutRegular
public import SteklovLean.Realization.Nonlinear.MirrorSolution

@[expose] public section

/-! **The reflection keeps zero jumps.** The jumps of the glued operator are the jumps of `𝒜₀` corrected by the differences of the conormals on the surface. If the charts are mirror images, then the corrections of the reflected height are the reflected corrections
(`jump_reflect`), so a height without jumps is reflected to a height without jumps (`IsGluedImage.reflect`). -/
noncomputable section
open scoped NNReal Topology
open Set Filter
namespace Steklov.Realization.Nonlinear
open Analytic Holder Neck Interface Jets Analytic.Collar
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.BridgeCurvature SteklovLean.Realization.Finite.BridgeTail SteklovLean.Realization.Finite.BridgeScale
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
local instance localInstance_618fac41_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
local notation "Pl" => ℝ × ℝ

theorem upSign_metric {a a' : Entry → ℝ} (h : ∀ i j : Fin 5, dot a' i j = upSign i.succ * upSign j.succ * dot a i j) : con1 a' = con1 a ∧ con2 a' = -con2 a := by
  have d00 : dot a' 0 0 = dot a 0 0 := by rw [h]; simp [upSign]
  have d01 : dot a' 0 1 = -dot a 0 1 := by rw [h]; simp [upSign]
  have d11 : dot a' 1 1 = dot a 1 1 := by rw [h]; simp [upSign]
  have g : gdet a' = gdet a := by simp only [gdet, d00, d01, d11]; ring
  constructor
  · simp only [con1, i11, d11, g]
  · simp only [con2, i11, i12, d01, d11, g]; ring

/-- The coefficients of the conormal derivative at a reflected cut. -/
theorem aux_reflect {a a' : Entry → ℝ} (h : ∀ i j : Fin 5, dot a' i j = upSign i.succ * upSign j.succ * dot a i j) (w : a' (.inr 0) = a (.inr 0)) : aux1 a' = aux1 a ∧ aux2 a' = -aux2 a := by
  obtain ⟨h1, h2⟩ := upSign_metric h
  exact ⟨by rw [aux1, aux1, h1, w], by rw [aux2, aux2, h2, w, neg_mul]⟩

/-- Half traces are determined by their values inside the interval. -/
theorem halfTrace_ext {α : ℝ≥0} {f g : HalfNeumannC1Jet α} (h : ∀ x : NeckHalfAngle, |x.1| < Real.pi / 2 → f.val.val.1 x = g.val.val.1 x) : f = g := by
  have d := dense_open_interval (show -(Real.pi / 2) < Real.pi / 2 by linarith [Real.pi_pos])
  exact Subtype.ext (halfNormalReading_injective α (f.val.val.1.continuous.ext_on d g.val.val.1.continuous fun x hx => h x (abs_lt.mpr hx)))

theorem radialTrace_halfHeightTo {S S' : ℝ} (h : S' = S) (hS' : 0 < S') (hS : 0 < S) {α : ℝ≥0} (U : neckAngularInvariantJetSubmodule hS'.le α) (r : Bool) :
    neckHalfC1RadialTraceCLM hS.le α (cylinderEndpoint hS r) (halfHeightTo h hS'.le hS.le α U) = halfC1NegCLM α (neckHalfC1RadialTraceCLM hS'.le α (cylinderEndpoint hS' r) U) := by
  subst h
  exact neckHalfC1RadialTrace_neg hS.le α _ U

/-- The normalized conormal derivative at a point of a reflected neck. -/
theorem neck_conormal_reflect {S : ExteriorAmbient ≃ₗᵢ[ℝ] ExteriorAmbient} {Q Q' : ExteriorAmbient ≃ₗᵢ[ℝ] ExteriorAmbient} {Y Y' : Pl → ExteriorAmbient} {p : Pl} (h : ∀ᶠ q in 𝓝 p, 0 + Q' (Y' q) = S (0 + Q (Y (sheetReflect 0 q)))) (C : ExteriorAmbient)
    (w w' : Fin 6 → Pl → ℝ) {u u' : Fin 6 → ℝ} (hu : ∀ m, u' m = upSign m * u m) :
    articleAuxiliaryRadialOmegaAmbient (0 + Q' C) / articleAuxiliaryRadialOmegaAmbient (0 + Q' (Y' p)) * conormal (entries (jetOf Y') w' p) u' =
      articleAuxiliaryRadialOmegaAmbient (0 + Q C) / articleAuxiliaryRadialOmegaAmbient (0 + Q (Y (sheetReflect 0 p))) * conormal (entries (jetOf Y) w (sheetReflect 0 p)) u := by
  have e : Y' =ᶠ[𝓝 p] fun q => ((Q.trans S).trans Q'.symm) (Y (sheetReflect 0 q)) := h.mono fun q hq => by
    rw [zero_add, zero_add] at hq
    change Y' q = Q'.symm (S (Q (Y (sheetReflect 0 q))))
    rw [← hq, Q'.symm_apply_apply]
  have n1 : articleAuxiliaryRadialOmegaAmbient (0 + Q' C) = articleAuxiliaryRadialOmegaAmbient (0 + Q C) := congrArg articleAuxiliaryRadialOmegaProfile (by rw [zero_add, zero_add, Q'.norm_map, Q.norm_map])
  have n2 : articleAuxiliaryRadialOmegaAmbient (0 + Q' (Y' p)) = articleAuxiliaryRadialOmegaAmbient (0 + Q (Y (sheetReflect 0 p))) := congrArg articleAuxiliaryRadialOmegaProfile (by rw [h.self_of_nhds, S.norm_map])
  rw [n1, n2, conormal_reflect (dot_reflect _ e w w') hu]

/-- The heights of the sheet in the charts of two reflected cuts. -/
theorem chartHeight_reflect {R C c θ θ' : ℝ} {u u' : Pl → ℝ} (hper : ∀ t θ, u (t, θ + 2 * Real.pi) = u (t, θ)) (hθ : (θ' : AddCircle (2 * Real.pi)) = ((c - θ : ℝ) : AddCircle (2 * Real.pi))) (x : Pl)
    (h : u' (cutPoint C θ R x) = u (sheetReflect c (cutPoint C θ R x))) : chartHeight C R θ u' x = chartHeight C R θ' u (sheetReflect 0 x) := by
  refine Eq.trans h ?_
  have e (y : Pl) : (R : ℂ) * Complex.exp (Jets.planeC y) = ((R * (Real.exp y.1 * Real.cos y.2) : ℝ) : ℂ) + ((R * (Real.exp y.1 * Real.sin y.2) : ℝ) : ℂ) * Complex.I := by
    rw [Jets.planeC_apply, Complex.mk_eq_add_mul_I, Complex.exp_add, Complex.exp_mul_I]
    push_cast
    ring
  change u (sheetReflect c (markPoint C θ ((R : ℂ) * Complex.exp (Jets.planeC x)))) = u (markPoint C θ' ((R : ℂ) * Complex.exp (Jets.planeC (sheetReflect 0 x))))
  rw [e, e, markPoint, markPoint, re_ofReal_add_mul_I, im_ofReal_add_mul_I, re_ofReal_add_mul_I, im_ofReal_add_mul_I]
  have e1 : Real.cos (0 - x.2) = Real.cos x.2 := by rw [zero_sub, Real.cos_neg]
  have e2 : Real.sin (0 - x.2) = -Real.sin x.2 := by rw [zero_sub, Real.sin_neg]
  simp only [sheetReflect_fst, sheetReflect_snd, e1, e2]
  refine eq_of_coe_eq hper _ ?_
  change ((c - (θ + R * (Real.exp x.1 * Real.sin x.2) / C) : ℝ) : AddCircle (2 * Real.pi)) = _
  rw [AddCircle.coe_add (p := 2 * Real.pi) θ', hθ, ← AddCircle.coe_add]
  exact congrArg _ (by ring)

variable {EF EH I : Type} [Fintype EF] [Fintype EH] [Fintype I] {SF : EF → ℝ} {SH : EH → ℝ} {hF : ∀ e, neckDNThreshold ≤ SF e} {hH : ∀ e, neckDNThreshold ≤ SH e}
  {T : I → ReferenceSheet} {R : ℝ} {hR : 0 < R} {α : ℝ≥0} {δ c0 : ℝ} {𝔯 : ∀ i, FilledCylinder (filledDoublingA (T i).d) → ℝ}
  {h𝔯 : ∀ i, ∀ p ∈ sheetClosedDomain (sheetTau (T i).tF) (mixAngle (T i).θF (T i).θH) (sheetHole R (T i).tF), 0 ≤ 𝔯 i p}
  {eF : EF × Bool ≃ Σ i, Fin (T i).γ} {eH : EH × Bool ≃ Σ i, Fin (T i).β} {χ : ForceProfileCutoff} {hα1 : (α : ℝ) ≤ 1} {ς : EH → EH} {c : I → ℝ} {ςS : ∀ i, Fin (T i).β → Fin (T i).β}

theorem end_algebra {L1 L2 t1 t2 e1 e2 m X1 X2 : ℝ} (a1 : L1 = t1 + e1) (k1 : L1 = m * X1) (c1 : X1 = X2) (k2 : L2 = m * X2) (a2 : L2 = t2 + e2) (b2 : t1 = t2) : e1 = e2 := by
  rw [c1] at k1
  linarith

theorem halfValueAt_sub_zero {κF κH : Type} [Fintype κF] [Fintype κH] {α : ℝ≥0} (j j' : κH) (hj : j' = j) (A B : ∀ i, MixV κF κH α i) (hB : B = 0) : halfValueAt j' (A - B) = halfValueAt j A := by
  subst hj hB
  rw [sub_zero]

/-- What `PieceDifferences.Reads` says at an end of a half neck. -/
def EndReads {S : ℝ} (hS : 0 < S) {α : ℝ≥0} (a : ℝ) (Q : ExteriorAmbient ≃ₗᵢ[ℝ] ExteriorAmbient) (Y : Pl → ExteriorAmbient) (r : Bool) (E : neckAngularInvariantJetSubmodule hS.le α →L[ℝ] HalfNeumannC1Jet α) : Prop :=
  ∀ U, ∀ x : NeckHalfAngle, |x.1| < Real.pi / 2 → ((neckHalfC1RadialTraceCLM hS.le α (cylinderEndpoint hS r) + E) U).val.val.1 x =
    a * Real.cosh (cylinderEndpoint hS r).1 * (articleAuxiliaryRadialOmegaAmbient (0 + Q (bridgeCentre true)) / articleAuxiliaryRadialOmegaAmbient (0 + Q (Y ((cylinderEndpoint hS r).1, x.1))) *
      conormal (entries (jetOf Y) (neckFactor 0 Q Y) ((cylinderEndpoint hS r).1, x.1)) fun m => heightJet hS.le U.val m ((cylinderEndpoint hS r).1, x.1))

/-- The difference of the conormal derivatives at an end of a reflected neck. -/
theorem EndReads.reflect {S S' : ℝ} (h : S' = S) (hS' : 0 < S') (hS : 0 < S) {α : ℝ≥0} {a a' : ℝ} (ha : a' = a) {Q Q' O : ExteriorAmbient ≃ₗᵢ[ℝ] ExteriorAmbient} {Y Y' : Pl → ExteriorAmbient} {r : Bool}
    (mir : ∀ p : Pl, |p.1| ≤ S → |p.2| < Real.pi / 2 → ∀ᶠ q in 𝓝 p, 0 + Q (Y q) = O (0 + Q' (Y' (sheetReflect 0 q)))) {E : neckAngularInvariantJetSubmodule hS.le α →L[ℝ] HalfNeumannC1Jet α} {E' : neckAngularInvariantJetSubmodule hS'.le α →L[ℝ] HalfNeumannC1Jet α}
    (k : EndReads hS a Q Y r E) (k' : EndReads hS' a' Q' Y' r E') (U : neckAngularInvariantJetSubmodule hS'.le α) : E (halfHeightTo h hS'.le hS.le α U) = halfC1NegCLM α (E' U) := by
  subst h ha
  refine halfTrace_ext fun x hx => ?_
  have hx' : |(halfAngleNeg x).1| < Real.pi / 2 := by change |-x.1| < _; rwa [abs_neg]
  have k1 := k (halfHeightTo rfl hS'.le hS'.le α U) x hx
  have k2 := k' U (halfAngleNeg x) hx'
  have a1 := add_value (neckHalfC1RadialTraceCLM hS'.le α (cylinderEndpoint hS' r)) E (halfHeightTo rfl hS'.le hS'.le α U) x
  have a2 := add_value (neckHalfC1RadialTraceCLM hS'.le α (cylinderEndpoint hS' r)) E' U (halfAngleNeg x)
  have a3 := congrArg (fun q : HalfNeumannC1Jet α => q.val.val.1 x) (radialTrace_halfHeightTo rfl hS' hS' U r)
  have bd : |(cylinderEndpoint hS' r).1| ≤ S' := by
    rw [cylinderEndpoint_val]
    cases r <;> simp [endSign, abs_of_pos hS']
  have c1 := neck_conormal_reflect (mir ((cylinderEndpoint hS' r).1, x.1) bd hx) (bridgeCentre true) (neckFactor 0 Q' Y') (neckFactor 0 Q Y)
    (u := fun m => heightJet hS'.le U.val m (sheetReflect 0 ((cylinderEndpoint hS' r).1, x.1)))
    (u' := fun m => heightJet hS'.le (halfHeightTo rfl hS'.le hS'.le α U).val m ((cylinderEndpoint hS' r).1, x.1)) fun m => heightJet_halfHeightTo rfl _ _ U m _
  have ep : sheetReflect 0 ((cylinderEndpoint hS' r).1, x.1) = ((cylinderEndpoint hS' r).1, (halfAngleNeg x).1) := Prod.ext rfl (zero_sub _)
  rw [ep] at c1
  exact end_algebra a1 k1 c1 k2 a2 a3

/-- The trace of a height at a cut without jump is the value of the neck. -/
theorem value_cut {x : BrokenHeights hF hH T hR α δ} {y : BrokenData T hR α δ c0 𝔯 h𝔯 SF SH} (h : IsBrokenImage hF hH T hR δ c0 𝔯 h𝔯 χ hα1 eF eH x y) (v0 : y.2.2.1 = 0) (p : EH × Bool) (φ : NeckHalfAngle) :
    chartHeight (filledDoublingC (T (eH p).1).d) R ((T (eH p).1).θH (eH p).2) ((SheetHeightData.mk (T (eH p).1) R hR α δ).toFun (x.2 (eH p).1)) (0, φ.val) =
      endSign p.2 * heightJet (neckDN_pos (hH p.1)).le (x.1.2.2.1 p.1).val 0 ((cylinderEndpoint (neckDN_pos (hH p.1)) p.2).1, φ.val) := by
  have tr := (h.sheet (eH p).1).traces
  have ep : eH.symm ⟨(eH p).1, (eH p).2⟩ = p := eH.symm_apply_apply p
  have eV : halfValueAt (eH p).2 (sheetV eF eH (eH p).1 ((fun j => neckValueAt hF hH j x.1) - y.2.2.1)) =
      endSign p.2 • neckHalfC2HeightTraceCLM (neckDN_pos (hH p.1)).le α (cylinderEndpoint (neckDN_pos (hH p.1)) p.2) (x.1.2.2.1 p.1) := halfValueAt_sub_zero p _ ep (fun j => neckValueAt hF hH j x.1) y.2.2.1 v0
  have h2 := congrArg ((SheetHeightData.mk (T (eH p).1) R hR α δ).toFun (x.2 (eH p).1)) (ray_eq_markPoint (T (eH p).1).pole.le (T (eH p).1).le_half ((T (eH p).1).θH (eH p).2) φ.val R)
  have h3 := half_trace_value (neckDN_pos (hH p.1)).le (x.1.2.2.1 p.1) (cylinderEndpoint (neckDN_pos (hH p.1)) p.2) (endSign p.2) φ
  exact h2.symm.trans ((tr.values (.inr (eH p).2) φ).trans ((congrArg (fun q : HalfNeumannC2Jet α => q.val.val.1 φ) eV).trans h3))

theorem value_cut_at {x : BrokenHeights hF hH T hR α δ} {y : BrokenData T hR α δ c0 𝔯 h𝔯 SF SH} (h : IsBrokenImage hF hH T hR δ c0 𝔯 h𝔯 χ hα1 eF eH x y) (v0 : y.2.2.1 = 0) (p : EH × Bool) (s : Σ i, Fin (T i).β) (hs : eH p = s) (φ : NeckHalfAngle) :
    chartHeight (filledDoublingC (T s.1).d) R ((T s.1).θH s.2) ((SheetHeightData.mk (T s.1) R hR α δ).toFun (x.2 s.1)) (0, φ.val) =
      endSign p.2 * heightJet (neckDN_pos (hH p.1)).le (x.1.2.2.1 p.1).val 0 ((cylinderEndpoint (neckDN_pos (hH p.1)) p.2).1, φ.val) := by
  subst hs
  exact value_cut h v0 p φ

theorem chartEntries_reflect {S : ExteriorAmbient ≃ₗᵢ[ℝ] ExteriorAmbient} {Z Z' : Pl → ExteriorAmbient} {p : Pl} (h : ∀ᶠ q in 𝓝 p, Z q = S (Z' (sheetReflect 0 q))) :
    aux1 (chartEntries Z p) = aux1 (chartEntries Z' (sheetReflect 0 p)) ∧ aux2 (chartEntries Z p) = -aux2 (chartEntries Z' (sheetReflect 0 p)) := by
  refine aux_reflect (fun i j => dot_reflect S h _ _ i j) ?_
  have e : articleAuxiliaryRadialOmegaAmbient (Z p) = articleAuxiliaryRadialOmegaAmbient (Z' (sheetReflect 0 p)) := congrArg articleAuxiliaryRadialOmegaProfile (by rw [h.self_of_nhds, S.norm_map])
  exact congrArg (fun t : ℝ => (scalarEmb t) 0) e

/-- The difference of the conormal derivatives at a hole, for a reflected height. -/
theorem hole_reflect {H : SheetHeightData} {C R θ θ' : ℝ} {S : ExteriorAmbient ≃ₗᵢ[ℝ] ExteriorAmbient} {Z Z' : Pl → ExteriorAmbient} {L L' : H.Space →L[ℝ] HalfNeumannC1Jet H.α} (hL : IsHalfFlatDifference H C R θ Z L) (hL' : IsHalfFlatDifference H C R θ' Z' L')
    (mir : ∀ φ : ℝ, |φ| < Real.pi / 2 → ∀ᶠ q in 𝓝 ((0, φ) : Pl), Z q = S (Z' (sheetReflect 0 q))) {v v' : H.Space}
    (rad : ∀ φ : ℝ, |φ| < Real.pi / 2 → ∀ᶠ ρ in 𝓝[>] (0 : ℝ), chartHeight C R θ (H.toFun v') (ρ, φ) = chartHeight C R θ' (H.toFun v) (ρ, -φ))
    (val : ∀ φ ∈ HalfAngle, chartHeight C R θ (H.toFun v') (0, φ) = chartHeight C R θ' (H.toFun v) (0, -φ))
    (der : ∀ x : NeckHalfAngle, ∃ P Q : ℝ, HasDerivWithinAt (fun ρ => chartHeight C R θ' (H.toFun v) (ρ, x.val)) P (Ici 0) 0 ∧ HasDerivWithinAt (fun φ => chartHeight C R θ' (H.toFun v) (0, φ)) Q HalfAngle x.val) :
    L v' = halfC1NegCLM H.α (L' v) := by
  refine halfTrace_ext fun x hx => ?_
  have hx' : |(halfAngleNeg x).1| < Real.pi / 2 := by change |-x.1| < _; rwa [abs_neg]
  obtain ⟨P, Q, hP, hQ⟩ := der (halfAngleNeg x)
  have ev : (fun ρ => chartHeight C R θ (H.toFun v') (ρ, x.val)) =ᶠ[𝓝[≥] 0] fun ρ => chartHeight C R θ' (H.toFun v) (ρ, (halfAngleNeg x).val) := by
    rw [← Ioi_insert, nhdsWithin_insert]
    exact Filter.eventually_sup.mpr ⟨Filter.eventually_pure.mpr (val x.1 x.2), rad x.1 hx⟩
  have hP' : HasDerivWithinAt (fun ρ => chartHeight C R θ (H.toFun v') (ρ, x.val)) P (Ici 0) 0 := hP.congr_of_eventuallyEq ev (val x.1 x.2)
  have hQ' : HasDerivWithinAt (fun φ => chartHeight C R θ (H.toFun v') (0, φ)) (-Q) HalfAngle x.val := by
    have m : MapsTo (fun φ : ℝ => -φ) HalfAngle HalfAngle := fun φ hφ => ⟨by linarith [hφ.2], by linarith [hφ.1]⟩
    have c := HasDerivWithinAt.comp x.val hQ (hasDerivAt_neg x.val).hasDerivWithinAt m
    exact (c.congr_deriv (mul_neg_one Q)).congr val (val x.1 x.2)
  have k1 := hL v' x hx P (-Q) hP' hQ'
  have k2 := hL' v (halfAngleNeg x) hx' P Q hP hQ
  obtain ⟨a1, a2⟩ := chartEntries_reflect (mir x.1 hx)
  have ep : sheetReflect 0 ((0, x.1) : Pl) = (0, (halfAngleNeg x).1) := Prod.ext rfl (zero_sub _)
  rw [ep] at a1 a2
  rw [a1, a2] at k1
  refine k1.trans (Eq.trans ?_ k2.symm)
  ring

theorem end_value {S S' : ℝ} (h : S' = S) (hS' : 0 < S') (hS : 0 < S) {α : ℝ≥0} (U : neckAngularInvariantJetSubmodule hS'.le α) (r : Bool) (φ : NeckHalfAngle) :
    heightJet hS.le (halfHeightTo h hS'.le hS.le α U).val 0 ((cylinderEndpoint hS r).1, φ.1) = heightJet hS'.le U.val 0 ((cylinderEndpoint hS' r).1, (halfAngleNeg φ).1) := by
  subst h
  have e : sheetReflect 0 ((cylinderEndpoint hS' r).1, φ.1) = ((cylinderEndpoint hS' r).1, (halfAngleNeg φ).1) := Prod.ext rfl (zero_sub _)
  exact (heightJet_halfHeightTo rfl hS'.le hS'.le U 0 _).trans ((one_mul _).trans (congrArg (heightJet hS'.le U.val 0) e))

omit [Fintype EF] [Fintype EH] [Fintype I] in
theorem centre_compat (hr : IsBrokenReflection SH T eH ς c ςS) (p : EH × Bool) : eH (endPerm ς p) = ⟨(eH p).1, ςS (eH p).1 (eH p).2⟩ := by
  have h := hr.compat (eH p).1 (eH p).2
  have e : eH.symm ⟨(eH p).1, (eH p).2⟩ = p := eH.symm_apply_apply p
  rw [e] at h
  rw [← h, eH.apply_symm_apply]

/-- **The corrections at the holes are reflected.** -/
theorem holeH_reflect {D : PieceDifferences hF hH T hR α δ c0 𝔯 h𝔯} {G : SurfaceCharts EF EH I T} (hD : D.Reads hα1 G) {S : ExteriorAmbient ≃ₗᵢ[ℝ] ExteriorAmbient} (hr : IsBrokenReflection SH T eH ς c ςS) (mir : G.IsMirror SH R S ς c ςS)
    (hRc : ∀ i, 37 / 20 * R ≤ filledDoublingC (T i).d * Real.pi) (apart : ∀ i, CentresApart R (sheetTau (T i).tF) (mixAngle (T i).θF (T i).θH) fun j => filledDoublingScale (T i).d (sheetTau (T i).tF j))
    {x x' : BrokenHeights hF hH T hR α δ} (h : IsReflectedHeight hr x x') {y y' : BrokenData T hR α δ c0 𝔯 h𝔯 SF SH} (hx : IsBrokenImage hF hH T hR δ c0 𝔯 h𝔯 χ hα1 eF eH x y) (hx' : IsBrokenImage hF hH T hR δ c0 𝔯 h𝔯 χ hα1 eF eH x' y')
    (v0 : y.2.2.1 = 0) (v0' : y'.2.2.1 = 0) (p : EH × Bool) :
    D.holeH (eH p).1 (eH p).2 (x'.2 (eH p).1) = halfC1NegCLM α (D.holeH (eH p).1 (ςS (eH p).1 (eH p).2) (x.2 (eH p).1)) := by
  have per := ((SheetHeightData.mk (T (eH p).1) R hR α δ).isHeight (x.2 (eH p).1)).periodic
  have ang := (hr.sheet (eH p).1).angle (eH p).2
  have pi0 := Real.pi_pos
  refine hole_reflect (hD.holeH (eH p).1 (eH p).2) (hD.holeH (eH p).1 (ςS (eH p).1 (eH p).2)) (mir.hole (eH p).1 (eH p).2) (fun φ hφ => ?_) (fun φ hφ => ?_) fun φ => ?_
  · have s1 : ∀ᶠ ρ : ℝ in 𝓝[>] 0, Real.exp ρ < 37 / 20 := nhdsWithin_le_nhds (Real.continuous_exp.continuousAt.eventually (gt_mem_nhds (by rw [Real.exp_zero]; norm_num)))
    filter_upwards [s1, self_mem_nhdsWithin] with ρ s1 (s2 : 0 < ρ)
    have o := cutPoint_outside hR (hRc (eH p).1) (apart (eH p).1) (eH p).2 (x := (ρ, φ)) s2 s1 hφ
    have k := chartHeight_reflect per ang (ρ, φ) (h.sheet (eH p).1 _ o.2)
    have e : sheetReflect 0 ((ρ, φ) : Pl) = (ρ, -φ) := Prod.ext rfl (zero_sub _)
    rw [e] at k
    exact k
  · have k1 := value_cut hx' v0' p ⟨φ, hφ⟩
    have k2 := value_cut_at hx v0 (endPerm ς p) _ (centre_compat hr p) (halfAngleNeg ⟨φ, hφ⟩)
    refine k1.trans (Eq.trans ?_ k2.symm)
    have e1 := congrArg (fun U : neckAngularInvariantJetSubmodule (neckDN_pos (hH p.1)).le α => heightJet (neckDN_pos (hH p.1)).le U.val 0 ((cylinderEndpoint (neckDN_pos (hH p.1)) p.2).1, φ)) (h.half p.1)
    exact congrArg (endSign p.2 * ·) (e1.trans (end_value (hr.length p.1) (neckDN_pos (hH (ς p.1))) (neckDN_pos (hH p.1)) (x.1.2.2.1 (ς p.1)) p.2 ⟨φ, hφ⟩))
  · have tr := (hx.sheet (eH p).1).traces
    exact ⟨_, _, tr.chart_radial hR (ςS (eH p).1 (eH p).2) φ, tr.chart_angular (ςS (eH p).1 (eH p).2) φ⟩

/-- **The corrections of the jumps are reflected.** -/
theorem jump_reflect [IsEmpty EF] {D : PieceDifferences hF hH T hR α δ c0 𝔯 h𝔯} {G : SurfaceCharts EF EH I T} (hD : D.Reads hα1 G) {S : ExteriorAmbient ≃ₗᵢ[ℝ] ExteriorAmbient} (hr : IsBrokenReflection SH T eH ς c ςS) (mir : G.IsMirror SH R S ς c ςS)
    (hRc : ∀ i, 37 / 20 * R ≤ filledDoublingC (T i).d * Real.pi) (apart : ∀ i, CentresApart R (sheetTau (T i).tF) (mixAngle (T i).θF (T i).θH) fun j => filledDoublingScale (T i).d (sheetTau (T i).tF j))
    {x x' : BrokenHeights hF hH T hR α δ} (h : IsReflectedHeight hr x x') {y y' : BrokenData T hR α δ c0 𝔯 h𝔯 SF SH} (hx : IsBrokenImage hF hH T hR δ c0 𝔯 h𝔯 χ hα1 eF eH x y) (hx' : IsBrokenImage hF hH T hR δ c0 𝔯 h𝔯 χ hα1 eF eH x' y')
    (v0 : y.2.2.1 = 0) (v0' : y'.2.2.1 = 0) : D.jump eF eH x' = reflectT α (endPerm ς) (D.jump eF eH x) := by
  funext j
  match j with
  | .inl p => exact isEmptyElim p.1
  | .inr p =>
    have a1 := (congrArg (D.endH p.1 p.2) (h.half p.1)).trans (EndReads.reflect (hr.length p.1) (neckDN_pos (hH (ς p.1))) (neckDN_pos (hH p.1)) (mir.waist p.1) (mir.half p.1) (hD.endH p.1 p.2) (hD.endH (ς p.1) p.2) (x.1.2.2.1 (ς p.1)))
    have a2 := holeH_reflect hD hr mir hRc apart h hx hx' v0 v0' p
    have a3 := congrArg (fun s : Σ i, Fin (T i).β => D.holeH s.1 s.2 (x.2 s.1)) (centre_compat hr p)
    have a4 := (map_sub (halfC1NegCLM α) (D.endH (ς p.1) p.2 (x.1.2.2.1 (ς p.1))) (D.holeH (eH (endPerm ς p)).1 (eH (endPerm ς p)).2 (x.2 (eH (endPerm ς p)).1))).symm
    exact (congrArg₂ (fun a b : HalfNeumannC1Jet α => a - b) a1 (a2.trans (congrArg (halfC1NegCLM α) a3.symm))).trans a4

omit [Fintype EF] [Fintype EH] in
theorem reflectV_zero (s : EH × Bool → EH × Bool) : reflectV α s (0 : ∀ j, MixV (EF × Bool) (EH × Bool) α j) = 0 := by
  funext j
  match j with
  | .inl k => rfl
  | .inr k => exact map_zero (halfC2NegCLM α)

/-- **A height without jumps is reflected to a height without jumps.** -/
theorem gluedImage_reflect [IsEmpty EF] {D : PieceDifferences hF hH T hR α δ c0 𝔯 h𝔯} {G : SurfaceCharts EF EH I T} (hD : D.Reads hα1 G) {S : ExteriorAmbient ≃ₗᵢ[ℝ] ExteriorAmbient} (hr : IsBrokenReflection SH T eH ς c ςS) (hρ : ∀ i p, 𝔯 i (cylReflect (c i) p) = 𝔯 i p)
    (mir : G.IsMirror SH R S ς c ςS) (hRc : ∀ i, 37 / 20 * R ≤ filledDoublingC (T i).d * Real.pi) (apart : ∀ i, CentresApart R (sheetTau (T i).tF) (mixAngle (T i).θF (T i).θH) fun j => filledDoublingScale (T i).d (sheetTau (T i).tF j))
    {x x' : BrokenHeights hF hH T hR α δ} (h : IsReflectedHeight hr x x') (comm : ∀ y : BrokenData T hR α δ c0 𝔯 h𝔯 SF SH, IsBrokenImage hF hH T hR δ c0 𝔯 h𝔯 χ hα1 eF eH x y → IsBrokenImage hF hH T hR δ c0 𝔯 h𝔯 χ hα1 eF eH x' (dataReflect hr hρ y))
    {y : BrokenData T hR α δ c0 𝔯 h𝔯 SF SH} (hy : D.IsGluedImage eF eH χ hα1 x y) (j0 : y.2.2 = 0) : ∃ y' : BrokenData T hR α δ c0 𝔯 h𝔯 SF SH, D.IsGluedImage eF eH χ hα1 x' y' ∧ y'.2.2 = 0 := by
  have hy1 : IsBrokenImage hF hH T hR δ c0 𝔯 h𝔯 χ hα1 eF eH x (y - D.fn eF eH x) := hy
  have hy2 := comm _ hy1
  have v0 : (y - D.fn eF eH x).2.2.1 = 0 := (sub_zero y.2.2.1).trans (congrArg Prod.fst j0)
  have t0 : (y - D.fn eF eH x).2.2.2 = -D.jump eF eH x := (congrArg (fun q : ∀ j, MixT (EF × Bool) (EH × Bool) α j => q - D.jump eF eH x) (congrArg Prod.snd j0)).trans (zero_sub _)
  have v1 : (dataReflect hr hρ (y - D.fn eF eH x)).2.2.1 = 0 := (reflectVCLM_apply α (endPerm ς) _).trans ((congrArg (reflectV α (endPerm ς)) v0).trans (reflectV_zero _))
  have t1 : (dataReflect hr hρ (y - D.fn eF eH x)).2.2.2 = -reflectT α (endPerm ς) (D.jump eF eH x) := by
    refine (congrArg (reflectTCLM α (endPerm ς)) t0).trans ?_
    rw [map_neg, reflectTCLM_apply]
  have jr := jump_reflect hD hr mir hRc apart h hy1 hy2 v0 v1
  refine ⟨dataReflect hr hρ (y - D.fn eF eH x) + D.fn eF eH x', ?_, Prod.ext ?_ ?_⟩
  · have e : dataReflect hr hρ (y - D.fn eF eH x) + D.fn eF eH x' - D.fn eF eH x' = dataReflect hr hρ (y - D.fn eF eH x) := add_sub_cancel_right _ _
    unfold PieceDifferences.IsGluedImage
    rw [e]
    exact hy2
  · exact (add_zero (dataReflect hr hρ (y - D.fn eF eH x)).2.2.1).trans v1
  · exact (congrArg₂ (fun a b : ∀ j, MixT (EF × Bool) (EH × Bool) α j => a + b) t1 jr).trans (neg_add_cancel _)


end Steklov.Realization.Nonlinear
