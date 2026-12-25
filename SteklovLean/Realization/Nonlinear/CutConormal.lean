module

public import SteklovLean.Realization.Analytic.CutCoefficients
public import SteklovLean.Realization.Nonlinear.ClosedJetExtension
public import SteklovLean.Realization.Nonlinear.CornerExtension

/-! This module is a part of a module of the full development: only the declarations needed for the main theorem are kept.
A name mentioned in a comment below and not declared in this repository belongs to the full development. -/
@[expose] public section

/-! **Equal conormal derivatives at a half cut**, in the form used by `cut_glue`: the condition of `glued_half_cut` (the vanishing of the derivative jump) is the equality of the conormal derivatives of the extended heights. -/
noncomputable section
open scoped NNReal ContDiff Topology RealInnerProductSpace
open Set Filter
namespace Steklov.Realization.Nonlinear
open Analytic Holder Neck Interface Jets
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.BridgeCurvature SteklovLean.Realization.Finite.BridgeTail SteklovLean.Realization.Finite.BridgeScale
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
local instance localInstance_9dafedda_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
local notation "Pl" => ℝ × ℝ
local notation "W" => articleAuxiliaryRadialOmegaAmbient


/-- The conormal derivative of a placed chart. -/
theorem conormal_placed {Y : Pl → ExteriorAmbient} {p : Pl} (hY : DifferentiableAt ℝ Y p) (P : ExteriorAmbient) (Q : ExteriorAmbient ≃ₗᵢ[ℝ] ExteriorAmbient) (w : Fin 6 → Pl → ℝ) (u : Fin 6 → ℝ) :
    conormal (surfaceEntries (fun q => P + Q (Y q)) p) u = conormal (entries (jetOf Y) w p) u := by
  let L : ExteriorAmbient →L[ℝ] ExteriorAmbient := Q.toContinuousLinearEquiv
  have q1 : fderiv ℝ (fun q => P + Q (Y q)) p = L.comp (fderiv ℝ Y p) := ((L.hasFDerivAt.comp p hY.hasFDerivAt).const_add P).fderiv
  have d (Z : Pl → ExteriorAmbient) (w : Fin 6 → Pl → ℝ) (i k : Fin 5) : dot (entries (jetOf Z) w p) i k = ⟪vjet Z p i.succ, vjet Z p k.succ⟫ := by
    rw [inner_eq_sp]
    simp only [dot, entries, Sum.elim_inl, jetOf_eq_vjet, sp]
  have j0 : vjet (fun q => P + Q (Y q)) p 1 = Q (vjet Y p 1) := congrArg (fun T : Pl →L[ℝ] ExteriorAmbient => T (1, 0)) q1
  have j1 : vjet (fun q => P + Q (Y q)) p 2 = Q (vjet Y p 2) := congrArg (fun T : Pl →L[ℝ] ExteriorAmbient => T (0, 1)) q1
  have e00 : dot (surfaceEntries (fun q => P + Q (Y q)) p) 0 0 = dot (entries (jetOf Y) w p) 0 0 := by
    rw [surfaceEntries, d, d]; change ⟪vjet _ p 1, vjet _ p 1⟫ = ⟪vjet Y p 1, vjet Y p 1⟫; rw [j0, Q.inner_map_map]
  have e01 : dot (surfaceEntries (fun q => P + Q (Y q)) p) 0 1 = dot (entries (jetOf Y) w p) 0 1 := by
    rw [surfaceEntries, d, d]; change ⟪vjet _ p 1, vjet _ p 2⟫ = ⟪vjet Y p 1, vjet Y p 2⟫; rw [j0, j1, Q.inner_map_map]
  have e11 : dot (surfaceEntries (fun q => P + Q (Y q)) p) 1 1 = dot (entries (jetOf Y) w p) 1 1 := by
    rw [surfaceEntries, d, d]; change ⟪vjet _ p 2, vjet _ p 2⟫ = ⟪vjet Y p 2, vjet Y p 2⟫; rw [j1, Q.inner_map_map]
  simp only [conormal, con1, con2, i11, i12, gdet, e00, e01, e11]

/-- The first derivatives of an extension of a neck height at the end are the first derivatives in the jet. -/
theorem extension_first {S : ℝ} (hS : 0 < S) {α : ℝ≥0} (U : NeckC2HolderJet hS.le α) {s : ℝ} (hs : |s| = 1) {φ : ℝ} {E : Pl → ℝ} (hE : DifferentiableAt ℝ E (s * S, φ))
    (EU : ∀ᶠ q in 𝓝 ((s * S, φ) : Pl), s * q.1 ≤ S → E q = heightJet hS.le U 0 q) : vjet E (s * S, φ) 1 = heightJet hS.le U 1 (s * S, φ) ∧ vjet E (s * S, φ) 2 = heightJet hS.le U 2 (s * S, φ) := by
  let D : Set Pl := {q | |q.1| < S}
  have es : D = Ioo (-S) S ×ˢ (univ : Set ℝ) := by ext q; simp [D, abs_lt]
  have ec : closure D = {q | |q.1| ≤ S} := by
    rw [es, closure_prod_eq, closure_Ioo (by linarith), closure_univ]
    ext q; simp [abs_le]
  have oD : IsOpen D := isOpen_lt (by fun_prop) continuous_const
  have cv : Convex ℝ D := by rw [es]; exact (convex_Ioo _ _).prod convex_univ
  have pD : ((s * S, φ) : Pl) ∈ closure D := by
    rw [ec]
    change |s * S| ≤ S
    rw [abs_mul, hs, one_mul, abs_of_pos hS]
  have cc (m : Fin 6) := (heightJet_continuous hS.le U m).continuousOn (s := closure D)
  obtain ⟨c2, j⟩ := isJet_contDiffOn oD (heightJet_isJet hS.le U) fun m => (heightJet_continuous hS.le U m).continuousOn
  have d := closure_derivative oD cv (cc 0) (cc 1) (cc 2) (fun q hq => by
    have e : fderiv ℝ (heightJet hS.le U 0) q = realCoordinateDifferential (heightJet hS.le U 1 q) (heightJet hS.le U 2 q) := by
      ext
      · simpa [realCoordinateDifferential_apply, vjet] using j q hq 1
      · simpa [realCoordinateDifferential_apply, vjet] using j q hq 2
    exact e ▸ (((c2.contDiffAt (oD.mem_nhds hq)).differentiableAt (by norm_num)).hasFDerivAt)) pD
  have e : ∀ᶠ q in 𝓝[closure D] ((s * S, φ) : Pl), E q = heightJet hS.le U 0 q := by
    filter_upwards [nhdsWithin_le_nhds EU, self_mem_nhdsWithin] with q h1 h2
    rw [ec] at h2
    refine h1 ((le_abs_self _).trans ?_)
    rw [abs_mul, hs, one_mul]
    exact h2
  have uq : UniqueDiffWithinAt ℝ (closure D) ((s * S, φ) : Pl) := uniqueDiffOn_convex cv.closure ((show D.Nonempty from ⟨(0, 0), by simpa [D] using hS⟩).mono (interior_maximal subset_closure oD)) _ pD
  have k := uq.eq hE.hasFDerivAt.hasFDerivWithinAt (d.congr_of_eventuallyEq e (e.self_of_nhdsWithin pD))
  constructor
  · change fderiv ℝ E (s * S, φ) (1, 0) = _
    rw [k, realCoordinateDifferential_apply]; simp
  · change fderiv ℝ E (s * S, φ) (0, 1) = _
    rw [k, realCoordinateDifferential_apply]; simp

theorem omega_centre (q : ExteriorAmbient ≃ₗᵢ[ℝ] ExteriorAmbient) : W (0 + q (bridgeCentre true)) = 1 := by
  have n : ‖(0 : ExteriorAmbient) + q (bridgeCentre true)‖ = 1 := by
    rw [zero_add, q.norm_map]
    simp [bridgeCentre, sphereChartXAxis]
  rw [articleAuxiliaryRadialOmegaAmbient, n, articleAuxiliaryRadialOmegaProfile_eq_inv one_pos (by norm_num), inv_one]

/-- **The equality of the conormal derivatives.** `Y` is the chart of the neck, `q` its position, `Zc` the chart of the sheet at the cut; `E` and `G` extend the heights `U` and `v`. -/
theorem conormal_match {a S s R ψ : ℝ} (hS : 0 < S) {α : ℝ≥0} (U : NeckC2HolderJet hS.le α) (hs : |s| = 1) (hR : 0 < R) (cut : a * Real.cosh S = R) {Y Zc : Pl → ExteriorAmbient} (q : ExteriorAmbient ≃ₗᵢ[ℝ] ExteriorAmbient)
    (hY : DifferentiableAt ℝ Y (s * S, ψ)) (eqv : 0 + q (Y (s * S, ψ)) = Zc (0, ψ)) (hψ : |ψ| < Real.pi / 2) {v E G : Pl → ℝ} (hE : DifferentiableAt ℝ E (s * S, ψ))
    (EU : ∀ᶠ y in 𝓝 ((s * S, ψ) : Pl), s * y.1 ≤ S → E y = heightJet hS.le U 0 y) (hG : DifferentiableAt ℝ G (0, ψ)) (Gv : ∀ x ∈ cutStrip, G x = v x)
    (jump : ∀ P Q : ℝ, HasDerivWithinAt (fun ρ => v (ρ, ψ)) P (Ici 0) 0 → HasDerivWithinAt (fun θ => v (0, θ)) Q HalfAngle ψ →
      a * Real.cosh (s * S) * (W (0 + q (bridgeCentre true)) / W (0 + q (Y (s * S, ψ))) * conormal (entries (jetOf Y) (neckFactor 0 q Y) (s * S, ψ)) fun m => heightJet hS.le U m (s * S, ψ)) =
        R * (aux1 (chartEntries Zc (0, ψ)) * P + aux2 (chartEntries Zc (0, ψ)) * Q)) :
    conormal (surfaceEntries (fun x => 0 + q (Y x)) (s * S, ψ)) (vjet E (s * S, ψ)) = conormal (surfaceEntries Zc (0, ψ)) (vjet G (0, ψ)) := by
  have mem : ψ ∈ HalfAngle := ⟨(abs_lt.mp hψ).1.le, (abs_lt.mp hψ).2.le⟩
  have l1 : HasDerivAt (fun ρ : ℝ => ((ρ, ψ) : Pl)) (1, 0) 0 := (hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) ψ)
  have l2 : HasDerivAt (fun θ : ℝ => (((0 : ℝ), θ) : Pl)) (0, 1) ψ := (hasDerivAt_const ψ (0 : ℝ)).prodMk (hasDerivAt_id ψ)
  have d1 : HasDerivWithinAt (fun ρ => v (ρ, ψ)) (vjet G (0, ψ) 1) (Ici 0) 0 := by
    have h : HasDerivAt (fun ρ : ℝ => G (ρ, ψ)) (fderiv ℝ G (0, ψ) (1, 0)) 0 := HasFDerivAt.comp_hasDerivAt (l := G) (f := fun ρ : ℝ => ((ρ, ψ) : Pl)) 0 hG.hasFDerivAt l1
    exact h.hasDerivWithinAt.congr (fun ρ hρ => (Gv _ ⟨hρ, hψ.le⟩).symm) (Gv _ ⟨le_refl (0 : ℝ), hψ.le⟩).symm
  have d2 : HasDerivWithinAt (fun θ => v (0, θ)) (vjet G (0, ψ) 2) HalfAngle ψ := by
    have h : HasDerivAt (fun θ : ℝ => G (0, θ)) (fderiv ℝ G (0, ψ) (0, 1)) ψ := HasFDerivAt.comp_hasDerivAt (l := G) (f := fun θ : ℝ => (((0 : ℝ), θ) : Pl)) ψ hG.hasFDerivAt l2
    exact h.hasDerivWithinAt.congr (fun θ hθ => (Gv _ ⟨le_refl (0 : ℝ), abs_le.mpr hθ⟩).symm) (Gv _ ⟨le_refl (0 : ℝ), hψ.le⟩).symm
  have k := jump _ _ d1 d2
  have ch : Real.cosh (s * S) = Real.cosh S := by rw [← Real.cosh_abs, abs_mul, hs, one_mul, Real.cosh_abs]
  obtain ⟨e1, e2⟩ := extension_first hS U hs hE EU
  have cU : conormal (entries (jetOf Y) (neckFactor 0 q Y) (s * S, ψ)) (fun m => heightJet hS.le U m (s * S, ψ)) = conormal (surfaceEntries (fun x => 0 + q (Y x)) (s * S, ψ)) (vjet E (s * S, ψ)) := by
    rw [conormal_placed hY 0 q (neckFactor 0 q Y)]
    simp only [conormal, e1, e2]
  have w0 : 0 < W (Zc (0, ψ)) := articleAuxiliaryRadialOmegaProfile_pos _
  have ew : chartEntries Zc (0, ψ) (.inr 0) = W (Zc (0, ψ)) := by simp [chartEntries, entries, scalarJet, Jets.jetOf, scalarEmb]
  rw [ch, cut, omega_centre, eqv, cU, aux1, aux2, ew] at k
  have k2 := mul_left_cancel₀ hR.ne' k
  change _ = con1 (chartEntries Zc (0, ψ)) * _ + con2 (chartEntries Zc (0, ψ)) * _
  field_simp at k2
  linarith


end Steklov.Realization.Nonlinear
