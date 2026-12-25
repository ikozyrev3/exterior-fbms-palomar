module

public import SteklovLean.Realization.Analytic.DoublingPairSolutions
public import SteklovLean.Realization.Analytic.WaistLogBounds

@[expose] public section

/-! **The reflection of a solution lies in a ball in which the solution is unique**, `γ, b ≥ 1`. The reflected height is `𝒜₀⁻¹` of the reflected data `𝒜₀ u`. For a solution `u` with `‖u‖ ≤ R` the norm of `𝒜₀ u` is of the order of the initial error, so that the reflected height
has norm at most `3 R`; no bound of `𝒜₀` itself is used. In the ball of radius `3 R` the solution is unique. -/
noncomputable section
open scoped NNReal Topology ContDiff
namespace Steklov.Realization.Analytic
open Holder Neck Set Filter Metric Function Jets Interface Collar Nonlinear
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.ForceBallField SteklovLean.Realization.Finite.InitialError
open SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.AnnulusGraph
open SteklovLean.Realization.Finite.BridgeTail hiding jetOf
open SteklovLean.Realization.Finite.FreeBoundary SteklovLean.Realization.Assembly
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000
local instance localInstance_b80b0d23_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
local notation "Phase" => ExteriorAmbient × ExteriorAmbient

/-- An isomorphism given by a relation, with a small bounded map removed. -/
theorem exists_unperturbed_equiv {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] {P : X → Y → Prop} {f : X → Y} (e : X ≃L[ℝ] Y) (he : ∀ x y, P x (y - f x) ↔ e x = y) {b : ℝ} (hb : 0 ≤ b)
    (hinv : ∀ y, ‖e.symm y‖ ≤ b * ‖y‖) {ε : ℝ} (hL : ∃ L : X →L[ℝ] Y, (∀ x, L x = f x) ∧ ‖L‖ ≤ 2 * ε) (hs : 4 * b * ε ≤ 1) :
    ∃ E : X ≃L[ℝ] Y, (∀ x y, P x y ↔ E x = y) ∧ (∀ x, ‖E x‖ ≤ ‖e x‖ + 2 * ε * ‖x‖) ∧ ∀ y, ‖E.symm y‖ ≤ 2 * b * ‖y‖ := by
  obtain ⟨L, h1, h2⟩ := hL
  have n1 : ‖-L‖ ≤ 2 * ε := (norm_neg L).trans_le h2
  obtain ⟨E, a1, a2, a3⟩ := exists_perturbed_equiv (P := fun x y => P x (y - f x)) e he hb hinv (f := fun x => (-L) x) (L := -L) (fun _ => rfl) n1 hs
  refine ⟨E, fun x y => ?_, fun x => ?_, a3⟩
  · rw [← a1 x y]
    have k : y - (-L) x - f x = y := by
      rw [← h1 x, ContinuousLinearMap.neg_apply]
      abel
    exact (congrArg (P x) k).symm.to_iff
  · rw [a2]
    exact (norm_add_le _ _).trans (add_le_add_right ((-L).le_of_opNorm_le n1 x) _)

theorem norm_le_of_add_eq {V : Type*} [SeminormedAddCommGroup V] {a f y : V} (h : a + f = y) {B : ℝ} (hf : ‖f‖ ≤ B) : ‖a‖ ≤ ‖y‖ + B := by
  rw [eq_sub_of_add_eq h]
  exact (norm_sub_le _ _).trans (add_le_add_right hf _)

namespace DoublingOperatorFamily
variable {γ b : ℕ} [NeZero γ] [NeZero b] {d : ℝ} {hd : 0 < d} {hd1 : d ≤ 1 / 2} {hc : 0 < realizationCriticalParameter d} {hc1 : realizationCriticalParameter d < 1} {χ : ForceProfileCutoff} {ψ : ℝ → ℝ} {α : ℝ≥0} {hα1 : (α : ℝ) ≤ 1}
  {δ C Λ0 K1 c0 : ℝ} {N0 : ℕ} {r₃ Kf Kh CZ CH : ℝ} {k : ℕ} (𝓕 : DoublingOperatorFamily γ b hd hd1 hc hc1 χ ψ α hα1 δ C Λ0 K1 c0 N0 r₃ Kf Kh CZ CH k)

/-- **A height `u` has a reflection which is `u` itself as soon as it solves the equation without jumps.** `u'` is the geometric reflection of `u`, and `𝒜₀ u'` is the reflection of `𝒜₀ u`. The reflected equation is not part of this statement. -/
def HasUniqueReflection (sym : ∀ F r p, 𝓕.𝔯 F r (cylReflect 0 p) = 𝓕.𝔯 F r p) (flow : Phase × ℝ → Phase) (F : ForceBall γ b d) (u : 𝓕.Heights F) : Prop :=
  ∃ u' : 𝓕.Heights F, IsMixedReflectedHeight (doubling_reflection hd hd1 α δ (𝓕.W F).hz (𝓕.W F).κ (𝓕.W F).G) (hF := 𝓕.hF F) (hH := 𝓕.hH F) (hR := (doublingSheetBase γ b hd hd1 α δ).pos) u u' ∧
    (∀ y : 𝓕.Data F, IsBrokenImage (𝓕.hF F) (𝓕.hH F) (fun r => ((doublingSheetBase γ b hd hd1 α δ).sheet (𝓕.marks F r)).T) (doublingSheetBase γ b hd hd1 α δ).pos δ c0 (𝓕.𝔯 F) (𝓕.h𝔯 F) χ hα1 (doublingEquiv γ) (doublingEquiv b) u y →
      IsBrokenImage (𝓕.hF F) (𝓕.hH F) (fun r => ((doublingSheetBase γ b hd hd1 α δ).sheet (𝓕.marks F r)).T) (doublingSheetBase γ b hd hd1 α δ).pos δ c0 (𝓕.𝔯 F) (𝓕.h𝔯 F) χ hα1 (doublingEquiv γ) (doublingEquiv b) u'
        (dataMixReflect (doubling_reflection hd hd1 α δ (𝓕.W F).hz (𝓕.W F).κ (𝓕.W F).G) (sym F) y)) ∧
    (𝓕.IsSolution flow F u' ∧ (∃ y, 𝓕.IsImage F u' y ∧ y.2.2 = 0) → u' = u)

/-- Uniqueness for the reference problem on all surfaces of the family. -/
def ReferenceIsUnique : Prop :=
  ∀ F, ReferenceUnique χ (𝓕.hF F) (𝓕.hH F) (fun r => ((doublingSheetBase γ b hd hd1 α δ).sheet (𝓕.marks F r)).T) (doublingSheetBase γ b hd hd1 α δ).R α δ C Λ0 c0 (doublingEquiv γ) (doublingEquiv b) (K1 * (1 + |Real.log (doublingSheetBase γ b hd hd1 α δ).R|) ^ N0)

/-- The conditions on the sheets with the logarithmic bound of the constants of the scale functions. -/
def AreLogAdmissible : Prop :=
  ∀ F, ∃ K r1 : Bool → ℝ, (∀ r, SheetOperatorData.Admissible ⟨(doublingSheetBase γ b hd hd1 α δ).sheet (𝓕.marks F r), c0, 𝓕.𝔯 F r, 𝓕.h𝔯 F r⟩ C Λ0 (K r) (r1 r) (k * (1 + |Real.log (doublingSheetBase γ b hd hd1 α δ).R|) ^ k)) ∧
    ∀ r, K r ≤ K1 * (1 + |Real.log (doublingSheetBase γ b hd hd1 α δ).R|) ^ N0

variable {𝓕} {flow : Phase × ℝ → Phase} {s r K : ℝ}

/-- The curvature map at a solution without jumps is the initial error. -/
theorem CurvatureMaps.solution_eq (m : 𝓕.CurvatureMaps flow s r K) (ah : 𝓕.AreAdmissible) (F : ForceBall γ b d) {Y : 𝓕.Data F} (hY : ((𝓕.W F).charts χ.χ ψ α δ).ReadsInitial flow Y) {u : 𝓕.Heights F} (hu : ‖u‖ ≤ r) (sol : 𝓕.IsSolution flow F u) (j : (m.𝒜 F u).2.2 = 0) :
    m.𝒜 F u + m.f F u = Y := by
  obtain ⟨K', r1, a⟩ := ah F
  have j' : (m.𝒜 F u + m.f F u).2.2 = 0 := by
    change (m.𝒜 F u).2.2 + (m.f F u).2.2 = 0
    rw [j, (m.remainder F u hu).jumps, add_zero]
  exact reads_of_projected _ a (m.reads F hu) hY sol j'

/-- **Solutions without jumps are unique** in every ball of radius `R₁ ≥ R` with `4 s K R₁ ≤ 1`. -/
theorem CurvatureMaps.solution_unique (m : 𝓕.CurvatureMaps flow s r K) (f0 : ∀ F, m.f F 0 = 0) (ah : 𝓕.AreAdmissible) (hs : 0 ≤ s) (hK : 0 ≤ K) {R R₁ s₀ : ℝ} (hR : 0 ≤ R₁) (hRR : R ≤ R₁) (hr : R₁ ≤ r) (sm : 4 * s * K * R₁ ≤ 1) (hi : 𝓕.HasInitial flow s₀ R) (e : s = 2 * s₀)
    (F : ForceBall γ b d) {u u' : 𝓕.Heights F} (hu : ‖u‖ ≤ R₁) (hu' : ‖u'‖ ≤ R₁) (sol : 𝓕.IsSolution flow F u) (sol' : 𝓕.IsSolution flow F u') (j : (m.𝒜 F u).2.2 = 0) (j' : (m.𝒜 F u').2.2 = 0) : u' = u := by
  obtain ⟨Y, hY, nY⟩ := hi F
  have cB : CompleteSpace (𝓕.Data F) := completeSpace_brokenData _ _ _ _ _ _ _ _ _
  have cA : CompleteSpace (𝓕.Heights F) := (completeSpace_congr (e := (m.𝒜 F).toEquiv) (m.𝒜 F).isUniformEmbedding).mpr cB
  have un := quadratic_solve (m.𝒜 F) hs hK (m.inv F) (f0 F) (m.quad F) hR hr sm (Y := Y) (by rw [e]; linarith)
  exact un.unique ⟨hu', m.solution_eq ah F hY (hu'.trans hr) sol' j'⟩ ⟨hu, m.solution_eq ah F hY (hu.trans hr) sol j⟩

/-- The operator `𝒜₀` on the surface of the force `F`. -/
theorem CurvatureMaps.exists_reference {ε s₀ : ℝ} (m : 𝓕.CurvatureMaps flow (2 * s₀) r K) (hε : 0 ≤ ε) (hs : 0 ≤ s₀) (F : ForceBall γ b d) (sm : (𝓕.D F).Small ε) (s1 : 8 * s₀ * ε ≤ 1) :
    ∃ E : 𝓕.Heights F ≃L[ℝ] 𝓕.Data F, (∀ x y, IsBrokenImage (𝓕.hF F) (𝓕.hH F) (fun r => ((doublingSheetBase γ b hd hd1 α δ).sheet (𝓕.marks F r)).T) (doublingSheetBase γ b hd hd1 α δ).pos δ c0 (𝓕.𝔯 F) (𝓕.h𝔯 F) χ hα1 (doublingEquiv γ) (doublingEquiv b) x y ↔ E x = y) ∧
      (∀ x, ‖E x‖ ≤ ‖m.𝒜 F x‖ + 2 * ε * ‖x‖) ∧ ∀ y, ‖E.symm y‖ ≤ 2 * (2 * s₀) * ‖y‖ := by
  have b0 : 0 ≤ 2 * s₀ := by positivity
  have b1 : 4 * (2 * s₀) * ε ≤ 1 := by linarith
  haveI cB : CompleteSpace (𝓕.Data F) := completeSpace_brokenData _ _ _ _ _ _ _ _ _
  have hb := (𝓕.D F).norm_fn_le (doublingEquiv γ) (doublingEquiv b) hε sm
  have hc := (𝓕.D F).fn_combination (doublingEquiv γ) (doublingEquiv b)
  have hL := exists_clm_of_combination (X := 𝓕.Heights F) (Y := 𝓕.Data F) (f := (𝓕.D F).fn (doublingEquiv γ) (doublingEquiv b)) hc (B := 2 * ε) (by positivity) hb
  exact exists_unperturbed_equiv (X := 𝓕.Heights F) (Y := 𝓕.Data F) (f := (𝓕.D F).fn (doublingEquiv γ) (doublingEquiv b))
    (P := fun x y => IsBrokenImage (𝓕.hF F) (𝓕.hH F) (fun r => ((doublingSheetBase γ b hd hd1 α δ).sheet (𝓕.marks F r)).T) (doublingSheetBase γ b hd hd1 α δ).pos δ c0 (𝓕.𝔯 F) (𝓕.h𝔯 F) χ hα1 (doublingEquiv γ) (doublingEquiv b) x y) (m.𝒜 F) (m.image F) b0 (m.inv F) hL b1

/-- **The reflection of a solution is the solution itself, if it solves the equation**: the operators with the differences `ε`, the remainders on the ball of radius `r`, the initial errors, and `8 s ε ≤ 1`, `24 s K R ≤ 1`, `3 R ≤ r`. -/
theorem hasUniqueReflection {ε : ℝ} (hε : 0 ≤ ε) (hs : 0 ≤ s) (hK : 0 ≤ K) (o : 𝓕.HasOperators (fun _ => ε) fun _ => s) (rm : 𝓕.HasRemainders flow r K) (al : 𝓕.AreLogAdmissible) (un : 𝓕.ReferenceIsUnique) (sym : ∀ F r p, 𝓕.𝔯 F r (cylReflect 0 p) = 𝓕.𝔯 F r p)
    {R : ℝ} (hR : 0 ≤ R) (hr : 3 * R ≤ r) (s1 : 8 * s * ε ≤ 1) (s2 : 24 * s * K * R ≤ 1) (hi : 𝓕.HasInitial flow s R) (F : ForceBall γ b d) {u : 𝓕.Heights F} (hu : ‖u‖ ≤ R) (sol : 𝓕.IsSolution flow F u) (j : ∃ y, 𝓕.IsImage F u y ∧ y.2.2 = 0) :
    𝓕.HasUniqueReflection sym flow F u := by
  have ah : 𝓕.AreAdmissible := fun F => (al F).imp fun _ h => h.imp fun _ h => h.1
  obtain ⟨m, f0⟩ := exists_maps o rm (s := 2 * s) fun _ => le_rfl
  have jz {v : 𝓕.Heights F} (h : ∃ y, 𝓕.IsImage F v y ∧ y.2.2 = 0) : (m.𝒜 F v).2.2 = 0 := h.elim fun y h => ((m.image F v y).mp h.1).symm ▸ h.2
  have hur : ‖u‖ ≤ r := hu.trans (by linarith)
  -- the norm of `𝒜 u`
  obtain ⟨Y, hY, nY⟩ := hi F
  have eq := m.solution_eq ah F hY hur sol (jz j)
  have q := m.quad F u 0 hur (by rw [norm_zero]; linarith)
  rw [f0, sub_zero, sub_zero, norm_zero, add_zero] at q
  have q' : ‖m.f F u‖ ≤ K * (R * R) := q.trans (mul_le_mul_of_nonneg_left (mul_le_mul hu hu (norm_nonneg _) hR) hK)
  have nA : ‖m.𝒜 F u‖ ≤ ‖Y‖ + K * (R * R) := norm_le_of_add_eq eq q'
  -- the reference operator
  obtain ⟨E, e1, e2, e3⟩ := m.exists_reference hε hs F (o F).1 s1
  obtain ⟨K', r1, a, hKl⟩ := al F
  have hr' := doubling_reflection hd hd1 α δ (𝓕.W F).hz (𝓕.W F).κ (𝓕.W F).G
  have k0 := (e1 u (E u)).mpr rfl
  let v := dataMixReflect hr' (sym F) (E u)
  have k1 := (e1 (E.symm v) v).mpr (E.apply_symm_apply v)
  have nv : ‖v‖ ≤ ‖E u‖ := norm_dataMixReflect_le hr' (sym F) (E u)
  have nE : ‖E u‖ ≤ ‖Y‖ + K * (R * R) + 2 * ε * R := (e2 u).trans (add_le_add nA (mul_le_mul_of_nonneg_left hu (by positivity)))
  have n3 : ‖E.symm v‖ ≤ 3 * R := by
    have c1 : ‖E.symm v‖ ≤ 2 * (2 * s) * (‖Y‖ + K * (R * R) + 2 * ε * R) := (e3 v).trans (mul_le_mul_of_nonneg_left (nv.trans nE) (by positivity))
    have c2 : 4 * s * (K * (R * R)) ≤ R := by
      have : 24 * s * K * R * R ≤ 1 * R := mul_le_mul_of_nonneg_right s2 hR
      have : 0 ≤ s * K * R * R := by positivity
      nlinarith
    have c3 : 8 * s * ε * R ≤ 1 * R := mul_le_mul_of_nonneg_right s1 hR
    calc _ ≤ _ := c1
      _ = 4 * s * ‖Y‖ + 4 * s * (K * (R * R)) + 8 * s * ε * R := by ring
      _ ≤ _ := by linarith
  refine ⟨E.symm v, IsBrokenImage.isMixedReflectedHeight a hKl (un F) hr' (sym F) k0 k1, fun y hy => ?_, fun h => ?_⟩
  · exact (e1 u y).mp hy ▸ k1
  · exact m.solution_unique f0 ah (by positivity) hK (R₁ := 3 * R) (by positivity) (by linarith) hr (by linarith) hi rfl F (hu.trans (by linarith)) n3 sol h.1 (jz j) (jz h.2)

/-- **The data of a solution without jumps are the initial error.** -/
theorem _root_.Steklov.Realization.Analytic.SurfaceCharts.initial_of_projected {EF EH I : Type} {SF : EF → ℝ} {SH : EH → ℝ} {hF : ∀ e, neckDNThreshold ≤ SF e} {hH : ∀ e, neckDNThreshold ≤ SH e} {T : I → ReferenceSheet} {R : ℝ} {hR : 0 < R} {α : ℝ≥0} {δ c0 : ℝ}
    {𝔯 : ∀ i, FilledCylinder (filledDoublingA (T i).d) → ℝ} {h𝔯 : ∀ i, ∀ p ∈ sheetClosedDomain (sheetTau (T i).tF) (mixAngle (T i).θF (T i).θH) (sheetHole R (T i).tF), 0 ≤ 𝔯 i p} {χ : ForceProfileCutoff} {hα1 : (α : ℝ) ≤ 1} (G : SurfaceCharts EF EH I T) {flow : Phase × ℝ → Phase}
    {x : BrokenHeights hF hH T hR α δ} {y : BrokenData T hR α δ c0 𝔯 h𝔯 SF SH} (h : G.ReadsCurvature hF hH hR δ c0 𝔯 h𝔯 χ hα1 flow x y) (hx : G.Projected flow hF hH hR δ χ hα1 𝔯 x) (j : y.2.2 = 0) : G.ReadsInitial flow y := by
  refine ⟨fun e p hp φ => ?_, fun e p hp hφ => ?_, fun i p o1 o2 => ?_, h.gaugeF.trans (funext hx.gaugeF), h.gaugeH.trans (funext hx.gaugeH), j⟩
  · have a : values (y.1.1 e) (p, (φ : AddCircle (2 * Real.pi))) + values (articleBrokenFullCoreProfileCLM χ α hα1 (x.1.2.1 e)) (p, (φ : AddCircle (2 * Real.pi))) = _ := h.neckF e p hp φ
    have b := hx.neckF e p hp φ
    linarith
  · have a : values (y.1.2.2.1 e) p + values (articleBrokenHalfCoreProfileCLM χ α hα1 (x.1.2.2.2 e)) p = _ := h.neckH e p hp hφ
    have b := hx.neckH e p hp hφ
    linarith
  · refine (h.sheet i p o1 o2).trans ((mul_sub _ _ _).trans ?_)
    exact (congrArg (· - _) (hx.sheet i p o1 o2)).trans (zero_sub _)

/-- `u` is a solution of the projected equation without jumps in the ball of radius `R`, and it is the only one. -/
def IsUniqueSolution (𝓕 : DoublingOperatorFamily γ b hd hd1 hc hc1 χ ψ α hα1 δ C Λ0 K1 c0 N0 r₃ Kf Kh CZ CH k) (flow : Phase × ℝ → Phase) (R : ℝ) (F : ForceBall γ b d) (u : 𝓕.Heights F) : Prop :=
  (‖u‖ ≤ R ∧ 𝓕.IsSolution flow F u ∧ ∃ y, 𝓕.IsImage F u y ∧ y.2.2 = 0) ∧ ∀ v : 𝓕.Heights F, ‖v‖ ≤ R ∧ 𝓕.IsSolution flow F v ∧ (∃ y, 𝓕.IsImage F v y ∧ y.2.2 = 0) → v = u

/-- **Solutions without jumps are unique in the ball of radius `R`**, `R ≤ r` and `8 s K R ≤ 1`. The initial error does not occur. -/
theorem solutions_unique {ε sF : ForceBall γ b d → ℝ} (hs : 0 ≤ s) (hK : 0 ≤ K) (o : 𝓕.HasOperators ε sF) (sl : ∀ F, sF F ≤ s) (rm : 𝓕.HasRemainders flow r K) (ah : 𝓕.AreAdmissible) {R : ℝ} (hr : R ≤ r) (s2 : 8 * s * K * R ≤ 1)
    (F : ForceBall γ b d) {u : 𝓕.Heights F} (hu : ‖u‖ ≤ R) (sol : 𝓕.IsSolution flow F u) (j : ∃ y, 𝓕.IsImage F u y ∧ y.2.2 = 0) : 𝓕.IsUniqueSolution flow R F u := by
  obtain ⟨m, -⟩ := exists_maps o rm (s := 2 * s) fun F => by linarith [sl F]
  have jz {v : 𝓕.Heights F} (h : ∃ y, 𝓕.IsImage F v y ∧ y.2.2 = 0) : (m.𝒜 F v).2.2 = 0 := h.elim fun y h => ((m.image F v y).mp h.1).symm ▸ h.2
  refine ⟨⟨hu, sol, j⟩, fun v ⟨hv, sol', j'⟩ => ?_⟩
  have ju : (m.𝒜 F u + m.f F u).2.2 = 0 := by
    change (m.𝒜 F u).2.2 + (m.f F u).2.2 = 0
    rw [jz j, (m.remainder F u (hu.trans hr)).jumps, add_zero]
  have hY : ((𝓕.W F).charts χ.χ ψ α δ).ReadsInitial flow (m.𝒜 F u + m.f F u) := SurfaceCharts.initial_of_projected _ (m.reads F (hu.trans hr)) sol ju
  have eq := m.solution_eq ah F hY (hv.trans hr) sol' (jz j')
  have e : m.𝒜 F (v - u) = m.f F u - m.f F v := by
    rw [map_sub]
    exact sub_eq_sub_iff_add_eq_add.mpr (eq.trans (add_comm _ _))
  have n := m.inv F (m.𝒜 F (v - u))
  rw [ContinuousLinearEquiv.symm_apply_apply, e] at n
  have q := m.quad F u v (hu.trans hr) (hv.trans hr)
  rw [norm_sub_rev u v] at q
  have n0 := norm_nonneg (v - u)
  have q2 : K * ((‖u‖ + ‖v‖) * ‖v - u‖) ≤ K * ((2 * R) * ‖v - u‖) := by gcongr; linarith
  have k : ‖v - u‖ ≤ 1 / 2 * ‖v - u‖ := by
    calc _ ≤ 2 * s * (K * ((2 * R) * ‖v - u‖)) := n.trans (mul_le_mul_of_nonneg_left (q.trans q2) (by positivity))
      _ = (8 * s * K * R) / 2 * ‖v - u‖ := by ring
      _ ≤ _ := by gcongr
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (by linarith) n0))

/-- The conditions on the sheets with the logarithmic bound, from the geometry of the marks. -/
theorem areLogAdmissible (hα : 0 < (α : ℝ)) (hα1' : (α : ℝ) < 1) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) (hc0 : 0 < c0) (hC : 1 ≤ C) (hΛ0 : 0 ≤ Λ0)
    (geo : ∀ F : ForceBall γ b d, (∀ j, filledDoublingA d + 1 ≤ (normalizedData (branchRadius γ b) hd F.1 (referenceWaist γ b d)).height j) ∧ (∀ j, (normalizedData (branchRadius γ b) hd F.1 (referenceWaist γ b d)).height j + 1 < filledDoublingT d + 12) ∧
      4 * (doublingSheetBase γ b hd hd1 α δ).R * (k * (1 + |Real.log (doublingSheetBase γ b hd hd1 α δ).R|) ^ k) ≤ 1)
    (cen : ∀ F : ForceBall γ b d, (normalizedData (branchRadius γ b) hd F.1 (referenceWaist γ b d)).Centres (matchedHeights (referenceData γ b d (𝓕.W F).z)) (matchedFullAngles (referenceData γ b d (𝓕.W F).z)) (matchedHalfAngles (referenceData γ b d (𝓕.W F).z))) :
    𝓕.AreLogAdmissible := fun F => by
  obtain ⟨g1, g2, g3⟩ := geo F
  obtain ⟨K, r1, hs⟩ := 𝓕.scale F
  exact ⟨K, r1, fun r => ⟨hα, hα1', hδ, hδ1, hc0, hC, hΛ0, hs.one_le_K r, hs.r1_pos r, hs.r1_le r, g3, fun j => (g1 j).trans_eq ((cen F).1 j).symm, fun j => (congrArg (· + 1) ((cen F).1 j)).trans_lt (g2 j), (𝓕.W F).radii r, hs.scale r⟩, hs.K_le_log⟩
end DoublingOperatorFamily

/-- `f √τ` is small. -/
theorem LogBounded.small_sqrt {γ b : ℕ} [NeZero γ] [NeZero b] {f : ℝ → ℝ} (h : LogBounded γ b f) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ d : ℝ in 𝓝[>] 0, f d * Real.sqrt (referenceWaist γ b d) ≤ ε := by
  have h2 := (h.mul h).small (ε := ε ^ 2) (by positivity)
  obtain ⟨C, m, hC, h⟩ := h
  filter_upwards [h, h2] with d h h2
  have ht : 0 < referenceWaist γ b d := referenceWaist_pos (γ := γ) (b := b) d
  refine le_of_sq_le_sq ?_ hε.le
  rw [mul_pow, Real.sq_sqrt ht.le, sq (f d)]
  exact h2


end Steklov.Realization.Analytic
