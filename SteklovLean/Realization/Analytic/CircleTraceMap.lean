module

public import SteklovLean.Realization.Analytic.CutCoefficients
public import SteklovLean.Realization.Analytic.NeckActualTrace
public import SteklovLean.Realization.Analytic.SheetTraceMaps

/-! This module is a part of a module of the full development: only the declarations needed for the main theorem are kept.
A name mentioned in a comment below and not declared in this repository belongs to the full development. -/
@[expose] public section

/-! **prop:operator, the derivative traces at a full cut.** On a full cut the trace spaces are `C^{2,α}` and `C^{1,α}` of the circle, without conditions at ends. `exists_circle_trace_product`:
multiplication of the traces by periodic coefficients of size `B` in `C^{1,α}` is a bounded map into `C^{1,α}` of the circle. `FullPiece.exists_height_trace_map`: at a full cut the difference of the
derivative traces along the auxiliary conormals of the catenoid and of the surface is a bounded linear map on the height space of a sheet, of norm at most `C ε`. -/
noncomputable section
open scoped NNReal Topology ContDiff
namespace Steklov.Realization.Analytic
open Holder Neck Set Filter Jets Collar Metric SteklovLean.Realization.Finite SteklovLean.Realization.Finite.AnnulusGraph
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
local instance localInstance_c343a815_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- Two points of the circle have lifts at their distance. -/
theorem circle_pair_rep (θ ψ : AddCircle (2 * Real.pi)) : ∃ x y : ℝ, (x : AddCircle (2 * Real.pi)) = θ ∧ (y : AddCircle (2 * Real.pi)) = ψ ∧ |x - y| = dist θ ψ := by
  obtain ⟨φ, h1, h2, -⟩ := circle_rep (θ - ψ)
  obtain ⟨y, hy⟩ := QuotientAddGroup.mk_surjective ψ
  have hy : (y : AddCircle (2 * Real.pi)) = ψ := hy
  exact ⟨φ + y, y, by rw [AddCircle.coe_add, h1, hy, sub_add_cancel], hy, by rw [add_sub_cancel_right, h2, dist_eq_norm]⟩

/-- **Periodic functions in `C^{1,α}`** are elements of the trace space of a full cut. -/
theorem exists_circle_jet {α : ℝ≥0} (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) ≤ 1) {B : ℝ} {f : ℝ → ℝ} (h : HB1 univ α B f) (hp : Function.Periodic f (2 * Real.pi)) :
    ∃ J : CircleC1Jet α, (∀ t : ℝ, values J.val.1 (t : AddCircle (2 * Real.pi)) = f t) ∧ ‖J‖ ≤ 3 * B := by
  obtain ⟨h0, f', h1, h2⟩ := h
  have d (t : ℝ) : HasDerivAt f (f' t) t := (h1 t (mem_univ _)).hasDerivAt univ_mem
  have hp' : Function.Periodic f' (2 * Real.pi) := fun t => by
    have e := (d (t + 2 * Real.pi)).comp_add_const t (2 * Real.pi)
    rw [show (fun x => f (x + 2 * Real.pi)) = f from funext hp] at e
    exact e.unique (d t)
  have hB : 0 ≤ B := (abs_nonneg _).trans (h0.bound 0 (mem_univ _))
  obtain ⟨J, j1, -, j3⟩ := exists_circleC1Jet_of_derivative_bounds hα hα1 hp.lift hp'.lift hB (fun x => by simpa only [Function.Periodic.lift_coe] using d x) (M := B) (N := B)
    (fun θ => by
      obtain ⟨x, -, rfl, -, -⟩ := circle_pair_rep θ θ
      exact h0.bound x (mem_univ _))
    (fun θ => by
      obtain ⟨x, -, rfl, -, -⟩ := circle_pair_rep θ θ
      exact h2.bound x (mem_univ _))
    fun θ ψ => by
      obtain ⟨x, y, rfl, rfl, e⟩ := circle_pair_rep θ ψ
      rw [← e]
      exact h2.incr x (mem_univ _) y (mem_univ _)
  refine ⟨J, fun t => j1 t, j3.trans ?_⟩
  simp only [max_le_iff]
  exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

theorem HB_circle_lift {α : ℝ≥0} (q : Source (AddCircle (2 * Real.pi)) α) {N : ℝ} (hN : ‖q‖ ≤ N) : HB univ (hd α) N fun t : ℝ => values q (t : AddCircle (2 * Real.pi)) := by
  refine ⟨fun t _ => (abs_values_le_norm q _).trans hN, fun x _ y _ => (abs_values_sub_le_quotient_norm q _ _).trans ?_⟩
  exact mul_le_mul ((le_max_right _ _ : ‖quotient q‖ ≤ ‖q‖).trans hN) (Real.rpow_le_rpow dist_nonneg (circle_coe_dist_le_abs x y) α.coe_nonneg) (Real.rpow_nonneg dist_nonneg _) ((norm_nonneg q).trans hN)

/-- The elements of the space of derivative traces as periodic functions. -/
theorem circleC1_HB1 {α : ℝ≥0} (W : CircleC1Jet α) {N : ℝ} (hN : ‖W‖ ≤ N) : HB1 univ α N fun t : ℝ => values W.val.1 (t : AddCircle (2 * Real.pi)) :=
  ⟨HB_circle_lift W.val.1 ((norm_fst_le W.val).trans hN), _, fun t _ => (circleC1Jet_hasDerivAt W t).hasDerivWithinAt, HB_circle_lift W.val.2 ((norm_snd_le W.val).trans hN)⟩

/-- The derivative of a value trace as a periodic function. -/
theorem circleC2_HB1 {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1) (Y : CircleC2Jet α) {N : ℝ} (hN : ‖Y‖ ≤ N) : HB1 univ α (3 * N) fun t : ℝ => Y.val.2.1 (t : AddCircle (2 * Real.pi)) := by
  have n0 : 0 ≤ N := (norm_nonneg Y).trans hN
  have n1 : ‖Y.val.2.1‖ ≤ N := ((norm_fst_le Y.val.2).trans (norm_snd_le Y.val)).trans hN
  have n2 : ‖Y.val.2.2‖ ≤ N := (circleC2Jet_second_norm_le Y).trans hN
  have b1 (θ : AddCircle (2 * Real.pi)) : ‖Y.val.2.1 θ‖ ≤ N := (Y.val.2.1.norm_coe_le_norm θ).trans n1
  have b2 (θ : AddCircle (2 * Real.pi)) : ‖values Y.val.2.2 θ‖ ≤ N := (abs_values_le_norm _ θ).trans n2
  have l := normed_bounded_lipschitz_holder hα1 (fun θ => Y.val.2.1 θ) n0 n0 b1 (normed_circle_lipschitz_of_derivative_bound (fun θ => Y.val.2.1 θ) (fun θ => values Y.val.2.2 θ) (circleC2Jet_second_hasDerivAt Y) b2)
  refine ⟨⟨fun t _ => (b1 _).trans (by linarith), fun x _ y _ => (l _ _).trans ?_⟩, _, fun t _ => (circleC2Jet_second_hasDerivAt Y t).hasDerivWithinAt, (HB_circle_lift Y.val.2.2 n2).mono (hd_nonneg _) (by linarith)⟩
  exact mul_le_mul (by linarith) (Real.rpow_le_rpow dist_nonneg (circle_coe_dist_le_abs x y) α.coe_nonneg) (Real.rpow_nonneg dist_nonneg _) (by positivity)

/-- **Multiplication by periodic coefficients**, for heights in a normed space `V` with bounded value traces `P` and derivative traces `Q` on the circle. -/
theorem exists_circle_trace_product {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {α : ℝ≥0} (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) ≤ 1) {B K : ℝ} (hK : 0 ≤ K) (P : V →ₗ[ℝ] CircleC2Jet α)
    (Q : V →ₗ[ℝ] CircleC1Jet α) (hP : ∀ u, ‖P u‖ ≤ K * ‖u‖) (hQ : ∀ u, ‖Q u‖ ≤ K * ‖u‖) {F₁ F₂ : ℝ → ℝ} (h1 : HB1 univ α B F₁) (h2 : HB1 univ α B F₂) (p1 : Function.Periodic F₁ (2 * Real.pi))
    (p2 : Function.Periodic F₂ (2 * Real.pi)) : ∃ L : V →L[ℝ] CircleC1Jet α,
      (∀ (u : V) (t : ℝ), values (L u).val.1 (t : AddCircle (2 * Real.pi)) = F₁ t * values (Q u).val.1 (t : AddCircle (2 * Real.pi)) - F₂ t * (P u).val.2.1 (t : AddCircle (2 * Real.pi))) ∧ ‖L‖ ≤ 48 * B * K := by
  have hB : 0 ≤ B := (abs_nonneg _).trans (h1.1.bound 0 (mem_univ _))
  have ex (u : V) : ∃ J : CircleC1Jet α, (∀ t : ℝ, values J.val.1 (t : AddCircle (2 * Real.pi)) = F₁ t * values (Q u).val.1 (t : AddCircle (2 * Real.pi)) - F₂ t * (P u).val.2.1 (t : AddCircle (2 * Real.pi))) ∧
      ‖J‖ ≤ 48 * B * K * ‖u‖ := by
    have k0 : 0 ≤ K * ‖u‖ := by positivity
    have b := ((h1.mul hB k0 (circleC1_HB1 (Q u) (hQ u))).add (h2.mul hB (by positivity) (circleC2_HB1 hα1 (P u) (hP u))).neg).congr_on (g := fun t : ℝ => F₁ t * values (Q u).val.1 (t : AddCircle (2 * Real.pi)) -
      F₂ t * (P u).val.2.1 (t : AddCircle (2 * Real.pi))) fun t _ => sub_eq_add_neg _ _
    obtain ⟨J, j1, j2⟩ := exists_circle_jet hα hα1 b fun t => by simp only [p1 t, p2 t, AddCircle.coe_add_period]
    exact ⟨J, j1, j2.trans (by nlinarith)⟩
  choose F rF nF using ex
  have inj {J J' : CircleC1Jet α} (h : ∀ t : ℝ, values J.val.1 (t : AddCircle (2 * Real.pi)) = values J'.val.1 (t : AddCircle (2 * Real.pi))) : J = J' := by
    have e1 : J.val.1 = J'.val.1 := source_ext fun θ => by
      obtain ⟨x, -, rfl, -, -⟩ := circle_pair_rep θ θ
      exact h x
    have e2 : J.val.2 = J'.val.2 := source_ext fun θ => by
      obtain ⟨x, -, rfl, -, -⟩ := circle_pair_rep θ θ
      have a := circleC1Jet_hasDerivAt J x
      rw [e1] at a
      exact a.unique (circleC1Jet_hasDerivAt J' x)
    exact Subtype.ext (Prod.ext e1 e2)
  have ad (u v : V) : F (u + v) = F u + F v := inj fun t => by
    have e1 : values (Q (u + v)).val.1 (t : AddCircle (2 * Real.pi)) = values (Q u).val.1 (t : AddCircle (2 * Real.pi)) + values (Q v).val.1 (t : AddCircle (2 * Real.pi)) :=
      congrArg (fun W : CircleC1Jet α => values W.val.1 (t : AddCircle (2 * Real.pi))) (Q.map_add u v)
    have e2 : (P (u + v)).val.2.1 (t : AddCircle (2 * Real.pi)) = (P u).val.2.1 (t : AddCircle (2 * Real.pi)) + (P v).val.2.1 (t : AddCircle (2 * Real.pi)) :=
      congrArg (fun Y : CircleC2Jet α => Y.val.2.1 (t : AddCircle (2 * Real.pi))) (P.map_add u v)
    change values (F (u + v)).val.1 (t : AddCircle (2 * Real.pi)) = values (F u).val.1 (t : AddCircle (2 * Real.pi)) + values (F v).val.1 (t : AddCircle (2 * Real.pi))
    rw [rF, rF, rF, e1, e2]
    ring
  have sm (c : ℝ) (u : V) : F (c • u) = c • F u := inj fun t => by
    have e1 : values (Q (c • u)).val.1 (t : AddCircle (2 * Real.pi)) = c * values (Q u).val.1 (t : AddCircle (2 * Real.pi)) :=
      congrArg (fun W : CircleC1Jet α => values W.val.1 (t : AddCircle (2 * Real.pi))) (Q.map_smul c u)
    have e2 : (P (c • u)).val.2.1 (t : AddCircle (2 * Real.pi)) = c * (P u).val.2.1 (t : AddCircle (2 * Real.pi)) :=
      congrArg (fun Y : CircleC2Jet α => Y.val.2.1 (t : AddCircle (2 * Real.pi))) (P.map_smul c u)
    change values (F (c • u)).val.1 (t : AddCircle (2 * Real.pi)) = c * values (F u).val.1 (t : AddCircle (2 * Real.pi))
    rw [rF, rF, e1, e2]
    ring
  let Λ : V →ₗ[ℝ] CircleC1Jet α := { toFun := F, map_add' := ad, map_smul' := sm }
  have m0 : 0 ≤ 48 * B * K := by positivity
  exact ⟨Λ.mkContinuous (48 * B * K) nF, fun u t => rF u t, Λ.mkContinuous_norm_le m0 nF⟩

/-- The coefficients of the auxiliary conormal of a chart `Z (R e^{ρ + iφ})` are periodic in `φ`. -/
theorem cutChart_aux_periodic (R : ℝ) (Z : ℂ → ExteriorAmbient) :
    Function.Periodic (fun φ => aux1 (chartEntries (cutChart R Z) (0, φ))) (2 * Real.pi) ∧ Function.Periodic (fun φ => aux2 (chartEntries (cutChart R Z) (0, φ))) (2 * Real.pi) := by
  have e : (fun v => cutChart R Z (patchPoint 0 (2 * Real.pi) 1 v)) = cutChart R Z := funext fun v => by
    have h : Jets.planeC (patchPoint 0 (2 * Real.pi) 1 v) = Jets.planeC v + 2 * Real.pi * Complex.I := by
      refine Complex.ext ?_ ?_ <;> simp [patchPoint, Jets.planeC_apply, add_comm]
    rw [cutChart, h, Complex.exp_periodic]
    rfl
  have q (φ : ℝ) : patchPoint 0 (2 * Real.pi) 1 (0, φ) = (0, φ + 2 * Real.pi) := by simp [patchPoint, add_comm]
  have k (φ : ℝ) := aux_patch (cutChart R Z) 0 (2 * Real.pi) one_pos (0, φ)
  simp only [e, q, inv_one, one_mul] at k
  exact ⟨fun φ => (k φ).1.symm, fun φ => (k φ).2.symm⟩


/-- The component of a family of traces at a full cut. -/
def fullValueAt {κF κH : Type} [Fintype κF] [Fintype κH] {α : ℝ≥0} (j : κF) : (∀ i, MixV κF κH α i) →ₗ[ℝ] CircleC2Jet α := LinearMap.proj (φ := fun i => MixV κF κH α i) (.inl j)
def fullDerivativeAt {κF κH : Type} [Fintype κF] [Fintype κH] {α : ℝ≥0} (j : κF) : (∀ i, MixT κF κH α i) →ₗ[ℝ] CircleC1Jet α := LinearMap.proj (φ := fun i => MixT κF κH α i) (.inl j)
theorem norm_fullValueAt_le {κF κH : Type} [Fintype κF] [Fintype κH] {α : ℝ≥0} (j : κF) (Y : ∀ i, MixV κF κH α i) : ‖fullValueAt j Y‖ ≤ ‖Y‖ := norm_le_pi_norm Y (.inl j)
theorem norm_fullDerivativeAt_le {κF κH : Type} [Fintype κF] [Fintype κH] {α : ℝ≥0} (j : κF) (W : ∀ i, MixT κF κH α i) : ‖fullDerivativeAt j W‖ ≤ ‖W‖ := norm_le_pi_norm W (.inl j)

/-- The traces at one full cut, in the spaces of the circle. -/
theorem SheetHeightData.exists_full_trace_maps (H : SheetHeightData) (hα : 0 < (H.α : ℝ)) (hα1 : (H.α : ℝ) ≤ 1) {K : ℝ} (hfar : ∀ j, filledDoublingA H.T.d + 1 ≤ (H.T.tF j).val)
    (hr : SheetHeightRadii (sheetTau H.T.tF) (mixAngle H.T.θF H.T.θH) (sheetHole H.R H.T.tF) H.T.κ K) (j : Fin H.T.γ) :
    ∃ (P : H.Space →ₗ[ℝ] CircleC2Jet H.α) (Q : H.Space →ₗ[ℝ] CircleC1Jet H.α), (∀ v, ‖P v‖ ≤ 3 * ‖v‖) ∧ (∀ v, ‖Q v‖ ≤ 3 * ‖v‖) ∧
      ∀ v Y W, H.T.HasTraces H.R (H.toFun v) Y W → fullValueAt j Y = P v ∧ fullDerivativeAt j W = Q v :=
  (H.exists_trace_maps hα hα1 hfar hr).elim fun P h' => h'.elim fun Q h => ⟨(fullValueAt j).comp P, (fullDerivativeAt j).comp Q,
    fun v => (norm_fullValueAt_le j (P v)).trans ((h v).2.1.trans (by linarith [norm_nonneg v])), fun v => (norm_fullDerivativeAt_le j (Q v)).trans (h v).2.2,
    fun _ _ _ hv => ⟨congrArg (fullValueAt j) (SheetOperatorData.mixTraces_unique hv (h _).1).1, congrArg (fullDerivativeAt j) (SheetOperatorData.mixTraces_unique hv (h _).1).2⟩⟩


end Steklov.Realization.Analytic
