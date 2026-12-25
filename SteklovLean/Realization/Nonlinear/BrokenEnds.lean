module

public import SteklovLean.Realization.Nonlinear.BrokenGlobal

@[expose] public section

/-! **The global height on the ends**: on the end of every sheet it converges in the weighted `C^{2,α}` norm, `broken_end`. -/
noncomputable section
open scoped NNReal ContDiff Topology RealInnerProductSpace
open Set Filter Function Metric
namespace Steklov.Realization.Nonlinear
open Analytic Holder Neck Collar Jets Interface
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.FreeBoundary SteklovLean.Realization.Finite.InitialError SteklovLean.Realization.Finite.AnnulusGraph
open SteklovLean.Realization.Finite.BridgeScale hiding patchPoint
open SteklovLean.Realization.Finite.BridgeTail SteklovLean.Realization.Flux SteklovLean.Realization.Flux.EndDecay
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000
set_option autoImplicit false
local instance localInstance_e31f0601_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
local notation "Pl" => ℝ × ℝ

/-- The bilinear form with the entries `a, b, c`. -/
def quadForm (a b c : ℝ) : Pl →L[ℝ] Pl →L[ℝ] ℝ := (realCoordinateDifferential a b).smulRight (ContinuousLinearMap.fst ℝ ℝ ℝ) + (realCoordinateDifferential b c).smulRight (ContinuousLinearMap.snd ℝ ℝ ℝ)

theorem quadForm_apply (a b c : ℝ) (v w : Pl) : quadForm a b c v w = (a * v.1 + b * v.2) * w.1 + (b * v.1 + c * v.2) * w.2 := by
  simp [quadForm, realCoordinateDifferential_apply]

theorem quadForm_le {a b c m : ℝ} (ha : |a| ≤ m) (hb : |b| ≤ m) (hc : |c| ≤ m) (v w : Pl) : |quadForm a b c v w| ≤ 4 * m * (‖v‖ * ‖w‖) := by
  have m0 := (abs_nonneg a).trans ha
  have v1 : |v.1| ≤ ‖v‖ := norm_fst_le v
  have v2 : |v.2| ≤ ‖v‖ := norm_snd_le v
  have w1 : |w.1| ≤ ‖w‖ := norm_fst_le w
  have w2 : |w.2| ≤ ‖w‖ := norm_snd_le w
  have k {p q : ℝ} (hp : |p| ≤ m) (hq : |q| ≤ m) : |p * v.1 + q * v.2| ≤ 2 * m * ‖v‖ := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have a1 := mul_le_mul hp v1 (abs_nonneg _) m0
    have a2 := mul_le_mul hq v2 (abs_nonneg _) m0
    linarith
  rw [quadForm_apply]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  have a1 := mul_le_mul (k ha hb) w1 (abs_nonneg _) (by positivity)
  have a2 := mul_le_mul (k hb hc) w2 (abs_nonneg _) (by positivity)
  linarith

/-- **From the norm of the sheets to the norm of the ends.** -/
theorem endHeight_of_patch {α : ℝ≥0} (hα : 0 < (α : ℝ)) {δ S M w₀ T : ℝ} {w g : Pl → ℝ} (hw : PatchC2Bound α {p | S ≤ p.1} w M) (hT : S < T) (e : ∀ p : Pl, S < p.1 → g p = w₀ + Real.exp (-δ * p.1) * w p) : endHeight α δ (4 * M) T w₀ g := by
  obtain ⟨G, ⟨g0, g1, g2, g3⟩, bd, hol⟩ := id hw
  have M0 : 0 ≤ M := (abs_nonneg _).trans (bd (S, 0) (le_refl S) 0)
  set h : Pl → ℝ := fun x => Real.exp (δ * x.1) * (g x - w₀) with hh
  have nh {p : Pl} (hp : S < p.1) : {p : Pl | S ≤ p.1} ∈ 𝓝 p := mem_of_superset ((isOpen_lt continuous_const continuous_fst).mem_nhds hp) fun q (hq : S < q.1) => hq.le
  have eh {p : Pl} (hp : S < p.1) : h p = w p := by
    simp only [hh]; rw [e p hp, add_sub_cancel_left, ← mul_assoc, ← Real.exp_add]; simp
  have ev {p : Pl} (hp : S < p.1) : ∀ᶠ q : Pl in 𝓝 p, S < q.1 := (isOpen_lt continuous_const continuous_fst).mem_nhds hp
  have d0 {p : Pl} (hp : S < p.1) : HasFDerivAt h (realCoordinateDifferential (G 1 p) (G 2 p)) p :=
    ((g1 p hp.le).hasFDerivAt (nh hp)).congr_of_eventuallyEq ((ev hp).mono fun q hq => (eh hq).trans (g0 q (le_of_lt hq)).symm)
  have d1 {p : Pl} (hp : S < p.1) : HasFDerivAt (fderiv ℝ h) (quadForm (G 3 p) (G 4 p) (G 5 p)) p := by
    have k := (((g2 p hp.le).hasFDerivAt (nh hp)).smul_const (ContinuousLinearMap.fst ℝ ℝ ℝ)).add (((g3 p hp.le).hasFDerivAt (nh hp)).smul_const (ContinuousLinearMap.snd ℝ ℝ ℝ))
    exact k.congr_of_eventuallyEq ((ev hp).mono fun q hq => (d0 hq).fderiv)
  have two {p : Pl} (hp : S < p.1) (v : Fin 2 → Pl) : iteratedFDeriv ℝ 2 h p v = quadForm (G 3 p) (G 4 p) (G 5 p) (v 0) (v 1) := by rw [iteratedFDeriv_two_apply, (d1 hp).fderiv]
  refine ⟨fun x hx => ?_, fun x y hx hy hd => ?_⟩
  · have hx' := hT.trans_le hx
    refine ⟨((contDiffWithinAt_of_patch hα hw (show x ∈ {p : Pl | S ≤ p.1} from hx'.le)).contDiffAt (nh hx')).congr_of_eventuallyEq ((ev hx').mono fun q hq => eh hq), fun j hj => ?_⟩
    interval_cases j
    · rw [norm_iteratedFDeriv_zero]
      change |h x| ≤ _
      rw [eh hx', ← g0 x hx'.le]
      linarith [bd x hx'.le 0]
    · rw [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_zero]
      change ‖fderiv ℝ h x‖ ≤ _
      rw [(d0 hx').fderiv]
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => (differential_le (bd x hx'.le 1) (bd x hx'.le 2) v).trans ?_
      have := mul_nonneg M0 (norm_nonneg v)
      linarith
    · refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun v => ?_
      change ‖iteratedFDeriv ℝ 2 h x v‖ ≤ _
      rw [two hx', Fin.prod_univ_two]
      exact quadForm_le (bd x hx'.le 3) (bd x hx'.le 4) (bd x hx'.le 5) _ _
  · have hx' := hT.trans_le hx
    have hy' := hT.trans_le hy
    have D0 : 0 ≤ dist x y ^ (α : ℝ) := Real.rpow_nonneg dist_nonneg _
    refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun v => ?_
    change ‖iteratedFDeriv ℝ 2 h x v - iteratedFDeriv ℝ 2 h y v‖ ≤ _
    rw [two hx', two hy', Fin.prod_univ_two]
    have k : quadForm (G 3 x) (G 4 x) (G 5 x) (v 0) (v 1) - quadForm (G 3 y) (G 4 y) (G 5 y) (v 0) (v 1) = quadForm (G 3 x - G 3 y) (G 4 x - G 4 y) (G 5 x - G 5 y) (v 0) (v 1) := by simp only [quadForm_apply]; ring
    rw [k, mul_assoc 4 M]
    exact quadForm_le (hol 3 le_rfl x hx'.le y hy'.le) (hol 4 (by decide) x hx'.le y hy'.le) (hol 5 (by decide) x hx'.le y hy'.le) _ _

namespace Atlas
variable {M : Set ExteriorAmbient} {EF EH I : Type} {T : I → ReferenceSheet} {G : SurfaceCharts EF EH I T} {SF : EF → ℝ} {SH : EH → ℝ} {R m : ℝ} {eH : EH × Bool ≃ Σ i, Fin (T i).β}
variable (h : G.IsBrokenAtlas SF SH R m M eH)
include h

/-- Far out there are no holes. -/
theorem exists_far (i : I) : ∃ S : ℝ, ∀ q : Pl, S < q.1 → q ∈ sheetDom (T i) R := by
  obtain ⟨B, hB⟩ := Set.finite_range (fun j => (sheetTau (T i).tF j : ℝ) + sheetHole R (T i).tF j) |>.bddAbove
  refine ⟨max B (filledDoublingA (T i).d), fun q hq => ⟨((le_max_right _ _).trans_lt hq).le, fun j => ?_⟩⟩
  have a := hB (mem_range_self j)
  have b := (le_abs_self _).trans (height_le_holeDist (sheetTau (T i).tF j) (mixAngle (T i).θF (T i).θH j) q)
  have c := (le_max_left B (filledDoublingA (T i).d)).trans_lt hq
  linarith

/-- On an end the global height is the height of the sheet up to one sign. -/
theorem end_sign {ν : ExteriorAmbient → ExteriorAmbient} (hν : unitNormalOn M ν) {uN : EH → Pl → ℝ} {uS : I → Pl → ℝ} (one : G.CoversOnce SH R M eH) (hu : Agrees T SH R eH uN uS) (ho : Oriented G SH R eH) (i : I) {S : ℝ} (hS : ∀ q : Pl, S < q.1 → q ∈ sheetDom (T i) R) :
    ∃ σ : ℝ, |σ| = 1 ∧ ∀ q : Pl, S < q.1 → globalHeight G SH R uN uS ν (G.X i q) = σ * uS i q := by
  let D := {q : Pl | filledDoublingA (T i).d ≤ q.1}
  let f : Pl → ℝ := fun q => ⟪ν (G.X i q), unitCross (fderivWithin ℝ (G.X i) D q)⟫
  have pc : IsPreconnected {q : Pl | S < q.1} := ((convex_Ioi S).is_linear_preimage (f := fun q : Pl => q.1) ⟨fun _ _ => rfl, fun _ _ => rfl⟩).isPreconnected
  have cf : ContinuousOn f {q : Pl | S < q.1} := fun q hq => by
    have qd := hS q hq
    obtain ⟨E, hE⟩ := (sheet_edge h i qd).extends_
    have k2 := edge_normal_continuous hE (sheet_rate h i _) (sideSet_convex _) (sideSet_fat _) qd.1
    have sub : {q : Pl | S < q.1} ⊆ sheetDom (T i) R := fun q hq => hS q hq
    have k1 : ContinuousWithinAt (fun y => ν (G.X i y)) {q : Pl | S < q.1} q :=
      (hν.1 (G.X i q) (into h (.inr ⟨i, ⟨q, qd⟩⟩))).comp ((sheet_edge h i qd).continuousWithinAt.mono fun y hy => (hS y hy).1) fun y hy => into h (.inr ⟨i, ⟨y, hS y hy⟩⟩)
    exact k1.inner (k2.mono fun y hy => (hS y hy).1)
  have sq : EqOn (f ^ 2) ((fun _ => (1 : ℝ)) ^ 2) {q : Pl | S < q.1} := fun q hq => by
    have k := normal_unit h hν (.inr ⟨i, ⟨q, hS q hq⟩⟩)
    simp only [Pi.pow_apply, one_pow]
    exact k
  have ev (q : Pl) (hq : S < q.1) : globalHeight G SH R uN uS ν (G.X i q) = f q * uS i q := height_eq h one hu ho (.inr ⟨i, ⟨q, hS q hq⟩⟩)
  rcases pc.eq_or_eq_neg_of_sq_eq cf continuousOn_const sq (fun _ => one_ne_zero) with k | k
  · exact ⟨1, abs_one, fun q hq => by rw [ev q hq, k hq]⟩
  · exact ⟨-1, by simp, fun q hq => by rw [ev q hq, k hq]; rfl⟩
end Atlas

variable {EF EH I : Type} [Fintype EF] [Fintype EH] [Fintype I] {SF : EF → ℝ} {SH : EH → ℝ} {hF : ∀ e, neckDNThreshold ≤ SF e} {hH : ∀ e, neckDNThreshold ≤ SH e}
  {T : I → ReferenceSheet} {R : ℝ} {hR : 0 < R} {α : ℝ≥0} {δ : ℝ} {eH : EH × Bool ≃ Σ i, Fin (T i).β}
variable {M : Set ExteriorAmbient} {G : SurfaceCharts EF EH I T} {m : ℝ} {x : BrokenHeights hF hH T hR α δ}

/-- **The global height converges on the end of every sheet**, in the weighted `C^{2,α}` norm of the ends, for every parametrization `φ` that is the chart of the sheet far out. -/
theorem broken_end {ν : ExteriorAmbient → ExteriorAmbient} (hν : unitNormalOn M ν) (hα : 0 < (α : ℝ)) (h : G.IsBrokenAtlas SF SH R m M eH) (one : G.CoversOnce SH R M eH) (hu : Agrees T SH R eH (neckHeight x) (sheetHeight x)) (ho : Oriented G SH R eH) (i : I) {φ : Pl → ExteriorAmbient} {S₁ : ℝ}
    (hφ : ∀ q : Pl, S₁ < q.1 → φ q = G.X i q) : ∃ w₀ B T', endHeight α δ B T' w₀ fun q => globalHeight G SH R (neckHeight x) (sheetHeight x) ν (φ q) := by
  obtain ⟨S₂, far⟩ := Atlas.exists_far h i
  obtain ⟨σ, -, hσ⟩ := Atlas.end_sign h hν one hu ho i far
  obtain ⟨-, -, l, w, -, hw, pb⟩ := (SheetHeightData.mk (T i) R hR α δ).bound_of_lt (lt_add_one ‖x.2 i‖)
  let S := max (max S₁ S₂) (filledDoublingT (T i).d + 12)
  have s1 : S₁ ≤ S := (le_max_left _ _).trans (le_max_left _ _)
  have s2 : S₂ ≤ S := (le_max_right _ _).trans (le_max_left _ _)
  have s3 : filledDoublingT (T i).d + 12 ≤ S := le_max_right _ _
  have pb' := (pb.restrict (D' := {p : Pl | S ≤ p.1}) fun p hp => s3.trans hp).smul σ
  refine ⟨σ * l, _, S + 1, endHeight_of_patch hα (δ := δ) pb' (lt_add_one S) fun p hp => ?_⟩
  rw [hφ p (s1.trans_lt hp), hσ p (s2.trans_lt hp)]
  have k : sheetHeight x i p = l + Real.exp (-δ * p.1) * w p := hw p (s3.trans hp.le)
  rw [k]; ring


end Steklov.Realization.Nonlinear
