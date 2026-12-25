module

public import SteklovLean.Realization.Analytic.SurfaceDifferences
public import SteklovLean.Realization.Nonlinear.WholeNeck

@[expose] public section

/-! **lem:nonlinear, the remainder of a glued surface** as a map between the spaces of def:broken. `SurfaceCharts.ReadsRemainder`: the element of the data space whose sources on the necks and on the sheets are the remainders of the charts;
gauges and jumps are linear in the heights, so these components are zero. `SurfaceCharts.exists_remainder`: the quadratic estimates of the pieces give one map with a quadratic estimate. -/
noncomputable section
open Set Metric Filter Topology Function
open scoped ContDiff NNReal
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.FreeBoundary
namespace Steklov.Realization.Nonlinear
open Analytic Holder Neck Collar Jets
set_option maxHeartbeats 1600000
set_option autoImplicit false
local notation "Phase" => ExteriorAmbient × ExteriorAmbient
local instance localInstance_e83b87b6_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

section
variable {EF EH I : Type} {SF : EF → ℝ} {SH : EH → ℝ} (hF : ∀ e, neckDNThreshold ≤ SF e) (hH : ∀ e, neckDNThreshold ≤ SH e)
  {T : I → ReferenceSheet} {R : ℝ} (hR : 0 < R) {α : ℝ≥0} (δ c0 : ℝ) (𝔯 : ∀ i, FilledCylinder (filledDoublingA (T i).d) → ℝ)
  (h𝔯 : ∀ i, ∀ p ∈ sheetClosedDomain (sheetTau (T i).tF) (mixAngle (T i).θF (T i).θH) (sheetHole R (T i).tF), 0 ≤ 𝔯 i p)

/-- **`y` is the remainder of the surface at the height `x`.** On a piece with the chart `X` the source is `𝔯² Ω H(M_x) - 𝔯² Ω H(M) - 𝔯² Ω J Ω⁻¹ x`. -/
structure _root_.Steklov.Realization.Analytic.SurfaceCharts.ReadsRemainder (G : SurfaceCharts EF EH I T) (flow : Phase × ℝ → Phase) (x : BrokenHeights hF hH T hR α δ) (y : BrokenData T hR α δ c0 𝔯 h𝔯 SF SH) : Prop where
  neckF : ∀ e, ∀ p : Icc (-SF e) (SF e), |p.1| < SF e → ∀ φ : ℝ,
    values (y.1.1 e) (p, (φ : AddCircle (2 * Real.pi))) = neckRemainder flow (G.aF e) (fun q => G.pF e + G.qF e (G.YF e q)) (neckDN_pos (hF e)).le (x.1.1 e) (p.1, φ)
  neckH : ∀ e, ∀ p : HalfAngularCylinder (SH e), |p.1.1| < SH e → |p.2.1| < Real.pi / 2 →
    values (y.1.2.2.1 e) p = neckRemainder flow (G.aH e) (fun q => 0 + G.qH e (G.YH e q)) (neckDN_pos (hH e)).le (x.1.2.2.1 e).val (p.1.1, p.2.1)
  sheet : ∀ i p, filledDoublingA (T i).d < p.1 → (T i).outside R p → (sheetOperatorData T hR α δ c0 𝔯 h𝔯 i).src.toFun (y.2.1 i) (sheetJetPoint (filledDoublingA (T i).d) p) =
    𝔯 i (sheetJetPoint (filledDoublingA (T i).d) p) ^ 2 * Nonlinear.chartRemainder flow (G.X i) 1 ((sheetOperatorData T hR α δ c0 𝔯 h𝔯 i).toFun (x.2 i)) p
  gaugeF : y.1.2.1 = 0
  gaugeH : y.1.2.2.2 = 0
  jumps : y.2.2 = 0

/-- The quadratic estimate of a map on a ball. -/
def QuadraticMap {A B : Type*} [NormedAddCommGroup A] [NormedAddCommGroup B] (r K : ℝ) (f : A → B) : Prop :=
  ∀ u u', ‖u‖ ≤ r → ‖u'‖ ≤ r → ‖f u - f u'‖ ≤ K * ((‖u‖ + ‖u'‖) * ‖u - u'‖)

theorem QuadraticMap.at {A B : Type*} [NormedAddCommGroup A] [NormedAddCommGroup B] {r K : ℝ} (hK : 0 ≤ K) {f : A → B} (h : QuadraticMap r K f) {u u' : A} {M M' e : ℝ} (hM : M ≤ r) (hM' : M' ≤ r)
    (h1 : ‖u‖ ≤ M) (h2 : ‖u'‖ ≤ M') (h3 : ‖u - u'‖ ≤ e) : ‖f u - f u'‖ ≤ K * ((M + M') * e) :=
  (h u u' (h1.trans hM) (h2.trans hM')).trans (mul_le_mul_of_nonneg_left (mul_le_mul (add_le_add h1 h2) h3 (norm_nonneg _) (add_nonneg ((norm_nonneg _).trans h1) ((norm_nonneg _).trans h2))) hK)

theorem QuadraticMap.weaken {A B : Type*} [NormedAddCommGroup A] [NormedAddCommGroup B] {r r' K K' : ℝ} {f : A → B} (h : QuadraticMap r K f) (hr : r' ≤ r) (hK : K ≤ K') : QuadraticMap r' K' f :=
  fun u u' hu hu' => (h u u' (hu.trans hr) (hu'.trans hr)).trans (mul_le_mul_of_nonneg_right hK (by positivity))

/-- The assembly for abstract spaces of the shape of def:broken. -/
theorem quadratic_assembly {EF EH I : Type} [Fintype EF] [Fintype EH] [Fintype I] {A A' : EF → Type} {B B' : EH → Type} {C C' : I → Type} {P P' G G' J : Type}
    [∀ e, NormedAddCommGroup (A e)] [∀ e, NormedAddCommGroup (A' e)] [∀ e, NormedAddCommGroup (B e)] [∀ e, NormedAddCommGroup (B' e)] [∀ i, NormedAddCommGroup (C i)] [∀ i, NormedAddCommGroup (C' i)]
    [NormedAddCommGroup P] [NormedAddCommGroup P'] [NormedAddCommGroup G] [NormedAddCommGroup G'] [NormedAddCommGroup J] {r K : ℝ} (hK : 0 ≤ K)
    {f : ∀ e, A e → A' e} {g : ∀ e, B e → B' e} {s : ∀ i, C i → C' i} (hf : ∀ e, QuadraticMap r K (f e)) (hg : ∀ e, QuadraticMap r K (g e)) (hs : ∀ i, QuadraticMap r K (s i)) :
    QuadraticMap r K fun x : ((∀ e, A e) × P × (∀ e, B e) × P') × (∀ i, C i) =>
      (((fun e => f e (x.1.1 e), 0, fun e => g e (x.1.2.2.1 e), 0), fun i => s i (x.2 i), 0) : ((∀ e, A' e) × G × (∀ e, B' e) × G') × (∀ i, C' i) × J) := by
  have n1 (x : ((∀ e, A e) × P × (∀ e, B e) × P') × (∀ i, C i)) (e : EF) : ‖x.1.1 e‖ ≤ ‖x‖ := (norm_le_pi_norm x.1.1 e).trans ((norm_fst_le x.1).trans (norm_fst_le x))
  have n2 (x : ((∀ e, A e) × P × (∀ e, B e) × P') × (∀ i, C i)) (e : EH) : ‖x.1.2.2.1 e‖ ≤ ‖x‖ :=
    (norm_le_pi_norm x.1.2.2.1 e).trans ((norm_fst_le x.1.2.2).trans ((norm_snd_le x.1.2).trans ((norm_snd_le x.1).trans (norm_fst_le x))))
  have n3 (x : ((∀ e, A e) × P × (∀ e, B e) × P') × (∀ i, C i)) (i : I) : ‖x.2 i‖ ≤ ‖x‖ := (norm_le_pi_norm x.2 i).trans (norm_snd_le x)
  intro x x' hx hx'
  have B : 0 ≤ K * ((‖x‖ + ‖x'‖) * ‖x - x'‖) := by positivity
  have z {A : Type} [NormedAddCommGroup A] : ‖(0 : A) - 0‖ ≤ K * ((‖x‖ + ‖x'‖) * ‖x - x'‖) := by rwa [sub_zero, norm_zero]
  refine norm_prod_le_iff.mpr ⟨norm_prod_le_iff.mpr ⟨(pi_norm_le_iff_of_nonneg B).mpr fun e => ?_, norm_prod_le_iff.mpr ⟨z, norm_prod_le_iff.mpr ⟨(pi_norm_le_iff_of_nonneg B).mpr fun e => ?_, z⟩⟩⟩,
    norm_prod_le_iff.mpr ⟨(pi_norm_le_iff_of_nonneg B).mpr fun i => ?_, z⟩⟩
  · exact (hf e).at hK hx hx' (n1 x e) (n1 x' e) (n1 (x - x') e)
  · exact (hg e).at hK hx hx' (n2 x e) (n2 x' e) (n2 (x - x') e)
  · exact (hs i).at hK hx hx' (n3 x i) (n3 x' i) (n3 (x - x') i)

section
variable [Fintype EF] [Fintype EH] [Fintype I]
/-- **The remainder is a map `BrokenHeights → BrokenData` on the ball of radius `r`, with the quadratic estimate with constant `K`.** -/
def _root_.Steklov.Realization.Analytic.SurfaceCharts.HasRemainder (G : SurfaceCharts EF EH I T) (flow : Phase × ℝ → Phase) (r K : ℝ) : Prop :=
  ∃ f : BrokenHeights hF hH T hR α δ → BrokenData T hR α δ c0 𝔯 h𝔯 SF SH, f 0 = 0 ∧ (∀ x, ‖x‖ ≤ r → G.ReadsRemainder hF hH hR δ c0 𝔯 h𝔯 flow x (f x)) ∧ QuadraticMap r K f
end

variable {hF hH hR δ c0 𝔯 h𝔯} [Fintype EF] [Fintype EH] [Fintype I]

/-- **The remainder of the glued surface** from the remainders of the pieces. -/
theorem _root_.Steklov.Realization.Analytic.SurfaceCharts.exists_remainder (G : SurfaceCharts EF EH I T) {flow : Phase × ℝ → Phase} {r K : ℝ} (hr : 0 ≤ r) (hK : 0 ≤ K)
    (nF : ∀ e, ∃ f : ArticleBrokenFullNeckHeight (neckDN_pos (hF e)).le α → ArticleBrokenFullNeckSource (SF e) α, f 0 = 0 ∧
      (∀ U, ‖U‖ ≤ r → ∀ p : Icc (-SF e) (SF e), |p.1| < SF e → ∀ φ : ℝ, values (f U) (p, (φ : AddCircle (2 * Real.pi))) = neckRemainder flow (G.aF e) (fun q => G.pF e + G.qF e (G.YF e q)) (neckDN_pos (hF e)).le U (p.1, φ)) ∧
      QuadraticMap r K f)
    (nH : ∀ e, ∃ f : ArticleBrokenHalfNeckHeight (neckDN_pos (hH e)).le α → ArticleBrokenHalfNeckSource (SH e) α, f 0 = 0 ∧
      (∀ U, ‖U‖ ≤ r → ∀ p : HalfAngularCylinder (SH e), |p.1.1| < SH e → |p.2.1| < Real.pi / 2 → values (f U) p = neckRemainder flow (G.aH e) (fun q => 0 + G.qH e (G.YH e q)) (neckDN_pos (hH e)).le U.val (p.1.1, p.2.1)) ∧
      QuadraticMap r K f)
    (sh : ∀ i, ∃ f : (sheetOperatorData T hR α δ c0 𝔯 h𝔯 i).Space → (sheetOperatorData T hR α δ c0 𝔯 h𝔯 i).src.Space, f 0 = 0 ∧
      (∀ w, ‖w‖ ≤ r → ∀ p, filledDoublingA (T i).d < p.1 → (T i).outside R p → (sheetOperatorData T hR α δ c0 𝔯 h𝔯 i).src.toFun (f w) (sheetJetPoint (filledDoublingA (T i).d) p) =
        𝔯 i (sheetJetPoint (filledDoublingA (T i).d) p) ^ 2 * Nonlinear.chartRemainder flow (G.X i) 1 ((sheetOperatorData T hR α δ c0 𝔯 h𝔯 i).toFun w) p) ∧ QuadraticMap r K f) :
    G.HasRemainder (α := α) hF hH hR δ c0 𝔯 h𝔯 flow r K := by
  choose f f0 f1 f2 using nF
  choose g g0 g1 g2 using nH
  choose s s0 s1 s2 using sh
  have n1 (x : BrokenHeights hF hH T hR α δ) (e : EF) : ‖x.1.1 e‖ ≤ ‖x‖ := (norm_le_pi_norm x.1.1 e).trans ((norm_fst_le x.1).trans (norm_fst_le x))
  have n2 (x : BrokenHeights hF hH T hR α δ) (e : EH) : ‖x.1.2.2.1 e‖ ≤ ‖x‖ :=
    (norm_le_pi_norm x.1.2.2.1 e).trans ((norm_fst_le x.1.2.2).trans ((norm_snd_le x.1.2).trans ((norm_snd_le x.1).trans (norm_fst_le x))))
  have n3 (x : BrokenHeights hF hH T hR α δ) (i : I) : ‖x.2 i‖ ≤ ‖x‖ := (norm_le_pi_norm x.2 i).trans (norm_snd_le x)
  refine ⟨fun x => ((fun e => f e (x.1.1 e), 0, fun e => g e (x.1.2.2.1 e), 0), fun i => s i (x.2 i), 0), ?_, fun x hx => ?_, quadratic_assembly hK f2 g2 s2⟩
  · exact Prod.ext (Prod.ext (funext fun e => f0 e) (Prod.ext rfl (Prod.ext (funext fun e => g0 e) rfl))) (Prod.ext (funext fun i => s0 i) rfl)
  · exact ⟨fun e => f1 e _ ((n1 x e).trans hx), fun e => g1 e _ ((n2 x e).trans hx), fun i => s1 i _ ((n3 x i).trans hx), rfl, rfl, rfl⟩

end


end Steklov.Realization.Nonlinear
