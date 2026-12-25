module

public import SteklovLean.Realization.Analytic.DoublingMaps
public import SteklovLean.Realization.Analytic.DoublingPairSame
public import SteklovLean.Realization.Analytic.SolutionStability

@[expose] public section

/-! **The solution of the projected equation is continuous in the force.** `γ, b ≥ 1`. For a `DoublingPair` with the operators, remainders and changes of variables of both families: if `u F` are small solutions in the spaces of the larger exponent and `x F` are the same functions in the spaces of the smaller one, then
`x F`, moved to the surface of the force `0`, is continuous in `F` in the norm of the smaller exponent. The surfaces for the different forces are chosen without any continuity. -/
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
local instance localInstance_34601dc2_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
local notation "Phase" => ExteriorAmbient × ExteriorAmbient

namespace DoublingOperatorFamily
variable {γ b : ℕ} [NeZero γ] [NeZero b] {d : ℝ} {hd : 0 < d} {hd1 : d ≤ 1 / 2} {hc : 0 < realizationCriticalParameter d} {hc1 : realizationCriticalParameter d < 1} {χ : ForceProfileCutoff} {ψ : ℝ → ℝ} {α : ℝ≥0} {hα1 : (α : ℝ) ≤ 1}
  {δ C Λ0 K1 c0 : ℝ} {N0 : ℕ} {r₃ Kf Kh CZ CH : ℝ} {k : ℕ} {𝓕 : DoublingOperatorFamily γ b hd hd1 hc hc1 χ ψ α hα1 δ C Λ0 K1 c0 N0 r₃ Kf Kh CZ CH k} {flow : Phase × ℝ → Phase} {s r K : ℝ}

/-- The values of a height of norm less than `η / 2` are less than `η` on the sheets. -/
theorem sheet_value_lt (hδ : 0 ≤ δ) (F : ForceBall γ b d) (x : 𝓕.Heights F) {η : ℝ} (hx : 2 * ‖x‖ < η) (r : Bool) {p : ℝ × ℝ} (hp : p ∈ ((doublingSheetBase γ b hd hd1 α δ).sheet (𝓕.marks F r)).closed) :
    |((doublingSheetBase γ b hd hd1 α δ).sheet (𝓕.marks F r)).toFun (x.2 r) p| < η := by
  have n : ‖x.2 r‖ ≤ ‖x‖ := (norm_le_pi_norm x.2 r).trans (norm_snd_le x)
  obtain ⟨m, m1, m2⟩ := exists_between (show ‖x.2 r‖ < η / 2 by linarith)
  have h := SheetHeightBound.value_le (((doublingSheetBase γ b hd hd1 α δ).sheet (𝓕.marks F r)).bound_of_lt m1) (((doublingSheetBase γ b hd hd1 α δ).sheet (𝓕.marks F r)).isHeight (x.2 r)).periodic ((doublingSheetBase γ b hd hd1 α δ).sheet (𝓕.marks F r)).hole_pos hp
  have a : (0 : ℝ) ≤ p.1 := (filledDoublingA_nonneg hd1).trans hp.1
  have e : Real.exp (-δ * p.1) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have m0 : 0 ≤ m := (norm_nonneg _).trans m1.le
  refine h.trans_lt ?_
  change (1 + Real.exp (-δ * p.1)) * m < η
  nlinarith

/-- The graph of `x` has the exact free boundary on the surface of the force `F`. -/
def IsFree (𝓕 : DoublingOperatorFamily γ b hd hd1 hc hc1 χ ψ α hα1 δ C Λ0 K1 c0 N0 r₃ Kf Kh CZ CH k) (flow : Phase × ℝ → Phase) (F : ForceBall γ b d) (x : 𝓕.Heights F) : Prop :=
  ((𝓕.W F).charts χ.χ ψ α δ).HasFreeBoundary (𝓕.hF F) (𝓕.hH F) (doublingSheetBase γ b hd hd1 α δ).pos δ flow x

/-- All surfaces of the family lie in the exterior of the ball. -/
def IsExterior (𝓕 : DoublingOperatorFamily γ b hd hd1 hc hc1 χ ψ α hα1 δ C Λ0 K1 c0 N0 r₃ Kf Kh CZ CH k) : Prop :=
  ∀ F, ((𝓕.W F).charts χ.χ ψ α δ).IsExterior (fun e => neckLen γ b hd F.1 (.inl e)) (fun e => neckLen γ b hd F.1 (.inr e)) (doublingSheetBase γ b hd hd1 α δ).R

/-- **The moved residual of a solution at the inner points**, for the maps of the family. -/
theorem CurvatureMaps.points (m : 𝓕.CurvatureMaps flow s r K) {M ρ η : ℝ} (hδ : 0 ≤ δ) (hM : 0 ≤ M) (t : 𝓕.Transports m.𝒜 M) (lk : 𝓕.HasLinks) {F₀ : ForceBall γ b d} (lim : 𝓕.HasCurvatureLimits flow η F₀) (ext : 𝓕.IsExterior)
    {x : ∀ F, 𝓕.Heights F} (hx : ∀ F, ‖x F‖ ≤ ρ) (hρ : ρ ≤ r) (hr : M * (M * ρ) ≤ r) (small : 2 * (M * ρ) < η) (sol : ∀ F, 𝓕.IsSolution flow F (x F)) (free : 𝓕.IsFree flow F₀ (x F₀)) :
    𝓕.PointsTendToZero (𝓝 F₀) fun F => t.eY F ((m.𝒜 F ((t.eX F).symm (t.eX F₀ (x F₀))) + m.f F ((t.eX F).symm (t.eX F₀ (x F₀)))) - (m.𝒜 F (x F) + m.f F (x F))) := by
  have n0 : ‖t.eX F₀ (x F₀)‖ ≤ M * ρ := (t.n1 F₀ _).trans (mul_le_mul_of_nonneg_left (hx F₀) hM)
  have nu (F) : ‖(t.eX F).symm (t.eX F₀ (x F₀))‖ ≤ r := ((t.n2 F _).trans (mul_le_mul_of_nonneg_left n0 hM)).trans hr
  have e0 : (t.eX F₀).symm (t.eX F₀ (x F₀)) = x F₀ := (t.eX F₀).symm_apply_apply _
  have at0 : 𝓕.SolvesAt flow η t.eX (t.eX F₀ (x F₀)) F₀ := by
    refine ⟨?_, ?_, by linarith [norm_nonneg (t.eX F₀ (x F₀))], fun r p hp => sheet_value_lt hδ _ _ (by linarith) r hp⟩
    · rw [e0]; exact sol F₀
    · rw [e0]; exact free
  exact at0.residual_points t.is lk lim ext fun F => SurfaceCharts.ReadsCurvature.sub_projected (m.reads F (nu F)) (m.reads F ((hx F).trans hρ)) (sol F)
end DoublingOperatorFamily

namespace DoublingPair
variable {γ b : ℕ} [NeZero γ] [NeZero b] {d : ℝ} {hd : 0 < d} {hd1 : d ≤ 1 / 2} {hc : 0 < realizationCriticalParameter d} {hc1 : realizationCriticalParameter d < 1} {flow : Phase × ℝ → Phase} {χ : ForceProfileCutoff} {ψ : ℝ → ℝ}
  {P : DoublingParameters} {C₂ ρh Qh C₅ ρf Qf : ℝ} {α : ℝ≥0} {hα1 : (α : ℝ) ≤ 1} {α' : ℝ≥0} {hα1' : (α' : ℝ) ≤ 1} {δ δ' K1 c0 : ℝ} {k k' : ℕ}
  {𝓠 : DoublingPair γ b hd hd1 hc hc1 flow χ ψ P C₂ ρh Qh C₅ ρf Qf α hα1 α' hα1' δ δ' K1 c0 k k'}

/-- **Norm convergence from the larger exponent**: sources that are bounded in the norm of the larger exponent and tend to zero at the inner points tend to zero in the norm of the smaller one. -/
theorem tendsto_data (hαα : α < α') (hδ : 0 ≤ δ) (hδδ : δ < δ') (hc0 : 0 < c0) (al : 𝓠.low.AreAdmissible) {J : Type*} {l : Filter J} {y : J → 𝓠.low.Data (zeroForce γ b d)} {v : J → 𝓠.high.Data (zeroForce γ b d)} (same : ∀ j, 𝓠.SameData (zeroForce γ b d) (y j) (v j)) {B : ℝ}
    (bd : ∀ᶠ j in l, ‖v j‖ ≤ B) (hB : 0 ≤ B) (pts : 𝓠.high.PointsTendToZero l v) (gF : Tendsto (fun j => (y j).1.2.1) l (𝓝 0)) (gH : Tendsto (fun j => (y j).1.2.2.2) l (𝓝 0)) (jp : Tendsto (fun j => (y j).2.2) l (𝓝 0)) : Tendsto y l (𝓝 0) := by
  obtain ⟨K, r1, a⟩ := al (zeroForce γ b d)
  refine tendsto_data_zero_of_points (T := fun r => ((doublingSheetBase γ b hd hd1 α' δ').sheet (𝓠.high.marks (zeroForce γ b d) r)).T) (κ' := 𝓠.κ (zeroForce γ b d)) (G' := 𝓠.G (zeroForce γ b d)) (hR := (doublingSheetBase γ b hd hd1 α' δ').pos) (𝔯 := 𝓠.𝔯 (zeroForce γ b d)) (h𝔯 := 𝓠.h𝔯 (zeroForce γ b d)) (α := α) (β := α') (δ := δ) (δ' := δ') (c0 := c0)
    (NNReal.coe_lt_coe.mpr hαα) hδ hδδ hc0 hB (fun e => neckDN_pos (𝓠.hF _ e)) (fun e => neckDN_pos (𝓠.hH _ e)) a (v := v) (Eventually.of_forall same) bd (fun e p hp φ => ?_) (fun e p hp hφ => ?_) (fun r p h1 h2 => ?_) gF gH jp
  · exact (pts.neckF e p hp φ).congr fun j => ((same j).neckF e _).symm
  · exact (pts.neckH e p hp hφ).congr fun j => ((same j).neckH e _).symm
  · exact (pts.sheet r p h1 h2).congr fun j => ((same j).sheet r _ fun i => (h2 i).le.trans_eq (centreDist_sheetJetPoint _ _ h1.le).symm).symm

/-- **The moved solutions are continuous in the force.** -/
theorem continuous_solution (hαα : α < α') (hδ : 0 ≤ δ) (hδδ : δ < δ') (hc0 : 0 < c0) {s r K M ρ s' r' K' M' ρ' η : ℝ} (hs : 0 ≤ s) (hK : 0 ≤ K) (hM : 0 ≤ M) (hK' : 0 ≤ K') (hM' : 0 ≤ M')
    (mL : 𝓠.low.CurvatureMaps flow s r K) (mH : 𝓠.high.CurvatureMaps flow s' r' K') (tL : 𝓠.low.Transports mL.𝒜 M) (tH : 𝓠.high.Transports mH.𝒜 M') (lk : 𝓠.high.HasLinks) (lim : ∀ F₀, 𝓠.high.HasCurvatureLimits flow η F₀) (ext : 𝓠.high.IsExterior)
    (al : 𝓠.low.AreAdmissible) (ah : 𝓠.high.AreAdmissible) (inc : ∀ F, ∀ u : 𝓠.high.Heights F, ∃ x : 𝓠.low.Heights F, 𝓠.Same F x u) {x : ∀ F, 𝓠.low.Heights F} {u : ∀ F, 𝓠.high.Heights F} (same : ∀ F, 𝓠.Same F (x F) (u F))
    (hx : ∀ F, ‖x F‖ ≤ ρ) (hu : ∀ F, ‖u F‖ ≤ ρ') (solx : ∀ F, 𝓠.low.IsSolution flow F (x F)) (solu : ∀ F, 𝓠.high.IsSolution flow F (u F)) (jump : ∀ F, (mL.𝒜 F (x F)).2.2 = 0) (free : ∀ F, 𝓠.high.IsFree flow F (u F))
    (hρ : ρ ≤ r) (hr : M * (M * ρ) ≤ r) (sm : 2 * s * K * (M * (M * ρ) + ρ) ≤ 1) (hρ' : ρ' ≤ r') (hr' : M' * (M' * ρ') ≤ r') (small : 2 * (M' * ρ') < η) : Continuous fun F => tL.eX F (x F) := by
  refine continuous_iff_continuousAt.mpr fun F₀ => ?_
  have n0 : ‖tL.eX F₀ (x F₀)‖ ≤ M * ρ := (tL.n1 F₀ _).trans (mul_le_mul_of_nonneg_left (hx F₀) hM)
  have n0' : ‖tH.eX F₀ (u F₀)‖ ≤ M' * ρ' := (tH.n1 F₀ _).trans (mul_le_mul_of_nonneg_left (hu F₀) hM')
  have nl (F) : ‖(tL.eX F).symm (tL.eX F₀ (x F₀))‖ ≤ r := ((tL.n2 F _).trans (mul_le_mul_of_nonneg_left n0 hM)).trans hr
  have nh (F) : ‖(tH.eX F).symm (tH.eX F₀ (u F₀))‖ ≤ r' := ((tH.n2 F _).trans (mul_le_mul_of_nonneg_left n0' hM')).trans hr'
  have moved := ((same F₀).transport hαα.le tL.is tH.is lk).transport_symm hαα.le tL.is tH.is lk inc
  let y : ∀ F, 𝓠.low.Data F := fun F => (mL.𝒜 F ((tL.eX F).symm (tL.eX F₀ (x F₀))) + mL.f F ((tL.eX F).symm (tL.eX F₀ (x F₀)))) - (mL.𝒜 F (x F) + mL.f F (x F))
  let v : ∀ F, 𝓠.high.Data F := fun F => (mH.𝒜 F ((tH.eX F).symm (tH.eX F₀ (u F₀))) + mH.f F ((tH.eX F).symm (tH.eX F₀ (u F₀)))) - (mH.𝒜 F (u F) + mH.f F (u F))
  have sd (F) : 𝓠.SameData F (y F) (v F) := (moved F).data al ah (SurfaceCharts.ReadsCurvature.sub_projected (mL.reads F (nl F)) (mL.reads F ((hx F).trans hρ)) (solx F)) (SurfaceCharts.ReadsCurvature.sub_projected (mH.reads F (nh F)) (mH.reads F ((hu F).trans hρ')) (solu F))
  have pts : 𝓠.high.PointsTendToZero (𝓝 F₀) fun F => tH.eY F (v F) := mH.points (hδ.trans hδδ.le) hM' tH lk (lim F₀) ext hu hρ' hr' small solu (free F₀)
  have cb := (tH.cont.norm.tendsto F₀).eventually (eventually_le_nhds (lt_add_one _))
  have N0 : 0 ≤ ‖𝓠.high.conj (fun F => (mH.𝒜 F : 𝓠.high.Heights F →L[ℝ] 𝓠.high.Data F)) tH.eX tH.eY F₀‖ + 1 := by positivity
  have bd := eventually_bounded_residual (fun F => (mH.𝒜 F : 𝓠.high.Heights F →L[ℝ] 𝓠.high.Data F)) hK' hM' N0 mH.quad tH.eX tH.eY tH.n1 tH.n3 cb (fun F => (hu F).trans hρ') nh
  have r0 : 0 ≤ r' := (norm_nonneg _).trans (nh F₀)
  obtain ⟨g1, g2, g3⟩ := mL.linear_tendsto tL (fun F => (hx F).trans hρ) solx jump F₀ nl (y := y) fun F => rfl
  have res : Tendsto (fun F => tL.eY F (y F)) (𝓝 F₀) (𝓝 0) := tendsto_data hαα hδ hδδ hc0 al (fun F => (sd F).transport tL.is tH.is lk) bd (by positivity) pts g1 g2 g3
  exact tendsto_of_residual mL.𝒜 hs hK hM mL.inv mL.quad tL.eX tL.eY tL.n1 tL.n2 tL.n4 hx hρ ((mul_le_mul_of_nonneg_left n0 hM).trans hr) ((mul_le_mul_of_nonneg_left (add_le_add_left (mul_le_mul_of_nonneg_left n0 hM) ρ) (by positivity)).trans sm) res

/-- **The amplitudes `z(F)` of the solutions are continuous in the force.** -/
theorem continuous_amplitudes {𝒜 : ∀ F, 𝓠.low.Heights F ≃L[ℝ] 𝓠.low.Data F} {M : ℝ} (t : 𝓠.low.Transports 𝒜 M) {x : ∀ F, 𝓠.low.Heights F} (h : Continuous fun F => t.eX F (x F)) : (Continuous fun F => (x F).1.2.1) ∧ Continuous fun F => (x F).1.2.2.2 :=
  ⟨((continuous_fst.comp (continuous_snd.comp continuous_fst)).comp h).congr fun F => (t.is.height F).zF (x F), ((continuous_snd.comp (continuous_snd.comp (continuous_snd.comp continuous_fst))).comp h).congr fun F => (t.is.height F).zH (x F)⟩
end DoublingPair


end Steklov.Realization.Analytic
