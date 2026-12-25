module

public import SteklovLean.Realization.Analytic.DoublingResidual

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
local instance localInstance_f3cfc288_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
local notation "Phase" => ExteriorAmbient × ExteriorAmbient

/-- The residual of a moved approximate solution is bounded near `p₀`. -/
theorem eventually_bounded_residual {P A₀ B₀ : Type*} {l : Filter P} [NormedAddCommGroup A₀] [NormedSpace ℝ A₀] [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] {A B : P → Type*} [∀ p, NormedAddCommGroup (A p)] [∀ p, NormedSpace ℝ (A p)]
    [∀ p, NormedAddCommGroup (B p)] [∀ p, NormedSpace ℝ (B p)] (L : ∀ p, A p →L[ℝ] B p) {K r M N : ℝ} (hK : 0 ≤ K) (hM : 0 ≤ M) (hN : 0 ≤ N) {f : ∀ p, A p → B p} (hf : ∀ p, QuadraticMap r K (f p)) (eX : ∀ p, A p ≃L[ℝ] A₀) (eY : ∀ p, B p ≃L[ℝ] B₀)
    (n1 : ∀ p x, ‖eX p x‖ ≤ M * ‖x‖) (n3 : ∀ p y, ‖eY p y‖ ≤ M * ‖y‖) (cb : ∀ᶠ p in l, ‖((eY p : B p →L[ℝ] B₀).comp (L p)).comp ((eX p).symm : A₀ →L[ℝ] A p)‖ ≤ N) {x : ∀ p, A p} (hx : ∀ p, ‖x p‖ ≤ r) {x₀ : A₀} (hx₀ : ∀ p, ‖(eX p).symm x₀‖ ≤ r) :
    ∀ᶠ p in l, ‖eY p ((L p ((eX p).symm x₀) + f p ((eX p).symm x₀)) - (L p (x p) + f p (x p)))‖ ≤ N * ‖x₀‖ + N * (M * r) + M * (K * ((r + r) * (r + r))) := by
  filter_upwards [cb] with p cb
  have a : ‖eY p (L p ((eX p).symm x₀))‖ ≤ N * ‖x₀‖ := (((eY p : B p →L[ℝ] B₀).comp (L p)).comp ((eX p).symm : A₀ →L[ℝ] A p)).le_of_opNorm_le cb x₀
  have b : ‖eY p (L p (x p))‖ ≤ N * (M * r) := by
    have h := (((eY p : B p →L[ℝ] B₀).comp (L p)).comp ((eX p).symm : A₀ →L[ℝ] A p)).le_of_opNorm_le cb (eX p (x p))
    have e : (((eY p : B p →L[ℝ] B₀).comp (L p)).comp ((eX p).symm : A₀ →L[ℝ] A p)) (eX p (x p)) = eY p (L p (x p)) := by simp
    rw [e] at h
    exact h.trans (mul_le_mul_of_nonneg_left ((n1 p _).trans (mul_le_mul_of_nonneg_left (hx p) hM)) hN)
  have r0 : 0 ≤ r := (norm_nonneg _).trans (hx p)
  have c : ‖eY p (f p ((eX p).symm x₀) - f p (x p))‖ ≤ M * (K * ((r + r) * (r + r))) := by
    refine (n3 p _).trans (mul_le_mul_of_nonneg_left (((hf p) _ _ (hx₀ p) (hx p)).trans (mul_le_mul_of_nonneg_left ?_ hK)) hM)
    exact mul_le_mul (add_le_add (hx₀ p) (hx p)) ((norm_sub_le _ _).trans (add_le_add (hx₀ p) (hx p))) (norm_nonneg _) (by linarith)
  have e : eY p ((L p ((eX p).symm x₀) + f p ((eX p).symm x₀)) - (L p (x p) + f p (x p))) = eY p (L p ((eX p).symm x₀)) - eY p (L p (x p)) + eY p (f p ((eX p).symm x₀) - f p (x p)) := by
    simp only [map_sub, map_add]
    abel
  rw [e]
  exact (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add a b)) c)

namespace DoublingOperatorFamily
variable {γ b : ℕ} [NeZero γ] [NeZero b] {d : ℝ} {hd : 0 < d} {hd1 : d ≤ 1 / 2} {hc : 0 < realizationCriticalParameter d} {hc1 : realizationCriticalParameter d < 1} {χ : ForceProfileCutoff} {ψ : ℝ → ℝ} {α : ℝ≥0} {hα1 : (α : ℝ) ≤ 1}
  {δ C Λ0 K1 c0 : ℝ} {N0 : ℕ} {r₃ Kf Kh CZ CH : ℝ} {k : ℕ} (𝓕 : DoublingOperatorFamily γ b hd hd1 hc hc1 χ ψ α hα1 δ C Λ0 K1 c0 N0 r₃ Kf Kh CZ CH k)

/-- `y` is the remainder of lem:nonlinear at the height `x` on the surface of the force `F`. -/
def IsRemainder (flow : Phase × ℝ → Phase) (F : ForceBall γ b d) (x : 𝓕.Heights F) (y : 𝓕.Data F) : Prop :=
  SurfaceCharts.ReadsRemainder (T := fun r => ((doublingSheetBase γ b hd hd1 α δ).sheet (𝓕.marks F r)).T) (SF := fun e => neckLen γ b hd F.1 (.inl e)) (SH := fun e => neckLen γ b hd F.1 (.inr e)) (R := (doublingSheetBase γ b hd hd1 α δ).R) (α := α) (𝓕.hF F) (𝓕.hH F) (doublingSheetBase γ b hd hd1 α δ).pos δ c0 (𝓕.𝔯 F) (𝓕.h𝔯 F)
    ((𝓕.W F).charts χ.χ ψ α δ) flow x y

/-- `y` is `H_F(u) - H_F(0) - Ψ z` at the height `x = (u, z)` on the surface of the force `F`. -/
def IsCurvature (flow : Phase × ℝ → Phase) (F : ForceBall γ b d) (x : 𝓕.Heights F) (y : 𝓕.Data F) : Prop :=
  SurfaceCharts.ReadsCurvature (T := fun r => ((doublingSheetBase γ b hd hd1 α δ).sheet (𝓕.marks F r)).T) (SF := fun e => neckLen γ b hd F.1 (.inl e)) (SH := fun e => neckLen γ b hd F.1 (.inr e)) (R := (doublingSheetBase γ b hd hd1 α δ).R) (α := α) (𝓕.hF F) (𝓕.hH F) (doublingSheetBase γ b hd hd1 α δ).pos δ c0 (𝓕.𝔯 F) (𝓕.h𝔯 F) χ hα1
    ((𝓕.W F).charts χ.χ ψ α δ) flow x y

/-- `x` solves the projected equation on the surface of the force `F`. -/
def IsSolution (flow : Phase × ℝ → Phase) (F : ForceBall γ b d) (x : 𝓕.Heights F) : Prop :=
  ((𝓕.W F).charts χ.χ ψ α δ).Projected flow (𝓕.hF F) (𝓕.hH F) (doublingSheetBase γ b hd hd1 α δ).pos δ χ hα1 (𝓕.𝔯 F) x

/-- The operators and the remainders of all surfaces of the family: `𝒜 F` is the glued operator with an inverse of norm at most `s`, `f F` is the remainder of lem:nonlinear with the quadratic estimate `K` on the ball of radius `r`. -/
structure CurvatureMaps (flow : Phase × ℝ → Phase) (s r K : ℝ) where
  𝒜 : ∀ F, 𝓕.Heights F ≃L[ℝ] 𝓕.Data F
  image : ∀ F x y, 𝓕.IsImage F x y ↔ 𝒜 F x = y
  inv : ∀ F y, ‖(𝒜 F).symm y‖ ≤ s * ‖y‖
  f : ∀ F, 𝓕.Heights F → 𝓕.Data F
  remainder : ∀ F x, ‖x‖ ≤ r → 𝓕.IsRemainder flow F x (f F x)
  quad : ∀ F, QuadraticMap r K (f F)

/-- The changes of variables of all surfaces of the family, with norms at most `M`, for which the transported operators are continuous in the force. -/
structure Transports (𝒜 : ∀ F, 𝓕.Heights F ≃L[ℝ] 𝓕.Data F) (M : ℝ) where
  eX : ∀ F, 𝓕.Heights F ≃L[ℝ] 𝓕.Heights (zeroForce γ b d)
  eY : ∀ F, 𝓕.Data F ≃L[ℝ] 𝓕.Data (zeroForce γ b d)
  is : 𝓕.IsTransport eX eY
  n1 : ∀ F x, ‖eX F x‖ ≤ M * ‖x‖
  n2 : ∀ F x, ‖(eX F).symm x‖ ≤ M * ‖x‖
  n3 : ∀ F y, ‖eY F y‖ ≤ M * ‖y‖
  n4 : ∀ F y, ‖(eY F).symm y‖ ≤ M * ‖y‖
  cont : Continuous (𝓕.conj (fun F => (𝒜 F : 𝓕.Heights F →L[ℝ] 𝓕.Data F)) eX eY)

variable {𝓕} {flow : Phase × ℝ → Phase} {s r K : ℝ}
theorem CurvatureMaps.reads (m : 𝓕.CurvatureMaps flow s r K) (F : ForceBall γ b d) {x : 𝓕.Heights F} (hx : ‖x‖ ≤ r) :
    𝓕.IsCurvature flow F x (m.𝒜 F x + m.f F x) :=
  SurfaceCharts.readsCurvature _ (𝓕.reads F) ((m.image F x _).mpr rfl) (m.remainder F x hx)

/-- The gauges and the jumps of the residual come from the linear part and vanish for a solution. -/
theorem CurvatureMaps.linear_part (m : 𝓕.CurvatureMaps flow s r K) (F : ForceBall γ b d) {u x : 𝓕.Heights F} (hu : ‖u‖ ≤ r) (hx : ‖x‖ ≤ r) :
    ((m.𝒜 F u + m.f F u) - (m.𝒜 F x + m.f F x)).1.2.1 = (m.𝒜 F u - m.𝒜 F x).1.2.1 ∧ ((m.𝒜 F u + m.f F u) - (m.𝒜 F x + m.f F x)).1.2.2.2 = (m.𝒜 F u - m.𝒜 F x).1.2.2.2 ∧
      ((m.𝒜 F u + m.f F u) - (m.𝒜 F x + m.f F x)).2.2 = (m.𝒜 F u - m.𝒜 F x).2.2 := by
  have a := m.remainder F u hu
  have c := m.remainder F x hx
  refine ⟨?_, ?_, ?_⟩
  · change ((m.𝒜 F u).1.2.1 + (m.f F u).1.2.1) - ((m.𝒜 F x).1.2.1 + (m.f F x).1.2.1) = (m.𝒜 F u).1.2.1 - (m.𝒜 F x).1.2.1
    rw [a.gaugeF, c.gaugeF, add_zero, add_zero]
  · change ((m.𝒜 F u).1.2.2.2 + (m.f F u).1.2.2.2) - ((m.𝒜 F x).1.2.2.2 + (m.f F x).1.2.2.2) = (m.𝒜 F u).1.2.2.2 - (m.𝒜 F x).1.2.2.2
    rw [a.gaugeH, c.gaugeH, add_zero, add_zero]
  · change ((m.𝒜 F u).2.2 + (m.f F u).2.2) - ((m.𝒜 F x).2.2 + (m.f F x).2.2) = (m.𝒜 F u).2.2 - (m.𝒜 F x).2.2
    rw [a.jumps, c.jumps, add_zero, add_zero]

/-- For a solution without jumps the gauges and the jumps of `𝒜 x` vanish. -/
theorem CurvatureMaps.linear_zero (m : 𝓕.CurvatureMaps flow s r K) (F : ForceBall γ b d) {x : 𝓕.Heights F} (hx : ‖x‖ ≤ r)
    (sol : 𝓕.IsSolution flow F x) : (m.𝒜 F x).1.2.1 = 0 ∧ (m.𝒜 F x).1.2.2.2 = 0 := by
  have h := m.reads F hx
  have c := m.remainder F x hx
  have a1 : (m.𝒜 F x).1.2.1 = (m.𝒜 F x).1.2.1 + (m.f F x).1.2.1 := (add_zero _).symm.trans (congrArg ((m.𝒜 F x).1.2.1 + ·) c.gaugeF.symm)
  have a2 : (m.𝒜 F x).1.2.2.2 = (m.𝒜 F x).1.2.2.2 + (m.f F x).1.2.2.2 := (add_zero _).symm.trans (congrArg ((m.𝒜 F x).1.2.2.2 + ·) c.gaugeH.symm)
  exact ⟨a1.trans (h.gaugeF.trans (funext sol.gaugeF)), a2.trans (h.gaugeH.trans (funext sol.gaugeH))⟩

/-- **The gauges and the jumps of the moved residual tend to zero.** -/
theorem CurvatureMaps.linear_tendsto (m : 𝓕.CurvatureMaps flow s r K) {M : ℝ} (t : 𝓕.Transports m.𝒜 M) {x : ∀ F, 𝓕.Heights F} (hx : ∀ F, ‖x F‖ ≤ r) (sol : ∀ F, 𝓕.IsSolution flow F (x F))
    (jump : ∀ F, (m.𝒜 F (x F)).2.2 = 0) (F₀ : ForceBall γ b d) (hu : ∀ F, ‖(t.eX F).symm (t.eX F₀ (x F₀))‖ ≤ r) {y : ∀ F, 𝓕.Data F}
    (hy : ∀ F, y F = (m.𝒜 F ((t.eX F).symm (t.eX F₀ (x F₀))) + m.f F ((t.eX F).symm (t.eX F₀ (x F₀)))) - (m.𝒜 F (x F) + m.f F (x F))) :
    Tendsto (fun F => (t.eY F (y F)).1.2.1) (𝓝 F₀) (𝓝 0) ∧ Tendsto (fun F => (t.eY F (y F)).1.2.2.2) (𝓝 F₀) (𝓝 0) ∧ Tendsto (fun F => (t.eY F (y F)).2.2) (𝓝 F₀) (𝓝 0) := by
  have lim : Tendsto (fun F => t.eY F (m.𝒜 F ((t.eX F).symm (t.eX F₀ (x F₀))))) (𝓝 F₀) (𝓝 (t.eY F₀ (m.𝒜 F₀ (x F₀)))) := by
    have h := ((ContinuousLinearMap.apply ℝ (𝓕.Data (zeroForce γ b d)) (t.eX F₀ (x F₀))).continuous.tendsto _).comp (t.cont.tendsto F₀)
    have e : 𝓕.conj (fun F => (m.𝒜 F : 𝓕.Heights F →L[ℝ] 𝓕.Data F)) t.eX t.eY F₀ (t.eX F₀ (x F₀)) = t.eY F₀ (m.𝒜 F₀ (x F₀)) := congrArg (fun z => t.eY F₀ (m.𝒜 F₀ z)) ((t.eX F₀).symm_apply_apply (x F₀))
    exact h.trans_eq (congrArg 𝓝 e)
  have z (F) := m.linear_zero F (hx F) (sol F)
  have p (F) := m.linear_part F (hu F) (hx F)
  refine ⟨?_, ?_, ?_⟩
  · have h := ((continuous_fst.comp (continuous_snd.comp continuous_fst)).tendsto _).comp lim
    refine (h.congr fun F => ?_).trans_eq (congrArg 𝓝 (((t.is.data F₀).gaugeF _).trans (z F₀).1))
    refine ((t.is.data F).gaugeF _).trans (Eq.trans ?_ ((t.is.data F).gaugeF _).symm)
    rw [hy F]
    exact ((p F).1.trans ((congrArg (_ - ·) (z F).1).trans (sub_zero _))).symm
  · have h := ((continuous_snd.comp (continuous_snd.comp (continuous_snd.comp continuous_fst))).tendsto _).comp lim
    refine (h.congr fun F => ?_).trans_eq (congrArg 𝓝 (((t.is.data F₀).gaugeH _).trans (z F₀).2))
    refine ((t.is.data F).gaugeH _).trans (Eq.trans ?_ ((t.is.data F).gaugeH _).symm)
    rw [hy F]
    exact ((p F).2.1.trans ((congrArg (_ - ·) (z F).2).trans (sub_zero _))).symm
  · have h := ((continuous_snd.comp continuous_snd).tendsto _).comp lim
    refine (h.congr fun F => ?_).trans_eq (congrArg 𝓝 (((t.is.data F₀).jump _).trans (jump F₀)))
    refine ((t.is.data F).jump _).trans (Eq.trans ?_ ((t.is.data F).jump _).symm)
    rw [hy F]
    exact ((p F).2.2.trans ((congrArg (_ - ·) (jump F)).trans (sub_zero _))).symm
end DoublingOperatorFamily


end Steklov.Realization.Analytic
