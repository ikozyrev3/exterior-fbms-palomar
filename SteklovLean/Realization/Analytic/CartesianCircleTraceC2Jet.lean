module

public import SteklovLean.Realization.Analytic.CircleSecondTraceHolder
public import SteklovLean.Realization.Analytic.Holder.CircleC2Jet
public import SteklovLean.Realization.Analytic.Holder.SourceHolderNorm

@[expose] public section

/-! Genuine compatible C²,α traces constructed from actual Cartesian derivatives.
The difference quotient and both derivative compatibilities are proved. -/
noncomputable section
open scoped NNReal BoundedContinuousFunction
namespace Steklov.Realization.Analytic
open Holder Neck
local instance localInstance_167c16ee_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩

theorem exists_cartesianCircleTrace_c2Jet {u : (ℝ×ℝ)→ℝ} {base : ℝ×ℝ}
    {r V G H K : ℝ} {α : ℝ≥0} (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)≤1) (hK : 0≤K)
    (hu : ∀ θ, ContDiffAt ℝ 2 u (cartesianCircleTracePoint base r θ))
    (hV : ∀ θ, |u (cartesianCircleTracePoint base r θ)|≤V)
    (hG : ∀ θ, ‖fderiv ℝ u (cartesianCircleTracePoint base r θ)‖≤G)
    (hH : ∀ θ, ‖fderiv ℝ (fderiv ℝ u) (cartesianCircleTracePoint base r θ)‖≤H)
    (hh : ∀ θ φ, ‖fderiv ℝ (fderiv ℝ u) (cartesianCircleTracePoint base r θ)-
      fderiv ℝ (fderiv ℝ u) (cartesianCircleTracePoint base r φ)‖≤K*dist θ φ^(α : ℝ)) :
    ∃ J : CircleC2Jet α,
      (∀ θ, J.val.1 θ=u (cartesianCircleTracePoint base r θ)) ∧
      (∀ θ, J.val.2.1 θ=cartesianCircleTraceFirst u base r θ) ∧
      (∀ θ, values J.val.2.2 θ=cartesianCircleTraceSecond u base r θ) ∧
      ‖J‖≤max V (max (G*|r|) (max (H*|r|^2+G*|r|) ((K+7*H)*|r|^2+5*G*|r|))) := by
  have hV0 : 0≤V := (abs_nonneg _).trans (hV 0)
  have hG0 : 0≤G := (norm_nonneg _).trans (hG 0)
  have hH0 : 0≤H := (norm_nonneg _).trans (hH 0)
  have hP : ∀ θ, |cartesianCircleTraceFirst u base r θ|≤G*|r| := by
    intro θ
    rw [cartesianCircleTraceFirst,← Real.norm_eq_abs]
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul (hG θ) (norm_cartesianCircleTraceVelocity_le r θ) (norm_nonneg _) hG0)
  have hQ := cartesianCircleTraceSecond_norm_bound hH hG
  have h0lip := normed_circle_lipschitz_of_derivative_bound
    (fun θ => u (cartesianCircleTracePoint base r θ)) (cartesianCircleTraceFirst u base r)
    (fun x => cartesianCircleTrace_value_hasDerivAt (hu (x : AddCircle (2*Real.pi))))
    (fun θ => by simpa only [Real.norm_eq_abs] using hP θ)
  have h1lip := normed_circle_lipschitz_of_derivative_bound
    (cartesianCircleTraceFirst u base r) (cartesianCircleTraceSecond u base r)
    (fun x => cartesianCircleTrace_first_hasDerivAt (hu (x : AddCircle (2*Real.pi))))
    (fun θ => by simpa only [Real.norm_eq_abs] using hQ θ)
  let F : C(AddCircle (2*Real.pi),ℝ) := ⟨fun θ => u (cartesianCircleTracePoint base r θ),
    (LipschitzWith.of_dist_le_mul (K := ⟨G*|r|,by positivity⟩)
      (fun θ φ => by simpa only [dist_eq_norm,NNReal.coe_mk] using! h0lip θ φ)).continuous⟩
  let P : C(AddCircle (2*Real.pi),ℝ) := ⟨cartesianCircleTraceFirst u base r,
    (LipschitzWith.of_dist_le_mul (K := ⟨H*|r|^2+G*|r|,by positivity⟩)
      (fun θ φ => by simpa only [dist_eq_norm,NNReal.coe_mk] using! h1lip θ φ)).continuous⟩
  let B := (K+7*H)*|r|^2+5*G*|r|
  have hB : 0≤B := by dsimp [B]; positivity
  have hb := cartesianCircleTraceSecond_holder hα1 hK hu hH hG hh
  have hc : Continuous (cartesianCircleTraceSecond u base r) :=
    (holderWith_of_real_bound _ hb : HolderWith ⟨B,hB⟩ α _).continuous (by exact_mod_cast hα)
  let Q : AddCircle (2*Real.pi) →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
    (cartesianCircleTraceSecond u base r) hc (H*|r|^2+G*|r|)
    (fun θ => by simpa only [Real.norm_eq_abs] using hQ θ)
  let q : Source (AddCircle (2*Real.pi)) α := ofBounded Q B hb
  let J := circleC2JetOfFunctions F P q
    (fun x => cartesianCircleTrace_value_hasDerivAt (hu (x : AddCircle (2*Real.pi))))
    (fun x => cartesianCircleTrace_first_hasDerivAt (hu (x : AddCircle (2*Real.pi))))
  refine ⟨J,fun _ => rfl,fun _ => rfl,fun _ => rfl,?_⟩
  have hFn : ‖F‖≤V := (ContinuousMap.norm_le F hV0).2 (fun θ => by
    simpa only [F,ContinuousMap.coe_mk,Real.norm_eq_abs] using! hV θ)
  have hPn : ‖P‖≤G*|r| := (ContinuousMap.norm_le P (by positivity)).2 (fun θ => by
    simpa only [P,ContinuousMap.coe_mk,Real.norm_eq_abs] using! hP θ)
  have hqn : ‖q‖≤max (H*|r|^2+G*|r|) B :=
    (norm_ofBounded_le Q hB hb).trans
      (max_le_max (BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ (by positivity) _) le_rfl)
  change max ‖F‖ (max ‖P‖ ‖q‖)≤_
  exact max_le_max hFn (max_le_max hPn hqn)

end Steklov.Realization.Analytic
