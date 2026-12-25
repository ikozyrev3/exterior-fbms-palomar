module

public import SteklovLean.Realization.Analytic.CircleMixedTraceHolder
public import SteklovLean.Realization.Analytic.Holder.CircleC1Jet
public import SteklovLean.Realization.Analytic.Holder.SourceHolderNorm

@[expose] public section

/-! Genuine compatible C¹,α jets for the actual radial derivative trace.
Both Holder difference quotients and derivative compatibility are constructed. -/
noncomputable section
open scoped NNReal BoundedContinuousFunction
namespace Steklov.Realization.Analytic
open Holder Neck
local instance localInstance_f71e21f4_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩

theorem exists_circleC1Jet_of_derivative_bounds {α : ℝ≥0} (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)≤1)
    (F Q : AddCircle (2*Real.pi)→ℝ) {M N K : ℝ} (hK : 0≤K)
    (hd : ∀ x : ℝ, HasDerivAt (fun y : ℝ => F (y : AddCircle (2*Real.pi))) (Q (x : AddCircle (2*Real.pi))) x)
    (hF : ∀ θ, |F θ|≤M) (hQ : ∀ θ, |Q θ|≤N)
    (hh : ∀ θ φ, |Q θ-Q φ|≤K*dist θ φ^(α : ℝ)) :
    ∃ J : CircleC1Jet α,
      (∀ θ, values J.val.1 θ=F θ) ∧ (∀ θ, values J.val.2 θ=Q θ) ∧
      ‖J‖≤max (max M (2*M+N)) (max N K) := by
  have hM : 0≤M := (abs_nonneg _).trans (hF 0)
  have hN : 0≤N := (abs_nonneg _).trans (hQ 0)
  have hl := normed_circle_lipschitz_of_derivative_bound F Q hd
    (fun θ => by simpa only [Real.norm_eq_abs] using hQ θ)
  have hf : ∀ θ φ, |F θ-F φ|≤(2*M+N)*dist θ φ^(α : ℝ) := by
    intro θ φ
    simpa only [Real.norm_eq_abs] using normed_bounded_lipschitz_holder hα1 F hM hN
      (fun ψ => by simpa only [Real.norm_eq_abs] using hF ψ) hl θ φ
  have hA : 0≤2*M+N := by positivity
  have hcF : Continuous F := (holderWith_of_real_bound F hf : HolderWith ⟨2*M+N,hA⟩ α F).continuous
    (by exact_mod_cast hα)
  have hcQ : Continuous Q := (holderWith_of_real_bound Q hh : HolderWith ⟨K,hK⟩ α Q).continuous
    (by exact_mod_cast hα)
  let fb : AddCircle (2*Real.pi) →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup F hcF M
    (fun θ => by simpa only [Real.norm_eq_abs] using hF θ)
  let qb : AddCircle (2*Real.pi) →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup Q hcQ N
    (fun θ => by simpa only [Real.norm_eq_abs] using hQ θ)
  let f : Source (AddCircle (2*Real.pi)) α := ofBounded fb (2*M+N) hf
  let q : Source (AddCircle (2*Real.pi)) α := ofBounded qb K hh
  let J : CircleC1Jet α := ⟨(f,q),(mem_circleC1JetSubmodule_iff_derivative (f,q)).2 hd⟩
  have hfn : ‖f‖≤max M (2*M+N) := (norm_ofBounded_le fb hA hf).trans
    (max_le_max (BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ hM _) le_rfl)
  have hqn : ‖q‖≤max N K := (norm_ofBounded_le qb hK hh).trans
    (max_le_max (BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ hN _) le_rfl)
  exact ⟨J,fun _ => rfl,fun _ => rfl,max_le_max hfn hqn⟩

theorem exists_cartesianCircleRadialTrace_c1Jet {u : (ℝ×ℝ)→ℝ} {base : ℝ×ℝ}
    {r G H K : ℝ} {α : ℝ≥0} (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)≤1) (hK : 0≤K)
    (hu : ∀ θ, ContDiffAt ℝ 2 u (cartesianCircleTracePoint base r θ))
    (hG : ∀ θ, ‖fderiv ℝ u (cartesianCircleTracePoint base r θ)‖≤G)
    (hH : ∀ θ, ‖fderiv ℝ (fderiv ℝ u) (cartesianCircleTracePoint base r θ)‖≤H)
    (hh : ∀ θ φ, ‖fderiv ℝ (fderiv ℝ u) (cartesianCircleTracePoint base r θ)-
      fderiv ℝ (fderiv ℝ u) (cartesianCircleTracePoint base r φ)‖≤K*dist θ φ^(α : ℝ)) :
    ∃ J : CircleC1Jet α,
      (∀ θ, values J.val.1 θ=cartesianCircleRadialTrace u base r θ) ∧
      (∀ θ, values J.val.2 θ=cartesianCircleMixedTrace u base r θ) ∧
      ‖J‖≤max (max G (2*G+(H*|r|+G))) (max (H*|r|+G) ((K+7*H)*|r|+5*G)) := by
  have hG0 := (norm_nonneg _).trans (hG 0)
  have hH0 := (norm_nonneg _).trans (hH 0)
  exact exists_circleC1Jet_of_derivative_bounds hα hα1
    (cartesianCircleRadialTrace u base r) (cartesianCircleMixedTrace u base r) (by positivity)
    (fun x => cartesianCircleRadialTrace_hasDerivAt (hu (x : AddCircle (2*Real.pi))))
    (cartesianCircleRadialTrace_norm_bound hG) (cartesianCircleMixedTrace_norm_bound hH hG)
    (cartesianCircleMixedTrace_holder hα1 hK hu hH hG hh)

end Steklov.Realization.Analytic
