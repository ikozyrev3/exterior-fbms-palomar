module

public import SteklovLean.Realization.Analytic.NeckFiniteFlatGreen
public import SteklovLean.Realization.Analytic.NeckGlobalMomentFlatGreen
public import SteklovLean.Realization.Analytic.NeckHigherFlatSource
public import SteklovLean.Realization.Analytic.NeckSeparatedWeak

@[expose] public section

/-! The actual original higher height has precisely the corrected flat Green moments. -/
noncomputable section
open scoped NNReal BoundedContinuousFunction
namespace Steklov.Realization.Analytic.Neck
open Holder Set
local instance localInstance_36e08841_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

def higherFlatMomentSource {S : ℝ} (hS : 1 ≤ S) {α : ℝ≥0}
    (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) ≤ 1) (q : AngularSource S α)
    (sine : Bool) (n : ℕ) : ℝ →ᵇ ℝ :=
  globalSourceMomentBounded
    (neckGlobalSourceExtensionCLM (show 0 ≤ S by linarith) α (higherAngularFlatSource hS hα0 hα1 q))
    sine (n : ℤ)

theorem higherFlatMomentSource_value {S : ℝ} (hS : 1 ≤ S) {α : ℝ≥0}
    (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) ≤ 1) (q : AngularSource S α)
    (sine : Bool) (k : ℕ) (s : Icc (-S) S) :
    higherFlatMomentSource hS hα0 hα1 q sine (k+2) s.val =
      values (angularSourceCoefficient q sine (k+2)) s / 2 -
        2*neckPotential s.val*(angularParticularMode (show 0 ≤ S by linarith) q sine (k+2) s.val/2) := by
  have hSpos : 0 < S := by linarith
  let F : C(AddCircle (2*Real.pi),ℝ) := ⟨fun θ => angularHighSource q (s,θ),
    (continuous_angularHighSource q).comp (continuous_const.prodMk continuous_id)⟩
  let U : C(AddCircle (2*Real.pi),ℝ) := ⟨fun θ => higherAngularSum hSpos.le q (s,θ),
    (continuous_higherAngularSum hSpos q).comp (continuous_const.prodMk continuous_id)⟩
  have he : globalSourceAngularSlice
      (neckGlobalSourceExtensionCLM (show 0 ≤ S by linarith) α (higherAngularFlatSource hS hα0 hα1 q)) s.val =
      F-(2*neckPotential s.val) • U := by
    ext θ
    change values (neckGlobalSourceExtensionCLM (show 0 ≤ S by linarith) α
      (higherAngularFlatSource hS hα0 hα1 q)) (s.val,θ) = _
    rw [neckGlobalSourceExtensionCLM_on_neck _ α _ (s,θ),higherAngularFlatSource_values]
    rfl
  unfold higherFlatMomentSource
  rw [globalSourceMomentBounded_value,he,map_sub,map_smul]
  change angularMoment (2*Real.pi) (fun θ => angularHighSource q (s,θ)) sine ((k+2 : ℕ) : ℤ) -
    (2*neckPotential s.val)*angularMoment (2*Real.pi) (fun θ => higherAngularSum hSpos.le q (s,θ)) sine ((k+2 : ℕ) : ℤ) = _
  rw [angularHighSource_moment,sourceAngularMoment_eq,higherAngularMoment_eq hSpos]

theorem angularParticularMode_eq_finiteFlatGreen {S : ℝ} (hS : 1 ≤ S) {α : ℝ≥0}
    (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) ≤ 1) (q : AngularSource S α)
    (sine : Bool) (k : ℕ) (s : ℝ) (hs : s ∈ Icc (-S) S) :
    angularParticularMode (show 0 ≤ S by linarith) q sine (k+2) s/2 =
      finiteFlatGreen ((k+2 : ℕ) : ℝ) S (higherFlatMomentSource hS hα0 hα1 q sine (k+2)) s := by
  have hSpos : 0 < S := by linarith
  have hu := angularParticularMode_c2 hSpos.le q sine (k+2) (by omega)
  have hd : deriv (fun t => angularParticularMode hSpos.le q sine (k+2) t/2) =
      fun t => deriv (angularParticularMode hSpos.le q sine (k+2)) t/2 :=
    funext fun t => ((hu.differentiable (by norm_num) t).hasDerivAt.div_const 2).deriv
  apply finiteFlatGreen_unique (by positivity) hSpos _ (hu.div_const 2) _ _ _ s hs
  · intro t ht
    have ht' : t ∈ Icc (-S) S := ⟨ht.1.le,ht.2.le⟩
    have heq := angularParticularMode_equation hSpos.le q sine (k+2) (by omega) ⟨t,ht'⟩
    rw [hd,((hu.differentiable_deriv_two t).hasDerivAt.div_const 2).deriv]
    rw [higherFlatMomentSource_value hS hα0 hα1 q sine k ⟨t,ht'⟩]
    dsimp [modeJacobi] at heq
    dsimp only
    linarith only [heq]
  · rw [(angularParticularMode_boundary hSpos q sine (k+2) (by omega)).1,zero_div]
  · rw [(angularParticularMode_boundary hSpos q sine (k+2) (by omega)).2,zero_div]


end Steklov.Realization.Analytic.Neck
