module

public import SteklovLean.Realization.Analytic.Holder.CircleContinuousPrimitive
public import SteklovLean.Realization.Analytic.NeckContinuousMoments

@[expose] public section

/-! The actual periodic primitive normalized by its genuine Haar mean. -/
noncomputable section
namespace Steklov.Realization.Analytic.Holder
open MeasureTheory
local instance localInstance_8fe34210_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩

def zeroMeanCirclePrimitive (F : C(AddCircle (2*Real.pi),ℝ))
    (hF : (∫ θ, F θ ∂AddCircle.haarAddCircle)=0) : C(AddCircle (2*Real.pi),ℝ) :=
  circleContinuousPrimitive F hF-ContinuousMap.const _
    (∫ θ, circleContinuousPrimitive F hF θ ∂AddCircle.haarAddCircle)

theorem zeroMeanCirclePrimitive_mean (F : C(AddCircle (2*Real.pi),ℝ))
    (hF : (∫ θ, F θ ∂AddCircle.haarAddCircle)=0) :
    (∫ θ, zeroMeanCirclePrimitive F hF θ ∂AddCircle.haarAddCircle)=0 := by
  let P := circleContinuousPrimitive F hF
  have hp : Integrable P AddCircle.haarAddCircle :=
    P.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  change (∫ θ, P θ-(∫ φ, P φ ∂AddCircle.haarAddCircle) ∂AddCircle.haarAddCircle)=0
  rw [integral_sub hp (integrable_const _)]
  simp

theorem hasDerivAt_zeroMeanCirclePrimitive (F : C(AddCircle (2*Real.pi),ℝ))
    (hF : (∫ θ, F θ ∂AddCircle.haarAddCircle)=0) (x : ℝ) :
    HasDerivAt (fun t : ℝ => zeroMeanCirclePrimitive F hF (t : AddCircle (2*Real.pi)))
      (F (x : AddCircle (2*Real.pi))) x :=
  (hasDerivAt_circleContinuousPrimitive F hF x).sub_const _

theorem norm_zeroMeanCirclePrimitive_le (F : C(AddCircle (2*Real.pi),ℝ))
    (hF : (∫ θ, F θ ∂AddCircle.haarAddCircle)=0) :
    ‖zeroMeanCirclePrimitive F hF‖≤(4*Real.pi)*‖F‖ := by
  let P := circleContinuousPrimitive F hF
  have hp : ‖P‖≤(2*Real.pi)*‖F‖ := norm_circleContinuousPrimitive_le F hF
  have hm : ‖∫ θ, P θ ∂AddCircle.haarAddCircle‖≤‖P‖ := by
    simpa only [angularMoment,realAngularMode,Bool.false_eq_true,ite_false,
      circleCosine,fourier_zero,Complex.one_re,one_mul] using
      Neck.norm_continuous_angularMoment_le P false 0
  have hc : ‖ContinuousMap.const (AddCircle (2*Real.pi))
      (∫ θ, P θ ∂AddCircle.haarAddCircle)‖≤‖P‖ := by
    exact (ContinuousMap.norm_le _ (norm_nonneg P)).mpr (fun _ => hm)
  exact (norm_sub_le P _).trans (by nlinarith only [hp,hc])

theorem circle_eq_zero_of_derivative_zero_mean_zero (F : C(AddCircle (2*Real.pi),ℝ))
    (hd : ∀ x : ℝ, HasDerivAt (fun t : ℝ => F (t : AddCircle (2*Real.pi))) 0 x)
    (hm : (∫ θ, F θ ∂AddCircle.haarAddCircle)=0) : F=0 := by
  let G := F-ContinuousMap.const _ (F 0)
  have hg : G=0 := circle_eq_zero_of_hasDerivAt_zero G
    (fun x => (hd x).sub_const (F 0)) 0 (sub_self _)
  have he : F=ContinuousMap.const _ (F 0) := sub_eq_zero.mp hg
  have h0 : F 0=0 := by
    have h := hm
    rw [he] at h
    simpa using h
  ext θ
  exact (DFunLike.congr_fun he θ).trans h0

theorem circle_primitive_unique_of_zero_means (F G q : C(AddCircle (2*Real.pi),ℝ))
    (hF : ∀ x : ℝ, HasDerivAt (fun t : ℝ => F (t : AddCircle (2*Real.pi)))
      (q (x : AddCircle (2*Real.pi))) x)
    (hG : ∀ x : ℝ, HasDerivAt (fun t : ℝ => G (t : AddCircle (2*Real.pi)))
      (q (x : AddCircle (2*Real.pi))) x)
    (hmF : (∫ θ, F θ ∂AddCircle.haarAddCircle)=0)
    (hmG : (∫ θ, G θ ∂AddCircle.haarAddCircle)=0) : F=G := by
  apply sub_eq_zero.mp
  apply circle_eq_zero_of_derivative_zero_mean_zero (F-G)
  · intro x
    simpa only [ContinuousMap.sub_apply,sub_self] using! (hF x).sub (hG x)
  · change (∫ θ, F θ-G θ ∂AddCircle.haarAddCircle)=0
    rw [integral_sub
      (F.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (G.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),hmF,hmG]
    ring

theorem zeroMeanCirclePrimitive_add (F G : C(AddCircle (2*Real.pi),ℝ))
    (hF : (∫ θ, F θ ∂AddCircle.haarAddCircle)=0)
    (hG : (∫ θ, G θ ∂AddCircle.haarAddCircle)=0)
    (hFG : (∫ θ, (F+G) θ ∂AddCircle.haarAddCircle)=0) :
    zeroMeanCirclePrimitive (F+G) hFG=zeroMeanCirclePrimitive F hF+zeroMeanCirclePrimitive G hG := by
  apply circle_primitive_unique_of_zero_means _ _ (F+G)
  · exact hasDerivAt_zeroMeanCirclePrimitive (F+G) hFG
  · intro x
    exact (hasDerivAt_zeroMeanCirclePrimitive F hF x).add
      (hasDerivAt_zeroMeanCirclePrimitive G hG x)
  · exact zeroMeanCirclePrimitive_mean (F+G) hFG
  · change (∫ θ, zeroMeanCirclePrimitive F hF θ+zeroMeanCirclePrimitive G hG θ ∂AddCircle.haarAddCircle)=0
    rw [integral_add
      ((zeroMeanCirclePrimitive F hF).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      ((zeroMeanCirclePrimitive G hG).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),
      zeroMeanCirclePrimitive_mean,zeroMeanCirclePrimitive_mean]
    ring

theorem zeroMeanCirclePrimitive_smul (F : C(AddCircle (2*Real.pi),ℝ)) (c : ℝ)
    (hF : (∫ θ, F θ ∂AddCircle.haarAddCircle)=0)
    (hcF : (∫ θ, (c • F) θ ∂AddCircle.haarAddCircle)=0) :
    zeroMeanCirclePrimitive (c • F) hcF=c • zeroMeanCirclePrimitive F hF := by
  apply circle_primitive_unique_of_zero_means _ _ (c • F)
  · exact hasDerivAt_zeroMeanCirclePrimitive (c • F) hcF
  · intro x
    exact (hasDerivAt_zeroMeanCirclePrimitive F hF x).const_mul c
  · exact zeroMeanCirclePrimitive_mean (c • F) hcF
  · change (∫ θ, c*zeroMeanCirclePrimitive F hF θ ∂AddCircle.haarAddCircle)=0
    rw [integral_const_mul,zeroMeanCirclePrimitive_mean,mul_zero]

end Steklov.Realization.Analytic.Holder
