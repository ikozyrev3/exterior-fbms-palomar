module

public import SteklovLean.Realization.Analytic.FilledHigherDerivativeBounds
public import SteklovLean.Realization.Analytic.FilledHigherPositiveBounds

@[expose] public section

/-! Actual scalar higher Green derivatives and Robin regularity for all
positive c, retaining the original frequency-uniform constants. -/
noncomputable section
namespace Steklov.Realization.Analytic
open Set MeasureTheory Neck

theorem filledModeRobin_robin_positive {k c d a : ℝ} (hk : 1≤k) (hc : 0<c) (hcritical : d=1-2*c^2)
    (hw : zeroField a=c) :
    filledModeRobinDerivative k c d a a-c*filledModeRobin k c d a a=0 := by
  have hg := filledModeGrowing_robin hw hcritical k
  have hy := filledModeDecaying_robin hw hcritical k
  rw [(hasDerivAt_filledModeDecaying k a a).deriv] at hy
  have hp := (filledModeDenominator_pos_of_critical hk hc hcritical).ne'
  unfold filledModeRobinDerivative filledModeRobin
  calc
    _ = (filledModeGrowingDerivative k a a-c*filledModeGrowing k a a)+
      filledModeReflection k c d*(filledModeDecayingDerivative k a a-c*filledModeDecaying k a a) := by ring
    _ = 0 := by rw [hg,hy]; unfold filledModeReflection; field_simp; ring

theorem filledHigherPrimitiveSolution_robin_positive {k c d a : ℝ} (hk : 2≤k) (hc : 0<c) (hcritical : d=1-2*c^2)
    (hw : zeroField a=c) (J : ℝ)
    {q : ℝ → ℝ} (hq : Continuous q) :
    deriv (filledHigherPrimitiveSolution k c d a J q) a-c*filledHigherPrimitiveSolution k c d a J q a=0 := by
  rw [(hasDerivAt_filledHigherPrimitiveSolution k c d a J hq a).deriv]
  unfold filledHigherPrimitiveDerivative filledHigherPrimitiveSolution
  simp only [intervalIntegral.integral_same,mul_zero,zero_add,sub_zero]
  calc
    _ = -(filledModeRobinDerivative k c d a a-c*filledModeRobin k c d a a)*J/(2*k*(k^2-1)) := by ring
    _ = 0 := by rw [filledModeRobin_robin_positive (by linarith : 1≤k) hc hcritical hw]; simp

theorem filledHigherPotential_eq_primitive_of_decay_positive {k c d δ A a t : ℝ}
    (hk : 2≤k) (hc : 0<c) (hcritical : d=1-2*c^2) (hδ : 0≤δ) (hδk : δ<k) (hA : 0≤A)
    (htt : a≤t) {q : ℝ → ℝ} (hq : Continuous q)
    (hdecay : ∀ s : ℝ, a≤s → |q s|≤A*Real.exp (-δ*s)) :
    filledHigherPotential k c d a q t=
      filledHigherPrimitiveSolution k c d a (∫ s : ℝ in Ioi a, filledModeDecaying k a s*q s) q t :=
  filledHigherPotential_eq_primitive htt
    (filledHigherPotential_positive_weighted_bound hk hc hcritical hδ hδk hA htt hq hdecay).1
    (integrable_filledModeDecaying_source hk hδ hA hq hdecay)


theorem hasDerivWithinAt_filledHigherPotential_robin_positive {k c d δ A a : ℝ}
    (hk : 2≤k) (hc : 0<c) (hcritical : d=1-2*c^2) (hδ : 0≤δ) (hδk : δ<k) (hA : 0≤A)
    (hw : zeroField a=c)
    {q : ℝ → ℝ} (hq : Continuous q)
    (hdecay : ∀ s : ℝ, a≤s → |q s|≤A*Real.exp (-δ*s)) :
    HasDerivWithinAt (filledHigherPotential k c d a q)
      (c*filledHigherPotential k c d a q a) (Ici a) a := by
  let J := ∫ s : ℝ in Ioi a, filledModeDecaying k a s*q s
  apply ((hasDerivAt_filledHigherPrimitiveSolution k c d a J hq a).hasDerivWithinAt.congr
    (fun r hr => filledHigherPotential_eq_primitive_of_decay_positive hk hc hcritical hδ hδk hA hr hq hdecay)
    (filledHigherPotential_eq_primitive_of_decay_positive hk hc hcritical hδ hδk hA le_rfl hq hdecay)).congr_deriv
  rw [filledHigherPotential_eq_primitive_of_decay_positive hk hc hcritical hδ hδk hA le_rfl hq hdecay]
  have hr := filledHigherPrimitiveSolution_robin_positive hk hc hcritical hw J hq
  rw [(hasDerivAt_filledHigherPrimitiveSolution k c d a J hq a).deriv] at hr
  linarith only [hr]

theorem hasDerivWithinAt_filledHigherPotential_positive {k c d δ A a t : ℝ}
    (hk : 2≤k) (hc : 0<c) (hcritical : d=1-2*c^2) (hδ : 0≤δ) (hδk : δ<k) (hA : 0≤A)
    (htt : a≤t) {q : ℝ → ℝ} (hq : Continuous q)
    (hdecay : ∀ s : ℝ, a≤s → |q s|≤A*Real.exp (-δ*s)) :
    HasDerivWithinAt (filledHigherPotential k c d a q)
      (filledHigherPotentialDerivative k c d a q t) (Ici a) t := by
  apply (hasDerivAt_filledHigherPrimitiveSolution k c d a _ hq t).hasDerivWithinAt.congr
  · intro r hr
    exact filledHigherPotential_eq_primitive_of_decay_positive hk hc hcritical hδ hδk hA hr hq hdecay
  · exact filledHigherPotential_eq_primitive_of_decay_positive hk hc hcritical hδ hδk hA htt hq hdecay

theorem hasDerivWithinAt_filledHigherPotentialDerivative_positive {k c d δ A a t : ℝ}
    (hk : 2≤k) (hc : 0<c) (hcritical : d=1-2*c^2) (hδ : 0≤δ) (hδk : δ<k) (hA : 0≤A)
    (htt : a≤t) {q : ℝ → ℝ} (hq : Continuous q)
    (hdecay : ∀ s : ℝ, a≤s → |q s|≤A*Real.exp (-δ*s)) :
    HasDerivWithinAt (filledHigherPotentialDerivative k c d a q)
      (q t+(k^2-2*neckPotential t)*filledHigherPotential k c d a q t) (Ici a) t := by
  rw [filledHigherPotential_eq_primitive_of_decay_positive hk hc hcritical hδ hδk hA htt hq hdecay]
  exact (hasDerivAt_filledHigherPrimitiveDerivative hk c d a _ hq t).hasDerivWithinAt

theorem filledHigherPotential_weighted_frequency_bound_positive {k c d δ A a t : ℝ}
    (hk : 2≤k) (hc : 0<c) (hcritical : d=1-2*c^2) (hδ : 0≤δ) (hδ1 : δ≤1) (hA : 0≤A)
    (htt : a≤t) {q : ℝ → ℝ} (hq : Continuous q)
    (hdecay : ∀ s : ℝ, a≤s → |q s|≤A*Real.exp (-δ*s)) :
    Real.exp (δ*t)*|filledHigherPotential k c d a q t|≤16*A/k^2 := by
  have hk0 : 0<k := by linarith
  have hβ : 0<k-δ := by linarith
  have hu := (filledHigherPotential_positive_weighted_bound hk hc hcritical hδ (by linarith) hA htt hq hdecay).2
  have hmul := (le_div_iff₀ (mul_pos hk0 hβ)).mp hu
  have hden : k^2≤2*(k*(k-δ)) := by nlinarith only [hk,hδ1,mul_nonneg hk0.le (sub_nonneg.mpr hδ1)]
  apply (le_div_iff₀ (sq_pos_of_pos hk0)).mpr
  have h := mul_le_mul_of_nonneg_left hden
    (show 0≤Real.exp (δ*t)*|filledHigherPotential k c d a q t| by positivity)
  nlinarith only [h,hmul]

theorem filledHigherPotential_second_weighted_bound_positive {k c d δ A a t : ℝ}
    (hk : 2≤k) (hc : 0<c) (hcritical : d=1-2*c^2) (hδ : 0≤δ) (hδ1 : δ≤1) (hA : 0≤A)
    (htt : a≤t) {q : ℝ → ℝ} (hq : Continuous q)
    (hdecay : ∀ s : ℝ, a≤s → |q s|≤A*Real.exp (-δ*s)) :
    Real.exp (δ*t)*|q t+(k^2-2*neckPotential t)*filledHigherPotential k c d a q t|≤17*A := by
  have hu := filledHigherPotential_weighted_frequency_bound_positive hk hc hcritical hδ hδ1 hA htt hq hdecay
  have hu' := (le_div_iff₀ (sq_pos_of_pos (show 0<k by linarith))).mp hu
  have hp0 : 0≤neckPotential t := by unfold neckPotential zeroField; linarith [Real.tanh_sq_lt_one t]
  have hp1 : neckPotential t≤1 := by unfold neckPotential; nlinarith only [sq_nonneg (zeroField t)]
  have hcoef : |k^2-2*neckPotential t|≤k^2 := by
    rw [abs_of_nonneg (by nlinarith only [hk,hp1,sq_nonneg (k-2)])]
    linarith only [hp0]
  have hq' := mul_le_mul_of_nonneg_left (hdecay t htt) (Real.exp_pos (δ*t)).le
  have he : Real.exp (δ*t)*Real.exp (-δ*t)=1 := by
    rw [← Real.exp_add,show δ*t+(-δ*t)=0 by ring,Real.exp_zero]
  have hqs : Real.exp (δ*t)*|q t|≤A := by
    calc
      _ ≤ Real.exp (δ*t)*(A*Real.exp (-δ*t)) := hq'
      _ = (Real.exp (δ*t)*Real.exp (-δ*t))*A := by ring
      _ = _ := by rw [he,one_mul]
  have hm := mul_le_mul_of_nonneg_right hcoef
    (show 0≤Real.exp (δ*t)*|filledHigherPotential k c d a q t| by positivity)
  have h := mul_le_mul_of_nonneg_left
    (abs_add_le (q t) ((k^2-2*neckPotential t)*filledHigherPotential k c d a q t)) (Real.exp_pos (δ*t)).le
  rw [abs_mul] at h
  nlinarith only [h,hm,hqs,hu']

theorem filledHigherPotential_first_weighted_bound_positive {k c d δ A a t : ℝ}
    (hk : 2≤k) (hc : 0<c) (hcritical : d=1-2*c^2) (hδ : 0≤δ) (hδ1 : δ≤1) (hA : 0≤A)
    (htt : a≤t) {q : ℝ → ℝ} (hq : Continuous q)
    (hdecay : ∀ s : ℝ, a≤s → |q s|≤A*Real.exp (-δ*s)) :
    Real.exp (δ*t)*|filledHigherPotentialDerivative k c d a q t|≤49*A/k := by
  have hk0 : 0<k := by linarith
  have hδk : δ<k := by linarith
  let J := ∫ s : ℝ in Ioi a, filledModeDecaying k a s*q s
  let f := filledHigherPrimitiveSolution k c d a J q
  let g := filledHigherPrimitiveDerivative k c d a J q
  have heq (x : ℝ) (hx : a≤x) : filledHigherPotential k c d a q x=f x :=
    filledHigherPotential_eq_primitive_of_decay_positive hk hc hcritical hδ hδk hA hx hq hdecay
  have hv (x : ℝ) (hx : t≤x) : |f x|≤(16*A/k^2)*Real.exp (-δ*t) := by
    have h := filledHigherPotential_weighted_frequency_bound_positive hk hc hcritical hδ hδ1 hA (htt.trans hx) hq hdecay
    rw [heq x (htt.trans hx)] at h
    exact abs_le_exp_of_weighted_bound hδ (by positivity) hx h
  have hs (x : ℝ) (hx : x∈Icc t (t+1/k)) :
      |q x+(k^2-2*neckPotential x)*f x|≤(17*A)*Real.exp (-δ*t) := by
    have h := filledHigherPotential_second_weighted_bound_positive hk hc hcritical hδ hδ1 hA (htt.trans hx.1) hq hdecay
    rw [heq x (htt.trans hx.1)] at h
    exact abs_le_exp_of_weighted_bound hδ (by positivity) hx.1 h
  have h := interval_first_derivative_bound (l := 1/k) (C := 0)
    (E := (16*A/k^2)*Real.exp (-δ*t)) (M := (17*A)*Real.exp (-δ*t))
    (by positivity) (by positivity)
    (fun x _ => hasDerivAt_filledHigherPrimitiveSolution k c d a J hq x)
    (fun x _ => hasDerivAt_filledHigherPrimitiveDerivative hk c d a J hq x)
    (by simpa only [sub_zero] using hv t le_rfl)
    (by simpa only [sub_zero] using hv (t+1/k) (by linarith [one_div_pos.mpr hk0])) hs
  have hg : |filledHigherPotentialDerivative k c d a q t|≤(49*A/k)*Real.exp (-δ*t) := by
    change |g t|≤_
    refine h.trans_eq ?_
    field_simp
    ring
  have he : Real.exp (δ*t)*Real.exp (-δ*t)=1 := by
    rw [← Real.exp_add,show δ*t+(-δ*t)=0 by ring,Real.exp_zero]
  calc
    _ ≤ Real.exp (δ*t)*((49*A/k)*Real.exp (-δ*t)) :=
      mul_le_mul_of_nonneg_left hg (Real.exp_pos (δ*t)).le
    _ = (Real.exp (δ*t)*Real.exp (-δ*t))*(49*A/k) := by ring
    _ = _ := by rw [he,one_mul]


end Steklov.Realization.Analytic
