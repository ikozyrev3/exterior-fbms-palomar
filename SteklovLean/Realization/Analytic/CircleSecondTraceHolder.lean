module

public import SteklovLean.Realization.Analytic.CartesianCircleDifferentialTrace

@[expose] public section

/-! Actual Hessian/gradient circle products have quantitative Holder
control, including BOTH velocity changes and circle acceleration. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck
local instance localInstance_83781466_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩

theorem norm_bilinear_diagonal_sub_le (H J : (ℝ×ℝ)→L[ℝ](ℝ×ℝ)→L[ℝ]ℝ) (v w : ℝ×ℝ) :
    ‖H v v-J w w‖≤‖H-J‖*‖v‖^2+‖J‖*‖v-w‖*(‖v‖+‖w‖) := by
  have he : H v v-J w w=(H-J) v v+J (v-w) v+J w (v-w) := by
    simp only [ContinuousLinearMap.sub_apply,map_sub]
    ring
  rw [he]
  calc
    _ ≤ ‖(H-J) v v‖+‖J (v-w) v‖+‖J w (v-w)‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ ‖H-J‖*‖v‖*‖v‖+‖J‖*‖v-w‖*‖v‖+‖J‖*‖w‖*‖v-w‖ :=
      add_le_add (add_le_add ((H-J).le_opNorm₂ _ _) (J.le_opNorm₂ _ _)) (J.le_opNorm₂ _ _)
    _ = _ := by ring

theorem norm_linear_apply_sub_le (D E : (ℝ×ℝ)→L[ℝ]ℝ) (a b : ℝ×ℝ) :
    ‖D a-E b‖≤‖D-E‖*‖a‖+‖E‖*‖a-b‖ := by
  have he : D a-E b=(D-E) a+E (a-b) := by simp only [ContinuousLinearMap.sub_apply,map_sub]; ring
  rw [he]
  exact (norm_add_le _ _).trans (add_le_add ((D-E).le_opNorm _) (E.le_opNorm _))

theorem cartesianCircleTraceAcceleration_hasDerivAt (r x : ℝ) :
    HasDerivAt (fun y : ℝ => cartesianCircleTraceAcceleration r (y : AddCircle (2*Real.pi)))
      (-cartesianCircleTraceVelocity r (x : AddCircle (2*Real.pi))) x := by
  have h := ((Real.hasDerivAt_cos x).const_mul (-r)).prodMk ((Real.hasDerivAt_sin x).const_mul (-r))
  convert! h using 1 <;>
    simp only [cartesianCircleTraceAcceleration_real,cartesianCircleTraceVelocity_real,realPolarAngular,
      Prod.neg_mk,neg_mul,mul_neg,neg_neg]

theorem cartesianCircleTraceVelocity_holder {α : ℝ≥0} (hα1 : (α : ℝ)≤1)
    (r : ℝ) (θ φ : AddCircle (2*Real.pi)) :
    ‖cartesianCircleTraceVelocity r θ-cartesianCircleTraceVelocity r φ‖≤
      (3*|r|)*dist θ φ^(α : ℝ) := by
  have hl := normed_circle_lipschitz_of_derivative_bound (cartesianCircleTraceVelocity r)
    (cartesianCircleTraceAcceleration r) (cartesianCircleTraceVelocity_hasDerivAt r)
    (norm_cartesianCircleTraceAcceleration_le r)
  have h := normed_bounded_lipschitz_holder hα1 (cartesianCircleTraceVelocity r) (abs_nonneg r) (abs_nonneg r)
    (norm_cartesianCircleTraceVelocity_le r) hl θ φ
  exact h.trans_eq (by ring)

theorem cartesianCircleTraceAcceleration_holder {α : ℝ≥0} (hα1 : (α : ℝ)≤1)
    (r : ℝ) (θ φ : AddCircle (2*Real.pi)) :
    ‖cartesianCircleTraceAcceleration r θ-cartesianCircleTraceAcceleration r φ‖≤
      (3*|r|)*dist θ φ^(α : ℝ) := by
  have hl := normed_circle_lipschitz_of_derivative_bound (cartesianCircleTraceAcceleration r)
    (fun ψ => -cartesianCircleTraceVelocity r ψ) (cartesianCircleTraceAcceleration_hasDerivAt r)
    (fun ψ => by simpa only [norm_neg] using norm_cartesianCircleTraceVelocity_le r ψ)
  have h := normed_bounded_lipschitz_holder hα1 (cartesianCircleTraceAcceleration r) (abs_nonneg r) (abs_nonneg r)
    (norm_cartesianCircleTraceAcceleration_le r) hl θ φ
  exact h.trans_eq (by ring)

theorem cartesianCircleTraceSecond_norm_bound {u : (ℝ×ℝ)→ℝ} {base : ℝ×ℝ} {r H G : ℝ}
    (hH : ∀ θ, ‖fderiv ℝ (fderiv ℝ u) (cartesianCircleTracePoint base r θ)‖≤H)
    (hG : ∀ θ, ‖fderiv ℝ u (cartesianCircleTracePoint base r θ)‖≤G) (θ : AddCircle (2*Real.pi)) :
    |cartesianCircleTraceSecond u base r θ|≤H*|r|^2+G*|r| := by
  have hHt := hH θ
  have hGt := hG θ
  have hH0 := (norm_nonneg _).trans (hH θ)
  have hG0 := (norm_nonneg _).trans (hG θ)
  have hv := norm_cartesianCircleTraceVelocity_le r θ
  have ha := norm_cartesianCircleTraceAcceleration_le r θ
  unfold cartesianCircleTraceSecond
  rw [← Real.norm_eq_abs]
  calc
    _ ≤ ‖fderiv ℝ (fderiv ℝ u) (cartesianCircleTracePoint base r θ)
        (cartesianCircleTraceVelocity r θ) (cartesianCircleTraceVelocity r θ)‖+
        ‖fderiv ℝ u (cartesianCircleTracePoint base r θ) (cartesianCircleTraceAcceleration r θ)‖ := norm_add_le _ _
    _ ≤ ‖fderiv ℝ (fderiv ℝ u) (cartesianCircleTracePoint base r θ)‖*‖cartesianCircleTraceVelocity r θ‖*‖cartesianCircleTraceVelocity r θ‖+
        ‖fderiv ℝ u (cartesianCircleTracePoint base r θ)‖*‖cartesianCircleTraceAcceleration r θ‖ :=
      add_le_add (ContinuousLinearMap.le_opNorm₂ _ _ _) (ContinuousLinearMap.le_opNorm _ _)
    _ ≤ H*|r| *|r|+G*|r| := by gcongr
    _ = _ := by ring

theorem cartesianCircleTraceSecond_holder {u : (ℝ×ℝ)→ℝ} {base : ℝ×ℝ} {r H G K : ℝ} {α : ℝ≥0}
    (hα1 : (α : ℝ)≤1) (hK : 0≤K)
    (hu : ∀ θ, ContDiffAt ℝ 2 u (cartesianCircleTracePoint base r θ))
    (hH : ∀ θ, ‖fderiv ℝ (fderiv ℝ u) (cartesianCircleTracePoint base r θ)‖≤H)
    (hG : ∀ θ, ‖fderiv ℝ u (cartesianCircleTracePoint base r θ)‖≤G)
    (hh : ∀ θ φ, ‖fderiv ℝ (fderiv ℝ u) (cartesianCircleTracePoint base r θ)-
      fderiv ℝ (fderiv ℝ u) (cartesianCircleTracePoint base r φ)‖≤K*dist θ φ^(α : ℝ))
    (θ φ : AddCircle (2*Real.pi)) :
    |cartesianCircleTraceSecond u base r θ-cartesianCircleTraceSecond u base r φ|≤
      ((K+7*H)*|r|^2+5*G*|r|)*dist θ φ^(α : ℝ) := by
  have hHt := hH φ
  have hGt := hG φ
  have hH0 := (norm_nonneg _).trans (hH φ)
  have hG0 := (norm_nonneg _).trans (hG φ)
  have hvθ := norm_cartesianCircleTraceVelocity_le r θ
  have hvφ := norm_cartesianCircleTraceVelocity_le r φ
  have haθ := norm_cartesianCircleTraceAcceleration_le r θ
  have hvd := cartesianCircleTraceVelocity_holder hα1 r θ φ
  have had := cartesianCircleTraceAcceleration_holder hα1 r θ φ
  have hhd := hh θ φ
  have hgd := cartesianCircleTrace_gradient_holder hα1 hu hH hG θ φ
  have hb := norm_bilinear_diagonal_sub_le
    (fderiv ℝ (fderiv ℝ u) (cartesianCircleTracePoint base r θ))
    (fderiv ℝ (fderiv ℝ u) (cartesianCircleTracePoint base r φ))
    (cartesianCircleTraceVelocity r θ) (cartesianCircleTraceVelocity r φ)
  have hl := norm_linear_apply_sub_le
    (fderiv ℝ u (cartesianCircleTracePoint base r θ)) (fderiv ℝ u (cartesianCircleTracePoint base r φ))
    (cartesianCircleTraceAcceleration r θ) (cartesianCircleTraceAcceleration r φ)
  have hb' : ‖fderiv ℝ (fderiv ℝ u) (cartesianCircleTracePoint base r θ)
        (cartesianCircleTraceVelocity r θ) (cartesianCircleTraceVelocity r θ)-
      fderiv ℝ (fderiv ℝ u) (cartesianCircleTracePoint base r φ)
        (cartesianCircleTraceVelocity r φ) (cartesianCircleTraceVelocity r φ)‖≤
      (K*dist θ φ^(α : ℝ))*|r|^2+H*((3*|r|)*dist θ φ^(α : ℝ))*(|r|+|r|) := by
    apply hb.trans
    gcongr
  have hl' : ‖fderiv ℝ u (cartesianCircleTracePoint base r θ) (cartesianCircleTraceAcceleration r θ)-
      fderiv ℝ u (cartesianCircleTracePoint base r φ) (cartesianCircleTraceAcceleration r φ)‖≤
      ((2*G+H*|r|)*dist θ φ^(α : ℝ))*|r|+G*((3*|r|)*dist θ φ^(α : ℝ)) := by
    apply hl.trans
    gcongr
  have he : cartesianCircleTraceSecond u base r θ-cartesianCircleTraceSecond u base r φ=
      (fderiv ℝ (fderiv ℝ u) (cartesianCircleTracePoint base r θ)
        (cartesianCircleTraceVelocity r θ) (cartesianCircleTraceVelocity r θ)-
       fderiv ℝ (fderiv ℝ u) (cartesianCircleTracePoint base r φ)
        (cartesianCircleTraceVelocity r φ) (cartesianCircleTraceVelocity r φ))+
      (fderiv ℝ u (cartesianCircleTracePoint base r θ) (cartesianCircleTraceAcceleration r θ)-
       fderiv ℝ u (cartesianCircleTracePoint base r φ) (cartesianCircleTraceAcceleration r φ)) := by
    unfold cartesianCircleTraceSecond
    ring
  rw [he,← Real.norm_eq_abs]
  exact (norm_add_le _ _).trans ((add_le_add hb' hl').trans_eq (by ring))

end Steklov.Realization.Analytic
