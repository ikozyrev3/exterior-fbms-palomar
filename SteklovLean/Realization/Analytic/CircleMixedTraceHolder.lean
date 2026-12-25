module

public import SteklovLean.Realization.Analytic.CircleSecondTraceHolder

@[expose] public section

/-! Actual radial trace and its angular derivative, with all-pair Holder control.
No third Cartesian derivative is required. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck
local instance localInstance_4777a6aa_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩

def cartesianCircleRadialDirection (θ : AddCircle (2*Real.pi)) : ℝ×ℝ :=
  cartesianCircleTracePoint 0 1 θ

theorem cartesianCircleRadialDirection_real (x : ℝ) :
    cartesianCircleRadialDirection (x : AddCircle (2*Real.pi))=realPolarRadial x := by
  simp only [cartesianCircleRadialDirection,cartesianCircleTracePoint_real,zero_add,realPolarPoint,
    realPolarRadial,one_mul]

theorem norm_cartesianCircleRadialDirection_le (θ : AddCircle (2*Real.pi)) :
    ‖cartesianCircleRadialDirection θ‖≤1 := by
  obtain ⟨x,rfl⟩ := QuotientAddGroup.mk_surjective θ
  rw [cartesianCircleRadialDirection_real]
  exact norm_realPolarRadial_le x

theorem cartesianCircleRadialDirection_hasDerivAt (x : ℝ) :
    HasDerivAt (fun y : ℝ => cartesianCircleRadialDirection (y : AddCircle (2*Real.pi)))
      (cartesianCircleTraceVelocity 1 (x : AddCircle (2*Real.pi))) x := by
  simpa only [cartesianCircleRadialDirection_real,cartesianCircleTraceVelocity_real] using
    realPolarRadial_hasDerivAt x

theorem cartesianCircleRadialDirection_holder {α : ℝ≥0} (hα1 : (α : ℝ)≤1)
    (θ φ : AddCircle (2*Real.pi)) :
    ‖cartesianCircleRadialDirection θ-cartesianCircleRadialDirection φ‖≤3*dist θ φ^(α : ℝ) := by
  have hl := normed_circle_lipschitz_of_derivative_bound cartesianCircleRadialDirection
    (cartesianCircleTraceVelocity 1) cartesianCircleRadialDirection_hasDerivAt
    (fun ψ => by simpa only [abs_one] using norm_cartesianCircleTraceVelocity_le 1 ψ)
  simpa only [mul_one,show (2 : ℝ)+1=3 by norm_num] using normed_bounded_lipschitz_holder hα1 cartesianCircleRadialDirection
    (by norm_num : (0 : ℝ)≤1) (by norm_num : (0 : ℝ)≤1)
    norm_cartesianCircleRadialDirection_le hl θ φ

def cartesianCircleRadialTrace (u : (ℝ×ℝ)→ℝ) (base : ℝ×ℝ) (r : ℝ)
    (θ : AddCircle (2*Real.pi)) : ℝ :=
  fderiv ℝ u (cartesianCircleTracePoint base r θ) (cartesianCircleRadialDirection θ)

def cartesianCircleMixedTrace (u : (ℝ×ℝ)→ℝ) (base : ℝ×ℝ) (r : ℝ)
    (θ : AddCircle (2*Real.pi)) : ℝ :=
  fderiv ℝ (fderiv ℝ u) (cartesianCircleTracePoint base r θ)
    (cartesianCircleTraceVelocity r θ) (cartesianCircleRadialDirection θ)+
  fderiv ℝ u (cartesianCircleTracePoint base r θ) (cartesianCircleTraceVelocity 1 θ)

theorem cartesianCircleRadialTrace_hasDerivAt {u : (ℝ×ℝ)→ℝ} {base : ℝ×ℝ} {r x : ℝ}
    (hu : ContDiffAt ℝ 2 u (cartesianCircleTracePoint base r (x : AddCircle (2*Real.pi)))) :
    HasDerivAt (fun y : ℝ => cartesianCircleRadialTrace u base r (y : AddCircle (2*Real.pi)))
      (cartesianCircleMixedTrace u base r (x : AddCircle (2*Real.pi))) x :=
  (cartesianCircleTrace_gradient_hasDerivAt hu).clm_apply (cartesianCircleRadialDirection_hasDerivAt x)

theorem cartesianCircleRadialTrace_eq_deriv {u : (ℝ×ℝ)→ℝ} {base : ℝ×ℝ} {r x : ℝ}
    (hu : ContDiffAt ℝ 2 u (cartesianCircleTracePoint base r (x : AddCircle (2*Real.pi)))) :
    cartesianCircleRadialTrace u base r (x : AddCircle (2*Real.pi))=
      deriv (fun s => u (base+realPolarPoint s x)) r := by
  rw [cartesianCircleTracePoint_real] at hu
  have h := (hu.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt r
    ((realPolarPoint_radial_hasDerivAt r x).const_add base)
  simpa only [cartesianCircleTracePoint_real,cartesianCircleRadialTrace,
    cartesianCircleRadialDirection_real] using! h.deriv.symm

theorem norm_bilinear_apply_sub_le (H J : (ℝ×ℝ)→L[ℝ](ℝ×ℝ)→L[ℝ]ℝ) (v w a b : ℝ×ℝ) :
    ‖H v a-J w b‖≤‖H-J‖*‖v‖*‖a‖+‖J‖*‖v-w‖*‖a‖+‖J‖*‖w‖*‖a-b‖ := by
  have he : H v a-J w b=(H-J) v a+J (v-w) a+J w (a-b) := by
    simp only [ContinuousLinearMap.sub_apply,map_sub]
    ring
  rw [he]
  exact ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans
    (add_le_add (add_le_add ((H-J).le_opNorm₂ _ _) (J.le_opNorm₂ _ _)) (J.le_opNorm₂ _ _))

theorem cartesianCircleRadialTrace_norm_bound {u : (ℝ×ℝ)→ℝ} {base : ℝ×ℝ} {r G : ℝ}
    (hG : ∀ θ, ‖fderiv ℝ u (cartesianCircleTracePoint base r θ)‖≤G)
    (θ : AddCircle (2*Real.pi)) : |cartesianCircleRadialTrace u base r θ|≤G := by
  rw [cartesianCircleRadialTrace,← Real.norm_eq_abs]
  exact (ContinuousLinearMap.le_opNorm _ _).trans
    ((mul_le_mul (hG θ) (norm_cartesianCircleRadialDirection_le θ) (norm_nonneg _)
      ((norm_nonneg _).trans (hG θ))).trans_eq (mul_one G))

theorem cartesianCircleMixedTrace_norm_bound {u : (ℝ×ℝ)→ℝ} {base : ℝ×ℝ} {r H G : ℝ}
    (hH : ∀ θ, ‖fderiv ℝ (fderiv ℝ u) (cartesianCircleTracePoint base r θ)‖≤H)
    (hG : ∀ θ, ‖fderiv ℝ u (cartesianCircleTracePoint base r θ)‖≤G)
    (θ : AddCircle (2*Real.pi)) : |cartesianCircleMixedTrace u base r θ|≤H*|r|+G := by
  have hHt := hH θ
  have hGt := hG θ
  have hH0 := (norm_nonneg _).trans hHt
  have hG0 := (norm_nonneg _).trans hGt
  have hv := norm_cartesianCircleTraceVelocity_le r θ
  have hn := norm_cartesianCircleRadialDirection_le θ
  have ht : ‖cartesianCircleTraceVelocity 1 θ‖≤1 := by simpa using norm_cartesianCircleTraceVelocity_le 1 θ
  unfold cartesianCircleMixedTrace
  rw [← Real.norm_eq_abs]
  calc
    _ ≤ ‖fderiv ℝ (fderiv ℝ u) (cartesianCircleTracePoint base r θ)
      (cartesianCircleTraceVelocity r θ) (cartesianCircleRadialDirection θ)‖+
      ‖fderiv ℝ u (cartesianCircleTracePoint base r θ) (cartesianCircleTraceVelocity 1 θ)‖ := norm_add_le _ _
    _ ≤ ‖fderiv ℝ (fderiv ℝ u) (cartesianCircleTracePoint base r θ)‖*‖cartesianCircleTraceVelocity r θ‖*
      ‖cartesianCircleRadialDirection θ‖+‖fderiv ℝ u (cartesianCircleTracePoint base r θ)‖*
      ‖cartesianCircleTraceVelocity 1 θ‖ :=
      add_le_add (ContinuousLinearMap.le_opNorm₂ _ _ _) (ContinuousLinearMap.le_opNorm _ _)
    _ ≤ H*|r| *1+G*1 := by gcongr
    _ = _ := by ring

theorem cartesianCircleMixedTrace_holder {u : (ℝ×ℝ)→ℝ} {base : ℝ×ℝ} {r H G K : ℝ} {α : ℝ≥0}
    (hα1 : (α : ℝ)≤1) (hK : 0≤K)
    (hu : ∀ θ, ContDiffAt ℝ 2 u (cartesianCircleTracePoint base r θ))
    (hH : ∀ θ, ‖fderiv ℝ (fderiv ℝ u) (cartesianCircleTracePoint base r θ)‖≤H)
    (hG : ∀ θ, ‖fderiv ℝ u (cartesianCircleTracePoint base r θ)‖≤G)
    (hh : ∀ θ φ, ‖fderiv ℝ (fderiv ℝ u) (cartesianCircleTracePoint base r θ)-
      fderiv ℝ (fderiv ℝ u) (cartesianCircleTracePoint base r φ)‖≤K*dist θ φ^(α : ℝ))
    (θ φ : AddCircle (2*Real.pi)) :
    |cartesianCircleMixedTrace u base r θ-cartesianCircleMixedTrace u base r φ|≤
      ((K+7*H)*|r|+5*G)*dist θ φ^(α : ℝ) := by
  have hHt := hH φ
  have hGt := hG φ
  have hH0 := (norm_nonneg _).trans hHt
  have hG0 := (norm_nonneg _).trans hGt
  have hvθ := norm_cartesianCircleTraceVelocity_le r θ
  have hvφ := norm_cartesianCircleTraceVelocity_le r φ
  have hnθ := norm_cartesianCircleRadialDirection_le θ
  have htθ : ‖cartesianCircleTraceVelocity 1 θ‖≤1 := by simpa using norm_cartesianCircleTraceVelocity_le 1 θ
  have hvd := cartesianCircleTraceVelocity_holder hα1 r θ φ
  have hnd := cartesianCircleRadialDirection_holder hα1 θ φ
  have htd : ‖cartesianCircleTraceVelocity 1 θ-cartesianCircleTraceVelocity 1 φ‖≤3*dist θ φ^(α : ℝ) := by
    simpa using cartesianCircleTraceVelocity_holder hα1 1 θ φ
  have hhd := hh θ φ
  have hgd := cartesianCircleTrace_gradient_holder hα1 hu hH hG θ φ
  have hb := norm_bilinear_apply_sub_le
    (fderiv ℝ (fderiv ℝ u) (cartesianCircleTracePoint base r θ))
    (fderiv ℝ (fderiv ℝ u) (cartesianCircleTracePoint base r φ))
    (cartesianCircleTraceVelocity r θ) (cartesianCircleTraceVelocity r φ)
    (cartesianCircleRadialDirection θ) (cartesianCircleRadialDirection φ)
  have hl := norm_linear_apply_sub_le
    (fderiv ℝ u (cartesianCircleTracePoint base r θ)) (fderiv ℝ u (cartesianCircleTracePoint base r φ))
    (cartesianCircleTraceVelocity 1 θ) (cartesianCircleTraceVelocity 1 φ)
  have hb' : ‖fderiv ℝ (fderiv ℝ u) (cartesianCircleTracePoint base r θ)
        (cartesianCircleTraceVelocity r θ) (cartesianCircleRadialDirection θ)-
      fderiv ℝ (fderiv ℝ u) (cartesianCircleTracePoint base r φ)
        (cartesianCircleTraceVelocity r φ) (cartesianCircleRadialDirection φ)‖≤
      (K*dist θ φ^(α : ℝ))*|r| *1+H*((3*|r|)*dist θ φ^(α : ℝ))*1+
        H*|r| *(3*dist θ φ^(α : ℝ)) := by
    apply hb.trans
    gcongr
  have hl' : ‖fderiv ℝ u (cartesianCircleTracePoint base r θ) (cartesianCircleTraceVelocity 1 θ)-
      fderiv ℝ u (cartesianCircleTracePoint base r φ) (cartesianCircleTraceVelocity 1 φ)‖≤
      ((2*G+H*|r|)*dist θ φ^(α : ℝ))*1+G*(3*dist θ φ^(α : ℝ)) := by
    apply hl.trans
    gcongr
  have he : cartesianCircleMixedTrace u base r θ-cartesianCircleMixedTrace u base r φ=
      (fderiv ℝ (fderiv ℝ u) (cartesianCircleTracePoint base r θ)
        (cartesianCircleTraceVelocity r θ) (cartesianCircleRadialDirection θ)-
       fderiv ℝ (fderiv ℝ u) (cartesianCircleTracePoint base r φ)
        (cartesianCircleTraceVelocity r φ) (cartesianCircleRadialDirection φ))+
      (fderiv ℝ u (cartesianCircleTracePoint base r θ) (cartesianCircleTraceVelocity 1 θ)-
       fderiv ℝ u (cartesianCircleTracePoint base r φ) (cartesianCircleTraceVelocity 1 φ)) := by
    unfold cartesianCircleMixedTrace
    ring
  rw [he,← Real.norm_eq_abs]
  exact (norm_add_le _ _).trans ((add_le_add hb' hl').trans_eq (by ring))

end Steklov.Realization.Analytic
