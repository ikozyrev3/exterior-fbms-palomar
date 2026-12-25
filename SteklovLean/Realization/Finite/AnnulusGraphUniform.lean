module

public import SteklovLean.Realization.Finite.AnnulusGraphRemainder

@[expose] public section

noncomputable section
namespace SteklovLean.Realization.Finite.AnnulusGraph
open MazetMendesParametrization (Ambient)
open Filter
open scoped Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000


variable {c t θ p q : ℝ} {f : ℝ → ℝ → ℝ}

theorem increment_bound (hc : 0 < c) (hc1 : c < 1) {w a M : ℝ}
    (hw : annulusRadius c t * |w| ≤ M) (hp : |p| ≤ M) (hq : |q| ≤ M)
    (ha : |a*w| ≤ 1/2) (θ : ℝ) :
    ‖normalIncrement c t θ w p q a‖ ≤ 4*annulusRadius c t*M := by
  let L := annulusRadius c t
  have hl : 0 < L := annulusRadius_pos hc hc1 t
  have hm := (abs_nonneg _).trans hp
  have ht : ‖annulusTimeVector c t θ‖ = L := by
    have h := annulus_time_metric hc hc1 t θ
    rw [real_inner_self_eq_norm_sq] at h
    exact (sq_eq_sq₀ (norm_nonneg _) hl.le).mp h
  have hb : ‖annulusAngleVector c t θ‖ = L := by
    have h := annulus_angle_metric hc hc1 t θ
    rw [real_inner_self_eq_norm_sq] at h
    exact (sq_eq_sq₀ (norm_nonneg _) hl.le).mp h
  have hn : ‖annulusNormal t θ‖ = 1 := by
    have h := annulusNormal_unit t θ
    rw [real_inner_self_eq_norm_sq] at h
    nlinarith [norm_nonneg (annulusNormal t θ)]
  have hu : |1-a*w| ≤ 1+1/2 := (abs_sub _ _).trans (by simpa using ha)
  have hv : |1+a*w| ≤ 1+1/2 := (abs_add_le _ _).trans (by simpa using ha)
  unfold normalIncrement
  refine (norm_sub_le _ _).trans ((add_le_add_left (norm_sub_le _ _) _).trans ?_)
  simp only [norm_smul,Real.norm_eq_abs,abs_neg,ht,hb,hn,mul_one]
  have h0 : |a*L^2*w^2| ≤ 1/2*L*M := by
    rw [show a*L^2*w^2 = a*w*L*(L*w) by ring,abs_mul,abs_mul,abs_mul L,abs_of_pos hl]
    change L*|w| ≤ M at hw
    gcongr
  rw [abs_mul p,abs_mul q]
  calc
    _ ≤ 1/2*L*M + M*(1+1/2)*L + M*(1+1/2)*L := by
      unfold L at *
      gcongr
    _ ≤ 4*L*M := by nlinarith [mul_nonneg hl.le hm]


theorem radial_norm (hc : 0 < c) (hc1 : c < 1) (t θ : ℝ) :
    ‖radial c t θ‖ = annulusRadius c t := by
  have h : radial c t θ = annulusAngleVector c t (θ-Real.pi/2) := by
    ext i
    fin_cases i <;> simp [radial,annulusAngleVector,Real.cos_sub,Real.sin_sub]
  rw [h]
  apply (sq_eq_sq₀ (norm_nonneg _) (annulusRadius_pos hc hc1 t).le).mp
  rw [← real_inner_self_eq_norm_sq,annulus_angle_metric hc hc1]

theorem mixed_norm (hc : 0 < c) (hc1 : c < 1) (t θ : ℝ) :
    ‖deriv (fun x => annulusAngleVector c x θ) t‖ ≤ annulusRadius c t := by
  have hs := (neckScale_pos hc hc1).ne'
  have hh := (Real.cosh_pos t).ne'
  have h : HasDerivAt (fun x => annulusAngleVector c x θ)
      (Real.tanh t • annulusAngleVector c t θ) t := by
    apply (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt
    apply hasDerivAt_pi.mpr
    intro i
    fin_cases i
    · convert (annulusRadius_derivative c t).neg.mul_const (Real.sin θ) using 1
      · rfl
      · change Real.tanh t * (-annulusRadius c t * Real.sin θ) = _
        rw [Real.tanh_eq_sinh_div_cosh,annulusRadius]
        field_simp
    · convert (annulusRadius_derivative c t).mul_const (Real.cos θ) using 1
      · rfl
      · change Real.tanh t * (annulusRadius c t * Real.cos θ) = _
        rw [Real.tanh_eq_sinh_div_cosh,annulusRadius]
        field_simp
    · convert hasDerivAt_const t (0:ℝ) using 1
      · rfl
      · change Real.tanh t * 0 = _
        ring
  rw [h.deriv,norm_smul,Real.norm_eq_abs]
  have hm := annulus_angle_metric hc hc1 t θ
  rw [real_inner_self_eq_norm_sq] at hm
  rw [(sq_eq_sq₀ (norm_nonneg _) (annulusRadius_pos hc hc1 t).le).mp hm]
  apply mul_le_of_le_one_left (annulusRadius_pos hc hc1 t).le
  rw [Real.tanh_eq_sinh_div_cosh,abs_div,abs_of_pos (Real.cosh_pos t),div_le_iff₀ (Real.cosh_pos t)]
  nlinarith [Real.cosh_sq_sub_sinh_sq t,sq_abs (Real.sinh t),Real.cosh_pos t]


