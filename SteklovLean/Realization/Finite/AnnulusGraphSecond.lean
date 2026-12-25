module

public import SteklovLean.Realization.Finite.AnnulusGraphNormal

@[expose] public section

noncomputable section
namespace SteklovLean.Realization.Finite.AnnulusGraph
open MazetMendesParametrization (Ambient)
open Filter
open scoped Topology
set_option backward.isDefEq.respectTransparency false
variable {c t θ p q : ℝ} {f : ℝ → ℝ → ℝ}

def radial (c t θ : ℝ) : Ambient := WithLp.toLp 2
  ![annulusRadius c t * Real.cos θ, annulusRadius c t * Real.sin θ, 0]

theorem time_second (c t θ : ℝ) :
    HasDerivAt (fun x => annulusTimeVector c x θ) (radial c t θ) t := by
  apply (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · exact ((Real.hasDerivAt_sinh t).const_mul (neckScale c)).mul_const _
  · exact ((Real.hasDerivAt_sinh t).const_mul (neckScale c)).mul_const _
  · exact hasDerivAt_const t _

theorem angle_second (c t θ : ℝ) :
    HasDerivAt (annulusAngleVector c t) (-radial c t θ) θ := by
  apply (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · convert (Real.hasDerivAt_sin θ).const_mul (-annulusRadius c t) using 1
    · rfl
    · change -(annulusRadius c t * Real.cos θ) = _
      ring
  · convert (Real.hasDerivAt_cos θ).const_mul (annulusRadius c t) using 1
    · rfl
    · change -(annulusRadius c t * Real.sin θ) = _
      ring
  · convert hasDerivAt_const θ (0:ℝ) using 1
    · rfl
    · change -(0:ℝ) = _
      ring

/-- Project the second derivative along a principal coordinate curve.
The derivative of the principal curvature drops out of this projection. -/
theorem principal_second {X T n : ℝ → Ambient} {g k : ℝ → ℝ} {z : ℝ}
    {R : Ambient} (hX : ∀ x, HasDerivAt X (T x) x) (hT : HasDerivAt T R z)
    (hn : ∀ x, HasDerivAt n (k x • T x) x) (hk : DifferentiableAt ℝ k z)
    (ho : ∀ x, inner ℝ (n x) (T x) = 0) (hu : inner ℝ (n z) (n z) = 1)
    (hg : ∀ᶠ x in 𝓝 z, DifferentiableAt ℝ g x) (hgg : DifferentiableAt ℝ (deriv g) z) :
    ∃ V : Ambient, inner ℝ (n z) V =
      deriv (deriv g) z - g z * k z ^ 2 * inner ℝ (T z) (T z) ∧
      ∀ a : ℝ, deriv (deriv (fun x => X x + (a*g x) • n x)) z = R + a • V := by
  have hr := ((hn z).inner ℝ hT).deriv
  rw [show (fun x => inner ℝ (n x) (T x)) = fun _ => 0 from funext ho,
    deriv_const',real_inner_smul_left] at hr
  let Y := fun x => g x • (k x • T x) + deriv g x • n x
  have hy := ((hg.self_of_nhds.hasDerivAt.smul (hk.hasDerivAt.smul hT))).add
    (hgg.hasDerivAt.smul (hn z))
  refine ⟨deriv Y z,?_,?_⟩
  · unfold Y
    change inner ℝ (n z) (deriv (g • (k • T) + deriv g • n) z) = _
    rw [hy.deriv]
    simp only [inner_add_right,real_inner_smul_right,ho,hu,show (k • T) z = k z • T z from rfl]
    rw [show inner ℝ (n z) R = -(k z * inner ℝ (T z) (T z)) by linarith]
    ring
  · intro a
    have he : deriv (fun x => X x + (a*g x) • n x) =ᶠ[𝓝 z] fun x => T x + a • Y x := by
      filter_upwards [hg] with x hx
      have h := (hX x).add ((hx.hasDerivAt.smul (hn x)).const_smul a)
      rw [show (fun x => X x + (a*g x) • n x) = X + a • (g • n) by
        funext y; simp [mul_smul],h.deriv]
    rw [he.deriv_eq]
    have hd : DifferentiableAt ℝ Y z := hy.differentiableAt
    exact (hT.add (hd.hasDerivAt.const_smul a)).deriv

def diagonal (c : ℝ) (f : ℝ → ℝ → ℝ) (t θ p q a : ℝ) :=
  let n := unitNormal c t θ (a*(f t θ*curvature c t)) (a*p) (a*q)
  inner ℝ n (deriv (deriv (fun u => graph c (fun x y => a*f x y) u θ)) t) +
  inner ℝ n (deriv (deriv (graph c (fun x y => a*f x y) t)) θ)

theorem diagonal_variation (hc : 0 < c) (hc1 : c < 1)
    (hp : HasDerivAt (fun u => f u θ) p t) (hq : HasDerivAt (f t) q θ)
    (ht : ∀ᶠ x in 𝓝 t, DifferentiableAt ℝ (fun u => f u θ) x)
    (ha : ∀ᶠ x in 𝓝 θ, DifferentiableAt ℝ (f t) x)
    (htt : DifferentiableAt ℝ (deriv (fun u => f u θ)) t)
    (haa : DifferentiableAt ℝ (deriv (f t)) θ) :
    HasDerivAt (diagonal c f t θ p q)
      (deriv (deriv (fun u => f u θ)) t + deriv (deriv (f t)) θ -
        2 * f t θ * curvature c t ^ 2 * annulusRadius c t ^ 2) 0 := by
  have hk : DifferentiableAt ℝ (curvature c) t :=
    (differentiableAt_const _).div ((annulusRadius_derivative c t).differentiableAt.pow 2)
      (pow_ne_zero _ (annulusRadius_pos hc hc1 t).ne')
  obtain ⟨U,hU,hu⟩ := principal_second (fun x => annulus_time_derivative c x θ)
    (time_second c t θ) (fun x => normal_time hc hc1 x θ) hk
    (fun x => annulusNormal_inner_time hc hc1 x θ) (annulusNormal_unit t θ) ht htt
  obtain ⟨V,hV,hv⟩ := principal_second (annulus_angle_derivative c t)
    (angle_second c t θ) (normal_angle hc hc1 t) (differentiableAt_const _)
    (annulusNormal_inner_angle hc hc1 t) (annulusNormal_unit t θ) ha haa
  rw [annulus_time_metric hc hc1] at hU
  rw [annulus_angle_metric hc hc1] at hV
  have hn := normal_variation hc hc1 hp hq
  have h := (hn.inner ℝ ((hasDerivAt_id' (0:ℝ)).smul_const (U+V)))
  simp only [zero_mul,normal_zero hc hc1,zero_smul,one_smul,inner_zero_right,add_zero,
    inner_add_right,hU,hV] at h
  have he : diagonal c f t θ p q = fun a => inner ℝ
      (unitNormal c t θ (a*(f t θ*curvature c t)) (a*p) (a*q)) (a • (U+V)) := by
    funext a
    unfold diagonal graph
    dsimp only
    rw [hu,hv,← inner_add_right]
    congr 1
    module
  rw [he]
  convert h using 1
  ring

theorem radial_projection (hc : 0 < c) (hc1 : c < 1) (t θ : ℝ) :
    inner ℝ (annulusNormal t θ) (radial c t θ) =
      -(curvature c t * annulusRadius c t ^ 2) := by
  have h := ((normal_time hc hc1 t θ).inner ℝ (time_second c t θ)).deriv
  simp only [annulusNormal_inner_time hc hc1,deriv_const',real_inner_smul_left,
    annulus_time_metric hc hc1] at h
  linarith

theorem potential (hc : 0 < c) (hc1 : c < 1) (t : ℝ) :
    curvature c t ^ 2 * annulusRadius c t ^ 2 = (Real.cosh t)⁻¹ ^ 2 := by
  have hs := (neckScale_pos hc hc1).ne'
  have hh := (Real.cosh_pos t).ne'
  unfold curvature annulusRadius
  field_simp


