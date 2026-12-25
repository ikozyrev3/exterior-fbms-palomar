module

public import SteklovLean.Realization.Finite.AnnulusGraphSecond

@[expose] public section

noncomputable section
namespace SteklovLean.Realization.Finite.AnnulusGraph
open MazetMendesParametrization (Ambient)
open Filter
open scoped Topology
set_option backward.isDefEq.respectTransparency false
variable {c t θ p q : ℝ} {f : ℝ → ℝ → ℝ}

/-- Cofactor contraction divided by the Gram determinant, with the
sum-of-principal-curvatures convention. -/
def traceForm (E F G B₁ B₂ B₁₂ : ℝ) :=
  (G*B₁ + E*B₂ - 2*F*B₁₂)/(E*G-F^2)

theorem trace_derivative {L w p q D K : ℝ} (hl : 0 < L)
    {u v m : ℝ → ℝ} (hu : DifferentiableAt ℝ u 0) (hv : DifferentiableAt ℝ v 0)
    (hm : DifferentiableAt ℝ m 0)
    (h0 : u 0 = -K) (h1 : v 0 = K) (hd : HasDerivAt (fun a => u a + v a) D 0) :
    HasDerivAt (fun a => traceForm (L^2*(1+a*w)^2+(a*p)^2) (a*p*(a*q))
      (L^2*(1-a*w)^2+(a*q)^2) (u a) (v a) (m a))
      ((D+4*w*K)/L^2) 0 := by
  have h := hasDerivAt_id' (0:ℝ)
  have he := (((h.mul_const w).const_add 1).pow 2).const_mul (L^2) |>.add ((h.mul_const p).pow 2)
  have hg := (((h.mul_const w).const_sub 1).pow 2).const_mul (L^2) |>.add ((h.mul_const q).pow 2)
  have hf := (h.mul_const p).mul (h.mul_const q)
  have hn := ((hg.mul hu.hasDerivAt).add (he.mul hv.hasDerivAt)).sub
    ((hf.const_mul 2).mul hm.hasDerivAt)
  have hden := (he.mul hg).sub (hf.pow 2)
  have hd' := (hu.hasDerivAt.add hv.hasDerivAt).unique hd
  have hh := hn.div hden (by simp [hl.ne'])
  unfold traceForm
  convert hh using 1
  simp [h0,h1,← hd']
  field_simp
  ring

def trace (c : ℝ) (f : ℝ → ℝ → ℝ) (t θ p q a : ℝ) :=
  let X := graph c (fun x y => a*f x y)
  let T := deriv (fun x => X x θ) t
  let A := deriv (X t) θ
  let n := unitNormal c t θ (a*(f t θ*curvature c t)) (a*p) (a*q)
  traceForm (inner ℝ T T) (inner ℝ T A) (inner ℝ A A)
    (inner ℝ n (deriv (deriv (fun x => X x θ)) t))
    (inner ℝ n (deriv (deriv (X t)) θ))
    (inner ℝ n (deriv (fun x => deriv (X x) θ) t))

theorem mixed_affine (hc : 0 < c) (hc1 : c < 1)
    (hp : HasDerivAt (fun u => f u θ) p t)
    (ha : ∀ᶠ x in 𝓝 t, DifferentiableAt ℝ (f x) θ)
    (hm : DifferentiableAt ℝ (fun x => deriv (f x) θ) t) :
    ∃ R V : Ambient, ∀ a : ℝ,
      deriv (fun x => deriv (graph c (fun u v => a*f u v) x) θ) t = R + a • V := by
  let A := fun x => annulusAngleVector c x θ
  have hA : DifferentiableAt ℝ A t := by
    apply (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.differentiableAt.comp t (f := fun x => ![-annulusRadius c x * Real.sin θ, annulusRadius c x * Real.cos θ, 0])
    apply differentiableAt_pi.mpr
    intro i
    fin_cases i <;> simp [annulusRadius]
  have hk : DifferentiableAt ℝ (curvature c) t :=
    (differentiableAt_const _).div ((annulusRadius_derivative c t).differentiableAt.pow 2)
      (pow_ne_zero _ (annulusRadius_pos hc hc1 t).ne')
  let Y := fun x => (-(f x θ * curvature c x)) • A x + deriv (f x) θ • annulusNormal x θ
  have hy : DifferentiableAt ℝ Y t :=
    (((hp.differentiableAt.mul hk).neg).smul hA).add (hm.smul (normal_time hc hc1 t θ).differentiableAt)
  refine ⟨deriv A t,deriv Y t,?_⟩
  intro a
  have he : (fun x => deriv (graph c (fun u v => a*f u v) x) θ) =ᶠ[𝓝 t]
      fun x => A x + a • Y x := by
    filter_upwards [ha] with x hx
    rw [(angle (f := fun u v => a*f u v) hc hc1 (hx.hasDerivAt.const_mul a)).deriv]
    unfold Y A
    module
  rw [he.deriv_eq]
  exact (hA.hasDerivAt.add (hy.hasDerivAt.const_smul a)).deriv

theorem trace_variation (hc : 0 < c) (hc1 : c < 1)
    (hp : HasDerivAt (fun u => f u θ) p t) (hq : HasDerivAt (f t) q θ)
    (ht : ∀ᶠ x in 𝓝 t, DifferentiableAt ℝ (fun u => f u θ) x)
    (ha : ∀ᶠ x in 𝓝 θ, DifferentiableAt ℝ (f t) x)
    (haθ : ∀ᶠ x in 𝓝 t, DifferentiableAt ℝ (f x) θ)
    (hm : DifferentiableAt ℝ (fun x => deriv (f x) θ) t)
    (htt : DifferentiableAt ℝ (deriv (fun u => f u θ)) t)
    (haa : DifferentiableAt ℝ (deriv (f t)) θ) :
    HasDerivAt (trace c f t θ p q)
      ((deriv (deriv (fun u => f u θ)) t + deriv (deriv (f t)) θ +
        2 * f t θ * (Real.cosh t)⁻¹ ^ 2) / annulusRadius c t ^ 2) 0 := by
  have hk : DifferentiableAt ℝ (curvature c) t :=
    (differentiableAt_const _).div ((annulusRadius_derivative c t).differentiableAt.pow 2)
      (pow_ne_zero _ (annulusRadius_pos hc hc1 t).ne')
  obtain ⟨U,hU,hu⟩ := principal_second (fun x => annulus_time_derivative c x θ)
    (time_second c t θ) (fun x => normal_time hc hc1 x θ) hk
    (fun x => annulusNormal_inner_time hc hc1 x θ) (annulusNormal_unit t θ) ht htt
  obtain ⟨V,hV,hv⟩ := principal_second (annulus_angle_derivative c t)
    (angle_second c t θ) (normal_angle hc hc1 t) (differentiableAt_const _)
    (annulusNormal_inner_angle hc hc1 t) (annulusNormal_unit t θ) ha haa
  obtain ⟨R,Z,hz⟩ := mixed_affine hc hc1 hp haθ hm
  let n := fun a => unitNormal c t θ (a*(f t θ*curvature c t)) (a*p) (a*q)
  let b := fun (r v : Ambient) (a : ℝ) => inner ℝ (n a) (r + a • v)
  have hb (r v : Ambient) : DifferentiableAt ℝ (b r v) 0 :=
    ((normal_variation hc hc1 hp hq).inner ℝ ((hasDerivAt_const (0:ℝ) r).add
      ((hasDerivAt_id' (0:ℝ)).smul_const v))).differentiableAt
  let X := radial c t θ
  have hd := diagonal_variation hc hc1 hp hq ht ha htt haa
  have he : diagonal c f t θ p q = fun a => b X U a + b (-X) V a := by
    funext a
    unfold diagonal graph
    dsimp only
    rw [hu,hv]
  rw [he] at hd
  have h := trace_derivative (w := f t θ*curvature c t) (p := p) (q := q)
    (K := curvature c t * annulusRadius c t ^ 2) (annulusRadius_pos hc hc1 t)
    (hb X U) (hb (-X) V) (hb R Z)
    (by simp [b,n,X,normal_zero hc hc1,radial_projection hc hc1])
    (by simp [b,n,X,normal_zero hc hc1,radial_projection hc hc1]) hd
  convert h using 1
  · funext a
    obtain ⟨h₁,h₂,h₃⟩ := metric (f := fun x y => a*f x y) hc hc1
      (hp.const_mul a) (hq.const_mul a)
    unfold trace
    dsimp only
    rw [h₁,h₂,h₃,hz]
    unfold graph
    rw [hu,hv]
    simp only [b,n,X,mul_assoc]
  · rw [← potential hc hc1]
    ring

theorem jacobi_stationary (hc : 0 < c) (hc1 : c < 1)
    (hp : HasDerivAt (fun u => f u θ) p t) (hq : HasDerivAt (f t) q θ)
    (ht : ∀ᶠ x in 𝓝 t, DifferentiableAt ℝ (fun u => f u θ) x)
    (ha : ∀ᶠ x in 𝓝 θ, DifferentiableAt ℝ (f t) x)
    (haθ : ∀ᶠ x in 𝓝 t, DifferentiableAt ℝ (f x) θ)
    (hm : DifferentiableAt ℝ (fun x => deriv (f x) θ) t)
    (htt : DifferentiableAt ℝ (deriv (fun u => f u θ)) t)
    (haa : DifferentiableAt ℝ (deriv (f t)) θ)
    (hj : deriv (deriv (fun u => f u θ)) t + deriv (deriv (f t)) θ +
      2 * f t θ * (Real.cosh t)⁻¹ ^ 2 = 0) :
    HasDerivAt (trace c f t θ p q) 0 0 := by
  simpa only [hj,zero_div] using trace_variation hc hc1 hp hq ht ha haθ hm htt haa


