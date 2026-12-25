module

public import SteklovLean.Realization.Finite.AnnulusGraphPhysical

@[expose] public section

noncomputable section
namespace SteklovLean.Realization.Finite.AnnulusGraph
open MazetMendesParametrization (Ambient)
open Filter
open scoped Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
variable {c t θ p q : ℝ} {f : ℝ → ℝ → ℝ}

/-- Differentiate a graph tangent along either coordinate. The input
vectors T and A may coincide. -/
theorem tangent_change {T n : ℝ → Ambient} {A : Ambient} {g h k : ℝ → ℝ} {z d : ℝ}
    {R : Ambient} (hT : HasDerivAt T R z) (hn : HasDerivAt n A z)
    (hk : HasDerivAt k d z) (hg : DifferentiableAt ℝ g z) (hh : DifferentiableAt ℝ h z)
    {L M : ℝ} (ht : ‖T z‖ ≤ L) (hr : ‖R‖ ≤ L) (ha : ‖A‖ ≤ 1)
    (hu : ‖n z‖ = 1) (hL : 0 < L) (hK : |k z| *L ≤ 1) (hd : |d| *L ≤ 2)
    (h₀ : |g z| ≤ M) (h₁ : |deriv g z| ≤ M) (h₂ : |h z| ≤ M) (h₃ : |deriv h z| ≤ M) :
    ‖deriv (fun x => (1+g x*k x) • T x + h x • n x) z - R‖ ≤ 6*M := by
  have hy := (((hg.hasDerivAt.mul hk).const_add 1).smul hT).add (hh.hasDerivAt.smul hn)
  rw [show (fun x => (1+g x*k x) • T x + h x • n x) =
    (fun x => 1+g x*k x) • T + h • n by rfl]
  have he : deriv ((fun x => 1+g x*k x) • T + h • n) z =
      (1+g z*k z) • R + (deriv g z*k z+g z*d) • T z +
      (h z • A + deriv h z • n z) := hy.deriv
  rw [he,show (1+g z*k z) • R + (deriv g z*k z+g z*d) • T z +
      (h z • A + deriv h z • n z) - R =
      (g z*k z) • R + (deriv g z*k z+g z*d) • T z +
      (h z • A + deriv h z • n z) by module]
  refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) (norm_add_le _ _)).trans ?_)
  simp only [norm_smul,Real.norm_eq_abs,hu,mul_one]
  have hm := (abs_nonneg _).trans h₀
  have hsum := abs_add_le (deriv g z*k z) (g z*d)
  simp only [abs_mul] at hsum
  rw [abs_mul]
  calc
    _ ≤ |g z| * |k z| *L + (|deriv g z| * |k z| + |g z| * |d|)*L +
        (|h z| *1+M) := by gcongr
    _ ≤ M*1+(M*1+M*2)+(M*1+M) := by
      rw [add_mul, mul_assoc _ _ L,mul_assoc _ _ L,mul_assoc _ _ L]
      gcongr
    _ = _ := by ring

theorem height_jets (hc : 0 < c) (hc1 : c < 1)
    (hp : HasDerivAt (fun u => f u θ) p t) (hq : HasDerivAt (f t) q θ)
    (ht : ∀ᶠ x in 𝓝 t, DifferentiableAt ℝ (fun u => f u θ) x)
    (ha : ∀ᶠ x in 𝓝 θ, DifferentiableAt ℝ (f t) x)
    (haθ : ∀ᶠ x in 𝓝 t, DifferentiableAt ℝ (f x) θ)
    (hm : DifferentiableAt ℝ (fun x => deriv (f x) θ) t)
    (htt : DifferentiableAt ℝ (deriv (fun u => f u θ)) t)
    (haa : DifferentiableAt ℝ (deriv (f t)) θ)
    {M : ℝ} (hf : |f t θ| ≤ M) (hpM : |p| ≤ M) (hqM : |q| ≤ M)
    (httM : |deriv (deriv (fun u => f u θ)) t| ≤ M)
    (haaM : |deriv (deriv (f t)) θ| ≤ M)
    (hmM : |deriv (fun x => deriv (f x) θ) t| ≤ M) :
    ‖deriv (deriv (fun x => graph c f x θ)) t - radial c t θ‖ ≤ 6*M ∧
    ‖deriv (deriv (graph c f t)) θ + radial c t θ‖ ≤ 6*M ∧
    ‖deriv (fun x => deriv (graph c f x) θ) t -
      deriv (fun x => annulusAngleVector c x θ) t‖ ≤ 6*M := by
  let L := annulusRadius c t
  have hl : 0 < L := annulusRadius_pos hc hc1 t
  have hT : ‖annulusTimeVector c t θ‖ = L := by
    rw [← sq_eq_sq₀ (norm_nonneg _) hl.le,← real_inner_self_eq_norm_sq]
    exact annulus_time_metric hc hc1 t θ
  have hA : ‖annulusAngleVector c t θ‖ = L := by
    rw [← sq_eq_sq₀ (norm_nonneg _) hl.le,← real_inner_self_eq_norm_sq]
    exact annulus_angle_metric hc hc1 t θ
  have hN : ‖annulusNormal t θ‖ = 1 := by
    have h := annulusNormal_unit t θ
    rw [real_inner_self_eq_norm_sq] at h
    nlinarith [norm_nonneg (annulusNormal t θ)]
  have hk : |curvature c t| * L ≤ 1 := by
    have h := neckScale_pos hc hc1
    change |neckScale c / L^2| * L ≤ 1
    rw [abs_of_pos (by positivity : 0 < neckScale c / L^2)]
    field_simp
    exact le_mul_of_one_le_right h.le (Real.one_le_cosh _)
  have hd : |(-2)*Real.tanh t*curvature c t| * L ≤ 2 := by
    have hw : |Real.tanh t| ≤ 1 := by
      rw [Real.tanh_eq_sinh_div_cosh,abs_div,abs_of_pos (Real.cosh_pos t),div_le_iff₀ (Real.cosh_pos t)]
      nlinarith [Real.cosh_sq_sub_sinh_sq t,sq_abs (Real.sinh t),Real.cosh_pos t]
    rw [abs_mul,abs_mul,mul_assoc _ _ L]
    exact (mul_le_of_le_one_right (by positivity) hk).trans
      ((mul_le_of_le_one_right (abs_nonneg _) hw).trans (by norm_num))
  have htN : ‖curvature c t • annulusTimeVector c t θ‖ ≤ 1 := by
    rwa [norm_smul,Real.norm_eq_abs,hT]
  have hpt : |deriv (fun x => f x θ) t| ≤ M := by rwa [hp.deriv]
  have hqa : |deriv (f t) θ| ≤ M := by rwa [hq.deriv]
  constructor
  · have he : deriv (fun x => graph c f x θ) =ᶠ[𝓝 t] fun x =>
        (1+f x θ*curvature c x) • annulusTimeVector c x θ +
          deriv (fun y => f y θ) x • annulusNormal x θ := by
      filter_upwards [ht] with x hx
      exact (time hc hc1 hx.hasDerivAt).deriv
    rw [he.deriv_eq]
    exact tangent_change (time_second c t θ) (normal_time hc hc1 t θ) (curvature_deriv hc hc1 t)
      hp.differentiableAt htt hT.le (radial_norm hc hc1 t θ).le htN hN hl hk hd hf hpt hpt httM
  constructor
  · have he : deriv (graph c f t) =ᶠ[𝓝 θ] fun y =>
        (1+f t y*(-curvature c t)) • annulusAngleVector c t y + deriv (f t) y • annulusNormal t y := by
      filter_upwards [ha] with y hy
      rw [(angle hc hc1 hy.hasDerivAt).deriv,mul_neg,← sub_eq_add_neg]
    rw [he.deriv_eq,← sub_neg_eq_add]
    exact tangent_change (angle_second c t θ) (normal_angle hc hc1 t θ)
      (hasDerivAt_const θ (-curvature c t)) hq.differentiableAt haa hA.le
      (by rw [norm_neg]; exact (radial_norm hc hc1 t θ).le)
      (by rw [norm_smul,Real.norm_eq_abs,abs_neg,hA]; exact hk) hN hl
      (by simpa using hk) (by simp) hf hqa hqa haaM
  · let A := fun x => annulusAngleVector c x θ
    have hA' : DifferentiableAt ℝ A t := by
      apply (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.differentiableAt.comp t (f := fun x => ![-annulusRadius c x * Real.sin θ, annulusRadius c x * Real.cos θ, 0])
      apply differentiableAt_pi.mpr
      intro i
      fin_cases i <;> simp [annulusRadius]
    have he : (fun x => deriv (graph c f x) θ) =ᶠ[𝓝 t] fun x =>
        (1+f x θ*(-curvature c x)) • A x + deriv (f x) θ • annulusNormal x θ := by
      filter_upwards [haθ] with x hx
      rw [(angle hc hc1 hx.hasDerivAt).deriv,mul_neg,← sub_eq_add_neg]
    rw [he.deriv_eq]
    exact tangent_change hA'.hasDerivAt (normal_time hc hc1 t θ) (curvature_deriv hc hc1 t).neg
      hp.differentiableAt hm hA.le (mixed_norm hc hc1 t θ) htN hN hl
      (by simpa using hk) (by simpa using hd) hf hpt hqa hmM

theorem scalar_to_physical (hc : 0 < c) (hc1 : c < 1)
    (hp : HasDerivAt (fun u => f u θ) p t) (hq : HasDerivAt (f t) q θ)
    (ht : ∀ᶠ x in 𝓝 t, DifferentiableAt ℝ (fun u => f u θ) x)
    (ha : ∀ᶠ x in 𝓝 θ, DifferentiableAt ℝ (f t) x)
    (haθ : ∀ᶠ x in 𝓝 t, DifferentiableAt ℝ (f x) θ)
    (hm : DifferentiableAt ℝ (fun x => deriv (f x) θ) t)
    (htt : DifferentiableAt ℝ (deriv (fun u => f u θ)) t)
    (haa : DifferentiableAt ℝ (deriv (f t)) θ)
    {r M : ℝ} (hr : 0 < r) (hrL : r ≤ annulusRadius c t)
    (hf : |f t θ| ≤ M) (hpM : r* |p| ≤ annulusRadius c t*M)
    (hqM : r* |q| ≤ annulusRadius c t*M)
    (httM : r^2* |deriv (deriv (fun u => f u θ)) t| ≤ annulusRadius c t^2*M)
    (haaM : r^2* |deriv (deriv (f t)) θ| ≤ annulusRadius c t^2*M)
    (hmM : r^2* |deriv (fun x => deriv (f x) θ) t| ≤ annulusRadius c t^2*M) :
    jetBounds c f t θ p q r (6*M) := by
  let L := annulusRadius c t
  have hl : 0 < L := annulusRadius_pos hc hc1 t
  have hM := (abs_nonneg _).trans hf
  have h6 : M ≤ 6*M := by linarith
  have h0 : M ≤ L^2*M/r^2 := by
    rw [le_div_iff₀ (by positivity : 0 < r^2),mul_comm]
    change r ≤ L at hrL
    gcongr
  have h1 (v : ℝ) (hv : r* |v| ≤ L*M) : |v| ≤ L^2*M/r^2 := by
    rw [le_div_iff₀ (by positivity : 0 < r^2)]
    calc
      _ = r*(r* |v|) := by ring
      _ ≤ L*(L*M) := mul_le_mul hrL hv (by positivity) hl.le
      _ = _ := by ring
  have h2 (v : ℝ) (hv : r^2* |v| ≤ L^2*M) : |v| ≤ L^2*M/r^2 := by
    rwa [le_div_iff₀ (by positivity : 0 < r^2),mul_comm]
  obtain ⟨hu,hv,hz⟩ := height_jets hc hc1 hp hq ht ha haθ hm htt haa
    (hf.trans h0) (h1 _ hpM) (h1 _ hqM) (h2 _ httM) (h2 _ haaM) (h2 _ hmM)
  have h3 (v : ℝ) (hv : v ≤ 6*(L^2*M/r^2)) : r^2*v ≤ L^2*(6*M) :=
    (mul_le_mul_of_nonneg_left hv (sq_nonneg _)).trans_eq (by field_simp)
  exact ⟨hf.trans h6,hpM.trans (mul_le_mul_of_nonneg_left h6 hl.le),
    hqM.trans (mul_le_mul_of_nonneg_left h6 hl.le),h3 _ hu,h3 _ hv,h3 _ hz⟩

theorem scalar_outer (hc : 0 < c) (hc1 : c < 1)
    (hp : HasDerivAt (fun u => f u θ) p t) (hq : HasDerivAt (f t) q θ)
    (ht : ∀ᶠ x in 𝓝 t, DifferentiableAt ℝ (fun u => f u θ) x)
    (ha : ∀ᶠ x in 𝓝 θ, DifferentiableAt ℝ (f t) x)
    (haθ : ∀ᶠ x in 𝓝 t, DifferentiableAt ℝ (f x) θ)
    (hm : DifferentiableAt ℝ (fun x => deriv (f x) θ) t)
    (htt : DifferentiableAt ℝ (deriv (fun u => f u θ)) t)
    (haa : DifferentiableAt ℝ (deriv (f t)) θ)
    {r M : ℝ} (hr : 0 < r) (hrL : r ≤ annulusRadius c t)
    (hf : |f t θ| ≤ M) (hpM : r* |p| ≤ annulusRadius c t*M)
    (hqM : r* |q| ≤ annulusRadius c t*M)
    (httM : r^2* |deriv (deriv (fun u => f u θ)) t| ≤ annulusRadius c t^2*M)
    (haaM : r^2* |deriv (deriv (f t)) θ| ≤ annulusRadius c t^2*M)
    (hmM : r^2* |deriv (fun x => deriv (f x) θ) t| ≤ annulusRadius c t^2*M)
    (hj : deriv (deriv (fun u => f u θ)) t + deriv (deriv (f t)) θ +
      2 * f t θ * (Real.cosh t)⁻¹ ^ 2 = 0)
    {a : ℝ} (hx : 1 ≤ ‖graph c (fun x y => a*f x y) t θ‖)
    (hl : 1/2 ≤ annulusRadius c t) (hs : |a| *(6*M) ≤ annulusRadius c t / 2)
    (har : |a| ≤ r^2) :
    |source c f t θ p q a r| ≤ 100*a^2*(4*(6*M)^2+(6*M)^3) := by
  have hb := scalar_to_physical hc hc1 hp hq ht ha haθ hm htt haa hr hrL hf hpM hqM httM haaM hmM
  exact outer_loss hl ((abs_nonneg _).trans hb.1) hr har
    (physical_source hc hc1 hp hq ht ha haθ hm htt haa hj hr hrL hx hb hs)


