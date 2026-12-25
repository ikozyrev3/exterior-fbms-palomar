module

public import SteklovLean.Realization.Finite.ArticleForcedCoreEmbedding
public import SteklovLean.Realization.Finite.ArticleHalfBridgeLocalRegularity

@[expose] public section

/-! Regularity of the forced half-core through the turning set of the
horizontal projection. At a stationary radius the vertical derivative
contains a positive term a cosh² σ. -/
noncomputable section
open Set Topology Filter
open scoped ContDiff
set_option autoImplicit false
namespace SteklovLean.Realization.Finite.BridgeScale

def forcedLift (χ : ℝ → ℝ) (a k c : ℝ) (B : ℝ → ℝ → ℝ) (p : ℝ × ℝ) :=
  forcedHalf χ a k c B p.1 p.2

variable {χ : ℝ → ℝ} (hc : ContDiff ℝ ∞ χ) (he : ∀ x, χ (-x) = χ x)
    (hs : tsupport χ ⊆ Ioo (-1) 1) (hn : ∀ x, 0 ≤ χ x) (hm : 0 < forceMass χ)
    {a k c φ s R α : ℝ} (ha : 0 < a) (hk : a*(14+3*|k|/4) ≤ 1/4)
    (hb : |c| ≤ 1/24) (B : ℝ → ℝ → ℝ)
    (hB : ScaledHolder.MemScaledHolder (Metric.ball (0 : ℝ × ℝ) R) 6 α R
      (Function.uncurry B))
    (hM : ScaledHolder.scaledHolderNorm (Metric.ball (0 : ℝ × ℝ) R) 6 α R
      (Function.uncurry B) ≤ R/64)
    (hz : fderiv ℝ (Function.uncurry B) 0 = 0)
    (hφ : |φ| ≤ Real.pi/2) (hw : a*Real.cosh s < R)

include hc ha hB hw in
theorem forcedLift_regular (k c φ : ℝ) :
    ContDiffAt ℝ 6 (forcedLift χ a k c B) (s,φ) := by
  have hN : ContDiff ℝ ∞ (fun p : ℝ × ℝ => articleBridgeNormal p.1 p.2) := by
    simp only [articleBridgeNormal,Real.Angle.cos_coe,Real.Angle.sin_coe,
      Real.tanh_eq_sinh_div_cosh]
    fun_prop (disch := intro x; exact (Real.cosh_pos _).ne')
  have hraw := articleHalfBridgeRawLift_contDiffAt_of_le_six 6 le_rfl a k s φ R α
    (Function.uncurry B) ha.le hw hB
  exact hraw.add (((force_height_smooth hc a 0 c).smul hN).contDiffAt.of_le (by simp))

theorem ray_norm (φ t : ℝ) : ‖ray φ t‖ ≤ |t| := by
  apply (norm_prod_le_iff).mpr
  simp only [ray,Real.norm_eq_abs,abs_mul]
  exact ⟨mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _),
    mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)⟩

include ha hB hM hz hw in
theorem middle_sigma (φ : ℝ) :
    ∃ m : ℝ, HasDerivAt (fun t => Function.uncurry B (ray φ (a*Real.cosh t))) m s ∧
      |m| ≤ a*Real.cosh s/64 := by
  let p := ray φ (a*Real.cosh s)
  have hR : 0 < R := lt_trans (by positivity) hw
  have hp : ‖p‖ < R := (ray_norm φ _).trans_lt (by
    rw [abs_of_pos (by positivity : 0 < a*Real.cosh s)]; exact hw)
  have hx : p ∈ Metric.ball (0 : ℝ × ℝ) R := by simpa [Metric.mem_ball] using hp
  have hd := ((hB.2.2.2.1 p hx).contDiffAt (Metric.isOpen_ball.mem_nhds hx)).differentiableAt
    (by norm_num)
  have hg : ‖fderiv ℝ (Function.uncurry B) p‖ ≤ 1/64 := by
    refine (articleBridgeMiddleGraph_fderiv_norm_le_of_order_six_and_vanishing
      R α _ p hR hB hz hx).trans ?_
    refine (mul_le_mul_of_nonneg_left hp.le (div_nonneg
      (ScaledHolder.scaledHolderNorm_nonneg _ _ _ _ _) (sq_nonneg _))).trans ?_
    rw [div_mul_eq_mul_div,div_le_iff₀ (sq_pos_of_pos hR)]
    linarith [mul_le_mul_of_nonneg_right hM hR.le]
  have H := (Real.hasDerivAt_cosh s).const_mul a
  have hu : HasDerivAt (fun t => ray φ (a*Real.cosh t)) (ray φ (a*Real.sinh s)) s :=
    (H.mul_const (Real.cos φ)).prodMk (H.mul_const (Real.sin φ))
  refine ⟨_,HasFDerivAt.comp_hasDerivAt s (l := Function.uncurry B) (l' := fderiv ℝ (Function.uncurry B) p) hd.hasFDerivAt hu,?_⟩
  have hsh : |Real.sinh s| ≤ Real.cosh s := by
    have hh := Real.sinh_lt_cosh (-s)
    rw [Real.sinh_neg,Real.cosh_neg] at hh
    exact abs_le.mpr ⟨by linarith,(Real.sinh_lt_cosh s).le⟩
  rw [← Real.norm_eq_abs]
  refine ((fderiv ℝ (Function.uncurry B) p).le_opNorm _).trans ?_
  have hh := ray_norm φ (a*Real.sinh s)
  rw [abs_mul,abs_of_pos ha] at hh
  exact (mul_le_mul hg (hh.trans (mul_le_mul_of_nonneg_left hsh ha.le))
    (norm_nonneg _) (by norm_num)).trans (by linarith)

include ha hB hM hz hw in
theorem stationary_polar_height (r z : ℝ → ℝ)
    (identity : ∀ t, z t = a*t + Function.uncurry B (ray φ (a*Real.cosh t)) +
      (a*Real.cosh t-r t)*Real.sinh t)
    (hr : r s - a*Real.cosh s ≤ a/2) (hstat : HasDerivAt r 0 s) :
    a/4 < deriv z s := by
  obtain ⟨m,hder,hbound⟩ := middle_sigma ha B hB hM hz hw φ
  have H := (((hasDerivAt_id' s).const_mul a).add hder).add
    ((((Real.hasDerivAt_cosh s).const_mul a).sub hstat).mul (Real.hasDerivAt_sinh s))
  rw [show z = _ from funext identity]
  have e := H.deriv
  simp only [Pi.add_def,Pi.sub_def,Pi.mul_def,Pi.sub_apply] at e
  rw [e]

  have h1 := Real.one_le_cosh s
  linarith [mul_le_mul_of_nonneg_right hr (Real.cosh_pos s).le,(abs_le.mp hbound).1,
    congrArg (fun x => a*x) (Real.cosh_sq_sub_sinh_sq s),
    mul_nonneg ha.le (sq_nonneg (Real.cosh s-1)),mul_le_mul_of_nonneg_left h1 ha.le]

include hc he hs hn hm ha hk hb hB hM hz hφ hw in
theorem stationary_height (hstat : HasDerivAt (fun t => forcedFactor χ a k c t φ) 0 s) :
    a/4 < deriv (fun t => forcedHalf χ a k c B t φ 2) s := by
  exact stationary_polar_height ha B hB hM hz hw _ _ (φ := φ)
    (fun t => forced_vertical_identity χ a k c t φ B)
    (abs_le.mp (forced_deviation hc he hs hn hm ha hk hb s hφ)).2 hstat

theorem polar_zero {r q w φ : ℝ} (hp : 0 < r)
    (h0 : q*Real.cos φ + r*(-Real.sin φ*w) = 0)
    (h1 : q*Real.sin φ + r*(Real.cos φ*w) = 0) :
    q = 0 ∧ w = 0 := by
  have h := Real.sin_sq_add_cos_sq φ
  constructor
  · linear_combination Real.cos φ * h0 + Real.sin φ * h1 - q * h
  · apply (mul_right_inj' hp.ne').mp
    rw [mul_zero]
    linear_combination Real.cos φ * h1 - Real.sin φ * h0 - r*w*h

theorem project_zero {f : ℝ → ExteriorAmbient} {x : ℝ}
    (hf : HasDerivAt f 0 x) (i : Fin 3) : HasDerivAt (fun t => f t i) 0 x := by
  let L := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => ℝ) i
  have H := L.hasFDerivAt.comp_hasDerivAt x hf
  rw [map_zero] at H
  exact H

variable {F : ℝ × ℝ → ExteriorAmbient} {r : ℝ × ℝ → ℝ}
    (hR : Differentiable ℝ r)
    (hxy : ∀ p : ℝ × ℝ, F p 0 = r p * Real.cos p.2 ∧ F p 1 = r p * Real.sin p.2)

include hR hxy in
theorem radial_kernel {f : ℝ → ℝ × ℝ} {x : ℝ} {v : ℝ × ℝ}
    (hf : HasDerivAt f v x) (hp : 0 < r (f x)) (hzero : HasDerivAt (F ∘ f) 0 x) :
    HasDerivAt (r ∘ f) 0 x ∧ v.2 = 0 := by
  have H := (hR (f x)).hasFDerivAt.comp_hasDerivAt x hf
  have hθ : HasDerivAt (fun y => (f y).2) v.2 x :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt x hf
  have hxy' (y : ℝ) :
      (F ∘ f) y 0 = (r ∘ f) y * Real.cos (f y).2 ∧
      (F ∘ f) y 1 = (r ∘ f) y * Real.sin (f y).2 :=
    hxy (f y)
  have h0 := project_zero hzero 0
  have h1 := project_zero hzero 1
  simp_rw [fun y => (hxy' y).1] at h0
  simp_rw [fun y => (hxy' y).2] at h1
  obtain ⟨e,w⟩ := polar_zero hp ((H.mul hθ.cos).unique h0) ((H.mul hθ.sin).unique h1)
  rw [e] at H
  exact ⟨H,w⟩

include hR hxy in
theorem polar_immersion (hreg : DifferentiableAt ℝ F (s,φ)) (hp : 0 < r (s,φ))
    (hstat : HasDerivAt (fun t => r (t,φ)) 0 s →
      0 < deriv (fun t => F (t,φ) 2) s) :
    Function.Injective (fderiv ℝ F (s,φ)) := by
  let D := fderiv ℝ F (s,φ)
  have hD : HasFDerivAt F D (s,φ) := hreg.hasFDerivAt
  apply (injective_iff_map_eq_zero _).2
  intro v hv
  change D v = 0 at hv
  let f := fun t : ℝ => (s + t*v.1,φ + t*v.2)
  have hf : HasDerivAt f v 0 := by
    simpa [f] using (((hasDerivAt_id' (0:ℝ)).mul_const v.1).const_add s).prodMk
      (((hasDerivAt_id' (0:ℝ)).mul_const v.2).const_add φ)
  have hf0 : f 0 = (s,φ) := by simp [f]
  have H : HasDerivAt (F ∘ f) 0 0 := by
    rw [← hv]
    exact HasFDerivAt.comp_hasDerivAt 0 (by rw [hf0]; exact hD) hf
  have hv2 := (radial_kernel hR hxy hf (by rw [hf0]; exact hp) H).2
  apply Prod.ext _ hv2
  change v.1 = 0
  by_contra hv1
  have E : v.1 • ((1,0) : ℝ × ℝ) = v := by ext <;> simp [hv2]
  have H1 : D (1,0) = 0 := by
    have hz' : v.1 • D (1,0) = 0 := by rw [← map_smul,E,hv]
    exact (smul_eq_zero.mp hz').resolve_left hv1
  have hl : HasDerivAt (fun t => (t,φ)) ((1,0) : ℝ × ℝ) s :=
    (hasDerivAt_id' s).prodMk (hasDerivAt_const s φ)
  have H2 : HasDerivAt (F ∘ fun t => (t,φ)) 0 s := by
    rw [← H1]
    exact HasFDerivAt.comp_hasDerivAt s hD hl
  have hr := (radial_kernel hR hxy hl hp H2).1
  have H3 : deriv (fun t => F (t,φ) 2) s = 0 :=
    (project_zero H2 2).deriv
  exact (hstat hr).ne' H3

include hc he hs hn hm ha hk hb hB hM hz hφ hw in
theorem forcedLift_immersion :
    Function.Injective (fderiv ℝ (forcedLift χ a k c B) (s,φ)) := by
  have hp : 0 < forcedFactor χ a k c s φ := by
    linarith [(abs_le.mp (forced_deviation hc he hs hn hm ha hk hb s hφ)).1,
      mul_le_mul_of_nonneg_left (Real.one_le_cosh s) ha.le]
  apply polar_immersion (r := fun p => forcedFactor χ a k c p.1 p.2)
    ((forced_radius_smooth hc true a k 0 c).differentiable (by simp))
    (fun p => forced_horizontal true χ a k 0 c B p.1 p.2)
    ((forcedLift_regular hc ha B hB hw k c φ).differentiableAt (by norm_num)) hp
  intro hr
  exact lt_trans (by positivity) (stationary_height hc he hs hn hm ha hk hb B hB hM hz hφ hw hr)

theorem chart_immersion {F : ℝ × ℝ → ExteriorAmbient} {p : ℝ × ℝ}
    (hd : sphereChartDenom (F p) ≠ 0) (hf : DifferentiableAt ℝ F p)
    (hi : Function.Injective (fderiv ℝ F p)) :
    Function.Injective (fderiv ℝ (sphereChart ∘ F) p) := by
  have h := (sphereChart_contDiffAt_of_denom_ne _ hd).differentiableAt (by simp)
  rw [fderiv_comp _ h hf]
  apply Function.Injective.comp _ hi
  apply (injective_iff_map_eq_zero (fderiv ℝ sphereChart (F p))).2
  intro v hv
  have hh := sphereChart_fderiv_inner (F p) v v hd
  rw [hv,inner_zero_left,real_inner_self_eq_norm_sq] at hh
  have h0 := (div_eq_zero_iff.mp hh.symm).resolve_right (pow_ne_zero _ hd)
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp h0)

include hc he hs hn hm ha hk hb hB hM hz in
theorem core_immersion {ρ : ℝ} (hsize : 2*a ≤ ρ) (hmatch : R = 5/2*ρ)
    (hsmall : ρ < 1) {p : ℝ × ℝ} (hp : p ∈ coreDomain χ a k c ρ) :
    let F := sphereChart ∘ forcedLift χ a k c B
    ContDiffAt ℝ 6 F p ∧ Function.Injective (fderiv ℝ F p) := by
  rcases p with ⟨s,φ⟩
  obtain ⟨hφ,hp⟩ := hp
  change |φ| ≤ Real.pi/2 at hφ
  change forcedFactor χ a k c s φ ≤ ρ at hp
  have h := (abs_le.mp (forced_deviation hc he hs hn hm ha hk hb s hφ)).1
  have hw : a*Real.cosh s < R := by linarith
  have hpos : 0 < forcedFactor χ a k c s φ := by
    linarith [mul_le_mul_of_nonneg_left (Real.one_le_cosh s) ha.le]
  have hd : 0 < sphereChartDenom (forcedLift χ a k c B (s,φ)) := by
    change 0 < sphereChartDenom (forcedHalf χ a k c B s φ)
    unfold sphereChartDenom
    rw [forced_first]
    linarith [mul_le_of_le_one_left hpos.le (Real.cos_le_one φ),
      sq_nonneg ‖forcedHalf χ a k c B s φ‖]
  have hreg := forcedLift_regular hc ha B hB hw k c φ
  exact ⟨((sphereChart_contDiffAt_of_denom_ne _ hd.ne').of_le (by simp)).comp _ hreg,
    chart_immersion hd.ne' (hreg.differentiableAt (by norm_num))
      (forcedLift_immersion hc he hs hn hm ha hk hb B hB hM hz hφ hw)⟩

end SteklovLean.Realization.Finite.BridgeScale
