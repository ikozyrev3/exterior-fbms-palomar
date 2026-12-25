module

public import SteklovLean.Realization.Finite.ArticleForcedFullImmersion

@[expose] public section

/-! Injectivity of the full forced core with both angular force components.
The trace-free correction loses a factor cosh σ in horizontal projection,
which controls its vertical effect uniformly along each meridian. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
set_option autoImplicit false
namespace SteklovLean.Realization.Finite.BridgeScale

variable {χ : ℝ → ℝ} (hc : ContDiff ℝ ∞ χ) (he : ∀ x, χ (-x) = χ x)
    (hs : tsupport χ ⊆ Ioo (-1) 1) (hn : ∀ x, 0 ≤ χ x) (hm : 0 < forceMass χ)
    {a k b c φ s t R α ρ : ℝ} (ha : 0 < a) (hk : a*(14+3*|k|/4) ≤ 1/4)
    (hb : |b|+|c| ≤ 1/24) (B : ℝ → ℝ → ℝ)
    (hB : ScaledHolder.MemScaledHolder (Metric.ball (0 : ℝ × ℝ) R) 6 α R
      (Function.uncurry B))
    (hM : ScaledHolder.scaledHolderNorm (Metric.ball (0 : ℝ × ℝ) R) 6 α R
      (Function.uncurry B) ≤ R/64)
    (hz : fderiv ℝ (Function.uncurry B) 0 = 0)
    (hsize : 2*a ≤ ρ) (hmatch : R = 5/2*ρ)
    (hka : a * |k| ≤ 1/8) (hβ : (|b|+|c|)*R ≤ a/64)

include hc he hs hn hm ha hka hβ in
theorem full_shift (φ : ℝ) (hw : a*Real.cosh s < R) :
    |a*Real.cosh s - forcedRadius false χ a k b c φ s| * Real.cosh s ≤ a/16 := by
  have hr : |rawRadius false a k s φ - a*Real.cosh s| * Real.cosh s ≤ a^2*|k|/4 := by
    simp only [rawRadius,Bool.false_eq_true,ite_false,articleFullBridgeRadialCoefficient,
      sub_right_comm,sub_self,zero_sub,abs_neg,abs_div,abs_mul,abs_of_pos (Real.cosh_pos s),
      abs_of_nonneg (sq_nonneg a),abs_of_pos (by norm_num : (0:ℝ)<1/4)]
    rw [div_mul_cancel₀ _ (Real.cosh_pos _).ne']
    apply (mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)).trans
    apply (mul_le_of_le_one_right (by positivity) (Real.abs_tanh_lt_one s).le).trans
    exact le_of_eq (by ring)
  have hforce := mul_le_mul_of_nonneg_right (force_radial_shift hc he hs hn hm ha b c s φ)
    (Real.cosh_pos s).le
  have hsmall : (|b|+|c|)*Real.cosh s ≤ 1/64 := by
    apply le_of_mul_le_mul_left _ ha
    linarith [mul_le_mul_of_nonneg_left hw.le (show 0 ≤ |b|+|c| by positivity)]
  rw [abs_sub_comm]
  unfold forcedRadius
  rw [sub_right_comm]
  refine (mul_le_mul_of_nonneg_right (abs_sub _ _) (Real.cosh_pos s).le).trans ?_
  linarith [mul_le_mul_of_nonneg_left hka ha.le,mul_le_mul_of_nonneg_left hsmall ha.le]

include hc he hs hn hm ha hk hb in
theorem full_outgoing (φ : ℝ) {d : ℝ} (hd : |d| = 1) :
    InjOn (fun t => forcedRadius false χ a k b c φ (d*t)) (Ici 1) := by
  rw [show (fun t => forcedRadius false χ a k b c φ (d*t)) =
      forcedRadius false χ a (d*k) b c φ from funext fun t =>
        forced_reflect he false a k b c φ t d hd]
  have hcont : Continuous (forcedRadius false χ a (d*k) b c φ) :=
    (forced_radius_smooth hc false a (d*k) b c).continuous.comp
      (continuous_id.prodMk continuous_const)
  apply StrictMonoOn.injOn
  apply strictMonoOn_of_deriv_pos (convex_Ici _) hcont.continuousOn
  intro t ht
  have ht' : 1 ≤ t := interior_subset ht
  have hp := Real.sinh_pos_iff.mpr (show 0 < t by linarith)
  have hk' : a*(14+3*|d*k|/4) ≤ 1/4 := by rwa [abs_mul,hd,one_mul]
  exact lt_of_lt_of_le (by positivity)
    (forced_deriv_lower hc he hs hn hm ha hk' hb (by simp) ht')

include hc he hs hn hm ha hk hb hB hM hz hka hβ in
theorem full_height_order (h : s < t) (hw : a*Real.cosh s < R) (ht : a*Real.cosh t < R)
    (e : forcedRadius false χ a k b c φ t = forcedRadius false χ a k b c φ s) :
    fullLift χ a k b c B (s,φ) 2 < fullLift χ a k b c B (t,φ) 2 := by
  have hR : 0 < R := lt_trans (by positivity) hw
  have h1 := full_shift hc he hs hn hm ha hka hβ φ hw
  have h2 := full_shift hc he hs hn hm ha hka hβ φ ht
  rw [e] at h2
  have hs' := (le_mul_of_one_le_right (abs_nonneg _) (Real.one_le_cosh s)).trans h1
  have ht' := (le_mul_of_one_le_right (abs_nonneg _) (Real.one_le_cosh t)).trans h2
  have hbg := middle_ray_shift B hR hB hM hz φ
    (by rwa [abs_of_pos (by positivity : 0 < a*Real.cosh s)])
    (by rwa [abs_of_pos (by positivity : 0 < a*Real.cosh t)])
  rw [full_vertical,full_vertical,e]
  by_cases hgap : 1 < t-s
  · have H (x y : ℝ) (hy : |y| * Real.cosh x ≤ a/16) : |y * Real.sinh x| ≤ a/16 := by
      have hn' := Real.sinh_lt_cosh (-x)
      rw [Real.sinh_neg,Real.cosh_neg] at hn'
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_left (abs_le.mpr
        ⟨by linarith,(Real.sinh_lt_cosh x).le⟩) (abs_nonneg _)).trans hy
    have hd : |a*Real.cosh s-a*Real.cosh t| ≤ a/8 := by
      apply abs_le.mpr
      constructor <;> linarith [(abs_le.mp hs').1,(abs_le.mp hs').2,
        (abs_le.mp ht').1,(abs_le.mp ht').2]
    linarith [(abs_le.mp (H s _ h1)).2,(abs_le.mp (H t _ h2)).1,
      (abs_le.mp hbg).2,mul_lt_mul_of_pos_left hgap ha]
  have hl : -2 ≤ s := by
    by_contra hneg
    have H := full_outgoing hc he hs hn hm ha hk hb φ (d := -1) (by norm_num)
      (show -t ∈ Ici (1:ℝ) by simp only [mem_Ici]; linarith)
      (show -s ∈ Ici (1:ℝ) by simp only [mem_Ici]; linarith) (by simpa using e)
    linarith
  have hu : t ≤ 2 := by
    by_contra hpos
    have H := full_outgoing hc he hs hn hm ha hk hb φ (d := 1) abs_one
      (show t ∈ Ici (1:ℝ) by simp only [mem_Ici]; linarith)
      (show s ∈ Ici (1:ℝ) by simp only [mem_Ici]; linarith) (by simpa using e)
    linarith
  obtain ⟨hd,hc'⟩ := short_secants h hl hu
  rw [← mul_sub,abs_mul,abs_of_pos ha,abs_sub_comm (Real.cosh s)] at hbg
  let r := forcedRadius false χ a k b c φ s
  have hsum : -(a/8) ≤ (a*Real.cosh t-r)+(a*Real.cosh s-r) := by
    unfold r
    linarith [(abs_le.mp hs').1,(abs_le.mp ht').1]
  have hdelta := mul_le_mul_of_nonneg_right hsum (sub_nonneg.mpr (Real.sinh_le_sinh.mpr h.le))
  unfold r at hdelta
  linarith [mul_le_mul_of_nonneg_left (radial_product_nonneg h) ha.le,
    mul_le_mul_of_nonneg_left hd ha.le,mul_le_mul_of_nonneg_left hc' ha.le,
    (abs_le.mp hbg).2,mul_lt_mul_of_pos_left h ha]

theorem polar_angle_unique {r u φ ψ : ℝ} (hr : 0 < r) (hu : 0 < u)
    (hx : r * Real.cos φ = u * Real.cos ψ) (hy : r * Real.sin φ = u * Real.sin ψ) :
    r = u ∧ (φ : Real.Angle) = (ψ : Real.Angle) := by
  have norm (x θ : ℝ) : (x * Real.cos θ)^2 + (x * Real.sin θ)^2 = x^2 := by
    rw [mul_pow,mul_pow,← mul_add,Real.cos_sq_add_sin_sq,mul_one]
  have H := norm r φ
  rw [hx,hy,norm] at H
  have heq : r = u := by nlinarith
  subst u
  exact ⟨rfl,Real.Angle.cos_sin_inj (mul_left_cancel₀ hr.ne' hx) (mul_left_cancel₀ hr.ne' hy)⟩

include hc he hs hn hm ha hk hb hB hM hz hsize hmatch hka hβ in
theorem fullCore_embedding : IsClosedEmbedding (fullCoreMap χ a k b c ρ B) := by
  let _ : CompactSpace (fullDomain χ a k b c ρ) :=
    isCompact_iff_compactSpace.mp (fullDomain_compact hc he hs hn hm ha hk hb hsize hmatch)
  apply (fullCoreMap_continuous hc he hs hn hm ha hk hb B hB hsize hmatch).isClosedEmbedding
  rintro ⟨⟨s,φ⟩,hs'⟩ ⟨⟨t,ψ⟩,ht'⟩ E
  change fullPoint χ a k b c B (s,φ) = fullPoint χ a k b c B (t,ψ) at E
  obtain ⟨hp,hw,_⟩ := full_domain_bounds hc he hs hn hm ha hk hb hsize hmatch hs'
  obtain ⟨hq,hu,_⟩ := full_domain_bounds hc he hs hn hm ha hk hb hsize hmatch ht'
  have xy (z : ℝ) (θ : Real.Angle) :
      fullPoint χ a k b c B (z,θ) 0 = fullRadius χ a k b c (z,θ) * Real.cos θ.toReal ∧
      fullPoint χ a k b c B (z,θ) 1 = fullRadius χ a k b c (z,θ) * Real.sin θ.toReal := by
    have H := full_horizontal χ a k b c B (z,θ.toReal)
    simp only [fullLift,← fullRadius_coe,Real.Angle.coe_toReal] at H
    exact H
  obtain ⟨x,y⟩ := xy s φ
  obtain ⟨X,Y⟩ := xy t ψ
  rw [E,X] at x
  rw [E,Y] at y
  obtain ⟨er,ea⟩ := polar_angle_unique hp hq x.symm y.symm
  rw [Real.Angle.coe_toReal,Real.Angle.coe_toReal] at ea
  subst ψ
  have eq : forcedRadius false χ a k b c φ.toReal t =
      forcedRadius false χ a k b c φ.toReal s := by
    rw [← fullRadius_coe,← fullRadius_coe,Real.Angle.coe_toReal]
    exact er.symm
  have ez : fullLift χ a k b c B (s,φ.toReal) 2 = fullLift χ a k b c B (t,φ.toReal) 2 := by
    simp only [fullLift,Real.Angle.coe_toReal,E]
  rcases lt_trichotomy s t with h | rfl | h
  · exact ((full_height_order hc he hs hn hm ha hk hb B hB hM hz hka hβ h hw hu eq).ne ez).elim
  · rfl
  · exact ((full_height_order hc he hs hn hm ha hk hb B hB hM hz hka hβ h hu hw eq.symm).ne ez.symm).elim

theorem eventually_full_bounds (K : ℝ) (hK : 0 < K) :
    ∀ᶠ t : ℝ in 𝓝[>] 0,
    let R := articleInitialErrorMatchingRadius t
    let ρ := articleInitialErrorRho t
    ∀ (a b c α : ℝ) (B : ℝ → ℝ → ℝ),
    0 < a → a ≤ K*t → |b|+|c| ≤ K*a →
    ScaledHolder.MemScaledHolder (Metric.ball (0 : ℝ × ℝ) R) 6 α R
      (Function.uncurry B) →
    ScaledHolder.scaledHolderNorm (Metric.ball (0 : ℝ × ℝ) R) 6 α R
      (Function.uncurry B) ≤ K*R^2 →
    let k := articleBridgeMiddleGraphTraceFreeCoefficient B
    a*(14+3*|k|/4) ≤ 1/4 ∧ |b|+|c| ≤ 1/24 ∧ a*(Real.cosh 1+1) ≤ ρ ∧
    ScaledHolder.scaledHolderNorm (Metric.ball (0 : ℝ × ℝ) R) 6 α R
      (Function.uncurry B) ≤ R/64 ∧ a*|k| ≤ 1/8 ∧ (|b|+|c|)*R ≤ a/64 := by
  have hlim : Tendsto articleInitialErrorRho (𝓝[>] 0) (𝓝 0) := by
    unfold articleInitialErrorRho
    simpa using
      (Real.continuous_sqrt.continuousAt (x := 0)).continuousWithinAt (s := Ioi 0) |>.tendsto
  have hRlim : Tendsto articleInitialErrorMatchingRadius (𝓝[>] 0) (𝓝 0) := by
    unfold articleInitialErrorMatchingRadius
    simpa using
      hlim.const_mul (5/2 : ℝ)
  have h1 := hRlim.eventually (gt_mem_nhds (show (0:ℝ) < 1/64 by norm_num))
  have h2 := hRlim.eventually (gt_mem_nhds (show 0 < 1/64/K by positivity))
  filter_upwards [self_mem_nhdsWithin,h1,h2] with t ht hRs hKR
  intro R ρ a b c α B ha haw hca hB hM k
  change 0 < t at ht
  change R < 1/64 at hRs
  change R < 1/64/K at hKR
  have hp : 0 < ρ := Real.sqrt_pos.mpr ht
  have hR : 0 < R := mul_pos (by norm_num : (0:ℝ) < 5/2) hp
  have hsq : ρ^2 = t := articleInitialErrorRho_sq ht.le
  have hKR' := (lt_div_iff₀ hK).mp hKR
  have ha' : 4*a ≤ ρ := by
    rw [← hsq] at haw
    have hw : K*ρ < 1/4 := by
      rw [show R = 5/2*ρ from rfl] at hKR'
      linarith
    linarith [mul_lt_mul_of_pos_left hw hp]
  have hM' : ScaledHolder.scaledHolderNorm (Metric.ball (0 : ℝ × ℝ) R) 6 α R
      (Function.uncurry B) ≤ R/64 := by linarith [mul_lt_mul_of_pos_left hKR' hR]
  have hca' : (|b|+|c|) * R ≤ a/64 := by
    linarith [mul_le_mul_of_nonneg_right hca hR.le,mul_lt_mul_of_pos_left hKR' ha]
  have hmatch : R = 5/2*ρ := rfl
  have hsmall : a ≤ R/10 := by linarith
  have hK' : |k| * R ≤ 3/64 := by
    unfold k
    refine (mul_le_mul_of_nonneg_right
      (articleBridgeMiddleGraphTraceFreeCoefficient_abs_le_scaledHolderNorm_of_order_six
        R α B hR hB) hR.le).trans ?_
    rw [div_mul_eq_mul_div, div_le_iff₀ (sq_pos_of_pos hR)]
    change 3 * ScaledHolder.scaledHolderNorm _ _ _ _ (Function.uncurry B) * R ≤ _
    linarith [mul_le_mul_of_nonneg_right hM' hR.le]
  have hka : a * |k| ≤ 1/8 := by
    linarith [mul_le_mul_of_nonneg_right hsmall (abs_nonneg k)]
  have hk : a*(14+3*|k|/4) ≤ 1/4 := by linarith
  have hb : |b|+|c| ≤ 1/24 := by
    apply le_of_mul_le_mul_right _ hR
    linarith
  have h1 : Real.cosh 1 ≤ 2 := by
    rw [Real.cosh_eq]
    have hneg : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
    linarith [Real.exp_one_lt_three]
  exact ⟨hk,hb,by nlinarith,hM',hka,hca'⟩


end SteklovLean.Realization.Finite.BridgeScale
