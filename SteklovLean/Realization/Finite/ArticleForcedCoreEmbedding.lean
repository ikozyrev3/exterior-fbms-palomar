module

public import SteklovLean.Realization.Finite.ArticleForcedTailSeparation
public import SteklovLean.Realization.Finite.ArticleInitialErrorScale

@[expose] public section

/-! Injectivity across the waist of a forced half bridge. Compare the
vertical coordinates at equal corrected radii, without differentiating
the inverse radial parameter near its turning point. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped ContDiff
namespace SteklovLean.Realization.Finite.BridgeScale

theorem cosh_small {x : ℝ} (h : |x| ≤ 2) : Real.cosh x ≤ 7 := by
  have h1 : Real.cosh 1 ≤ 2 := by
    rw [Real.cosh_eq]
    have hneg : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
    linarith [Real.exp_one_lt_three]
  refine (Real.cosh_le_cosh.mpr (show |x| ≤ |2 * (1:ℝ)| by simpa using h)).trans ?_
  rw [Real.cosh_two_mul]
  nlinarith [Real.cosh_sq_sub_sinh_sq 1,Real.cosh_pos 1]

theorem short_secants {s t : ℝ} (h : s < t) (hl : -2 ≤ s) (hu : t ≤ 2) :
    Real.sinh t - Real.sinh s ≤ 7*(t-s) ∧
    |Real.cosh t - Real.cosh s| ≤ 7*(t-s) := by
  obtain ⟨x,hx,h1⟩ := exists_deriv_eq_slope Real.sinh h Real.continuous_sinh.continuousOn
    (fun y _ => (Real.hasDerivAt_sinh y).differentiableAt.differentiableWithinAt)
  obtain ⟨y,hy,h2⟩ := exists_deriv_eq_slope Real.cosh h Real.continuous_cosh.continuousOn
    (fun z _ => (Real.hasDerivAt_cosh z).differentiableAt.differentiableWithinAt)
  rw [Real.deriv_sinh] at h1
  rw [Real.deriv_cosh] at h2
  have Hx := cosh_small (abs_le.mpr ⟨hl.trans hx.1.le,hx.2.le.trans hu⟩)
  have Hy := cosh_small (abs_le.mpr ⟨hl.trans hy.1.le,hy.2.le.trans hu⟩)
  have H : |Real.sinh y| ≤ 7 := by
    have hn := Real.sinh_lt_cosh (-y)
    rw [Real.sinh_neg,Real.cosh_neg] at hn
    exact abs_le.mpr ⟨by linarith,(Real.sinh_lt_cosh y).le.trans Hy⟩
  rw [h1] at Hx
  rw [h2,abs_div,abs_of_pos (sub_pos.mpr h)] at H
  exact ⟨(div_le_iff₀ (sub_pos.mpr h)).mp Hx,(div_le_iff₀ (sub_pos.mpr h)).mp H⟩

theorem radial_product_nonneg {s t : ℝ} (h : s < t) :
    0 ≤ (Real.cosh t - Real.cosh s)*(Real.sinh t + Real.sinh s) := by
  rcases le_total (-s) t with hst | hst
  · have H := Real.sinh_le_sinh.mpr hst
    rw [Real.sinh_neg] at H
    exact mul_nonneg (sub_nonneg.mpr (Real.cosh_le_cosh.mpr
      (abs_le.mpr ⟨by linarith [le_abs_self t],h.le.trans (le_abs_self _)⟩))) (by linarith)
  · have H := Real.sinh_le_sinh.mpr hst
    rw [Real.sinh_neg] at H
    exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (Real.cosh_le_cosh.mpr
      (abs_le.mpr ⟨by linarith [neg_le_abs s],hst.trans (neg_le_abs _)⟩))) (by linarith)

variable {χ : ℝ → ℝ} (hc : ContDiff ℝ ∞ χ) (he : ∀ x, χ (-x) = χ x)
    (hs : tsupport χ ⊆ Ioo (-1) 1) (hn : ∀ x, 0 ≤ χ x) (hm : 0 < forceMass χ)
    {a k c φ ρ R α : ℝ} (ha : 0 < a)
    (hk : a*(14+3*|k|/4) ≤ 1/32) (hb : |c| ≤ 1/64)
    (B : ℝ → ℝ → ℝ) (hR : 0 < R)
    (hB : ScaledHolder.MemScaledHolder (Metric.ball (0 : ℝ × ℝ) R) 6 α R
      (Function.uncurry B))
    (hM : ScaledHolder.scaledHolderNorm (Metric.ball (0 : ℝ × ℝ) R) 6 α R
      (Function.uncurry B) ≤ R/64)
    (hz : fderiv ℝ (Function.uncurry B) 0 = 0)

include hc he hs hn hm ha hk hb in
theorem small_shift (s : ℝ) (hφ : |φ| ≤ Real.pi/2) :
    |a*Real.cosh s - forcedFactor χ a k c s φ| ≤ a/16 := by
  rw [abs_sub_comm]
  change |forcedRadius true χ a k 0 c φ s - _| ≤ _
  unfold forcedRadius
  rw [sub_right_comm]
  refine ((abs_sub _ _).trans (add_le_add (raw_radius_error true a k s φ (fun _ => hφ))
    (force_radial_shift hc he hs hn hm ha 0 c s φ))).trans ?_
  rw [abs_zero]
  have H : a*(10+|k|/4) ≤ 1/32 := by nlinarith [abs_nonneg k]
  linarith [mul_le_mul_of_nonneg_left H ha.le,mul_le_mul_of_nonneg_left hb ha.le]

include hc he hs hn hm ha hk hb hR hB hM hz in
theorem waist_order {s t r : ℝ} (hφ : |φ| ≤ Real.pi/2) (h : s < t)
    (hl : -2 ≤ s) (hu : t ≤ 2) (hsR : a*Real.cosh s < R) (htR : a*Real.cosh t < R)
    (hsr : forcedFactor χ a k c s φ = r) (htr : forcedFactor χ a k c t φ = r) :
    forcedHalf χ a k c B s φ 2 < forcedHalf χ a k c B t φ 2 := by
  have h1 := small_shift hc he hs hn hm ha hk hb s hφ
  have h2 := small_shift hc he hs hn hm ha hk hb t hφ
  rw [hsr] at h1
  rw [htr] at h2
  obtain ⟨hd,hc'⟩ := short_secants h hl hu
  have hbg := middle_ray_shift B hR hB hM hz φ
    (by rwa [abs_of_pos (by positivity : 0 < a*Real.cosh s)])
    (by rwa [abs_of_pos (by positivity : 0 < a*Real.cosh t)])
  rw [← mul_sub,abs_mul,abs_of_pos ha,abs_sub_comm (Real.cosh s)] at hbg
  have hsum : -(a/8) ≤ (a*Real.cosh t-r)+(a*Real.cosh s-r) := by
    linarith [(abs_le.mp h1).1,(abs_le.mp h2).1]
  have hdelta := mul_le_mul_of_nonneg_right hsum (sub_nonneg.mpr (Real.sinh_le_sinh.mpr h.le))
  rw [forced_vertical_identity,forced_vertical_identity,hsr,htr]
  linarith [mul_le_mul_of_nonneg_left (radial_product_nonneg h) ha.le,
    mul_le_mul_of_nonneg_left hd ha.le,mul_le_mul_of_nonneg_left hc' ha.le,
    (abs_le.mp hbg).2,mul_lt_mul_of_pos_left h ha]

include hc he hs hn hm ha hk hb in
theorem tail_injective (hφ : |φ| ≤ Real.pi/2) {d : ℝ} (hd : |d| = 1) :
    InjOn (fun t => forcedFactor χ a k c (d*t) φ) (Ici 1) := by
  rw [show (fun t => forcedFactor χ a k c (d*t) φ) =
      forcedRadius true χ a (d*k) 0 c φ from funext fun t =>
        forced_reflect he true a k 0 c φ t d hd]
  have hcont : Continuous (forcedRadius true χ a (d*k) 0 c φ) :=
    (forced_radius_smooth hc true a (d*k) 0 c).continuous.comp
      (continuous_id.prodMk continuous_const)
  apply StrictMonoOn.injOn
  apply strictMonoOn_of_deriv_pos (convex_Ici _) hcont.continuousOn
  intro t ht
  have ht' : 1 ≤ t := interior_subset ht
  have hp := Real.sinh_pos_iff.mpr (show 0 < t by linarith)
  have hk' : a*(14+3*|d*k|/4) ≤ 1/4 := by rw [abs_mul,hd,one_mul]; linarith
  have hb' : |(0:ℝ)| + |c| ≤ 1/24 := by rw [abs_zero]; linarith
  exact lt_of_lt_of_le (by positivity)
    (forced_deriv_lower hc he hs hn hm ha hk' hb' (fun _ => hφ) ht')

variable (hRs : R ≤ 1/64) (hmatch : R = 5/2 * ρ) (hsize : 4*a ≤ ρ)
    (hkB : k = articleBridgeMiddleGraphTraceFreeCoefficient B) (hca : |c| *R ≤ a/64)

include ha hRs hmatch hsize hB hM hkB hca in
theorem core_bounds :
    |k| *R ≤ 3/64 ∧ a*(14+3*|k|/4) ≤ 1/32 ∧ |c| ≤ 1/64 := by
  have hR' : 0 < R := by linarith
  have hK : |k| * R ≤ 3/64 := by
    rw [hkB]
    refine (mul_le_mul_of_nonneg_right
      (articleBridgeMiddleGraphTraceFreeCoefficient_abs_le_scaledHolderNorm_of_order_six
        R α B hR' hB) hR'.le).trans ?_
    rw [div_mul_eq_mul_div, div_le_iff₀ (sq_pos_of_pos hR')]
    change 3 * ScaledHolder.scaledHolderNorm _ _ _ _ (Function.uncurry B) * R ≤ _
    linarith [mul_le_mul_of_nonneg_right hM hR'.le]
  have haw : a ≤ R/10 := by linarith
  refine ⟨hK,?_,?_⟩
  · linarith [mul_le_mul_of_nonneg_left haw (abs_nonneg k)]
  · apply le_of_mul_le_mul_right _ hR'
    linarith

include hc he hs hn hm ha hk hb hmatch hsize in
theorem core_radius {s : ℝ} (hφ : |φ| ≤ Real.pi/2)
    (hr : forcedFactor χ a k c s φ ≤ ρ) :
    0 < forcedFactor χ a k c s φ ∧ a*Real.cosh s < R := by
  have H := abs_le.mp (small_shift hc he hs hn hm ha hk hb s hφ)
  constructor <;> linarith [mul_le_mul_of_nonneg_left (Real.one_le_cosh s) ha.le]

include hc he hs hn hm ha hB hM hz hRs hmatch hsize hkB hca in
theorem core_height_order {s t : ℝ} (hφ : |φ| ≤ Real.pi/2) (h : s < t)
    (hr : forcedFactor χ a k c s φ ≤ ρ)
    (heq : forcedFactor χ a k c s φ = forcedFactor χ a k c t φ) :
    forcedHalf χ a k c B s φ 2 < forcedHalf χ a k c B t φ 2 := by
  obtain ⟨hK,hk',hb'⟩ := core_bounds ha B hB hM hRs hmatch hsize hkB hca
  have hR' : 0 < R := by linarith
  obtain ⟨hp,hw⟩ := core_radius hc he hs hn hm ha hk' hb' hmatch hsize hφ hr
  have ht := core_radius hc he hs hn hm ha hk' hb' hmatch hsize hφ (heq ▸ hr
    : forcedFactor χ a k c t φ ≤ ρ)
  by_cases hgap : 1 < t-s
  · have H (x : ℝ) (hx : a*Real.cosh x < R)
        (heqx : forcedFactor χ a k c x φ = forcedFactor χ a k c s φ) :
        |forcedHalf χ a k c B x φ 2 -
          Function.uncurry B (ray φ (forcedFactor χ a k c s φ)) - a*x| ≤ a/2 := by
      have Hc : |c| * Real.cosh x ≤ 1/64 := by
        apply le_of_mul_le_mul_left _ ha
        linarith [mul_le_mul_of_nonneg_left hx.le (abs_nonneg c)]
      rw [← heqx]
      exact forced_height_error hc he hs hn hm ha (by linarith) (by linarith)
        B hR' hB hM hz hφ hx (by linarith) (by rw [heqx,abs_of_pos hp]; linarith)
    linarith [(abs_le.mp (H s hw rfl)).2,(abs_le.mp (H t ht.2 heq.symm)).1,
      mul_lt_mul_of_pos_left hgap ha]
  apply waist_order hc he hs hn hm ha hk' hb' B hR' hB hM hz hφ h _ _ hw ht.2 heq rfl
  · by_contra hneg
    have H := tail_injective hc he hs hn hm ha hk' hb' hφ (d := -1) (by norm_num)
      (show -s ∈ Ici (1:ℝ) by simp only [mem_Ici]; linarith)
      (show -t ∈ Ici (1:ℝ) by simp only [mem_Ici]; linarith) (by simpa using heq)
    linarith
  · by_contra hpos
    have H := tail_injective hc he hs hn hm ha hk' hb' hφ (d := 1) abs_one
      (show s ∈ Ici (1:ℝ) by simp only [mem_Ici]; linarith)
      (show t ∈ Ici (1:ℝ) by simp only [mem_Ici]; linarith) (by simpa using heq)
    linarith

def coreDomain (χ : ℝ → ℝ) (a k c ρ : ℝ) :=
  {p : ℝ × ℝ | |p.2| ≤ Real.pi/2 ∧ forcedFactor χ a k c p.1 p.2 ≤ ρ}

def coreMap (χ : ℝ → ℝ) (a k c ρ : ℝ) (B : ℝ → ℝ → ℝ)
    (p : coreDomain χ a k c ρ) :=
  sphereChart (forcedHalf χ a k c B p.val.1 p.val.2)

theorem coreMap_range (χ : ℝ → ℝ) (a k c ρ : ℝ) (B : ℝ → ℝ → ℝ) :
    range (coreMap χ a k c ρ B) = forcedPatch χ a k c ρ B := by
  ext X
  constructor
  · rintro ⟨p,rfl⟩
    exact ⟨_,_,p.property.1,p.property.2,rfl⟩
  · rintro ⟨s,φ,hφ,hr,rfl⟩
    exact ⟨⟨(s,φ),hφ,hr⟩,rfl⟩

include hc he hs hn hm ha hk hb hmatch hsize in
theorem core_compact : IsCompact (coreDomain χ a k c ρ) := by
  apply ((isCompact_Icc (a := -(R/a)) (b := R/a)).prod
    (isCompact_Icc (a := -(Real.pi/2)) (b := Real.pi/2))).of_isClosed_subset
  · exact (isClosed_le continuous_snd.abs continuous_const).inter
      (isClosed_le (forced_radius_smooth hc true a k 0 c).continuous continuous_const)
  rintro ⟨s,φ⟩ ⟨hφ,hr⟩
  refine ⟨abs_le.mp ?_,abs_le.mp hφ⟩
  have h := (core_radius hc he hs hn hm ha hk hb hmatch hsize hφ hr).2
  have H := Real.sinh_lt_cosh |s|
  rw [Real.cosh_abs] at H
  exact (Real.self_le_sinh_iff.mpr (abs_nonneg s)).trans (H.le.trans
    ((le_div_iff₀ ha).mpr (by rw [mul_comm]; exact h.le)))

theorem core_xy (χ : ℝ → ℝ) (a k c : ℝ) (B : ℝ → ℝ → ℝ) (s φ : ℝ) :
    forcedHalf χ a k c B s φ 0 = forcedFactor χ a k c s φ * Real.cos φ ∧
    forcedHalf χ a k c B s φ 1 = forcedFactor χ a k c s φ * Real.sin φ :=
  forced_horizontal true χ a k 0 c B s φ

theorem polar_unique {r u φ ψ : ℝ} (hr : 0 < r) (hu : 0 < u)
    (hφ : |φ| ≤ Real.pi/2) (hψ : |ψ| ≤ Real.pi/2)
    (hx : r * Real.cos φ = u * Real.cos ψ) (hy : r * Real.sin φ = u * Real.sin ψ) :
    r = u ∧ φ = ψ := by
  have norm (x θ : ℝ) : (x * Real.cos θ)^2 + (x * Real.sin θ)^2 = x^2 := by
    rw [mul_pow,mul_pow,← mul_add,Real.cos_sq_add_sin_sq,mul_one]
  have H := norm r φ
  rw [hx,hy,norm] at H
  have heq : r = u := by nlinarith
  subst u
  exact ⟨rfl,Real.strictMonoOn_sin.injOn (abs_le.mp hφ) (abs_le.mp hψ)
    (mul_left_cancel₀ hr.ne' hy)⟩


include hc he hs hn hm ha hk hb hmatch hsize hB in
theorem core_cont :
    Continuous (fun p : coreDomain χ a k c ρ => forcedHalf χ a k c B p.val.1 p.val.2) := by
  let S := fun p : coreDomain χ a k c ρ => p.val.1
  let P := fun p : coreDomain χ a k c ρ => p.val.2
  have hS : Continuous S := continuous_subtype_val.fst
  have hP : Continuous P := continuous_subtype_val.snd
  have hf : Continuous (fun p => forcedFactor χ a k c (S p) (P p)) :=
    (forced_radius_smooth hc true a k 0 c).continuous.comp continuous_subtype_val
  have hg : Continuous (fun p => Function.uncurry B (ray (P p) (a*Real.cosh (S p)))) := by
    have hD : Continuous (fun p => ray (P p) (a*Real.cosh (S p))) := by unfold ray; fun_prop
    apply (show ContinuousOn (Function.uncurry B) (Metric.ball 0 R) from
      hB.2.2.2.1.continuousOn).comp_continuous hD
    intro p
    have H : a*Real.cosh (S p) < R :=
      (core_radius hc he hs hn hm ha hk hb hmatch hsize p.property.1 p.property.2).2
    rw [Metric.mem_ball,dist_zero_right]
    refine lt_of_le_of_lt ((norm_prod_le_iff).mpr ?_) H
    simp only [ray,Real.norm_eq_abs,abs_mul,abs_of_pos ha,abs_of_pos (Real.cosh_pos _)]
    exact ⟨mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _),
      mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)⟩
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
    (f := fun p i => forcedHalf χ a k c B (S p) (P p) i)
  apply continuous_pi
  intro i
  fin_cases i
  · change Continuous (fun p => forcedHalf χ a k c B (S p) (P p) 0)
    simp only [forced_first]
    exact (Real.continuous_cos.comp hP).mul hf
  · change Continuous (fun p => forcedHalf χ a k c B (S p) (P p) 1)
    simp only [(core_xy χ a k c B _ _).2]
    exact hf.mul (Real.continuous_sin.comp hP)
  · change Continuous (fun p => forcedHalf χ a k c B (S p) (P p) 2)
    simp only [forced_vertical_identity]
    exact ((continuous_const.mul hS).add hg).add
      (((continuous_const.mul (Real.continuous_cosh.comp hS)).sub hf).mul
        (Real.continuous_sinh.comp hS))

include hc he hs hn hm ha hB hM hz hRs hmatch hsize hkB hca in
theorem coreMap_embedding : IsClosedEmbedding (coreMap χ a k c ρ B) := by
  obtain ⟨_,hk',hb'⟩ := core_bounds ha B hB hM hRs hmatch hsize hkB hca
  let _ : CompactSpace (coreDomain χ a k c ρ) := isCompact_iff_compactSpace.mp
    (core_compact hc he hs hn hm ha hk' hb' hmatch hsize)
  let g := fun p : coreDomain χ a k c ρ => forcedHalf χ a k c B p.val.1 p.val.2
  have hg : Continuous g := core_cont hc he hs hn hm ha hk' hb' B hB hmatch hsize
  have hd (p : coreDomain χ a k c ρ) : 0 < sphereChartDenom (g p) := by
    have hp := (core_radius hc he hs hn hm ha hk' hb' hmatch hsize p.property.1 p.property.2).1
    have H := mul_le_of_le_one_left hp.le (Real.cos_le_one p.val.2)
    unfold sphereChartDenom g
    rw [forced_first]
    linarith [p.property.2,sq_nonneg ‖forcedHalf χ a k c B p.val.1 p.val.2‖]
  have H : Continuous (coreMap χ a k c ρ B) := continuous_iff_continuousAt.mpr fun p =>
    (sphereChart_contDiffAt_of_denom_ne (g p) (hd p).ne').continuousAt.comp
      (f := g) (hg.continuousAt (x := p))
  apply H.isClosedEmbedding
  intro p q e
  have E := congrArg sphereChartInverse e
  change sphereChartInverse (sphereChart (g p)) = sphereChartInverse (sphereChart (g q)) at E
  rw [sphereChartInverse_leftInverse_of_denom_pos _ (hd p),
    sphereChartInverse_leftInverse_of_denom_pos _ (hd q)] at E
  rcases p with ⟨⟨s,φ⟩,hφ,hr⟩
  rcases q with ⟨⟨t,ψ⟩,hψ,hu⟩
  change forcedHalf χ a k c B s φ = forcedHalf χ a k c B t ψ at E
  have hs' := (core_radius hc he hs hn hm ha hk' hb' hmatch hsize hφ hr).1
  have ht' := (core_radius hc he hs hn hm ha hk' hb' hmatch hsize hψ hu).1
  obtain ⟨x,y⟩ := core_xy χ a k c B s φ
  obtain ⟨X,Y⟩ := core_xy χ a k c B t ψ
  rw [E,X] at x
  rw [E,Y] at y
  obtain ⟨eq,rfl⟩ := polar_unique hs' ht' hφ hψ x.symm y.symm
  rcases lt_trichotomy s t with h | rfl | h
  · have hlt := core_height_order hc he hs hn hm ha B hB hM hz hRs hmatch hsize hkB hca hφ h hr eq
    rw [E] at hlt
    exact (lt_irrefl _ hlt).elim
  · rfl
  · have hlt := core_height_order hc he hs hn hm ha B hB hM hz hRs hmatch hsize hkB hca hφ h hu eq.symm
    rw [E] at hlt
    exact (lt_irrefl _ hlt).elim

theorem eventually_core_data (K : ℝ) (hK : 0 < K) :
    ∀ᶠ t : ℝ in 𝓝[>] 0,
    let R := articleInitialErrorMatchingRadius t
    let ρ := articleInitialErrorRho t
    ∀ (χ : ℝ → ℝ), ContDiff ℝ ∞ χ → (∀ x, χ (-x) = χ x) →
    tsupport χ ⊆ Ioo (-1) 1 → (∀ x, 0 ≤ χ x) → 0 < forceMass χ →
    ∀ (a c α : ℝ) (B : ℝ → ℝ → ℝ),
    0 < a → a ≤ K*t → |c| ≤ K*a →
    ScaledHolder.MemScaledHolder (Metric.ball (0 : ℝ × ℝ) R) 6 α R
      (Function.uncurry B) →
    ScaledHolder.scaledHolderNorm (Metric.ball (0 : ℝ × ℝ) R) 6 α R
      (Function.uncurry B) ≤ K*R^2 →
    fderiv ℝ (Function.uncurry B) 0 = 0 →
    let k := articleBridgeMiddleGraphTraceFreeCoefficient B
    IsClosedEmbedding (coreMap χ a k c ρ B) ∧
    a*(14+3*|k|/4) ≤ 1/4 ∧ |c| ≤ 1/24 ∧ a*(Real.cosh 1 + 1) ≤ ρ ∧ 4*ρ < 1 := by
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
  intro R ρ χ hc he hs hn hm a c α B ha haw hca hB hM hz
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
  have hca' : |c| * R ≤ a/64 := by
    linarith [mul_le_mul_of_nonneg_right hca hR.le,mul_lt_mul_of_pos_left hKR' ha]
  let k := articleBridgeMiddleGraphTraceFreeCoefficient B
  obtain ⟨_,hk,hb⟩ := core_bounds (k := k) ha B hB hM' hRs.le rfl ha' rfl hca'
  have h1 : Real.cosh 1 ≤ 2 := by
    rw [Real.cosh_eq]
    have hneg : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
    linarith [Real.exp_one_lt_three]
  refine ⟨coreMap_embedding hc he hs hn hm ha B hB hM' hz hRs.le rfl ha' rfl hca',?_,?_,?_,?_⟩
  · change a*(14+3*|k|/4) ≤ 1/4
    linarith
  · linarith
  · nlinarith
  · rw [show R = 5/2*ρ from rfl] at hRs
    linarith


end SteklovLean.Realization.Finite.BridgeScale
