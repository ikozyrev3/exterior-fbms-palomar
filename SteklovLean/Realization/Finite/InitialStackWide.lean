module

public import SteklovLean.Realization.Finite.ArticleStackingGapEstimate
public import SteklovLean.Realization.Finite.InitialHalfData
public import SteklovLean.Realization.Finite.WideRing

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# The half gap of the stacking on the wide annulus

At every half centre of the stacking the vertical half gap has size `C τ |log τ|` in `C^{4,α}` on
all rings of radius comparable to `√τ`.
-/

noncomputable section
open Set Filter Metric Function
open scoped Topology ContDiff NNReal
namespace SteklovLean.Realization.Finite.InitialError
open BridgeScale ScaledHolder
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
private abbrev Plane := ℝ × ℝ

/-- Two inverses of the horizontal chart at the marks agree near the mark. -/
theorem marksInverse_eventuallyEq {W W' : Plane → Plane} {δ δ' : ℝ} (h : marksInverse W δ)
    (h' : marksInverse W' δ') : W =ᶠ[𝓝 0] W' := by
  obtain ⟨e,he,_,_,_,_,_,_,hg⟩ :=
    articleActualAnnulus_verticalGraph_height_zero_jet (θ := 0) (by norm_num : (0:ℝ)<4/5) (by norm_num)
  filter_upwards [marksInverse_chart h he hg,marksInverse_chart h' he hg] with y a b
  have := a.1.symm.trans b.1
  exact Prod.ext (add_left_cancel (congrArg Prod.fst this)) (add_left_cancel (congrArg Prod.snd this))

/-- **The half gap of the stacking on the wide annulus.** For every separated solution of the exact
matching equations, the vertical half gap at each half centre has size `E τ |log τ|` in `C^{4,e}` on
the half annuli `R/8 < |x| < 16R` for `√τ/16 ≤ R ≤ 8√τ`. The constant is chosen before `τ`. -/
theorem wide_stack_gap {W : Plane → Plane} {δ : ℝ} (hW : marksInverse W δ) (n : ℕ → ℕ) (m : ℕ)
    {q C d e : ℝ} (hq : 0 < q) (hq1 : q < 1) (hC : 0 < C) (hd : 0 < d) (he : 0 < e) (he1 : e < 1) :
    ∃ E : ℝ, 0 < E ∧
      ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ (v : (i : ℕ) → Fin (n i+1) → Real.Angle)
        (p : StackingNormalizedHeightInput n m), p.1 = 1/|Real.log τ| → ‖p.2.2‖ < C →
        stackingPhaseMetricSeparated n m v p.2.1 d →
        let angle := stackingPhysicalAngle n m v p
        let waist := stackingPhysicalWaist n m v q τ p
        let alpha := stackingPhysicalRadialGrowth (m+2) (fun u => q^(u-1))
          (stackingPhysicalHeightOffset n m v p) |Real.log τ|
        (∀ (i : Fin (m+1)) (j : Fin (n i.val+1)),
          stackingHeightResidual (m+2) (stackingHeightSourceCount n) angle waist alpha
            (i.val+1) j = 0) →
        ∀ (i : Fin (m+1)) (j : Fin (n i.val+1)), ∀ R ∈ Icc (Real.sqrt τ/16) (8*Real.sqrt τ),
          let u := fun x : EuclideanSpace ℝ (Fin 2) =>
            stackGap W (m+2) angle waist alpha (i.val+1) j (complexPlaneIsometry.symm x)
          MemScaledHolder (AuxGraph.domain true R) 4 e R u ∧
          scaledHolderNorm (AuxGraph.domain true R) 4 e R u ≤ E*(τ*|Real.log τ|) := by
  obtain ⟨M,hM,hmass⟩ := stackingPhysical_gap_mass n m hq hq1
  obtain ⟨W',t,D,ht,hD,hsmooth,h0,hmap,hbound⟩ :=
    stackingVerticalHalfGap_article_holder hd (show 2*Real.pi-d < 2*Real.pi by linarith) he he1
  obtain ⟨η,A,hη,hA,harea⟩ := boundaryBaseHeight_area_uniform
    (by norm_num : (0:ℝ) < 4/5) (by norm_num) hsmooth h0 he he1
  obtain ⟨J,hJ,hβ⟩ := stackingGap_slope_le_mass hd (show 2*Real.pi-d < 2*Real.pi by linarith)
  obtain ⟨P,hP,hprincipal⟩ := articleHalfGapPrincipal_holder 4 he he1
  obtain ⟨ζ,hζ,same⟩ := Metric.eventually_nhds_iff_ball.mp
    (marksInverse_eventuallyEq hW ⟨ht,hsmooth,h0,hmap⟩)
  let D₀ := D*(M+1)
  let c₀ := 2+|Real.log (4/q^m)|
  let P₀ := P*(c₀+J*M)
  let T := (2:ℝ)^(2*(4+1))*(chartProductConstant 4 : ℝ)
  let E := D₀+T*A*(D₀+P₀)
  let Λ := 4+2*Real.log 320
  let Z := 2*(P*(7*c₀+J*M)+4096*(E*Λ))
  have hD₀ : 0 < D₀ := by unfold D₀; positivity
  have hc₀ : 0 < c₀ := by unfold c₀; positivity
  have hP₀ : 0 < P₀ := by unfold P₀; positivity
  have hT : 0 ≤ T := by unfold T; positivity
  have hE : D₀ ≤ E := le_add_of_nonneg_right (by positivity)
  have hE0 := hD₀.trans_le hE
  have hL : (1:ℝ) ≤ 320 := by norm_num
  have hlogL : 0 ≤ Real.log 320 := Real.log_nonneg hL
  have hΛ : 0 < Λ := by unfold Λ; positivity
  have hZ : 0 < Z := by unfold Z; positivity
  refine ⟨8^5*(7*Z),by positivity,?_⟩
  have hlt : ∀ᶠ t : ℝ in 𝓝[>] 0, |Real.log t| *t ≤ 1 := by
    have : Tendsto (fun t => Real.log t*t) (𝓝[>] 0) (𝓝 0) := by
      simpa using tendsto_log_mul_rpow_nhdsGT_zero (r := 1) one_pos
    filter_upwards [this.abs.eventually_lt_const (show |(0:ℝ)| < 1 by simp),self_mem_nhdsWithin]
      with t h h0
    rw [abs_mul,abs_of_pos (show 0 < t from h0)] at h
    exact h.le
  filter_upwards [articleMatchingRadius_window 1 one_pos hL one_pos
      (show 0 < min (min t η) ζ/8 by positivity),
    Real.tendsto_log_nhdsGT_zero.eventually_le_atBot (-(4*C)),hlt] with τ hwin hlog hlτ v p hp1 hY hsep
  intro angle waist alpha hex i j Rd hRd
  obtain ⟨hτ,ht1,hs,hR,hlo,hhi⟩ := hwin
  let s := |Real.log τ|
  let ρ := Real.sqrt τ
  have hρ : 0 < ρ := Real.sqrt_pos.mpr hτ
  have ρ2 : ρ^2 = τ := Real.sq_sqrt hτ.le
  have eR : articleInitialErrorMatchingRadius τ = 5/2*ρ := by
    simp [articleInitialErrorMatchingRadius,articleInitialErrorRho,ρ]
  change 1 ≤ s at hs
  have hs0 : 0 < s := lt_of_lt_of_le zero_lt_one hs
  have hhi' : 320*(5/2*ρ) < min (min (min t η) ζ/8) 1 := by
    rw [← eR]; exact hlo.trans_lt hhi
  have q1 := hhi'.trans_le (min_le_left _ _)
  have q2 := hhi'.trans_le (min_le_right _ _)
  have q3 : min (min t η) ζ ≤ t := (min_le_left _ _).trans (min_le_left _ _)
  have q4 : min (min t η) ζ ≤ η := (min_le_left _ _).trans (min_le_right _ _)
  have q5 : min (min t η) ζ ≤ ζ := min_le_right _ _
  let a := waist (i.val+1) j
  let β := stackGapSlope (m+2) angle waist alpha (i.val+1) j
  let V := fun ξ : ℂ => stackingVerticalHalfGapPullback (m+2) (stackingHeightSourceCount n)
    angle waist alpha (i.val+1) j (W' (ξ.re,ξ.im))
  have hCs : 4*C ≤ s := by unfold s; linarith [neg_le_abs (Real.log τ)]
  have hexp : Real.exp (-s) = τ := stacking_exp_neg_abs_log τ hτ ht1
  have herr (i : Fin (m+1)) (j : Fin (n i.val+1)) :=
    stackingPhysicalWaist_relative_error_large_s n m v q τ s C hq.ne' hτ.ne' hs0 (by linarith)
      p hp1 hY.le i j
  obtain ⟨ha,hal,hau,hma⟩ := hmass v τ s C p hτ hexp hs hCs hC hY.le herr i j
  obtain ⟨ψ,hψ,hψ'⟩ := stackingPhysicalAngle_other_lifts n m v p hsep i j
  have hR0 : 0 < Rd := (by positivity : 0 < ρ/16).trans_le hRd.1
  refine BridgeTail.wide_domain true (k := 4) (A := Z*(τ*s)) he he1 hR0
    (by positivity) (fun r hr => ?_) |>.imp id fun n => n.trans (le_of_eq (by push_cast; ring))
  have r1 : ρ/128 ≤ r := by have := hr.1; have := hRd.1; change ρ/16 ≤ Rd at this; linarith
  have r2 : r ≤ 64*ρ := by have := hr.2; have := hRd.2; change Rd ≤ 8*ρ at this; linarith
  have hr0 : 0 < r := (by positivity : 0 < ρ/128).trans_le r1
  have hlow : articleInitialErrorMatchingRadius τ/320 ≤ r := by rw [eR]; linarith
  have hr1 : r ≤ 1 := by linarith
  have hh := hbound (m+2) (stackingHeightSourceCount n) angle waist alpha (i.val+1) j
    (by omega) ha (hex i j) ψ hψ hψ' r hr0 (by linarith)
  let X := Λ*s^2
  have hlogr : (1+s)*(1+|Real.log r|) ≤ X :=
    articleMatchingRadius_log_loss hτ hs hL hlow hr1
  have h1 : 1+|Real.log r| ≤ X :=
    (le_mul_of_one_le_left (by positivity) (show 1 ≤ 1+s by linarith)).trans hlogr
  have h2 : s ≤ X := (show s ≤ 1+s by linarith).trans
    ((le_mul_of_one_le_right (by positivity) (show 1 ≤ 1+|Real.log r| by simp)).trans hlogr)
  let S := complexHalfAnnulus r (2*r)
  have hX : 0 < X := hs0.trans_le h2
  let Q := fun z => V z - articleHalfGapPrincipal a β z
  have heq : (fun ξ : ℂ =>
      let x := (ξ.re,ξ.im)
      stackingVerticalHalfGapPullback (m+2) (stackingHeightSourceCount n)
        angle waist alpha (i.val+1) j (W' x) - articleCatenoidLogTail a ‖ξ‖ -
        a*articleBridgeHalfTailCorrection 1 ‖ξ‖ (Complex.arg ξ) -
        (a*stackingForce (m+2) (stackingHeightSourceCount n) angle waist alpha
          (i.val+1) j/(4/5))*ξ.im) = Q := by
    funext z
    unfold Q V articleHalfGapPrincipal β stackGapSlope
    ring
  have hmem : MemScaledHolder S 4 e r Q := heq ▸ hh.1
  have hQ : scaledHolderNorm S 4 e r Q ≤ D₀*a*X*r^2 := by
    rw [← heq]
    apply hh.2.trans
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg r)
    change _ ≤ D*(M+1)*a*X
    rw [show D*(M+1)*a*X = D*(M*a*X+a*X) by ring]
    exact mul_le_mul_of_nonneg_left (add_le_add
      (hma.trans (mul_le_mul_of_nonneg_left h2 (mul_pos hM ha).le))
      (mul_le_mul_of_nonneg_left h1 ha.le)) hD.le
  have hbnd : |β| ≤ J*(M*a*s) :=
    (hβ _ _ angle waist alpha (i.val+1) j (by omega) ha ψ hψ hψ').trans
      (mul_le_mul_of_nonneg_left ((le_add_of_nonneg_left (abs_nonneg _)).trans hma) hJ.le)
  have hlog' := gap_log_waist_bound hτ (by positivity : 0 < q^m) hal hau hr0 h2 h1
  obtain ⟨hp,hpn⟩ := hprincipal a β r ha hr0 hr1
  have hpn' : scaledHolderNorm S 4 e r (articleHalfGapPrincipal a β) ≤ P₀*a*X := by
    apply hpn.trans
    have hbr := (mul_le_of_le_one_right (abs_nonneg β) hr1).trans
      (hbnd.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2
        (mul_pos hM ha).le) hJ.le))
    apply (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hlog' ha.le)
      hbr) hP.le).trans
    unfold P₀
    exact le_of_eq (by ring)
  obtain ⟨hw,hwn⟩ := harea (angle (i.val+1) j).toReal r hr0
    (by linarith)
  obtain ⟨hu,hun⟩ := halfGap_area_transfer hr0 hr1 hA.le hw hwn hp hpn' hmem hQ
  -- the size of the principal part, with one logarithm
  have l128 : Real.log 128 ≤ 5 := by
    rw [show (128:ℝ) = 2^7 by norm_num,Real.log_pow]
    have := Real.log_two_lt_d9
    push_cast; linarith
  have h3 : 1+|Real.log r| ≤ 7*s := by
    rw [abs_of_nonpos (Real.log_nonpos hr0.le hr1)]
    have h := Real.log_le_log (by positivity) r1
    rw [Real.log_div hρ.ne' (by norm_num),Real.log_sqrt hτ.le] at h
    have : s = -Real.log τ := abs_of_nonpos (Real.log_nonpos hτ.le ht1.le)
    linarith
  have hlog'' := gap_log_waist_bound hτ (by positivity : 0 < q^m) hal hau hr0
    (by linarith : s ≤ 7*s) h3
  have hpn'' : scaledHolderNorm S 4 e r (articleHalfGapPrincipal a β) ≤ a*(P*(7*c₀+J*M))*s := by
    refine hpn.trans ?_
    have hbr := (mul_le_of_le_one_right (abs_nonneg β) hr1).trans hbnd
    refine (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hlog'' ha.le)
      hbr) hP.le).trans (le_of_eq ?_)
    unfold c₀; ring
  have hS := complexHalfAnnulus_uniqueDiffOn hr0 (by linarith : r < 2*r)
  have ms := hu.add hp hS
  have ns := (scaledHolderNorm_add_le hS hu hp).trans (add_le_add hun hpn'')
  let u' := fun ξ : ℂ => stackGap W (m+2) angle waist alpha (i.val+1) j ξ
  have ep : EqOn (fun z => heightGraphAreaDensity (boundaryBaseHeight (4/5)
      (angle (i.val+1) j).toReal W') z*V z-articleHalfGapPrincipal a β z+
        articleHalfGapPrincipal a β z) u' S := by
    intro ξ hξ
    have near : ∀ᶠ z in 𝓝 ξ, W (z.re,z.im) = W' (z.re,z.im) := by
      filter_upwards [(continuous_norm.continuousAt (x := ξ)).eventually_lt_const
        (show ‖ξ‖ < ζ by linarith [hξ.1.2])] with z hz
      exact same _ (by rw [mem_ball_zero_iff]; exact (sup_le z).trans_lt hz)
    have e₁ : boundaryBaseHeight (4/5) (angle (i.val+1) j).toReal W =ᶠ[𝓝 ξ]
        boundaryBaseHeight (4/5) (angle (i.val+1) j).toReal W' := by
      filter_upwards [near] with z hz
      unfold boundaryBaseHeight
      rw [hz]
    simp only [u',stackGap,V]
    unfold heightGraphAreaDensity
    rw [e₁.fderiv_eq,near.self_of_nhds]
    ring
  change MemScaledHolder S 4 e r u' ∧ scaledHolderNorm S 4 e r u' ≤ _
  refine ⟨ms.congr ep,?_⟩
  unfold scaledHolderNorm
  rw [← eScaledHolderNorm_congr _ _ _ _ ep]
  refine ns.trans ?_
  have hr2 : r^2 ≤ 4096*τ := by
    have := pow_le_pow_left₀ hr0.le r2 2
    rwa [mul_pow,ρ2,show (64:ℝ)^2 = 4096 by norm_num] at this
  have h4 : X*r^2 ≤ 4096*Λ*s := by
    calc X*r^2 ≤ X*(4096*τ) := mul_le_mul_of_nonneg_left hr2 hX.le
      _ = 4096*Λ*s*(s*τ) := by unfold X; ring
      _ ≤ 4096*Λ*s*1 := mul_le_mul_of_nonneg_left hlτ (by positivity)
      _ = _ := mul_one _
  have h5 : (D₀*a*X+2^(2*(4+1))*(chartProductConstant 4 : ℝ)*A*(D₀*a*X+P₀*a*X))*r^2 ≤
      a*(E*(4096*Λ*s)) := by
    calc _ = a*E*(X*r^2) := by unfold E T; ring
      _ ≤ a*E*(4096*Λ*s) := mul_le_mul_of_nonneg_left h4 (by positivity)
      _ = _ := by ring
  refine (add_le_add h5 le_rfl).trans ?_
  have h6 : 0 ≤ E*(4096*Λ*s)+P*(7*c₀+J*M)*s := by positivity
  have h7 := mul_le_mul_of_nonneg_right hau h6
  unfold Z
  linarith

end SteklovLean.Realization.Finite.InitialError
