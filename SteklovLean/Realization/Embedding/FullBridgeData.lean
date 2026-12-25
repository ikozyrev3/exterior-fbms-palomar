module

public import SteklovLean.Realization.Embedding.HalfCollarGap
public import SteklovLean.Realization.Embedding.OuterFull
public import SteklovLean.Realization.Finite.DoublingFullCollar

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! The data of an actual full bridge which the tube estimate uses: the parameters, the jet of the middle graph, the
size of the two graphs on the two overlapping parts of the collar, and the gap of the two sides. The data hold for the
matched full bridges of the doubling, uniformly on the force ball. -/
noncomputable section
open Set Filter Topology Metric Function
open scoped ContDiff
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace SteklovLean.Realization.Embedding
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.StackOuter
open SteklovLean.Realization.Finite.InitialError SteklovLean.Realization.Finite.ScaledHolder
open SteklovLean.Realization.Finite.ForceBallField

private abbrev Plane := ℝ × ℝ

/-- **The two tails of a full bridge differ by at least the waist.** -/
theorem full_tail_gap {χ : ℝ → ℝ} (hc : ContDiff ℝ ∞ χ) (he : ∀ x, χ (-x) = χ x)
    (hs : tsupport χ ⊆ Ioo (-1) 1) (hn : ∀ x, 0 ≤ χ x) (hm : 0 < forceMass χ) {a k b c ρ R α : ℝ}
    (ha : 0 < a) (hk : a*(14+3*|k|/4) ≤ 1/4) (hb : |b|+|c| ≤ 1/24) (hr : a*(Real.cosh 1+1) ≤ ρ)
    (B : ℝ → ℝ → ℝ) (hRs : R ≤ 1/64) (hB : MemScaledHolder (ball (0 : Plane) R) 6 α R (uncurry B))
    (hM : scaledHolderNorm (ball (0 : Plane) R) 6 α R (uncurry B) ≤ R/64)
    (hz : fderiv ℝ (uncurry B) 0 = 0) (hmatch : R = 5/2*ρ) (hkR : |k| * R ≤ 1/8) (hβ : (|b|+|c|)*R ≤ a/64)
    {x : Plane} (hx : Real.sqrt (articlePregluingRadiusSq x) ∈ Icc ρ (2*ρ)) :
    fullTailHeight χ a k b c (-1) B x+a < fullTailHeight χ a k b c 1 B x := by
  have hρ : 0 < ρ := lt_of_lt_of_le (by positivity) hr
  have hR : 0 < R := by linarith
  have size : 2*a ≤ ρ := by
    have := mul_le_mul_of_nonneg_left (Real.one_le_cosh 1) ha.le
    linarith
  set r := Real.sqrt (articlePregluingRadiusSq x)
  let θ := fullAngle x
  have H (sign : ℝ) (hsg : |sign| = 1) : let s := fullCut χ a k b c sign r θ
      1 < sign*s ∧ |fullTailHeight χ a k b c sign B x-uncurry B (ray θ.toReal r)-a*s| ≤ a/2 := by
    intro s
    obtain ⟨h1,h2,_⟩ := fullCut_spec hc he hs hn hm ha hk hb (hr.trans hx.1) hsg θ
    change fullRadius χ a k b c (s,θ) = r at h2
    refine ⟨h1,?_⟩
    have e₁ : fullTailHeight χ a k b c sign B x = fullLift χ a k b c B (s,θ.toReal) 2 := by
      change fullPoint χ a k b c B (s,θ) 2 = fullPoint χ a k b c B (s,((θ.toReal : ℝ) : Real.Angle)) 2
      rw [Real.Angle.coe_toReal]
    have e₂ : forcedRadius false χ a k b c θ.toReal s = r := by
      rw [← fullRadius_coe,Real.Angle.coe_toReal]; exact h2
    rw [e₁,full_vertical,e₂]
    have hd := full_deviation hc he hs hn hm ha hk hb s θ.toReal
    rw [e₂] at hd
    have cp := Real.cosh_pos s
    have hw : a*Real.cosh s < R := by linarith [(abs_le.mp hd).1,hx.2]
    have shift : |a*Real.cosh s-r| ≤ a^2*(10+|k|/4)+2*a*(|b|+|c|) := by
      rw [abs_sub_comm,← e₂]
      unfold forcedRadius
      rw [sub_right_comm]
      exact (abs_sub _ _).trans (add_le_add (raw_radius_error false a k s θ.toReal (fun h => by simp at h))
        (force_radial_shift hc he hs hn hm ha b c s θ.toReal))
    have hsinh : |Real.sinh s| ≤ Real.cosh s := by
      refine abs_le.mpr ⟨?_,(Real.sinh_lt_cosh s).le⟩
      have h := Real.sinh_lt_cosh (-s)
      rw [Real.sinh_neg,Real.cosh_neg] at h
      linarith
    have β0 : 0 ≤ |b|+|c| := by positivity
    have small : (|b|+|c|)*Real.cosh s ≤ 1/64 := by
      refine le_of_mul_le_mul_left ?_ ha
      linarith [mul_le_mul_of_nonneg_left hw.le β0]
    have hv : |(a*Real.cosh s-r)*Real.sinh s| ≤ a/4 := by
      rw [abs_mul]
      refine (mul_le_mul shift hsinh (abs_nonneg _) (by positivity)).trans ?_
      have h₁ := mul_le_mul_of_nonneg_left hw.le (show 0 ≤ a*(10+|k|/4) by positivity)
      have h₂ := mul_le_mul_of_nonneg_left small ha.le
      have h₃ := mul_le_mul_of_nonneg_left hkR ha.le
      have h₄ := mul_le_mul_of_nonneg_left hRs ha.le
      linarith
    have hg := middle_ray_shift B hR hB hM hz θ.toReal (t := a*Real.cosh s) (u := r)
      (by rwa [abs_of_pos (by positivity)]) (by rw [abs_of_pos (hρ.trans_le hx.1)]; linarith [hx.2])
    rw [abs_sub_comm] at hd
    have hbg := hg.trans (mul_le_mul_of_nonneg_left hd (by norm_num : (0:ℝ) ≤ 1/64))
    rw [abs_le] at hv hbg ⊢
    constructor <;> linarith [hv.1,hv.2,hbg.1,hbg.2]
  obtain ⟨hl,hleft⟩ := H (-1) (by norm_num)
  obtain ⟨hu,hright⟩ := H 1 abs_one
  linarith [(abs_le.mp hleft).2,(abs_le.mp hright).1,mul_lt_mul_of_pos_left hl ha,mul_lt_mul_of_pos_left hu ha]

/-- The data of a full bridge at the waist scale `τ`. -/
def fullBridgeData (N r τ : ℝ) (T : FullBridge) : Prop :=
  let ρ := Real.sqrt τ
  (T.valid ρ ∧ T.tailed ρ) ∧ (τ ≤ N*T.a ∧ T.a ≤ N*τ ∧ |T.b|+|T.c| ≤ N*T.a) ∧
  (∃ (B' : Plane → ℝ) (t : ℝ), EqOn (uncurry T.B) B' (closedBall 0 (4*ρ)) ∧
    BridgeCurvature.MiddleJet B' r N T.k t ∧ |T.k| ≤ N ∧ |t| ≤ N) ∧
  (∃ α : ℝ, MemScaledHolder (ball (0 : Plane) (5/2*ρ)) 6 α (5/2*ρ) (uncurry T.B) ∧
    scaledHolderNorm (ball (0 : Plane) (5/2*ρ)) 6 α (5/2*ρ) (uncurry T.B) ≤ 5/2*ρ/64 ∧ fderiv ℝ (uncurry T.B) 0 = 0) ∧
  (∀ d : ℝ, |d| = 1 → ∃ g₁ g₂ : ℂ → ℝ, RingSize false ρ (N*(τ*|Real.log τ|)) g₁ ∧
    RingSize false ρ (N*(τ*|Real.log τ|)) g₂ ∧
    (∀ x ∈ planeRing false ρ, ‖toComplex x‖ ≤ 3*ρ → T.f d x = g₁ (toComplex x)) ∧
    ∀ x ∈ planeRing false ρ, 2*ρ ≤ ‖toComplex x‖ → T.f d x = g₂ (toComplex x)) ∧
  ∀ x ∈ planeRing false ρ, T.f (-1) x+T.a ≤ T.f 1 x

theorem fullAnnulus_ring {ρ : ℝ} (hρ : 0 < ρ) : fullAnnulus ρ = planeRing false ρ := by
  ext x
  have n0 : 0 ≤ articlePregluingRadiusSq x := by unfold articlePregluingRadiusSq; positivity
  have e : x ∈ planeRing false ρ ↔ (ρ ≤ ‖toComplex x‖ ∧ ‖toComplex x‖ ≤ 4*ρ) := Iff.rfl
  rw [e,toComplex_norm_eq,Real.le_sqrt hρ.le n0,Real.sqrt_le_left (by positivity)]
  exact Iff.rfl

theorem fullGapEstimate_mono {K K' τ a b c α : ℝ} {v : Plane → ℝ} (hK : K ≤ K') (ha : 0 < a)
    (h : fullGapEstimate K τ a b c α v) : fullGapEstimate K' τ a b c α v := by
  intro r hr
  refine ⟨(h r hr).1,(h r hr).2.trans ?_⟩
  have : 0 ≤ a*(|Real.log τ|^2*r^2) := by positivity
  have := mul_le_mul_of_nonneg_right hK this
  linarith

/-- **The full bridges of the doubling satisfy the data**, uniformly for forces of norm at most `d²`. -/
theorem matched_full_bridge_data (γ b : ℕ) [NeZero γ] [NeZero b] {χ : ℝ → ℝ}
    (hc : ContDiff ℝ ∞ χ) (he : ∀ x, χ (-x) = χ x) (hs : tsupport χ ⊆ Ioo (-1) 1) (hn : ∀ x, 0 ≤ χ x)
    (hm : 0 < forceMass χ) {α K : ℝ} (hK : 0 < K) (ha : 0 < α) (ha1 : α < 1) :
    ∃ N r : ℝ, 1 ≤ N ∧ 0 < r ∧ ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ F : IndependentDoublingForces γ b, ‖F‖ ≤ d^2 →
      ∀ z : AdmissibleCriticalDoublingCoordinates γ b d, z.val = input γ b (branchRadius γ b) d F →
      let A := referenceData γ b d z
      let τ := referenceWaist γ b d
      ∀ (hu : 0 < realizationCriticalParameter d) (hu1 : realizationCriticalParameter d < 1) (h : fullGraphs A τ d),
        h.ordered → ∀ (i : ZMod γ) (B gap : Plane → ℝ), fullMatchedData A τ d α K i B gap →
        fullBridgeData N r τ (fullModel h hu hu1 i B gap χ) := by
  obtain ⟨ε₀,r,K',hε₀,hr,hK',data⟩ := doubling_full_data (ZMod γ) (ZMod b) ha ha1
  obtain ⟨C₂,hC₂,outer⟩ := doubling_full_outer_size γ b hc he hs hn hm (K₀ := K) hK.le ha ha1
  let L := 2+K+K'
  have L1 : 1 ≤ L := by unfold L; linarith
  have LK : K ≤ L := by unfold L; linarith
  have LK' : K' ≤ L := by unfold L; linarith
  obtain ⟨C₁,hC₁,inner⟩ := full_interpolant_size hc he hs hn hm L1 hr ha ha1
  let N := 2*L+C₁+C₂
  have NL : 2*L ≤ N := by unfold N; linarith
  have N1 : C₁ ≤ N := by unfold N; linarith
  have N2 : C₂ ≤ N := by unfold N; linarith
  have N0 : 0 < N := by linarith
  obtain ⟨_,_,win⟩ := matched_normal_window γ b one_pos one_pos
  have gp := half_pos (doublingSourceGamma_pos γ b)
  refine ⟨N,r,by linarith,hr,?_⟩
  filter_upwards [data,outer,win,reference_weights γ b,matched_centres γ b,waist_eventually gp inner,
    waist_eventually gp (full_model_valid (U := ZMod γ) (V := ZMod b) hK),
    waist_eventually gp (eventually_full_bounds K hK),waist_eventually gp (eventually_full_gap_lower hK),
    waist_eventually gp (sqrt_log_small (show 0 < 1/(4*C₂) by positivity)),
    waist_eventually_small gp (show 0 < min (min ε₀ 1) (min (1/160) (1/(20*L))) by positivity)]
    with d data outer win wts hts inner val bd low sl small F hF z hz A τ hu hu1 h ho i B gap hB
  obtain ⟨hv,_,_,_,hp,_,_,_,_,_,_,hsep,_⟩ := win F hF z hz
  have ht : 0 < τ := finiteDoublingWaistScale_pos _ _
  set ρ := Real.sqrt τ with hρd
  have hρ : 0 < ρ := Real.sqrt_pos.mpr ht
  have ρρ : ρ*ρ = τ := Real.mul_self_sqrt ht.le
  have sm : ρ ≤ _ := small _ hv
  simp only [le_min_iff] at sm
  obtain ⟨⟨sm₁,sm₂⟩,sm₃,sm₄⟩ := sm
  let T := fullModel h hu hu1 i B gap χ
  obtain ⟨V,-⟩ := val _ hv hu hu1 h ho i α B gap hB χ hc he hs hn hm
  obtain ⟨B',k,eB,mid,-⟩ := data τ ht sm₁ A hp (hts F hF z hz) hsep K i B gap hB
  have out := outer F hF z hz hu hu1 h i B gap hB
  obtain ⟨hap,haτ,hβ,hC,-,hz0,mem,nm,-,hgap,-⟩ := id hB
  change 0 < T.a at hap
  change T.a ≤ K*τ at haτ
  change |T.b|+|T.c| ≤ K*T.a at hβ
  change fullGapEstimate K τ T.a T.b T.c α gap at hgap
  have ek : T.k = k := traceFree_eq (B := curry B) (by positivity) eB mid
  obtain ⟨b₁,b₂,b₃,b₄,-,b₆⟩ := bd _ hv T.a T.b T.c α (curry B) hap haτ hβ mem nm
  have hτa : τ ≤ 2*T.a := by
    have h₁ := mul_le_mul_of_nonneg_left ((wts F hF z hz).1 i).1 ht.le
    change _ ≤ T.a at h₁
    linarith
  have kL : |T.k| ≤ L := by rw [ek]; exact (mid.coeff hr).1.trans LK'
  change MemScaledHolder (ball (0 : Plane) (5/2*ρ)) 6 α (5/2*ρ) (uncurry (curry B)) at mem
  change scaledHolderNorm (ball (0 : Plane) (5/2*ρ)) 6 α (5/2*ρ) (uncurry (curry B)) ≤ 5/2*ρ/64 at b₄
  change (|T.b|+|T.c|)*(5/2*ρ) ≤ T.a/64 at b₆
  have sizes := inner _ hv T.a T.b T.c k 0 0 B B' gap hap (hτa.trans (mul_le_mul_of_nonneg_right (by unfold L; linarith) hap.le))
    (haτ.trans (mul_le_mul_of_nonneg_right LK ht.le)) (hβ.trans (mul_le_mul_of_nonneg_right LK hap.le)) eB
    (middleGraph_weaken LK' le_rfl mid) (fullGapEstimate_mono LK hap hgap)
  have t0 : 0 ≤ τ*|Real.log τ| := by positivity
  refine ⟨⟨V,full_model_tailed h hu hu1 i B gap χ V⟩,
    ⟨hτa.trans (mul_le_mul_of_nonneg_right (by linarith) hap.le),haτ.trans (mul_le_mul_of_nonneg_right (by linarith) ht.le),
      hβ.trans (mul_le_mul_of_nonneg_right (by linarith) hap.le)⟩,
    ⟨B',0,eB,by rw [ek]; exact mid.middleJet hr (by linarith),by linarith,by rw [abs_zero]; exact N0.le⟩,
    ⟨α,mem,b₄,hz0⟩,fun e hed => ?_,fun x hx => ?_⟩
  · obtain ⟨g₁,m₁,n₁,e₁⟩ := sizes e hed (h.outer hu hu1 i)
    obtain ⟨g₂,m₂,-,e₂⟩ := out e hed
    exact ⟨g₁,g₂,(RingSize.of_holder (by norm_num) hρ m₁ n₁).mono hρ (mul_le_mul_of_nonneg_right N1 t0),
      m₂.mono hρ (mul_le_mul_of_nonneg_right N2 t0),fun x hx hx3 => e₁ (toComplex x) hx hx3,
      fun x hx hx2 => e₂ (toComplex x) hx hx2 _ _ _ _ _⟩
  have hx' := hx
  rw [← fullAnnulus_ring hρ] at hx'
  have hv0 : T.a ≤ gap x := low _ hv T.a T.b T.c α gap hap haτ hβ hgap x hx'
  have nx := toComplex_norm_eq x
  rcases le_or_gt (articlePregluingRadiusSq x) ((2*ρ)^2) with near | far
  · have h3ρ : articlePregluingRadiusSq x ≤ (3*ρ)^2 := near.trans (by nlinarith)
    change articlePregluingGraphBlend ρ (2*ρ) _ (articlePregluingOuterInterpolation ρ _ _) x+T.a ≤
      articlePregluingGraphBlend ρ (2*ρ) _ (articlePregluingOuterInterpolation ρ _ _) x
    refine blend_gap ?_ ?_
    · have L0 : 0 < L := by linarith
      have kR : |T.k| * (5/2*ρ) ≤ 1/8 := by
        rw [le_div_iff₀ (by positivity)] at sm₄
        have := mul_le_mul_of_nonneg_right kL (show 0 ≤ 5/2*ρ by positivity)
        linarith
      exact (full_tail_gap (ρ := ρ) hc he hs hn hm hap b₁ b₂ b₃ (curry B) (by linarith) mem b₄ hz0 rfl kR b₆
        ⟨Real.le_sqrt_of_sq_le hx'.1,Real.sqrt_le_iff.mpr ⟨by positivity,near⟩⟩).le
    · rw [articlePregluingOuterInterpolation_eq_plateau hρ _ _ _ h3ρ,
        articlePregluingOuterInterpolation_eq_plateau hρ _ _ _ h3ρ]
      unfold articlePregluingPlateauGraph
      linarith
  · have far' : 2*ρ ≤ ‖toComplex x‖ := by rw [nx]; exact Real.le_sqrt_of_sq_le far.le
    obtain ⟨g₁,-,w₁,e₁⟩ := out 1 abs_one
    obtain ⟨g₂,-,w₂,e₂⟩ := out (-1) (by norm_num)
    have q₁ := (abs_le.mp (w₁ (toComplex x) hx)).1
    have q₂ := (abs_le.mp (w₂ (toComplex x) hx)).2
    have r₁ : T.f 1 x = g₁ (toComplex x) := e₁ (toComplex x) hx far' _ _ _ _ _
    have r₂ : T.f (-1) x = g₂ (toComplex x) := e₂ (toComplex x) hx far' _ _ _ _ _
    rw [r₁,r₂]
    change _ ≤ g₁ (toComplex x)-(B x+1*gap x) at q₁
    change g₂ (toComplex x)-(B x+(-1)*gap x) ≤ _ at q₂
    have h₄ : C₂*(τ*|Real.log τ|)^2 ≤ T.a/2 := by
      have t₁ : ρ*(ρ*|Real.log τ|^2) ≤ 1/(4*C₂) :=
        (mul_le_of_le_one_left (show 0 ≤ ρ*|Real.log τ|^2 by positivity) sm₂).trans (sl _ hv)
      have t₂ : τ*|Real.log τ|^2 ≤ 1/(4*C₂) := by rwa [← mul_assoc,ρρ] at t₁
      calc C₂*(τ*|Real.log τ|)^2 = C₂*τ*(τ*|Real.log τ|^2) := by ring
        _ ≤ C₂*(2*T.a)*(1/(4*C₂)) := by gcongr
        _ = T.a/2 := by field_simp; norm_num
    linarith

end SteklovLean.Realization.Embedding
