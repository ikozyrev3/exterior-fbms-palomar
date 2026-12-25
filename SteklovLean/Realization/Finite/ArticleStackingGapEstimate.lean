module

public import SteklovLean.Realization.Finite.ArticleHalfGapLower
public import SteklovLean.Realization.Finite.ArticleStackingMiddleGraph
public import SteklovLean.Realization.Finite.BoundaryArticleMatchingScales
public import SteklovLean.Realization.Finite.StackingGapArticleEstimate
public import SteklovLean.Realization.Finite.StackingGapMass
public import SteklovLean.Realization.Finite.StackingGapSlope
public import SteklovLean.Realization.Finite.VerticalGapWindow

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! The half gap estimate at every half centre, for all separated solutions of
the exact matching equations and in the chart used for the middle graphs. -/
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
namespace SteklovLean.Realization.Finite.BridgeScale
open ScaledHolder

private abbrev Plane := ℝ × ℝ

/-- Half gap of adjacent sheets, lifted vertically with the area factor. -/
def stackGap (W : Plane → Plane) (ell : ℕ) {n : ℕ → ℕ} (a : (i : ℕ) → Fin (n i) → Real.Angle)
    (w : (i : ℕ) → Fin (n i) → ℝ) (α : ℕ → ℝ) (i : ℕ) (j : Fin (n i)) (ξ : ℂ) : ℝ :=
  heightGraphAreaDensity (boundaryBaseHeight (4/5) (a i j).toReal W) ξ *
    stackingVerticalHalfGapPullback ell n a w α i j (W (ξ.re,ξ.im))

/-- Tangential slope of the half gap. -/
def stackGapSlope (ell : ℕ) {n : ℕ → ℕ} (a : (i : ℕ) → Fin (n i) → Real.Angle)
    (w : (i : ℕ) → Fin (n i) → ℝ) (α : ℕ → ℝ) (i : ℕ) (j : Fin (n i)) : ℝ :=
  w i j * stackingForce ell n a w α i j/(4/5)

theorem stack_half_gap (n : ℕ → ℕ) (m : ℕ) {q C d e : ℝ} (hq : 0 < q) (hq1 : q < 1)
    (hC : 0 < C) (hd : 0 < d) (he : 0 < e) (he1 : e < 1) :
    ∃ (W : Plane → Plane) (δ E : ℝ), marksInverse W δ ∧ 0 < E ∧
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
        ∀ (i : Fin (m+1)) (j : Fin (n i.val+1)),
          let a := waist (i.val+1) j
          0 < a ∧ τ*q^m/2 ≤ a ∧ a ≤ 2*τ ∧
            halfGapEstimate E τ a (stackGapSlope (m+2) angle waist alpha (i.val+1) j) e
              (stackGap W (m+2) angle waist alpha (i.val+1) j) := by
  obtain ⟨M,hM,hmass⟩ := stackingPhysical_gap_mass n m hq hq1
  obtain ⟨W,t,D,ht,hD,hsmooth,h0,hmap,hbound⟩ :=
    stackingVerticalHalfGap_article_holder hd (show 2*Real.pi-d < 2*Real.pi by linarith) he he1
  obtain ⟨η,A,hη,hA,harea⟩ := boundaryBaseHeight_area_uniform
    (by norm_num : (0:ℝ) < 4/5) (by norm_num) hsmooth h0 he he1
  obtain ⟨J,hJ,hβ⟩ := stackingGap_slope_le_mass hd (show 2*Real.pi-d < 2*Real.pi by linarith)
  obtain ⟨P,hP,hprincipal⟩ := articleHalfGapPrincipal_holder 4 he he1
  let D₀ := D*(M+1)
  let P₀ := P*(2+|Real.log (4/q^m)|+J*M)
  let T := (2:ℝ)^(2*(4+1))*(chartProductConstant 4 : ℝ)
  let E := D₀+T*A*(D₀+P₀)
  have hD₀ : 0 < D₀ := by unfold D₀; positivity
  have hP₀ : 0 < P₀ := by unfold P₀; positivity
  have hT : 0 ≤ T := by unfold T; positivity
  have hE : D₀ ≤ E := le_add_of_nonneg_right (by positivity)
  have hE0 := hD₀.trans_le hE
  have hL : (1:ℝ) ≤ 5/2 := by norm_num
  have hlogL : 0 ≤ Real.log (5/2) := Real.log_nonneg hL
  refine ⟨W,t,E*(4+2*Real.log (5/2)),⟨ht,hsmooth,h0,hmap⟩,by positivity,?_⟩
  filter_upwards [articleMatchingRadius_window 1 one_pos hL one_pos
      (show 0 < min t η/8 by positivity),
    Real.tendsto_log_nhdsGT_zero.eventually_le_atBot (-(4*C))] with τ hwin hlog v p hp1 hY hsep
  intro angle waist alpha hex i j a
  obtain ⟨hτ,ht1,hs,hR,hlo,hhi⟩ := hwin
  let s := |Real.log τ|
  let R := articleInitialErrorMatchingRadius τ
  change 1 ≤ s at hs
  let β := stackGapSlope (m+2) angle waist alpha (i.val+1) j
  let V := fun ξ : ℂ => stackingVerticalHalfGapPullback (m+2) (stackingHeightSourceCount n)
    angle waist alpha (i.val+1) j (W (ξ.re,ξ.im))
  have hs0 : 0 < s := lt_of_lt_of_le zero_lt_one hs
  have hCs : 4*C ≤ s := by unfold s; linarith [neg_le_abs (Real.log τ)]
  have hexp : Real.exp (-s) = τ := stacking_exp_neg_abs_log τ hτ ht1
  have herr (i : Fin (m+1)) (j : Fin (n i.val+1)) :=
    stackingPhysicalWaist_relative_error_large_s n m v q τ s C hq.ne' hτ.ne' hs0 (by linarith)
      p hp1 hY.le i j
  obtain ⟨ha,hal,hau,hma⟩ := hmass v τ s C p hτ hexp hs hCs hC hY.le herr i j
  obtain ⟨ψ,hψ,hψ'⟩ := stackingPhysicalAngle_other_lifts n m v p hsep i j
  refine ⟨ha,hal,hau,halfGapEstimate_of_window hτ ha le_rfl hlo ?_⟩
  intro r hlow hhigh
  have hr : 0 < r := (div_pos hR (by norm_num)).trans_le hlow
  have hrt := hhigh.trans_lt (hhi.trans_le (min_le_left _ _))
  have hr1 := hhigh.trans (hhi.le.trans (min_le_right _ _))
  have hh := hbound (m+2) (stackingHeightSourceCount n) angle waist alpha (i.val+1) j
    (by omega) ha (hex i j) ψ hψ hψ' r hr (by linarith [min_le_left t η])
  let X := (4+2*Real.log (5/2))*s^2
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
        angle waist alpha (i.val+1) j (W x) - articleCatenoidLogTail a ‖ξ‖ -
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
  have hlog' := gap_log_waist_bound hτ (by positivity : 0 < q^m) hal hau hr h2 h1
  obtain ⟨hp,hpn⟩ := hprincipal a β r ha hr hr1
  have hpn' : scaledHolderNorm S 4 e r (articleHalfGapPrincipal a β) ≤ P₀*a*X := by
    apply hpn.trans
    have hbr := (mul_le_of_le_one_right (abs_nonneg β) hr1).trans
      (hbnd.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2
        (mul_pos hM ha).le) hJ.le))
    apply (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hlog' ha.le)
      hbr) hP.le).trans
    unfold P₀
    exact le_of_eq (by ring)
  obtain ⟨hw,hwn⟩ := harea (angle (i.val+1) j).toReal r hr
    (by linarith [min_le_right t η])
  obtain ⟨hu,hun⟩ := halfGap_area_transfer hr hr1 hA.le hw hwn hp hpn' hmem hQ
  refine ⟨hu,hun.trans ?_⟩
  unfold E T
  exact le_of_eq (by ring)

end SteklovLean.Realization.Finite.BridgeScale
