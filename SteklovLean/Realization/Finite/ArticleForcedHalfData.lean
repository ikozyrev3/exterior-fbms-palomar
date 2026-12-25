module

public import Mathlib.Analysis.Calculus.DifferentialForm.Basic
public import SteklovLean.Realization.Finite.ArticleMatchedHalfAttachment
public import SteklovLean.Realization.Finite.ArticleMiddlePhysicalHolder
public import SteklovLean.Realization.Finite.ArticleReferenceTransfer
public import SteklovLean.Realization.Finite.BoundaryForceBallArticleHolder
public import SteklovLean.Realization.Finite.VerticalGapDoublingTransfer

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

noncomputable section
open Set Filter Metric Function
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite.BridgeScale
open ScaledHolder ForceBallField
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
private abbrev Plane := ℝ × ℝ

/-- The middle graph at a half centre is the graph of the critical annulus in the chart of the mark,
on the whole matching disk and not only on the interpolation collar. -/
def markedGraph (u θ ρ : ℝ) (P : Plane → ℝ) : Prop :=
  ∀ x : Plane, ‖x‖ ≤ 4*ρ → ∃ w : Plane, ‖w‖ ≤ 4*‖x‖ ∧
    nativeBoundaryHorizontal u θ w = x ∧ nativeBoundaryChartHeight u θ w = P x ∧
      ContDiffAt ℝ ∞ P x

def forcedHalfData {u : ℝ} {U V : Type} [Fintype U] [Fintype V]
    (A : FiniteDoublingData u U V) (τ d α K : ℝ) (j : V)
    (B : ℝ → ℝ → ℝ) (v : ℂ → ℝ) :=
  let a := τ*A.boundaryWeight j
  let β := a*finiteDoublingBoundaryForce d A j/u
  let R := articleInitialErrorMatchingRadius τ
  let ρ := Real.sqrt τ
  let θ := Real.Angle.toReal (A.boundaryAngle j)
  let P := uncurry B
  let G := fun z : ℂ => P (z.re,z.im)
  0 < a ∧ τ ≤ K*a ∧ a ≤ K*τ ∧ |β| ≤ K*a ∧
  Continuous P ∧ P 0 = 0 ∧ fderiv ℝ P 0 = 0 ∧
  MemScaledHolder (ball 0 R) 6 α R P ∧ scaledHolderNorm (ball 0 R) 6 α R P ≤ K*R^2 ∧
  halfGapEstimate K τ a β α v ∧
  ((smoothMiddle τ B ∧ markedGraph u θ ρ P) ∧ ∀ x : Plane, physicalRadiusFlatDisplacement x ≤ 4*ρ → |P x| ≤ ρ) ∧
  ∀ x ∈ halfCollar ρ, ContDiffAt ℝ 7 P x ∧ ∃ w : Plane, 0 ≤ w.1 ∧ ‖w‖ ≤ 4*‖x‖ ∧
    nativeBoundaryHorizontal u θ w = x ∧ nativeBoundaryChartHeight u θ w = P x ∧
    gapPlane v x = heightGraphAreaDensity G ⟨x.1,x.2⟩ *
      finiteDoublingVerticalHalfGapPullback θ τ d A w

theorem forcedHalf_log_loss {τ τ₀ r : ℝ} (ht : 0 < τ) (hs : 1 ≤ |Real.log τ|)
    (hc : |Real.log τ₀| ≤ 4*|Real.log τ|) (hr : Real.sqrt τ ≤ r) (hr1 : r ≤ 1) :
    (1+|Real.log τ₀|)*(1+|Real.log r|) ≤ 4*((4+2*Real.log (5/2))*|Real.log τ|^2) := by
  have h := articleMatchingRadius_log_loss ht hs (by norm_num : (1:ℝ) ≤ 5/2)
    (show articleInitialErrorMatchingRadius τ / (5/2) ≤ r by
      simpa [articleInitialErrorMatchingRadius,articleInitialErrorRho] using hr) hr1
  linarith only [h,mul_le_mul_of_nonneg_right
    (show 1+|Real.log τ₀| ≤ 4*(1+|Real.log τ|) by linarith) (show 0 ≤ 1+|Real.log r| by positivity)]

theorem matched_forcedHalfData (γ b : ℕ) [NeZero γ] [NeZero b] {α : ℝ}
    (hα : 0 < α) (hα1 : α < 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ d : ℝ in 𝓝[>] 0,
      ∀ F : IndependentDoublingForces γ b, ‖F‖ ≤ d^2 →
      ∃ z : AdmissibleCriticalDoublingCoordinates γ b d,
        z.val = input γ b (branchRadius γ b) d F ∧ criticalDoublingResidualMap d z = (0,0,F) ∧
        let A := ForceBallField.referenceData γ b d z
        let τ := ForceBallField.referenceWaist γ b d
        ∀ j, ∃ B v, forcedHalfData A τ d α K j B v := by
  obtain ⟨_,R,δ,C,_,rfl,_,hδ,hC,_,H⟩ :=
    forceBall_articleHalfGap_scaled_holder_with_limit γ b hα hα1
  obtain ⟨t,E,ht,hE,harea⟩ := doubling_halfGap_area_window hα hα1 (show 0 < 4*C by positivity)
  obtain ⟨ε,M,hε,hM,hmid⟩ := criticalBranch_middle_matching
  obtain ⟨_,_,_,rfl,_,_,_,hscale⟩ := forceBall_boundaryWaist_log_scale γ b
  let K := max (max 4 M) (E*(4+2*Real.log (5/2)))
  have hk : 4 ≤ K := (le_max_left _ _).trans (le_max_left _ _)
  have hmk : M ≤ K := (le_max_right _ _).trans (le_max_left _ _)
  have hek : E*(4+2*Real.log (5/2)) ≤ K := le_max_right _ _
  refine ⟨K,hM.trans_le hmk,?_⟩
  obtain ⟨_,rfl,_,hw⟩ := matched_window_height γ b
  have hsmall : 0 < min (ε/2) (min (t/16) (min (δ/32) (1/4))) := by positivity
  filter_upwards [H,harea,reference_weights γ b,reference_log γ b,hscale,hw _ 1 hsmall one_pos,self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0:ℝ) < 1/2)).filter_mono nhdsWithin_le_nhds,
    waist_eventually (half_pos (doublingSourceGamma_pos γ b))
      (Real.tendsto_log_nhdsGT_zero.eventually_le_atBot (-1))]
    with d h ha hW hlogs sc win hd hd1 small F hF
  change 0 < d at hd
  obtain ⟨z,hz,hres,hfull⟩ := h F hF
  obtain ⟨y,hy,_,_,_,_,_,_,_,_,_,_,hweights⟩ := sc F hF
  obtain ⟨w,hw',_,hρ,_,_,hvar,_⟩ := win F hF
  have ey : y = z := Subtype.ext (hy.trans hz.symm)
  have ew : w = z := Subtype.ext (hw'.trans hz.symm)
  subst y w
  unfold waist at hfull hweights
  unfold scale at hweights
  have hlogF := hlogs F hF
  unfold waist at hlogF
  rw [← hz] at hfull hweights hlogF
  simp only [reference_boundaryWaist,reference_boundaryForce,reference_halfGap] at hfull hweights
  have hwt := (hW F hF z hz).2
  refine ⟨z,hz,hres,?_⟩
  intro A τ j
  let τ₀ := waist γ b (branchRadius γ b) d 0
  have hτ : 0 < τ := finiteDoublingWaistScale_pos _ _
  have hs : 1 ≤ |Real.log τ| := by
    have h : Real.log τ ≤ -1 := small _ hvar
    linarith only [h,neg_le_abs (Real.log τ)]
  have hcomp : |Real.log τ₀| ≤ 4*|Real.log τ| := by
    change |Real.log τ| ≤ _
    linarith only [abs_nonneg (Real.log τ)]
  let c := realizationCriticalParameter d
  let θ := A.boundaryAngle j
  let a := τ*A.boundaryWeight j
  let β := a*finiteDoublingBoundaryForce d A j/c
  let W := fun x : Plane => invFunOn
    (fun w => w+(c⁻¹ • nativeBoundaryHorizontal c (Real.Angle.toReal θ) w-w)) (ball 0 R) (c⁻¹ • x)
  let V := fun ξ : ℂ => finiteDoublingVerticalHalfGapPullback (Real.Angle.toReal θ) τ d A (W (ξ.re,ξ.im))
  obtain ⟨G,_,_,hgraph,hu⟩ := ha
  obtain ⟨B,hcont,hzero,hder,hB⟩ := hmid d hd hd1.le θ
  have hρ' : Real.sqrt τ ≤ ε/2 ∧ Real.sqrt τ ≤ t/16 ∧ Real.sqrt τ ≤ δ/32 ∧ Real.sqrt τ ≤ 1/4 := by
    simpa only [le_min_iff] using hρ
  obtain ⟨hbase,hreg,hval⟩ := hB τ hτ (by linarith only [hρ'.1,hε])
  let P := fun z : ℂ => uncurry B (z.re,z.im)
  let v := fun ξ => heightGraphAreaDensity P ξ * V ξ
  have hlarge := (hB ((2*Real.sqrt τ)^2) (by positivity) (by rw [Real.sqrt_sq (by positivity)]; linarith only [hρ'.1])).1
  have eq (ξ : ℂ) (hξ : ‖ξ‖ ≤ 8*Real.sqrt τ) : P ξ = G ξ := by
    have hx : ‖(ξ.re,ξ.im)‖ ≤ ‖ξ‖ := by
      simpa [Prod.norm_def,Real.norm_eq_abs] using max_le (Complex.abs_re_le_norm ξ) (Complex.abs_im_le_norm ξ)
    obtain ⟨w,hw,he,hh⟩ := hlarge (ξ.re,ξ.im) (by rw [Real.sqrt_sq (by positivity)]; linarith only [hx,hξ])
    exact hh.1.symm.trans ((hgraph ξ (by linarith only [hρ'.2.1,hξ,ht])).2 θ w hw he).symm
  obtain ⟨ha,hforce,hmap,hest⟩ := hfull j
  have hc : 1/2 ≤ c := realizationCriticalParameter_ge_half hd1.le
  have hb : |β| ≤ 2*a := by
    unfold β
    rw [abs_div,abs_mul,abs_of_pos ha,abs_of_pos (by linarith only [hc] : 0 < c)]
    apply (div_le_iff₀ (by linarith only [hc] : 0 < c)).mpr
    have h : |finiteDoublingBoundaryForce d A j| ≤ 1 := hforce.trans (pow_le_one₀ hd.le (by linarith only [hd1]))
    linarith only [mul_le_mul_of_nonneg_left h ha.le,mul_le_mul_of_nonneg_left hc ha.le]
  have hlog : |Real.log (2/a)| ≤ 4*|Real.log τ|+Real.log 8 :=
    (hweights j).2.2.1.trans (by linarith only [hlogF,abs_nonneg (Real.log τ)])
  obtain ⟨hm,hn⟩ := hreg α hα hα1
  refine ⟨B,v,ha,?_,?_,hb.trans (mul_le_mul_of_nonneg_right (by linarith only [hk] : 2 ≤ K) ha.le),
    hcont,hzero,hder,hm,hn.trans (mul_le_mul_of_nonneg_right hmk (sq_nonneg _)),?_,
    ⟨⟨smoothMiddle.of_norm hτ fun x hx => (hbase x hx).choose_spec.2.2.2,hbase⟩,hval⟩,?_⟩
  · have hw : 1/4 ≤ A.boundaryWeight j := (hwt j).1
    change τ ≤ K*a
    exact (show τ ≤ 4*a by unfold a; linarith only [mul_le_mul_of_nonneg_left hw hτ.le]).trans (mul_le_mul_of_nonneg_right hk ha.le)
  · exact (mul_le_mul_of_nonneg_left ((hwt j).2.trans (by linarith only [hk] : 2 ≤ K)) hτ.le).trans_eq
      (mul_comm _ _)
  · intro r hr Q
    have hr0 := (Real.sqrt_pos.mpr hτ).trans_le hr.1
    have hr1 : r ≤ 1 := by linarith only [hr.2,hρ'.2.2.2]
    have hlo : articleInitialErrorMatchingRadius τ / (5/2) ≤ r := by
      simpa [articleInitialErrorMatchingRadius,articleInitialErrorRho] using hr.1
    have hx := hu τ a β r (5/2) V hτ hs ha hlog hb (by norm_num) hlo hr0 hr1
      (by linarith only [hr.2,hρ'.2.1,ht])
    obtain ⟨hmem,hbound⟩ := hest r hr0 (by linarith only [hr.2,hρ'.2.2.1,hδ])
    simp only [articleHalfGapPrincipal,← sub_sub] at hx
    have hlog' := forcedHalf_log_loss hτ hs hcomp hr.1 hr1
    have hbnd : a*(C*(1+|Real.log τ₀|)*r^2*(1+|Real.log r|)) ≤
        a*(4*C*(4+2*Real.log (5/2))*|Real.log τ|^2*r^2) := by
      linarith only [mul_le_mul_of_nonneg_right hlog' (show 0 ≤ a*C*r^2 by positivity)]
    obtain ⟨hmem',hbound'⟩ := hx hmem (hbound.trans hbnd)
    have ep : EqOn (fun z => heightGraphAreaDensity G z * V z -
        articleHalfGapPrincipal a β z) Q (complexHalfAnnulus r (2*r)) := by
      intro ξ hξ
      have e : fderiv ℝ P ξ = fderiv ℝ G ξ := by
        have he : P =ᶠ[𝓝 ξ] G := by
          filter_upwards [(continuous_norm.continuousAt (x := ξ)).eventually_lt_const
            (show ‖ξ‖ < 8*Real.sqrt τ by linarith only [hξ.1.2,hr.2,hr0])] with z hz1
          exact eq z hz1.le
        exact he.fderiv_eq
      change _ = heightGraphAreaDensity P ξ * V ξ - articleHalfGapPrincipal a β ξ
      unfold heightGraphAreaDensity
      rw [e]
    simp only [articleHalfGapPrincipal,← sub_sub] at ep
    refine ⟨hmem'.congr ep,?_⟩
    unfold scaledHolderNorm
    rw [← eScaledHolderNorm_congr _ _ _ _ ep]
    apply hbound'.trans
    linarith only [mul_le_mul_of_nonneg_right hek (show 0 ≤ a*|Real.log τ|^2*r^2 by positivity)]
  · intro x hx
    have hn := (physicalRadiusFlatDisplacement_norm_bounds x).1.trans
      (show physicalRadiusFlatDisplacement x ≤ 4*Real.sqrt τ from Real.sqrt_le_iff.mpr ⟨by positivity,hx.2.2⟩)
    have hxδ : x ∈ closedBall (0:Plane) δ := by
      rw [mem_closedBall,dist_zero_right]
      linarith only [hn,hρ'.2.2.1,hδ]
    obtain ⟨hxW,hwW,hp⟩ := hmap x hxδ hx.1
    refine ⟨(hbase x hn).choose_spec.2.2.2.of_le (by simp),W x,hp,hwW,hxW,?_,rfl⟩
    have hh := (hgraph ⟨x.1,x.2⟩ (by
      linarith only [(halfCollar_complex hτ hx).1.2,hρ'.2.1,ht])).2 θ (W x) hwW hxW
    exact hh.symm.trans (eq ⟨x.1,x.2⟩ (by linarith only [(halfCollar_complex hτ hx).1.2,Real.sqrt_pos.mpr hτ])).symm

end SteklovLean.Realization.Finite.BridgeScale
