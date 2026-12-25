module

public import SteklovLean.Realization.Finite.ArticleForcedHalfData
public import SteklovLean.Realization.Finite.BoundaryInteriorSmooth
public import SteklovLean.Realization.Finite.GraphCurvatureStability
public import SteklovLean.Realization.Finite.InitialMiddleGraph

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# The matched data at the half centres of the doubling

The middle graph of the matched data is, on the whole matching disk, the middle graph for which the
hypotheses of the bridge curvature lemma are proved, and the half gap is smooth inside the matching
ring.
-/

noncomputable section
open Set Filter Metric Function
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite.InitialError
open BridgeScale ScaledHolder
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
private abbrev Plane := ℝ × ℝ

theorem density_smooth {G : ℂ → ℝ} {x : ℂ} (h : ContDiffAt ℝ ∞ G x) :
    ContDiffAt ℝ ∞ (heightGraphAreaDensity G) x := by
  have hd : ContDiffAt ℝ ∞ (fderiv ℝ G) x := h.fderiv_right (by simp)
  have h1 := hd.clm_apply (contDiffAt_const (c := (1:ℂ)))
  have h2 := hd.clm_apply (contDiffAt_const (c := Complex.I))
  change ContDiffAt ℝ ∞ (fun x => Real.sqrt (1+(fderiv ℝ G x 1)^2+(fderiv ℝ G x Complex.I)^2)) x
  refine ContDiffAt.sqrt ((contDiffAt_const.add (h1.pow 2)).add (h2.pow 2)) ?_
  positivity

theorem ring_collar {ρ : ℝ} (hρ : 0 < ρ) {y : ℂ} (hy : y ∈ BridgeTail.ringP true ρ) :
    ((y.re,y.im) : Plane) ∈ halfCollar ρ := by
  have e : articlePregluingRadiusSq (y.re,y.im) = ‖y‖^2 := by
    rw [Complex.sq_norm,Complex.normSq_apply]
    simp [articlePregluingRadiusSq,sq]
  refine ⟨(hy.2.2 rfl).le,?_⟩
  rw [e]
  exact ⟨pow_le_pow_left₀ hρ.le hy.1.le 2,pow_le_pow_left₀ (norm_nonneg _) hy.2.1.le 2⟩

theorem sup_le (z : ℂ) : ‖((z.re,z.im) : Plane)‖ ≤ ‖z‖ :=
  max_le (Complex.abs_re_le_norm z) (Complex.abs_im_le_norm z)

/-- **The matched data at a half centre of the doubling.** -/
theorem doubling_half_data {α : ℝ} (ha : 0 < α) (ha1 : α < 1) :
    ∃ ε r₀ K' : ℝ, 0 < ε ∧ 0 < r₀ ∧ 0 < K' ∧ ∀ d : ℝ, 0 < d → d ≤ 1/2 → ∀ τ : ℝ, 0 < τ →
      Real.sqrt τ ≤ ε → ∀ {U V : Type} [Fintype U] [Fintype V]
      (A : FiniteDoublingData (realizationCriticalParameter d) U V),
      (∀ i, Real.artanh (realizationCriticalParameter d)+1 ≤ ((A.fullPole i).1.1 : ℝ)) →
      ∀ (K : ℝ) (j : V) (B : ℝ → ℝ → ℝ) (v : ℂ → ℝ), forcedHalfData A τ d α K j B v →
      ∃ (B' : Plane → ℝ) (k : ℝ), EqOn (uncurry B) B' (closedBall 0 (4*Real.sqrt τ)) ∧
        BridgeTail.MiddleGraph true α K' r₀ k 0 0 B' ∧
        ContDiffOn ℝ ∞ v (BridgeTail.ringP true (Real.sqrt τ)) ∧
        ∀ x ∈ ball (0 : Plane) r₀, ∃ w : Plane, ‖w‖ ≤ 4*‖x‖ ∧
          nativeBoundaryHorizontal (realizationCriticalParameter d)
            (Real.Angle.toReal (A.boundaryAngle j)) w = x ∧
          nativeBoundaryChartHeight (realizationCriticalParameter d)
            (Real.Angle.toReal (A.boundaryAngle j)) w = B' x := by
  obtain ⟨r₀,K',hr₀,hK',mid⟩ := doubling_half_middle ha ha1
  obtain ⟨δ₁,h₁,inv⟩ := inverse_smooth
  obtain ⟨r,δ₂,hr,h₂,chart⟩ := criticalBranch_nativeBoundary_uniform_halfDisk_inverse
  let ε := min (min (r₀/8) (δ₁/8)) (min (min (r/32) (δ₂/8)) (1/32))
  have hε : 0 < ε := by unfold ε; positivity
  refine ⟨ε,r₀,K',hε,hr₀,hK',?_⟩
  intro d hd hd1 τ ht hτ U V _ _ A hp K j B v hdata
  let c := realizationCriticalParameter d
  let ρ := Real.sqrt τ
  let φ : Real.Angle := A.boundaryAngle j
  have hρ : 0 < ρ := Real.sqrt_pos.mpr ht
  simp only [ε,le_min_iff] at hτ
  obtain ⟨⟨s₁,s₂⟩,⟨s₃,s₄⟩,s₅⟩ := hτ
  change ρ ≤ _ at s₁ s₂ s₃ s₄ s₅
  have hc : c ∈ Ioo (0:ℝ) 1 := realizationCriticalParameter_mem_Ioo ⟨hd,by linarith⟩
  have hcrit : criticality c ≠ 0 := by
    rw [realizationCriticalParameter_criticality (show d ≤ 1 by linarith)]
    exact hd.ne'
  obtain ⟨_,_,_,_,_,_,_,_,_,_,⟨⟨_,mark⟩,_⟩,hgap⟩ := hdata
  obtain ⟨B',k,_,hB',_,hmid⟩ := mid d hd hd1 φ
  obtain ⟨inj,cover⟩ := chart d hd hd1 φ
  have inr {x w : Plane} (hx : ‖x‖ ≤ 4*ρ) (hw : ‖w‖ ≤ 4*‖x‖) : w ∈ ball (0:Plane) r := by
    rw [mem_ball_zero_iff]; linarith
  refine ⟨B',k,?_,hmid,?_,hB'⟩
  · intro x hx
    rw [mem_closedBall_zero_iff] at hx
    obtain ⟨w,hw,e,h,_⟩ := mark x hx
    obtain ⟨w',hw',e',h'⟩ := hB' x (by rw [mem_ball_zero_iff]; linarith)
    have : w = w' := inj (inr hx hw) (inr hx hw') (e.trans e'.symm)
    rw [← h,← h',this]
  intro x hx
  have hopen := BridgeTail.ringP_open true hρ
  -- the native coordinates of the points of the ring
  have hW : ∀ y : Plane, ∃ w : Plane, y ∈ halfCollar ρ →
      ‖w‖ ≤ 4*‖y‖ ∧ nativeBoundaryHorizontal c φ.toReal w = y ∧
      nativeBoundaryChartHeight c φ.toReal w = uncurry B y ∧
      gapPlane v y = heightGraphAreaDensity (fun z : ℂ => uncurry B (z.re,z.im)) ⟨y.1,y.2⟩ *
        finiteDoublingVerticalHalfGapPullback φ.toReal τ d A w := by
    intro y
    by_cases hy : y ∈ halfCollar ρ
    · obtain ⟨_,w,_,h₁,h₂,h₃,h₄⟩ := hgap y hy
      exact ⟨w,fun _ => ⟨h₁,h₂,h₃,h₄⟩⟩
    · exact ⟨0,fun h => absurd h hy⟩
  choose W hW using hW
  let L : ℂ →L[ℝ] Plane := Complex.reCLM.prod Complex.imCLM
  have small {y : ℂ} (hy : y ∈ BridgeTail.ringP true ρ) : ‖L y‖ ≤ 4*ρ :=
    (sup_le y).trans hy.2.1.le
  have near : ∀ᶠ y : Plane in 𝓝 (L x), y ∈ halfCollar ρ := by
    have cont : Continuous fun y : Plane => (⟨y.1,y.2⟩ : ℂ) :=
      Complex.equivRealProdCLM.symm.continuous
    have : ∀ᶠ y : Plane in 𝓝 (L x), (⟨y.1,y.2⟩ : ℂ) ∈ BridgeTail.ringP true ρ :=
      cont.continuousAt.eventually (hopen.mem_nhds (show (⟨(L x).1,(L x).2⟩ : ℂ) ∈ _ from hx))
    exact this.mono fun y hy => ring_collar hρ hy
  have sW : ContDiffAt ℝ ∞ W (L x) := inv d hd hd1 φ W (L x)
    (by linarith [small hx]) (near.mono fun y hy => ⟨(hW y hy).1,(hW y hy).2.1⟩)
  obtain ⟨w₁,w₂,w₃,_⟩ := hW (L x) (ring_collar hρ hx)
  have pos : 0 < (W (L x)).1 := by
    obtain ⟨w,⟨m,e,_,p,_⟩,_⟩ := cover (L x) (by
      rw [mem_closedBall_zero_iff]; linarith [small hx])
    have : W (L x) = w := inj (inr (small hx) w₁) m (w₂.trans e.symm)
    rw [this]; exact p.mpr (hx.2.2 rfl)
  have lt1 : (W (L x)).1 < 1 := by
    have h := norm_fst_le (W (L x))
    rw [Real.norm_eq_abs] at h
    linarith [le_abs_self (W (L x)).1,small hx]
  have den : (articleAnnulusHalfCenterFrame c φ.toReal 0).symm
      (annulusPosition c (Real.artanh c+(W (L x)).1) (φ.toReal+(W (L x)).2)) + sphereChartXAxis ≠ 0 := by
    have h := (graph_point hc.1 hc.2 w₁ w₂ w₃).1
    have e : framed c φ.toReal (Real.artanh c+(W (L x)).1,φ.toReal+(W (L x)).2) =
      articleAnnulusInverseFrameLinear c φ.toReal 0
        (annulusPosition c (Real.artanh c+(W (L x)).1) (φ.toReal+(W (L x)).2)) := add_zero _
    rwa [e] at h
  have sV := finiteDoublingVerticalHalfGapPullback_contDiffAt_collar hc.1 hc.2 hcrit φ.toReal τ d A
    (W (L x)) hp pos lt1 den
  have sG : ContDiffAt ℝ ∞ (fun z : ℂ => uncurry B (z.re,z.im)) x := by
    obtain ⟨_,_,_,_,h⟩ := mark (L x) (small hx)
    exact ContDiffAt.comp x h L.contDiff.contDiffAt
  have s : ContDiffAt ℝ ∞ (fun y : ℂ => finiteDoublingVerticalHalfGapPullback φ.toReal τ d A (W (L y))) x :=
    ContDiffAt.comp (g := finiteDoublingVerticalHalfGapPullback φ.toReal τ d A) (f := fun y : ℂ => W (L y))
      x sV (ContDiffAt.comp (g := W) (f := L) x sW L.contDiff.contDiffAt)
  refine (((density_smooth sG).mul s).congr_of_eventuallyEq ?_).contDiffWithinAt
  filter_upwards [hopen.mem_nhds hx] with y hy
  exact (hW (L y) (ring_collar hρ hy)).2.2.2

end SteklovLean.Realization.Finite.InitialError
