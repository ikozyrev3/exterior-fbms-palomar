module

public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import SteklovLean.Realization.Finite.InitialHalfData

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Smoothness of the wide half gap inside the annulus
-/

noncomputable section
open Set Filter Metric Function
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite.InitialError
open BridgeScale ScaledHolder
set_option autoImplicit false
set_option maxHeartbeats 1000000
private abbrev Plane := ℝ × ℝ

/-- The half gap read in the marked chart is smooth at every interior point near the mark. -/
theorem wide_smooth : ∃ ε : ℝ, 0 < ε ∧ ∀ d : ℝ, 0 < d → d ≤ 1/2 → ∀ {U V : Type} [Fintype U] [Fintype V]
    (A : FiniteDoublingData (realizationCriticalParameter d) U V),
    (∀ i, Real.artanh (realizationCriticalParameter d)+1 ≤ ((A.fullPole i).1.1 : ℝ)) →
    let c := realizationCriticalParameter d
    ∀ (φ : Real.Angle) (τ s : ℝ) (B : Plane → ℝ) (W : Plane → Plane), s ≤ ε →
      (∀ x : Plane, ‖x‖ ≤ s → 0 ≤ x.1 →
        nativeBoundaryHorizontal c φ.toReal (W x) = x ∧ ‖W x‖ ≤ 4*‖x‖ ∧ 0 ≤ (W x).1) →
      ∀ x : ℂ, ‖x‖ < s → 0 < x.re → ContDiffAt ℝ ∞ B (x.re,x.im) →
        ContDiffAt ℝ ∞ (fun ξ : ℂ => heightGraphAreaDensity (pull B) ξ*
          finiteDoublingVerticalHalfGapPullback φ.toReal τ d A (W (ξ.re,ξ.im))) x := by
  obtain ⟨δ₁,h₁,inv⟩ := inverse_smooth
  obtain ⟨r,δ₂,hr,h₂,chart⟩ := criticalBranch_nativeBoundary_uniform_halfDisk_inverse
  let ε := min δ₁ (min (min (r/8) δ₂) (1/8))
  have hε : 0 < ε := by unfold ε; positivity
  refine ⟨ε,hε,?_⟩
  intro d hd hd1 U V _ _ A hp c φ τ s B W hs hW x hx hx0 sB
  have hs' := hs
  simp only [ε,le_min_iff] at hs'
  obtain ⟨s₁,⟨s₂,s₃⟩,s₄⟩ := hs'
  have hc : c ∈ Ioo (0:ℝ) 1 := realizationCriticalParameter_mem_Ioo ⟨hd,by linarith⟩
  have hcrit : criticality c ≠ 0 := by
    rw [realizationCriticalParameter_criticality (show d ≤ 1 by linarith)]
    exact hd.ne'
  obtain ⟨inj,cover⟩ := chart d hd hd1 φ
  let L : ℂ →L[ℝ] Plane := Complex.reCLM.prod Complex.imCLM
  have nx : ‖L x‖ < s := (sup_le x).trans_lt hx
  have near : ∀ᶠ y : Plane in 𝓝 (L x), ‖y‖ ≤ s ∧ 0 ≤ y.1 := by
    have a₁ : ∀ᶠ y : Plane in 𝓝 (L x), ‖y‖ < s :=
      continuous_norm.continuousAt.eventually_lt_const nx
    have a₂ : ∀ᶠ y : Plane in 𝓝 (L x), 0 < y.1 :=
      continuous_fst.continuousAt.eventually_const_lt (show 0 < (L x).1 from hx0)
    filter_upwards [a₁,a₂] with y h h' using ⟨h.le,h'.le⟩
  have sW : ContDiffAt ℝ ∞ W (L x) := inv d hd hd1 φ W (L x) (by linarith)
    (near.mono fun y hy => ⟨(hW y hy.1 hy.2).2.1,(hW y hy.1 hy.2).1⟩)
  obtain ⟨w₂,w₁,_⟩ := hW (L x) nx.le hx0.le
  have pos : 0 < (W (L x)).1 := by
    obtain ⟨w,⟨m,e,_,p,_⟩,_⟩ := cover (L x) (by rw [mem_closedBall_zero_iff]; linarith)
    have : W (L x) = w := inj (by rw [mem_ball_zero_iff]; linarith) m (w₂.trans e.symm)
    rw [this]; exact p.mpr hx0
  have lt1 : (W (L x)).1 < 1 := by
    have h := norm_fst_le (W (L x))
    rw [Real.norm_eq_abs] at h
    linarith [le_abs_self (W (L x)).1]
  have den : (articleAnnulusHalfCenterFrame c φ.toReal 0).symm
      (annulusPosition c (Real.artanh c+(W (L x)).1) (φ.toReal+(W (L x)).2)) + sphereChartXAxis ≠ 0 := by
    have h := (graph_point hc.1 hc.2 w₁ w₂ rfl).1
    have e : framed c φ.toReal (Real.artanh c+(W (L x)).1,φ.toReal+(W (L x)).2) =
      articleAnnulusInverseFrameLinear c φ.toReal 0
        (annulusPosition c (Real.artanh c+(W (L x)).1) (φ.toReal+(W (L x)).2)) := add_zero _
    rwa [e] at h
  have sV := finiteDoublingVerticalHalfGapPullback_contDiffAt_collar hc.1 hc.2 hcrit φ.toReal τ d A
    (W (L x)) hp pos lt1 den
  have sG : ContDiffAt ℝ ∞ (pull B) x :=
    ContDiffAt.comp (g := B) (f := L) x sB L.contDiff.contDiffAt
  have s : ContDiffAt ℝ ∞ (fun y : ℂ => finiteDoublingVerticalHalfGapPullback φ.toReal τ d A (W (L y))) x :=
    ContDiffAt.comp (g := finiteDoublingVerticalHalfGapPullback φ.toReal τ d A) (f := fun y : ℂ => W (L y))
      x sV (ContDiffAt.comp (g := W) (f := L) x sW L.contDiff.contDiffAt)
  exact (density_smooth sG).mul s

/-- Near a mark the horizontal coordinates are close to the native ones, with any prescribed relative
error. -/
theorem mark_linear {m : ℝ} (hm : 0 < m) (hm1 : m ≤ 1/2) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ d : ℝ, 0 < d → d ≤ 1/2 → ∀ φ : Real.Angle, ∀ w ∈ ball (0 : Plane) ε,
      ‖nativeBoundaryHorizontal (realizationCriticalParameter d) φ.toReal w -
        realizationCriticalParameter d • w‖ ≤ m/2*‖w‖ := by
  obtain ⟨ε,hε,hest⟩ := uniform_horizontal_linearization
    articleJointHorizontalProjection Prod.fst continuous_fst criticalBoundaryMarks
    criticalBoundaryMarks_compact hm
    (fun z hz => by
      obtain ⟨hc,hc1,hq,_⟩ := criticalBoundaryMarks_valid hz
      rcases z with ⟨⟨c,θ⟩,q⟩
      dsimp at hq
      subst q
      exact articleJointHorizontalProjection_contDiffAt hc hc1)
    (fun z hz => by
      obtain ⟨hc,hc1,hq,_⟩ := criticalBoundaryMarks_valid hz
      rcases z with ⟨⟨c,θ⟩,q⟩
      dsimp at hq
      subst q
      exact articleJointHorizontalProjection_partial hc hc1)
    (fun z hz => hm1.trans (criticalBoundaryMarks_valid hz).2.2.2)
  obtain ⟨_,_,disp⟩ := criticalBranch_native_normalized_displacement 0
  refine ⟨ε,hε,?_⟩
  intro d hd hdhalf φ w hw
  let c := realizationCriticalParameter d
  let θ := φ.toReal
  have hc : (1/2:ℝ) ≤ c := realizationCriticalParameter_ge_half hdhalf
  have hcsq : c^2 = (1-d)/2 := by
    dsimp [c,realizationCriticalParameter]
    rw [Real.sq_sqrt (by linarith : 0 ≤ (1-d)/2)]
  have hchi : c ≤ (3/4:ℝ) := by nlinarith
  have hθ : θ ∈ Icc (-Real.pi) Real.pi := by
    have hh := Real.Angle.abs_toReal_le_pi φ
    exact ⟨(abs_le.mp hh).1,(abs_le.mp hh).2⟩
  let q : Plane := (Real.artanh c,θ)
  let z : (ℝ × ℝ) × (ℝ × ℝ) := ((c,θ),q)
  have hz : z ∈ criticalBoundaryMarks := ⟨(c,θ),⟨⟨hc,hchi⟩,hθ⟩,rfl⟩
  have hmap (w : Plane) :
      articleJointHorizontalProjection (z.1,q+w) = nativeBoundaryHorizontal c θ w := by
    cases w
    rfl
  have h0 : nativeBoundaryHorizontal c θ 0 = 0 := by
    have h := (disp d hd hdhalf φ).1
    change c⁻¹ • nativeBoundaryHorizontal c θ 0-0 = 0 at h
    rw [sub_zero] at h
    exact (smul_eq_zero.mp h).resolve_left (inv_ne_zero (by linarith))
  have hh := hest z hz (q+0) (by rw [add_zero]; exact mem_ball_self hε) (q+w) (by
    rw [mem_ball_iff_norm,add_sub_cancel_left]; exact mem_ball_zero_iff.mp hw)
  rw [hmap,hmap,h0,sub_zero,add_zero,add_sub_cancel_left] at hh
  exact hh

end SteklovLean.Realization.Finite.InitialError
