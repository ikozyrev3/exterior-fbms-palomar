module

public import SteklovLean.Realization.Finite.ActualAnnulusChartDifferential
public import SteklovLean.Realization.Finite.ArticlePregluingEnds
public import SteklovLean.Realization.Finite.PhysicalRadiusProjection

@[expose] public section

/-! Tangential projection of the half-centre seam in the original annulus frame. -/
noncomputable section
open Set Filter Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SteklovLean.Realization.Finite.BridgeScale
open FraserSargentProperEmbedding (HalfCylinder)

variable {c : ℝ} (hc : 0 < c) (hc1 : c < 1)

include hc hc1 in
theorem half_frame_projection_sq (θ : ℝ) (Z : ExteriorAmbient) :
    let W := articleAnnulusInverseFrameLinear c θ 0 Z
    ‖physicalRadiusProjection c (Real.artanh c) θ Z‖ ^ 2 =
      W.ofLp 0 ^ 2 + W.ofLp 1 ^ 2 := by
  let L := articleAnnulusInverseFrameLinear c θ 0
  have hL (X Y : ExteriorAmbient) : inner ℝ (L X) (L Y) = inner ℝ X Y := by
    let R := (articleAnnulusAzimuthRotationLinearIsometryEquiv (θ : Real.Angle)).symm.trans
      (articleHalfRecenteringQTransposeLinearIsometryEquiv
        (articleAnnulusBoundaryChartDisplacement c) 0)
    exact R.inner_map_map X Y
  have ht := (articleActualAnnulusChart_time_hasDerivAt hc hc1 θ 0).unique
    (articleActualAnnulusChart_time_derivative_eq hc hc1 θ 0)
  have ha := (articleActualAnnulusChart_angle_hasDerivAt hc hc1 θ 0).unique
    (articleActualAnnulusChart_angle_derivative_zero_slope hc hc1 θ)
  dsimp only
  rw [physicalRadiusProjection_norm_sq hc hc1,annulusRadius_boundary hc hc1,
    ← hL Z (annulusTimeVector _ _ _),← hL Z (annulusAngleVector _ _ _)]
  unfold L
  rw [ht,ha,inner_smul_right,inner_smul_right]
  simp only [sphereChartXAxis,EuclideanSpace.inner_single_right,one_mul,
    conj_trivial]
  field_simp


open Metric
open AnnulusGraph (endpoint)
open scoped ContDiff

theorem endpoint_displacement :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ (P N : ExteriorAmbient) (s : ℝ),
      1 ≤ ‖P‖ → ‖N‖ = 1 → |s| ≤ δ → ‖endpoint ((P,N),s) - P‖ ≤ C*|s| := by
  obtain ⟨η,hη,V,hV,hK,β,hβ,h0,_,he⟩ := AnnulusGraph.compact_flow
  let δ := min (η/4) (1/4)
  have hd : 0 < δ := by unfold δ; positivity
  have hdη : δ < η/2 := by unfold δ; linarith [min_le_left (η/4) (1/4)]
  let K := articleSectionTwoAuxiliaryCompactPhaseSet ×ˢ closedBall (0:ℝ) δ
  have hk : IsCompact K :=
    (((isCompact_closedBall (0 : ExteriorAmbient) 5).inter_right
      (isOpen_ball (x := (0 : ExteriorAmbient)) (ε := 1/2)).isClosed_compl).prod
      (isCompact_closedBall (0 : ExteriorAmbient) 5)).prod (isCompact_closedBall 0 δ)
  have hl : LocallyLipschitzOn K β := by
    intro z hz
    have hz' : z ∈ V ×ˢ ball (0:ℝ) η :=
      ⟨hK hz.1,ball_subset_ball (show η/2 ≤ η by linarith) (closedBall_subset_ball hdη hz.2)⟩
    have h : ContDiffAt ℝ 1 β z := (hβ.contDiffAt
      ((hV.prod isOpen_ball).mem_nhds hz')).of_le (by simp)
    obtain ⟨M,U,hu,hM⟩ := h.exists_lipschitzOnWith
    exact ⟨M,U,mem_nhdsWithin_of_mem_nhds hu,hM⟩
  obtain ⟨M,hM⟩ := hl.exists_lipschitzOnWith_of_compact hk
  refine ⟨δ,M+1,hd,by positivity,?_⟩
  intro P N s hP hn hs
  rcases le_total ‖P‖ 4 with hp|hp
  · have hq := AnnulusGraph.phase_ball (p := (P,N)) hP hp hn.le
      (subset_closure (mem_ball_self (by norm_num)))
    have h := hM.dist_le_mul (x := ((P,N),s)) (y := ((P,N),0))
      ⟨hq,by simpa [mem_closedBall] using hs⟩ ⟨hq,mem_closedBall_self hd.le⟩
    rw [h0 _ (hK hq),Prod.dist_eq,Prod.dist_eq] at h
    simp only [dist_self,dist_zero_right,Real.norm_eq_abs,max_eq_right (abs_nonneg s)] at h
    rw [(he _ (hK hq) s (hs.trans_lt hdη)).1,← dist_eq_norm]
    exact (le_max_left _ _).trans (h.trans (by linarith [abs_nonneg s]))
  · have hf : 3 + 2*|s| *‖N‖ < ‖P‖ := by
      rw [hn]
      linarith [hs.trans (show δ ≤ 1/4 from min_le_right _ _)]
    rw [(AnnulusGraph.relative_flat hf).1,add_sub_cancel_left,norm_smul,hn,
      Real.norm_eq_abs,mul_one]
    exact le_mul_of_one_le_left (abs_nonneg _) (by simp)

theorem outer_sheet_shift :
    ∃ δ κ : ℝ, 0 < δ ∧ 0 < κ ∧ ∀ {ρ c : ℝ}, 0 < c → c < 1 → 0 < ρ → ρ ≤ δ →
      ∀ (f : HalfCylinder (Real.artanh c) → ℝ) (q : HalfCylinder (Real.artanh c)),
        |f q| ≤ κ*ρ → ‖outerSheet c f q - annulusCylinderPosition c q‖ ≤ ρ/4 := by
  obtain ⟨δ,C,hd,hc,H⟩ := endpoint_displacement
  refine ⟨δ,min 1 (1/(4*C)),hd,by positivity,?_⟩
  intro ρ c h0 h1 hr hs f q hq
  have ht := hq.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hr.le)
  have hu := hq.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hr.le)
  have hn := articleAnnulusCylinderNormal_unit c q
  rw [real_inner_self_eq_norm_sq] at hn
  have hn' : ‖articleAnnulusCylinderNormal c q‖ = 1 := by
    nlinarith [norm_nonneg (articleAnnulusCylinderNormal c q)]
  refine (H _ _ (f q) (annulusCylinderPosition_exterior h0 h1 q) hn' (by linarith)).trans ?_
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)] at hu
  linarith


end SteklovLean.Realization.Finite.BridgeScale
