module

public import Mathlib.Analysis.Calculus.DifferentialForm.Basic
public import SteklovLean.Realization.Finite.ArticleShiftedSectors

@[expose] public section

noncomputable section
open Set Filter Topology
namespace SteklovLean.Realization.Finite.BridgeScale
open ForceBallField
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

theorem matched_shiftedRim (γ b : ℕ) [NeZero γ] [NeZero b] {r : ℝ} (hr : 0 < r) :
    ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ F : IndependentDoublingForces γ b, ‖F‖ ≤ d^2 →
      ∃ z : AdmissibleCriticalDoublingCoordinates γ b d,
        z.val = input γ b (branchRadius γ b) d F ∧ criticalDoublingResidualMap d z = (0,0,F) ∧
        let A := ForceBallField.referenceData γ b d z
        let τ := ForceBallField.referenceWaist γ b d
        ∀ a : collarAtlas A τ d r, ∀ i, shiftedRim a i := by
  obtain ⟨_,_,rfl,_,_,P⟩ := matched_proper_cuts_weights γ b
  obtain ⟨_,_,_,e,he,H⟩ := Classical.choose_spec (estimates γ b)
  have gp := half_pos (doublingSourceGamma_pos γ b)
  have hstep := polygonStep_pos b
  filter_upwards [matched_halfRimEndpoints γ b,matched_exactEdge γ b,matched_sheet_bands γ b,
    matched_rimIncidence γ b,P,H,he.eventually_lt_const (show 0 < min 1 (polygonStep b/8) by positivity),
    high_centres one_pos,baseAway_separated (U := ZMod γ) (V := ZMod b) gp,
    waist_eventually_small gp (show 0 < min (r/720) (min (1/6400) (polygonStep b/2880)) by positivity),
    self_mem_nhdsWithin,(eventually_lt_nhds (by norm_num : (0:ℝ)<1/2)).filter_mono nhdsWithin_le_nhds]
    with d E X B R p est err high sep small hd hd1 F hF
  change 0 < d at hd
  obtain ⟨z,hz,heq,_,hp,hv,_,_,_,hpol⟩ := p F hF
  obtain ⟨w,hw,_,hw'⟩ := E F hF
  obtain ⟨x,hx,_,hx'⟩ := X F hF
  obtain ⟨y,hy,_,hb⟩ := B F hF
  obtain ⟨v,hv',_,hs,_⟩ := R F hF
  have ew : w = z := Subtype.ext (hw.trans hz.symm)
  have ex : x = z := Subtype.ext (hx.trans hz.symm)
  have ey : y = z := Subtype.ext (hy.trans hz.symm)
  have ev : v = z := Subtype.ext (hv'.trans hz.symm)
  subst w x y v
  refine ⟨z,hz,heq,?_⟩
  intro A τ a i
  have hc := realizationCriticalParameter_mem_Ioo (show d ∈ Ioo (0:ℝ) 1 from ⟨hd,by linarith⟩)
  have hn := critical_neck_lower hd hd1
  have ht : 0 < τ := finiteDoublingWaistScale_pos _ _
  obtain ⟨h₁,h₂,h₃⟩ := (le_min_iff.mp (show Real.sqrt τ ≤ _ from small _ hv)).imp_right le_min_iff.mp
  have hh := a.corners hn ht (by linarith) hw' hx'
  have hcl : ∀ j, IsClosed (verticalSheets A τ d j) := fun j =>
    verticalDomain_closed hc.1 hc.2 A _ _
      (hp j _ (baseAway_closed hc.1 hc.2 A _) (sep _ hv A hpol)).1
  have hi := hh.intervals hc.1 hc.2 hn ht (by linarith) hb hs hcl
  have hdev : ‖z.val - regularPolygonDoublingCoordinates γ b‖ ≤ e d := by
    rw [hz]
    exact (est F hF).2.1
  have C := doublingCoordinateDifference_abs_le z.val (regularPolygonDoublingCoordinates γ b)
  let u := fun j => doublingBoundaryAngle z.val j - regularPolygonPhase b j
  apply hi.shifted ht hn h₃ _ u _ _ i
  · intro k θ
    have hq := ((C.2.2.2.2.1 k).trans hdev).trans (err.le.trans (min_le_left _ _))
    change |doublingOffset z.val k - 0| ≤ 1 at hq
    have ht' := (high (realizationCriticalHeight d + doublingOffset z.val k) (by simpa using hq)).1
    have hh' := (norm_fst_le _).trans (collarLift_le_distance hn θ (A.fullPole k).val)
    rw [Real.norm_eq_abs] at hh'
    have hb' := (le_abs_self _).trans hh'
    change realizationCriticalHeight d + doublingOffset z.val k -
      Real.artanh (realizationCriticalParameter d) ≤ _ at hb'
    unfold centreDistance at hb' ⊢
    rw [dist_comm]
    linarith
  · exact fun j => ((C.2.2.2.2.2.2 j).trans hdev).trans (err.le.trans (min_le_right _ _))
  · intro j
    unfold polygonRay u
    rw [← regularPolygonPhase_coe,AddCircle.coe_sub,add_comm,sub_add_cancel]
    rfl


end SteklovLean.Realization.Finite.BridgeScale
