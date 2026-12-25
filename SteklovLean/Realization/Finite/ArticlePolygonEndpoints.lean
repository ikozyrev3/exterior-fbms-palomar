module

public import SteklovLean.Realization.Finite.ArticleCollarAttachment
public import SteklovLean.Realization.Finite.ArticleEdgeUnique
public import SteklovLean.Realization.Finite.ArticleRectangleSphere

@[expose] public section

/-! Matching the signed rectangle corners to the actual cuts of the boundary circle. -/
noncomputable section
open Set Filter Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SteklovLean.Realization.Finite.BridgeScale
open ForceBallField
variable {c τ d r : ℝ} {U V : Type} [Fintype U] [Fintype V]
variable {A : FiniteDoublingData c U V}

def cornerIncidence (h : collarAtlas A τ d r) :=
  ∀ i j, ∃ s ∈ Ioo (-Real.pi) 0, ∃ t ∈ Ioo 0 Real.pi,
    let q := angularRay (seamPole A (.inr j))
    h.source i j (collarRay (Real.sqrt τ) (sideAngle false)) = q s ∧
    h.source i j (collarRay (Real.sqrt τ) (sideAngle true)) = q t ∧
    {p ∈ frontier (verticalSheets A τ d i) | (p.1 : ℝ) = Real.artanh c ∧
      centreDistance (seamPole A (.inr j)) p ≤ 16*Real.sqrt τ} = {q s,q t}

theorem collarAtlas.corners (h : collarAtlas A τ d r) (hn : 1/4 ≤ neckScale c)
    (ht : 0 < τ) (hr : 360*Real.sqrt τ < r)
    (he : halfRimEndpoints A τ d) (hex : exactEdge A τ d) : cornerIncidence h := by
  intro i j
  obtain ⟨s,hs,t,ht',es,et,vs,vt,ne,ps,pt⟩ := he i j
  let q := angularRay (seamPole A (.inr j))
  let θ := A.boundaryAngle j
  let f := outerSheet c (doublingSheets τ d A i)
  let ρ := Real.sqrt τ
  have hp := Real.sqrt_pos.mpr ht
  have corner (u : ℝ) (b : Bool) (hu : rimAtAngle A τ d i (.inr j) u)
      (hv : q u ∈ verticalSheets A τ d i)
      (hz : halfRimPoint c θ (f (q u)) (if b then 4*ρ else -(4*ρ))) :
      h.source i j (collarRay ρ (sideAngle b)) = q u := by
    have hl := (collarLift_le_distance hn θ (q u)).trans (mul_le_mul_of_nonneg_left
      hu.2.2.1 (by norm_num : (0:ℝ) ≤ 24))
    have hq : q u ∈ collarPatch A τ r θ := by
      refine ⟨⟨hv.1,?_⟩,hl.trans_lt (by linarith)⟩
      change Real.artanh c ≤ Real.artanh c + 1/2
      linarith
    have eq : collarCoord c θ (f (q u)) = collarRay ρ (sideAngle b) := by
      change ((sphereChartInverse (rimFrame c θ (f (q u)))).ofLp 0,
        (sphereChartInverse (rimFrame c θ (f (q u)))).ofLp 1) = _
      rw [hz.2.2.1,hz.2.2.2]
      cases b <;> simp [collarRay,ray,sideAngle,edgeAngle,neg_div]
    obtain ⟨ha,_,hb⟩ := h.source_spec i j (collarRay_mem hp (sideAngle b))
    exact h.1.injOn i θ ha hq (hb.trans eq.symm)
  refine ⟨s,hs,t,ht',corner s false es vs ps,corner t true et vt pt,?_⟩
  obtain ⟨a,b,_,_,_,_,e⟩ := hex i j
  have mem (u : ℝ) (hu : rimAtAngle A τ d i (.inr j) u) : q u ∈ ({a,b} : Set _) := by
    rw [← e]
    exact ⟨hu.1,rfl,hu.2.2.1.trans (by linarith)⟩
  have diff : q s ≠ q t := fun hst => ne (congrArg f hst)
  rw [e]
  rcases mem s es with h|h <;> rcases mem t et with g|g <;>
    simp only [mem_singleton_iff] at * <;> grind

theorem genusZero_corners (b : ℕ) [NeZero b] {r : ℝ} (hr : 0 < r) :
    ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ h : collarAtlas (genusZeroNativeData b d)
      (genusZeroWaist b d) d r, cornerIncidence h := by
  filter_upwards [genusZero_halfRimEndpoints b,genusZero_exactEdge b,
    genusZero_window_height b (show 0 < r/720 by positivity) one_pos,
    self_mem_nhdsWithin,(eventually_lt_nhds (by norm_num : (0:ℝ)<1/2)).filter_mono
      nhdsWithin_le_nhds] with d he hx hw hd hd1 h
  exact h.corners (critical_neck_lower hd hd1) (genusZeroWaist_pos b d) (by linarith [hw.1]) he hx

end SteklovLean.Realization.Finite.BridgeScale
