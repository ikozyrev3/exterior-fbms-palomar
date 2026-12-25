module

public import SteklovLean.Realization.Finite.ArticleFullGapField
public import SteklovLean.Realization.Finite.ArticleFullMatchedData

@[expose] public section

noncomputable section
open Set Filter Function Topology
open scoped ContDiff
namespace SteklovLean.Realization.Finite.BridgeScale
open ForceBallField
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
variable {U V : Type} [Fintype U] [Fintype V] {u τ d : ℝ} {A : FiniteDoublingData u U V}

/-- Placement of the entire three-stage interpolation at the actual pole. -/
def fullGraphs.cylinder (h : fullGraphs A τ d) (hu : 0 < u) (hu1 : u < 1) (i : U)
    (B gap : ℝ × ℝ → ℝ) (χ : ℝ → ℝ) : fullCylinder → ExteriorAmbient :=
  let p := (A.fullPole i).val
  let L := annulusRadius u p.1
  let a := τ*A.fullWeight i
  let b := a/L*finiteDoublingFullRadialForce d A i
  let c := a/L*finiteDoublingFullAngularForce d A i
  let k := articleBridgeMiddleGraphTraceFreeCoefficient (curry B)
  fullPlace hu hu1 p ∘ fullExtendedMap χ a k b c (Real.sqrt τ) (curry B) gap (h.outer hu hu1 i)

def fullGraphs.attached (h : fullGraphs A τ d) (hu : 0 < u) (hu1 : u < 1) (i : U)
    (G : fullCylinder → ExteriorAmbient) :=
  IsClosedEmbedding G ∧ startEdge G = h.circle hu hu1 0 i ∧ endEdge G = h.circle hu hu1 1 i ∧
  range (startEdge G) = outerSheet u (doublingSheets τ d A 0) ''
    frontier (removedRegion A τ d 0 (.inl i)) ∧
  range (endEdge G) = outerSheet u (doublingSheets τ d A 1) ''
    frontier (removedRegion A τ d 1 (.inl i)) ∧
  ∀ q : fullCylinder, fullHorizontalRadius (A.fullPole i).val (G q) ≤ 4*Real.sqrt τ ∧
    (4*Real.sqrt τ ≤ fullHorizontalRadius (A.fullPole i).val (G q) ↔ q.1.val = 0 ∨ q.1.val = 1)

theorem fullGraphs.cylinder_ends (h : fullGraphs A τ d) (hu : 0 < u) (hu1 : u < 1) (i : U)
    (B gap : ℝ × ℝ → ℝ) (χ : ℝ → ℝ) (ht : 0 < τ) :
    startEdge (h.cylinder hu hu1 i B gap χ) = h.circle hu hu1 0 i ∧
    endEdge (h.cylinder hu hu1 i B gap χ) = h.circle hu hu1 1 i := by
  let p := (A.fullPole i).val
  let T := fullPlace hu hu1 p
  let L := annulusRadius u p.1
  let a := τ*A.fullWeight i
  let k := articleBridgeMiddleGraphTraceFreeCoefficient (curry B)
  obtain ⟨hl,hr⟩ := fullExtended_ends (curry B) gap (h.outer hu hu1 i) χ a k
    (a/L*finiteDoublingFullRadialForce d A i) (a/L*finiteDoublingFullAngularForce d A i)
    (Real.sqrt_pos.mpr ht)
  have e₀ : h.outer hu hu1 i (-1) = h.graph hu hu1 0 i := by norm_num [fullGraphs.outer]
  have e₁ : h.outer hu hu1 i 1 = h.graph hu hu1 1 i := by norm_num [fullGraphs.outer]
  rw [e₀] at hl
  rw [e₁] at hr
  exact ⟨congrArg (fun f => T ∘ f) hl,congrArg (fun f => T ∘ f) hr⟩

theorem fullGraphs.attach (K : ℝ) (hK : 0 < K) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ {u d : ℝ} {A : FiniteDoublingData u U V}
    (hu : 0 < u) (hu1 : u < 1) (h : fullGraphs A t d), h.ordered →
    ∀ (i : U) (α : ℝ) (B gap : ℝ × ℝ → ℝ), fullMatchedData A t d α K i B gap →
    ∀ (χ : ℝ → ℝ), ContDiff ℝ ∞ χ → (∀ x, χ (-x) = χ x) →
    tsupport χ ⊆ Ioo (-1) 1 → (∀ x, 0 ≤ χ x) → 0 < forceMass χ →
    h.attached hu hu1 i (h.cylinder hu hu1 i B gap χ) := by
  filter_upwards [fullGraphs.extended (U := U) (V := V) K hK,eventually_full_bounds K hK,
    self_mem_nhdsWithin] with t H E ht
  intro u d A hu hu1 h ho i α B gap hdata χ hc he hs hn hm
  obtain ⟨ha,haw,hca,hC,_,hz,hB,hM,_,hv,_⟩ := hdata
  let p := (A.fullPole i).val
  let L := annulusRadius u p.1
  let a := t*A.fullWeight i
  let b := a/L*finiteDoublingFullRadialForce d A i
  let c := a/L*finiteDoublingFullAngularForce d A i
  obtain ⟨hk,hb,hr,_⟩ := E a b c α (curry B) ha haw hca hB hM
  obtain ⟨emb,eq,_⟩ := H hu hu1 h ho i χ hc he hs hn hm a b c α B ha haw hca hB hM hz hC gap hv
  obtain ⟨hl,hr'⟩ := h.cylinder_ends hu hu1 i B gap χ ht
  refine ⟨(fullPlace hu hu1 p).isClosedEmbedding.comp emb,hl,hr',hl ▸ ?_,hr' ▸ ?_,fun q => ?_⟩
  · exact h.circle_range hu hu1 ht 0 i
  · exact h.circle_range hu hu1 ht 1 i
  · let k := articleBridgeMiddleGraphTraceFreeCoefficient (curry B)
    let F := fullExtendedMap χ a k b c (Real.sqrt t) (curry B) gap (h.outer hu hu1 i)
    have hq := eq.subset (show F q ∈ range F from mem_range_self q)
    exact ⟨(fullPatch_radius hu hu1 p hc he hs hn hm ha hk hb hr (curry B) gap (h.outer hu hu1 i) hq).1,
      fullCylinder_cut_iff hu hu1 p hc he hs hn hm ha hk hb hr (curry B) gap (h.outer hu hu1 i)
        emb.injective eq q⟩

theorem matched_fullCylinders (γ b : ℕ) [NeZero γ] [NeZero b] {α : ℝ}
    (hα : 0 < α) (hα1 : α < 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ d : ℝ in 𝓝[>] 0,
      ∀ F : IndependentDoublingForces γ b, ‖F‖ ≤ d^2 →
      ∃ z : AdmissibleCriticalDoublingCoordinates γ b d,
        z.val = input γ b (branchRadius γ b) d F ∧ criticalDoublingResidualMap d z = (0,0,F) ∧
        let A := ForceBallField.referenceData γ b d z
        let τ := ForceBallField.referenceWaist γ b d
        0 < d ∧ d < 1/2 ∧ separateShells A τ ∧ IsClosedEmbedding (verticalFamily A τ d) ∧
        ∃ h : fullGraphs A τ d, h.ordered ∧
          ∀ i, ∃ B gap, fullMatchedData A τ d α K i B gap ∧
            ∀ (hu : 0 < realizationCriticalParameter d) (hu1 : realizationCriticalParameter d < 1)
              (χ : ℝ → ℝ), ContDiff ℝ ∞ χ → (∀ x, χ (-x) = χ x) →
              tsupport χ ⊆ Ioo (-1) 1 → (∀ x, 0 ≤ χ x) → 0 < forceMass χ →
              h.attached hu hu1 i (h.cylinder hu hu1 i B gap χ) := by
  obtain ⟨K,hK,H⟩ := matched_fullData γ b hα hα1
  obtain ⟨_,_,rfl,_,_,P⟩ := matched_proper_cuts_weights γ b
  refine ⟨K,hK,?_⟩
  filter_upwards [H,P,matched_fullOrder γ b,
    waist_eventually (half_pos (doublingSourceGamma_pos γ b))
      (fullGraphs.attach (U := ZMod γ) (V := ZMod b) K hK)] with d H' P' O W F hF
  obtain ⟨z,hz,he,hd,hd1,hs,hemb,h,ho⟩ := O F hF
  obtain ⟨w,hw,_,_,_,hv,_⟩ := P' F hF
  obtain ⟨y,hy,_,hdata⟩ := H' F hF
  have ew : w = z := Subtype.ext (hw.trans hz.symm)
  have ey : y = z := Subtype.ext (hy.trans hz.symm)
  subst w y
  refine ⟨z,hz,he,hd,hd1,hs,hemb,h,ho,?_⟩
  intro i
  obtain ⟨B,gap,hg⟩ := hdata i
  exact ⟨B,gap,hg,fun hu hu1 => W _ hv hu hu1 h ho i α B gap hg⟩

end SteklovLean.Realization.Finite.BridgeScale
