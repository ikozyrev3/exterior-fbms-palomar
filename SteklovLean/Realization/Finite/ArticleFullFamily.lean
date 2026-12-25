module

public import SteklovLean.Realization.Finite.ArticleFullCylinderBound
public import SteklovLean.Realization.Finite.ArticleFullExclusion

@[expose] public section

/-! Exact contact with the retained sheets and separation of the placed full bridges. -/
noncomputable section
open Set Filter Function Topology
open scoped ContDiff
namespace SteklovLean.Realization.Finite.BridgeScale
open ForceBallField
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
variable {U V : Type} [Fintype U] [Fintype V] {u τ d : ℝ} {A : FiniteDoublingData u U V}

theorem fullGraphs.contact (ht : 0 < τ) (he : fullExclusion A τ d)
    (h : fullGraphs A τ d) (hu : 0 < u) (hu1 : u < 1) (i : U)
    {G : fullCylinder → ExteriorAmbient} (hg : h.attached hu hu1 i G)
    (hl : ∀ q, dist (G q) (annulusCylinderPosition u (A.fullPole i).val) ≤ 15*Real.sqrt τ) :
    ∀ q : fullCylinder, G q ∈ retainedSheets A τ d ↔ q.1.val = 0 ∨ q.1.val = 1 := by
  obtain ⟨_,h₀,h₁,_,_,hr⟩ := hg
  have aux (j : Fin 2) (φ : Real.Angle) : h.circle hu hu1 j i φ ∈ retainedSheets A τ d := by
    obtain ⟨p,hp,_,e⟩ := h.circle_source hu hu1 ht j i φ
    exact mem_iUnion.mpr ⟨j,p,hp,e⟩
  intro q
  refine ⟨fun hq => (hr q).2.mp (he.2 i _ hq (hl q)),?_⟩
  rintro (e|e)
  · have eq : G q = startEdge G q.2 := congrArg G (Prod.ext (Subtype.ext e) rfl)
    rw [eq,h₀]
    exact aux _ _
  · have eq : G q = endEdge G q.2 := congrArg G (Prod.ext (Subtype.ext e) rfl)
    rw [eq,h₁]
    exact aux _ _

omit [Fintype V] in
theorem fullGraphs.family_closed [TopologicalSpace U] [DiscreteTopology U]
    {A : FiniteDoublingData (realizationCriticalParameter d) U V} {ε : ℝ}
    (hd : 0 < d) (hd1 : d < 1/2) (hg : seamGap A ε) (hs : 40*Real.sqrt τ < ε)
    (G : U → fullCylinder → ExteriorAmbient) (hemb : ∀ i, IsClosedEmbedding (G i))
    (hl : ∀ i q, dist (G i q) (annulusCylinderPosition _ (A.fullPole i).val) ≤ 15*Real.sqrt τ) :
    IsClosedEmbedding (Function.uncurry G) := by
  let _ : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  let _ : CompactSpace Real.Angle := AddCircle.compactSpace (2 * Real.pi)
  have H : Continuous (Function.uncurry G) := by
    rw [continuous_prod_of_discrete_left]
    exact fun i => (hemb i).continuous
  apply H.isClosedEmbedding
  rintro ⟨i,q⟩ ⟨j,r⟩ e
  change G i q = G j r at e
  have hij : i = j := by
    by_contra hn
    have hx := (hg.2 (.inl i) (.inl j) (fun h => hn (Sum.inl.inj h))).trans
      (ambient_chord_lower (critical_neck_lower hd hd1) _ _)
    let P := fun i => annulusCylinderPosition _ (A.fullPole i).val
    change 6*ε ≤ 8*dist (P i) (P j) at hx
    have h₁ : dist (G i q) (P i) ≤ 15*Real.sqrt τ := hl i q
    rw [e] at h₁
    have h₂ : dist (G j r) (P j) ≤ 15*Real.sqrt τ := hl j r
    linarith [dist_triangle_left (P i) (P j) (G j r)]
  subst j
  exact Prod.ext rfl ((hemb i).injective e)

theorem matched_fullFamily (γ b : ℕ) [NeZero γ] [NeZero b] {α : ℝ}
    (hα : 0 < α) (hα1 : α < 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ d : ℝ in 𝓝[>] 0,
      ∀ F : IndependentDoublingForces γ b, ‖F‖ ≤ d^2 →
      ∃ z : AdmissibleCriticalDoublingCoordinates γ b d,
        z.val = input γ b (branchRadius γ b) d F ∧ criticalDoublingResidualMap d z = (0,0,F) ∧
        let A := ForceBallField.referenceData γ b d z
        let τ := ForceBallField.referenceWaist γ b d
        0 < d ∧ d < 1/2 ∧ separateShells A τ ∧ IsClosedEmbedding (verticalFamily A τ d) ∧
        ∃ (h : fullGraphs A τ d) (B gap : ZMod γ → ℝ × ℝ → ℝ),
          h.ordered ∧ (∀ i, fullMatchedData A τ d α K i (B i) (gap i)) ∧
          ∀ (hu : 0 < realizationCriticalParameter d) (hu1 : realizationCriticalParameter d < 1)
            (χ : ℝ → ℝ), ContDiff ℝ ∞ χ → (∀ x, χ (-x) = χ x) →
            tsupport χ ⊆ Ioo (-1) 1 → (∀ x, 0 ≤ χ x) → 0 < forceMass χ →
            let G := fun i => h.cylinder hu hu1 i (B i) (gap i) χ
            (∀ i, h.attached hu hu1 i (G i)) ∧
            (∀ i q, G i q ∈ retainedSheets A τ d ↔ q.1.val = 0 ∨ q.1.val = 1) ∧
            (∀ i q, dist (G i q) (annulusCylinderPosition _ (A.fullPole i).val) ≤ 15*Real.sqrt τ) ∧
            ∀ [TopologicalSpace (ZMod γ)] [DiscreteTopology (ZMod γ)],
              IsClosedEmbedding (Function.uncurry G) := by
  obtain ⟨K,hK,H⟩ := matched_fullCylinders γ b hα hα1
  obtain ⟨_,_,rfl,_,_,P⟩ := matched_proper_cuts_weights γ b
  obtain ⟨ε,hε,_,S⟩ := matched_seam_gap γ b
  have hg := half_pos (doublingSourceGamma_pos γ b)
  refine ⟨K,hK,?_⟩
  filter_upwards [H,P,S,matched_fullShellControl γ b (by norm_num : (0:ℝ) < 1/2),
    matched_fullExclusion γ b,waist_eventually_small hg (show 0 < ε/50 by positivity),
    waist_eventually hg (fullGraphs.cylinder_bound (U := ZMod γ) (V := ZMod b) K hK)]
    with d H' P' S' C E W L F hF
  obtain ⟨z,hz,he,hd,hd1,hs,hemb,h,ho,hdata⟩ := H' F hF
  obtain ⟨w,hw,_,_,_,hv,_⟩ := P' F hF
  obtain ⟨y,hy,_,hctl⟩ := C F hF
  obtain ⟨v,hv',_,hex⟩ := E F hF
  have ew : w = z := Subtype.ext (hw.trans hz.symm)
  have ey : y = z := Subtype.ext (hy.trans hz.symm)
  have ev : v = z := Subtype.ext (hv'.trans hz.symm)
  subst w y v
  choose B gap hbg using hdata
  refine ⟨z,hz,he,hd,hd1,hs,hemb,h,B,gap,ho,fun i => (hbg i).1,?_⟩
  intro hu hu1 χ hc he' ht hn hm G
  have ha (i) : h.attached hu hu1 i (G i) := (hbg i).2 hu hu1 χ hc he' ht hn hm
  have hl (i) := L _ hv (critical_neck_lower hd hd1) hctl hu hu1 h ho i α (B i) (gap i)
    (hbg i).1 χ hc he' ht hn hm
  refine ⟨ha,fun i => h.contact (finiteDoublingWaistScale_pos _ _) hex hu hu1 i (ha i) (hl i),hl,?_⟩
  intro _ _
  exact fullGraphs.family_closed hd hd1 (S' F hF z hz).1 (by linarith only [W _ hv,hε])
    G (fun i => (ha i).1) hl

end SteklovLean.Realization.Finite.BridgeScale
