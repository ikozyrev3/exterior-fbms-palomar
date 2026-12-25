module

public import SteklovLean.Realization.Finite.ArticleMatchedSheetExterior
public import SteklovLean.Realization.Finite.ArticlePolygonSheetEmbedding

@[expose] public section

/-! Global sheet embeddings and the exact intersection locus of the two branches. -/
noncomputable section
open Set Filter Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SteklovLean.Realization.Finite.BridgeScale
open ForceBallField
open FraserSargentProperEmbedding (HalfCylinder)

variable {c τ d : ℝ} {U V : Type} [Fintype U] [Fintype V]
variable {A : FiniteDoublingData c U V}

def sheetSeparation (A : FiniteDoublingData c U V) (τ d : ℝ) :=
  ∀ i j, ∀ p ∈ verticalSheets A τ d i, ∀ q ∈ verticalSheets A τ d j,
    outerSheet c (doublingSheets τ d A i) p = outerSheet c (doublingSheets τ d A j) q ↔
    p = q ∧ (i = j ∨ finiteDoublingField τ d A p = 0)

theorem zero_field_retained (i j : Fin 2) {p : HalfCylinder (Real.artanh c)}
    (hp : p ∈ verticalSheets A τ d i) (hz : finiteDoublingField τ d A p = 0) :
    p ∈ verticalSheets A τ d j := by
  have e : outerSheet c (doublingSheets τ d A i) p = outerSheet c (doublingSheets τ d A j) p := by
    unfold outerSheet auxiliaryTail doublingSheets
    simp [hz]
  refine ⟨hp.1,mem_iInter.mpr fun k => ?_⟩
  rcases mem_iInter.mp hp.2 k with h|h
  · exact Or.inl h
  right
  change verticalCutTest A _ k (outerSheet _ _ _)
  rw [← e]
  exact h

theorem sheetSeparation.closed_iff (H : sheetSeparation A τ d) (hc : 0 < c) (hc1 : c < 1)
    (hp : properCutPair τ d A) (hsep : ∀ q ∈ baseAway A (Real.sqrt τ), poleSeparated A τ q) :
    IsClosedEmbedding (verticalFamily A τ d) ↔
      ∀ p ∈ verticalSheets A τ d 0, finiteDoublingField τ d A p ≠ 0 := by
  constructor
  · intro he p hq hz
    have hq' := zero_field_retained 0 1 hq hz
    have eq : verticalFamily A τ d ⟨0,p,hq⟩ = verticalFamily A τ d ⟨1,p,hq'⟩ :=
      (H 0 1 p hq p hq').mpr ⟨rfl,Or.inr hz⟩
    exact zero_ne_one (α := Fin 2) (congrArg Sigma.fst (he.injective eq))
  intro hn
  apply verticalFamily_closed hc hc1 hp hsep
  rintro ⟨i,p⟩ ⟨j,q⟩ eq
  obtain ⟨ep,hi|hz⟩ := (H i j _ p.property _ q.property).mp eq
  · subst j
    exact congrArg (Sigma.mk i) (Subtype.ext ep)
  exact False.elim (hn _ (zero_field_retained i 0 p.property hz) hz)

theorem sheetSeparation.single (H : sheetSeparation A τ d) (hc : 0 < c) (hc1 : c < 1)
    (hp : properCutPair τ d A) (hsep : ∀ q ∈ baseAway A (Real.sqrt τ), poleSeparated A τ q)
    (i : Fin 2) :
    IsClosedEmbedding ((verticalSheets A τ d i).domRestrict
      (outerSheet c (doublingSheets τ d A i))) := by
  have h := (hp i _ (verticalDomain_closed hc hc1 A _ _
      (hp i _ (baseAway_closed hc hc1 A _) hsep).1) (fun q hq => hsep q hq.1)).2.1
  exact IsClosedEmbedding.of_continuous_injective_isClosedMap h.continuous
    (fun p q e => Subtype.ext ((H i i _ p.property _ q.property).mp e).1) h.isClosedMap

theorem matched_sheet_embeddings (γ b : ℕ) [NeZero γ] [NeZero b] :
    ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ F : IndependentDoublingForces γ b, ‖F‖ ≤ d^2 →
      ∃ z : AdmissibleCriticalDoublingCoordinates γ b d,
        z.val = input γ b (branchRadius γ b) d F ∧ criticalDoublingResidualMap d z = (0,0,F) ∧
        let A := ForceBallField.referenceData γ b d z
        let τ := ForceBallField.referenceWaist γ b d
        let c := realizationCriticalParameter d
        sheetExterior A τ d ∧ sheetSeparation A τ d ∧
        (∀ i, IsClosedEmbedding ((verticalSheets A τ d i).domRestrict
          (outerSheet c (doublingSheets τ d A i)))) ∧
        (IsClosedEmbedding (verticalFamily A τ d) ↔
          ∀ p ∈ verticalSheets A τ d 0, finiteDoublingField τ d A p ≠ 0) := by
  obtain ⟨η,hη,H⟩ := annulusTube_global
  obtain ⟨_,L,rfl,_,hl,P⟩ := matched_proper_cuts_weights γ b
  have hg := half_pos (doublingSourceGamma_pos γ b)
  filter_upwards [P,matched_sheet_exterior γ b,
    baseAway_separated (U := ZMod γ) (V := ZMod b) hg,
    relative_small hg hl hη,self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0:ℝ)<1/2)).filter_mono nhdsWithin_le_nhds]
    with d p w G hsmall hd hd1 F hF
  change 0 < d at hd
  obtain ⟨z,hz,heq,_,hp,hv,hbg,hB,hF',ha⟩ := p F hF
  obtain ⟨u,hu,_,hw⟩ := w F hF
  have eu : u = z := Subtype.ext (hu.trans hz.symm)
  subst u
  refine ⟨z,hz,heq,?_⟩
  intro A τ c
  have hc := realizationCriticalParameter_mem_Ioo (show d ∈ Ioo (0:ℝ) 1 from ⟨hd,by linarith⟩)
  have he := realizationCriticalParameter_criticality (show d ≤ 1 by linarith)
  have sep := G _ hv A ha
  have hhalf := realizationCriticalParameter_ge_half hd1.le
  have hn := critical_neck_lower hd hd1
  have hcsq : c^2 = (1-d)/2 := Real.sq_sqrt (by linarith)
  have hc3 : c ≤ 3/4 := by nlinarith
  obtain ⟨ht,hs⟩ := hsmall _ hv
  have ht' : 0 < τ := finiteDoublingWaistScale_pos _ _
  have bound (i : Fin 2) (q : HalfCylinder (Real.artanh c)) (hq : q ∈ verticalSheets A τ d i) :
      |doublingSheets τ d A i q| ≤ η * ‖annulusCylinderPosition c q‖ := by
    have h := (doubling_relative hhalf hc.2 hn ht' ht q τ hd he A hbg hB hF'
      (sep _ hq.1)).trans (mul_le_mul_of_nonneg_right hs (norm_nonneg _))
    unfold doublingSheets
    split <;> simpa only [abs_neg] using h
  have hsep : sheetSeparation A τ d := by
    intro i j p hp q hq
    constructor
    · intro eq
      obtain ⟨ep,ev⟩ := H hhalf hc3 hn p q _ _ (bound i p hp) (bound j q hq) eq
      subst q
      refine ⟨rfl,?_⟩
      by_cases hij : i = j
      · exact Or.inl hij
      right
      fin_cases i <;> fin_cases j <;> simp [doublingSheets] at hij ev <;> linarith
    rintro ⟨rfl,hij|hz⟩
    · rw [hij]
    unfold outerSheet auxiliaryTail doublingSheets
    simp [hz]
  exact ⟨hw,hsep,hsep.single hc.1 hc.2 hp sep,hsep.closed_iff hc.1 hc.2 hp sep⟩

end SteklovLean.Realization.Finite.BridgeScale
