module

public import SteklovLean.Realization.Finite.ArticleAnnulusTubeGlobal
public import SteklovLean.Realization.Finite.ArticlePolygonFieldPositive

@[expose] public section

/-! Both unbounded retained polygon sheets embed jointly in the ambient space. -/
noncomputable section
open Set Filter Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SteklovLean.Realization.Finite.BridgeScale
open ForceBallField
variable {c τ d : ℝ} {U V : Type} [Fintype U] [Fintype V]

def verticalFamily (A : FiniteDoublingData c U V) (τ d : ℝ)
    (p : Σ i, ↥(verticalSheets A τ d i)) :=
  outerSheet c (doublingSheets τ d A p.1) p.2.val

theorem verticalFamily_range (A : FiniteDoublingData c U V) (τ d : ℝ) :
    range (verticalFamily A τ d) = retainedSheets A τ d := by
  ext X
  constructor
  · rintro ⟨⟨i,q⟩,rfl⟩
    exact mem_iUnion.mpr ⟨i,q.val,q.property,rfl⟩
  intro h
  obtain ⟨i,q,hq,rfl⟩ := mem_iUnion.mp h
  exact ⟨⟨i,q,hq⟩,rfl⟩

theorem verticalFamily_closed {A : FiniteDoublingData c U V} (hc : 0 < c) (hc1 : c < 1)
    (hp : properCutPair τ d A)
    (hsep : ∀ q ∈ baseAway A (Real.sqrt τ), poleSeparated A τ q)
    (hi : Function.Injective (verticalFamily A τ d)) :
    IsClosedEmbedding (verticalFamily A τ d) := by
  have proper (i : Fin 2) :
      IsProperMap ((verticalSheets A τ d i).domRestrict (outerSheet c (doublingSheets τ d A i))) :=
    (hp i _ (verticalDomain_closed hc hc1 A _ _
      (hp i _ (baseAway_closed hc hc1 A _) hsep).1) (fun q hq => hsep q hq.1)).2.1
  refine IsClosedEmbedding.of_continuous_injective_isClosedMap
    (continuous_sigma_iff.mpr fun i => (proper i).continuous) hi ?_
  intro S hS
  have eq : verticalFamily A τ d '' S = ⋃ i : Fin 2,
      (verticalSheets A τ d i).domRestrict (outerSheet c (doublingSheets τ d A i)) ''
        (@Sigma.mk (Fin 2) (fun k => ↥(verticalSheets A τ d k)) i ⁻¹' S) := by
    ext X
    constructor
    · rintro ⟨⟨i,q⟩,hq,rfl⟩
      exact mem_iUnion.mpr ⟨i,q,hq,rfl⟩
    intro h
    obtain ⟨i,q,hq,rfl⟩ := mem_iUnion.mp h
    exact ⟨⟨i,q⟩,hq,rfl⟩
  rw [eq]
  exact isClosed_iUnion_of_finite fun i =>
    (proper i).isClosedMap _ (hS.preimage continuous_sigmaMk)

theorem genusZero_vertical_embedding (b : ℕ) [NeZero b] :
    ∀ᶠ d : ℝ in 𝓝[>] 0, IsClosedEmbedding
      (verticalFamily (genusZeroNativeData b d) (genusZeroWaist b d) d) := by
  obtain ⟨η,hη,H⟩ := annulusTube_global
  let L := |(-genusZeroGamma b)| + b + 1
  have hl : 0 < L := by unfold L; positivity
  have hlim := (genusZeroBackground_tendsto b).abs.eventually_lt_const
    (show |(-genusZeroGamma b)| < L by unfold L; linarith [Nat.cast_nonneg (α := ℝ) b])
  filter_upwards [genusZero_field_positive b,hlim,genusZero_proper_cuts b,
    baseAway_separated (U := Fin 0) (V := ZMod b) (genusZeroGamma_pos b),
    relative_small (genusZeroGamma_pos b) hl hη,self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0:ℝ)<1/2)).filter_mono nhdsWithin_le_nhds]
    with d hpos hbg hp G hsmall hd hd1
  change 0 < d at hd
  let A := genusZeroNativeData b d
  let c := realizationCriticalParameter d
  let τ := genusZeroWaist b d
  have hc := realizationCriticalParameter_mem_Ioo (show d ∈ Ioo (0:ℝ) 1 from ⟨hd,by linarith⟩)
  have he := realizationCriticalParameter_criticality (show d ≤ 1 by linarith)
  have sep := G _ le_rfl A (fun j => Fin.elim0 j)
  have hhalf := realizationCriticalParameter_ge_half hd1.le
  have hn := critical_neck_lower hd hd1
  have hcsq : c^2 = (1-d)/2 := Real.sq_sqrt (by linarith)
  have hc3 : c ≤ 3/4 := by nlinarith
  have hB : (∑ j, |A.boundaryWeight j|) ≤ L := by
    simp [A,genusZeroNativeData,ZMod.card]
    unfold L
    linarith [abs_nonneg (-genusZeroGamma b)]
  have hF : (∑ j, |A.fullWeight j|) ≤ L := by simpa [A,genusZeroNativeData] using hl.le
  obtain ⟨ht,hs⟩ := hsmall _ le_rfl
  have ht' := genusZeroWaist_pos b d
  have bound (i : Fin 2) (q : ↥(verticalSheets A τ d i)) :
      |doublingSheets τ d A i q| ≤ η * ‖annulusCylinderPosition c q‖ := by
    have h := (doubling_relative hhalf hc.2 hn ht' ht q.val τ hd he A hbg.le hB hF
      (sep _ q.property.1)).trans (mul_le_mul_of_nonneg_right hs (norm_nonneg _))
    unfold doublingSheets
    split <;> simpa only [abs_neg] using h
  apply verticalFamily_closed hc.1 hc.2 hp.2 sep
  rintro ⟨i,p⟩ ⟨j,q⟩ eq
  obtain ⟨ep,eu⟩ := H hhalf hc3 hn p.val q.val _ _ (bound i p) (bound j q) eq
  rw [← ep] at eu
  have hpositive : 0 < finiteDoublingField τ d A p.val :=
    lt_trans (mul_pos ht' (div_pos (genusZeroGamma_pos b) (by positivity))) (hpos _ p.property.1)
  have hij : i = j := by
    fin_cases i <;> fin_cases j <;> simp [doublingSheets] at eu ⊢ <;> linarith
  subst j
  exact congrArg (Sigma.mk i) (Subtype.ext ep)

end SteklovLean.Realization.Finite.BridgeScale
