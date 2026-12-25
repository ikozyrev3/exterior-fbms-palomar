module

public import SteklovLean.Realization.Finite.ArticleFullSeam
public import SteklovLean.Realization.Finite.ArticleFullSheetProjection
public import SteklovLean.Realization.Finite.ArticleRimCrossing

@[expose] public section

/-! The boundary of a deleted full region and its actual projected circle. -/
noncomputable section
open Set Filter Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SteklovLean.Realization.Finite.BridgeScale
open FraserSargentProperEmbedding (HalfCylinder)
open ForceBallField
variable {c τ d ρ : ℝ} {U V : Type} [Fintype U] [Fintype V]
variable {A : FiniteDoublingData c U V}

def fullCircle (ρ : ℝ) := {y | physicalRadiusFlatDisplacement y = 4*ρ}

theorem fullCircle_range (hp : 0 < ρ) : range (fullRay (4*ρ)) = fullCircle ρ := by
  ext y
  constructor
  · rintro ⟨φ,rfl⟩
    apply (sq_eq_sq₀ (physicalRadiusFlatDisplacement_nonneg _) (by positivity)).mp
    rw [physicalRadiusFlatDisplacement_sq]
    exact fullRay_square _ _
  · intro hy
    exact ⟨fullAngle y,by rw [← show physicalRadiusFlatDisplacement y = 4*ρ from hy]
                          exact fullRay_angle _⟩

theorem fullCircle_subset (hp : 0 < ρ) : fullCircle ρ ⊆ fullAnnulus ρ := by
  rw [← fullCircle_range hp]
  rintro _ ⟨φ,rfl⟩
  change articlePregluingRadiusSq _ ∈ Icc _ _
  rw [fullRay_square]
  exact ⟨by nlinarith,le_rfl⟩

theorem fullCircle_approach (hr : 0 < ρ) {y : ℝ × ℝ} (hy : y ∈ fullCircle ρ) :
    y ∈ closure {z ∈ fullAnnulus ρ | physicalRadiusFlatDisplacement z < 4*ρ} := by
  change physicalRadiusFlatDisplacement y = 4*ρ at hy
  have h : (1:ℝ) ∈ closure (Ico (3/4:ℝ) 1) := by
    rw [closure_Ico (by norm_num)]
    norm_num
  have H := (show Continuous (fun t : ℝ => t • y) by fun_prop).continuousWithinAt.mem_closure_image h
  rw [one_smul] at H
  refine closure_mono ?_ H
  rintro _ ⟨t,⟨ht,ht'⟩,rfl⟩
  have ht0 : 0 ≤ t := by linarith
  have he : physicalRadiusFlatDisplacement (t • y) = t*(4*ρ) := by
    rw [← hy]
    apply (sq_eq_sq₀ (physicalRadiusFlatDisplacement_nonneg _)
      (mul_nonneg ht0 (physicalRadiusFlatDisplacement_nonneg _))).mp
    rw [physicalRadiusFlatDisplacement_sq,mul_pow,physicalRadiusFlatDisplacement_sq]
    simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    ring
  have hlow : ρ ≤ physicalRadiusFlatDisplacement (t • y) := by rw [he]; nlinarith
  have hhigh : physicalRadiusFlatDisplacement (t • y) < 4*ρ := by rw [he]; nlinarith
  refine ⟨?_,hhigh⟩
  change (t • y) ∈ fullAnnulus ρ
  have eq : articlePregluingRadiusSq (t • y) = physicalRadiusFlatDisplacement (t • y)^2 :=
    (physicalRadiusFlatDisplacement_sq _).symm
  exact ⟨(pow_le_pow_left₀ hr.le hlow 2).trans_eq eq.symm,
    eq.trans_le (pow_le_pow_left₀ (hr.le.trans hlow) hhigh.le 2)⟩

theorem fullSheetPlane_radius (hc : 0 < c) (hc1 : c < 1)
    (p q : HalfCylinder (Real.artanh c)) (f : HalfCylinder (Real.artanh c) → ℝ) :
    physicalRadiusFlatDisplacement (fullSheetPlane hc hc1 p f q) =
      fullHorizontalRadius p (outerSheet c f q) := by
  have H := fullPlace_projection_sq hc hc1 p ((fullPlace hc hc1 p).symm (outerSheet c f q))
  rw [Homeomorph.apply_symm_apply] at H
  apply (sq_eq_sq₀ (physicalRadiusFlatDisplacement_nonneg _) (norm_nonneg _)).mp
  rw [physicalRadiusFlatDisplacement_sq]
  exact H.symm

theorem full_frontier_localize (hc : 0 < c) (hc1 : c < 1) (ht : 0 < τ)
    (hb : sheetBands A τ d) (hs : separateShells A τ) (hf : horizontalFrontier A τ d)
    (i : Fin 2) (j : U) (q : HalfCylinder (Real.artanh c))
    (hq : q ∈ frontier (removedRegion A τ d i (.inl j))) :
    q ∈ baseAway A (Real.sqrt τ) ∧
    centreDistance (A.fullPole j).val q ≤ 15*Real.sqrt τ ∧
    physicalRadiusFlatDisplacement (fullSheetPlane hc hc1 (A.fullPole j).val
      (doublingSheets τ d A i) q) = 4*Real.sqrt τ := by
  rw [removedRegion_frontier hc hc1 ht hb hs] at hq
  have hr := Real.sqrt_pos.mpr ht
  have hu : centreDistance (seamPole A (.inl j)) q < 16*Real.sqrt τ := hq.2
  obtain ⟨k,hl,hd,he⟩ := hf i q hq.1
  have ek : k = Sum.inl j := by
    by_contra h
    exact disjoint_left.mp (hs h) (hd.trans (by linarith)) hu.le
  subst k
  refine ⟨?_,hd,?_⟩
  · intro k
    by_cases e : k = Sum.inl j
    · subst k
      linarith
    · exact le_of_not_gt fun hk => disjoint_left.mp (hs e)
        (show centreDistance (seamPole A k) q ≤ 16*Real.sqrt τ by linarith) hu.le
  · rw [fullSheetPlane_radius]
    exact he

theorem fullCircle_frontier (hc : 0 < c) (hc1 : c < 1) (ht : 0 < τ)
    (hs : separateShells A τ) (i : Fin 2) (j : U)
    (g : ℝ × ℝ → HalfCylinder (Real.artanh c))
    (hg : ContinuousOn g (fullAnnulus (Real.sqrt τ)))
    (hl : ∀ y ∈ fullAnnulus (Real.sqrt τ),
      centreDistance (A.fullPole j).val (g y) < 16*Real.sqrt τ)
    (ha : MapsTo g (fullCircle (Real.sqrt τ)) (baseAway A (Real.sqrt τ)))
    (he : ∀ y ∈ fullAnnulus (Real.sqrt τ),
      fullSheetPlane hc hc1 (A.fullPole j).val (doublingSheets τ d A i) (g y) = y) :
    MapsTo g (fullCircle (Real.sqrt τ)) (frontier (removedRegion A τ d i (.inl j))) := by
  intro y hy
  have hr := Real.sqrt_pos.mpr ht
  have htest (x) (hx : x ∈ fullAnnulus (Real.sqrt τ)) :
      verticalCutTest A (Real.sqrt τ) (.inl j) (outerSheet c (doublingSheets τ d A i) (g x)) ↔
        4*Real.sqrt τ ≤ physicalRadiusFlatDisplacement x := by
    change 4*Real.sqrt τ ≤ fullHorizontalRadius (A.fullPole j).val _ ↔ _
    rw [← fullSheetPlane_radius hc hc1,he x hx]
  have hy' := fullCircle_subset hr hy
  have hret : g y ∈ verticalSheets A τ d i := by
    refine ⟨ha hy,mem_iInter.mpr fun k => ?_⟩
    by_cases e : Sum.inl j = k
    · subst k
      exact Or.inr ((htest y hy').mpr (le_of_eq (Eq.symm hy)))
    · left
      change 16*Real.sqrt τ ≤ centreDistance (seamPole A k) (g y)
      exact le_of_not_gt fun hk => disjoint_left.mp (hs e) (hl y hy').le hk.le
  refine ⟨?_,fun hi => (interior_subset hi).2 hret⟩
  have hcont := (hg y hy').mono
    (show {z ∈ fullAnnulus (Real.sqrt τ) | physicalRadiusFlatDisplacement z < 4*Real.sqrt τ}
      ⊆ fullAnnulus (Real.sqrt τ) from fun _ hz => hz.1)
  refine closure_mono ?_ (hcont.mem_closure_image (fullCircle_approach hr hy))
  rintro _ ⟨z,⟨hz,hz'⟩,rfl⟩
  refine ⟨hl z hz,fun hm => hz'.not_ge ((htest z hz).mp ?_)⟩
  exact (mem_iInter.mp hm.2 (.inl j)).resolve_left (hl z hz).not_ge

theorem fullCircle_image_eq (hc : 0 < c) (hc1 : c < 1) (ht : 0 < τ)
    (hb : sheetBands A τ d) (hs : separateShells A τ) (hf : horizontalFrontier A τ d)
    (i : Fin 2) (j : U) (g : ℝ × ℝ → HalfCylinder (Real.artanh c))
    (hg : ContinuousOn g (fullAnnulus (Real.sqrt τ)))
    (hl : ∀ y ∈ fullAnnulus (Real.sqrt τ),
      centreDistance (A.fullPole j).val (g y) < 16*Real.sqrt τ)
    (ha : MapsTo g (fullCircle (Real.sqrt τ)) (baseAway A (Real.sqrt τ)))
    (he : ∀ y ∈ fullAnnulus (Real.sqrt τ),
      fullSheetPlane hc hc1 (A.fullPole j).val (doublingSheets τ d A i) (g y) = y)
    (hinv : ∀ q ∈ baseAway A (Real.sqrt τ), centreDistance (A.fullPole j).val q ≤ 15*Real.sqrt τ →
      let x := fullSheetPlane hc hc1 (A.fullPole j).val (doublingSheets τ d A i) q
      x ∈ fullCircle (Real.sqrt τ) → g x = q) :
    g '' range (fullRay (4*Real.sqrt τ)) = frontier (removedRegion A τ d i (.inl j)) := by
  rw [fullCircle_range (Real.sqrt_pos.mpr ht)]
  refine Subset.antisymm
    (mapsTo_iff_image_subset.mp (fullCircle_frontier hc hc1 ht hs i j g hg hl ha he)) ?_
  intro q hq
  obtain ⟨ha',hu,hx⟩ := full_frontier_localize hc hc1 ht hb hs hf i j q hq
  exact ⟨_,hx,hinv q ha' hu hx⟩

end SteklovLean.Realization.Finite.BridgeScale
