module

public import SteklovLean.Realization.Finite.ArticleDoublingFramed
public import SteklovLean.Realization.Finite.ArticleDoublingGapRegular
public import SteklovLean.Realization.Finite.ArticleHalfFamily
public import SteklovLean.Realization.Finite.ArticleSheetCollarSign
public import SteklovLean.Realization.Finite.ArticleStackingBridgeNormal

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! Each half bridge of the doubling carries a continuous unit normal, which on the
contact arcs is a common sign times the normal of the upper sheet and the opposite
sign times the normal of the lower sheet. -/
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace SteklovLean.Realization.Finite.BridgeScale
open FraserSargentProperEmbedding (HalfCylinder)
open ForceBallField
private abbrev Plane := ℝ × ℝ
variable {U V : Type} [Fintype U] [Fintype V]

/-- The sheet `0` of the doubling is the lower one. -/
def sheetSign (i : Fin 2) : ℝ := if i = 0 then -1 else 1

theorem sheetSign_abs (i : Fin 2) : |sheetSign i| = 1 := by
  fin_cases i <;> simp [sheetSign]

/-- The half bridge of the doubling in the chart of its boundary mark. -/
def HalfInputs.chartBridge {c τ d r : ℝ} {A : FiniteDoublingData c U V} (D : HalfInputs V)
    (a : collarAtlas A τ d r) (j : V) : StackHalfBridge :=
  halfBridgeOf D.χ (D.a j) (D.b j) (D.B j) (D.v j) (a.outerData j)

theorem HalfInputs.patch_range {c τ d r : ℝ} {A : FiniteDoublingData c U V} (D : HalfInputs V)
    (a : collarAtlas A τ d r) (j : V) :
    range (D.patch a j) =
      halfFrame c (A.boundaryAngle j) '' range ((D.chartBridge a j).rectangle (Real.sqrt τ)) := by
  rw [← range_comp]
  rfl

theorem outerData_sign {c τ d r : ℝ} {A : FiniteDoublingData c U V}
    (a : collarAtlas A τ d r) (j : V) (i : Fin 2) :
    a.outerData j (sheetSign i) = a.height i j := by
  fin_cases i <;> norm_num [sheetSign,collarAtlas.outerData]

theorem doubling_half_normal {G K : ℝ} (hg : 0 < G) (hK : 0 < K) :
    ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ u : ℝ, u ≤ -G →
      let τ := finiteDoublingWaistScale u d
      ∀ A : FiniteDoublingData (realizationCriticalParameter d) U V,
      (∀ k, ((A.fullPole k).val.1 : ℝ) ≤ realizationCriticalHeight d + 2) →
      (∀ k, Real.artanh (realizationCriticalParameter d) + 1 ≤ ((A.fullPole k).1.1 : ℝ)) →
      smallWindow d τ 1 A → collarBound A τ d (1/2) → separateShells A τ →
      (∀ q, poleSeparated A τ q → ∀ i : Fin 2,
        ∃ Φ, sheetExt (doublingSheets τ d A i) (cylinderLift q q) Φ ∧
          Function.Injective (fderiv ℝ Φ (cylinderLift q q))) →
      ∀ {r s : ℝ} (_ : wideAtlas A τ d s) (a : collarAtlas A τ d r) (D : HalfInputs V),
      D.valid a K → ∀ j : V, collarGapField A τ d j (Function.uncurry (D.B j)) (D.v j) →
      (∀ i, ContinuousOn (a.height i j) (halfAnnulus (Real.sqrt τ)) ∧
        ∀ y ∈ halfAnnulus (Real.sqrt τ), |a.height i j y| ≤ Real.sqrt τ) →
      ∃ (δ : ℝ) (μ : ExteriorAmbient → ExteriorAmbient), |δ| = 1 ∧
        unitNormalOn (range (D.patch a j)) μ ∧
        ∀ (i : Fin 2) (φ : coreAngles) (Φ : Plane → ExteriorAmbient),
          let q := a.source i j (collarRay (Real.sqrt τ) φ)
          sheetExt (doublingSheets τ d A i) (cylinderLift q q) Φ →
          μ (a.arc i j φ) = (sheetSign i * δ) • unitCross (fderiv ℝ Φ (cylinderLift q q)) := by
  obtain ⟨ε,hε,gap⟩ := doubling_gap_regular (U := U) (V := V)
  filter_upwards [window_framed (U := U) (V := V) hg,baseAway_separated (U := U) (V := V) hg,
    waist_eventually hg (eventually_halfBridge_normal hK),
    waist_eventually_small hg (show 0 < min ε (1/8) by positivity),self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0:ℝ)<1/2)).filter_mono nhdsWithin_le_nhds]
    with d fr away nor hs hd hd1 u hu τ A ha hp hw hb hsep im r s w a D hD j hgap hh
  change 0 < d at hd
  let c := realizationCriticalParameter d
  let ρ := Real.sqrt τ
  let L := halfFrame c (A.boundaryAngle j)
  let E := D.chartBridge a j
  have hc : c ∈ Ioo (0:ℝ) 1 := realizationCriticalParameter_mem_Ioo ⟨hd,by linarith⟩
  have hc2 : 1/2 ≤ c := realizationCriticalParameter_ge_half hd1.le
  have ht : 0 < τ := finiteDoublingWaistScale_pos u d
  have hρ : 0 < ρ := Real.sqrt_pos.mpr ht
  obtain ⟨s1,s2⟩ := le_min_iff.mp (hs u hu)
  change ρ ≤ _ at s1 s2
  have hsmall : 4*ρ < 1 := by linarith
  have G (i : Fin 2) := fr u hu A ha hw hb w a i j
  have sep (i : Fin 2) {y : Plane} (hy : y ∈ halfAnnulus ρ) : poleSeparated A τ (a.source i j y) :=
    away u hu A ha _ (a.source_spec i j hy).1.1.1
  have reg (i : Fin 2) : edgeRegular ρ (a.height i j) := by
    intro y hy
    obtain ⟨Φ,hΦ,_⟩ := im _ (sep i hy) i
    obtain ⟨H,_,hH,_,e,_⟩ := (G i).regular hρ hsmall hy hΦ.smooth hΦ.extends_
    exact ⟨H,hH,e⟩
  obtain ⟨hχ,he,hsχ,hn,hm,V⟩ := hD
  obtain ⟨p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11⟩ := V j
  have N : E.hasNormal ρ := by
    refine nor u hu D.χ hχ he hsχ hn hm _ _ D.α (D.B j) (D.v j) (a.outerData j) p1 p2 p3 p4 p5 p6
      p7 p11 p9 p8 (fun e => hh _) ?_ (fun x hx => (hgap x hx).1.of_le (by norm_num))
      (gap d hd hd1 τ ht s1 A hp hsep j _ _ hgap) (fun e _ => reg _)
    intro y hy
    have h1 := p10 y hy
    simpa only [collarAtlas.outerData,show (-1:ℝ) < 0 by norm_num,if_true,
      show ¬ (1:ℝ) < 0 by norm_num,if_false] using h1
  obtain ⟨R,μ₀,hμ₀,val⟩ := N
  obtain ⟨μ,hμ,vμ⟩ := hμ₀.isometry L
  obtain ⟨δ,hδ,sgn⟩ := unitCross_isometry L
  refine ⟨δ,μ,hδ,?_,?_⟩
  · rw [D.patch_range]
    exact hμ
  intro i φ Φ q hΦ
  let y := collarRay ρ φ
  let e := sheetSign i
  have he' : |e| = 1 := sheetSign_abs i
  have hy : y ∈ halfAnnulus ρ := collarRay_mem hρ φ
  have hr : articlePregluingRadiusSq y = (4*ρ)^2 := by
    simp only [articlePregluingRadiusSq,y,collarRay,ray]
    linear_combination (4*ρ)^2 * Real.cos_sq_add_sin_sq φ.val
  have hyc : y ∈ halfCollar ρ := by
    refine ⟨hy.1,?_,hr.le⟩
    rw [hr]
    nlinarith
  obtain ⟨m1,m2⟩ := (G i).normal_match hc2 hc.2 hρ hsmall hy hr hΦ
    (tailHeight D.χ (D.a j) (articleBridgeMiddleGraphTraceFreeCoefficient (D.B j)) (D.b j) e (D.B j))
    (R e he').1 hδ sgn
  have eF : E.collar ρ e = articlePregluingThreeStageInterpolation ρ
      (tailHeight D.χ (D.a j) (articleBridgeMiddleGraphTraceFreeCoefficient (D.B j)) (D.b j) e (D.B j))
      (articlePregluingPlateauGraph e (Function.uncurry (D.B j)) (gapPlane (D.v j)))
      (a.height i j) := by
    rw [← outerData_sign a j i]
    rfl
  have m1' : L (chartGraph (E.collar ρ e) y) = a.arc i j φ := by
    rw [eF]
    exact m1
  have m2' : unitCross (fderiv ℝ Φ (cylinderLift q q)) = δ • L (upNormal ρ (E.collar ρ e) y) := by
    rw [eF]
    exact m2
  have mem : a.arc i j φ ∈ L '' range (E.rectangle ρ) := by
    rw [← D.patch_range a j]
    obtain ⟨h0,h1⟩ := a.rectangle_ends ht j D.χ (D.a j)
      (articleBridgeMiddleGraphTraceFreeCoefficient (D.B j)) (D.b j) (D.B j) (gapPlane (D.v j))
    fin_cases i
    · exact ⟨_,congrFun h0 φ⟩
    · exact ⟨_,congrFun h1 φ⟩
  obtain ⟨Z,hZ,eZ⟩ := mem
  have eZ' : Z = chartGraph (E.collar ρ e) y := L.injective (eZ.trans m1'.symm)
  have dd : δ*δ = 1 := by nlinarith [sq_abs δ]
  rw [← eZ,vμ Z hZ,eZ',val e he' y hyc,map_smul,m2',smul_smul,mul_assoc,dd,mul_one]

end SteklovLean.Realization.Finite.BridgeScale
