module

public import SteklovLean.Realization.Finite.ArticlePolygonRimPositive
public import SteklovLean.Realization.Finite.ArticleVerticalCollarOrder

@[expose] public section

/-! Separation of the two actual retained rims, including within a single sector. -/
noncomputable section
open Set Filter Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SteklovLean.Realization.Finite.BridgeScale
open ForceBallField

theorem genusZero_rim_disjoint (b : ℕ) [NeZero b] :
    ∀ᶠ d : ℝ in 𝓝[>] 0, let A := genusZeroNativeData b d
      let τ := genusZeroWaist b d
      Disjoint (rimMap A τ d 0 '' parameterRim A τ d 0)
        (rimMap A τ d 1 '' parameterRim A τ d 1) := by
  obtain ⟨ε,hε,H⟩ := verticalCollar_order
  obtain ⟨δ,κ,hδ,hκ,E⟩ := outer_sheet_shift
  let K := min 1 κ
  have hK : 0 < K := lt_min one_pos hκ
  filter_upwards [genusZero_rim_positive b,genusZero_window_height b
    (show 0 < min δ (ε/24) by positivity) hK,
    baseAway_separated (U := Fin 0) (V := ZMod b) (genusZeroGamma_pos b),self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0:ℝ)<1/2)).filter_mono nhdsWithin_le_nhds]
    with d hpos hw G hd hd1 A τ
  change 0 < d at hd
  let c := realizationCriticalParameter d
  have hc := realizationCriticalParameter_mem_Ioo (show d ∈ Ioo (0:ℝ) 1 from ⟨hd,by linarith⟩)
  have sep := G _ le_rfl A (fun j => Fin.elim0 j)
  have ht : 0 < τ := genusZeroWaist_pos b d
  have hρ := Real.sqrt_pos.mpr ht
  obtain ⟨hδ',hr⟩ := le_min_iff.mp hw.1
  have small (i : Fin 2) (θ : Real.Angle) (hθ : θ ∈ parameterRim A τ d i) :
      let p := boundaryCylinderPoint c θ
      |doublingSheets τ d A i p| < ε ∧
        ‖rimMap A τ d i θ - annulusCylinderPosition c p‖ ≤ Real.sqrt τ / 4 := by
    intro p
    have hm : Real.artanh c ≤ realizationCriticalHeight d + 2 := by
      unfold realizationCriticalHeight c
      linarith [Real.log_nonneg ((one_le_div hd).mpr (by linarith : d ≤ 1))]
    have hu := hw.2.2 _ hm (sep _ hθ.1)
    have hb : |doublingSheets τ d A i p| ≤ K * Real.sqrt τ := by
      unfold doublingSheets
      split <;> simpa only [abs_neg] using hu
    exact ⟨hb.trans_lt ((mul_le_mul_of_nonneg_right (min_le_left (1:ℝ) κ) hρ.le).trans_lt
      (by linarith)), E hc.1 hc.2 hρ hδ' _ _ (hb.trans
        (mul_le_mul_of_nonneg_right (min_le_right _ _) hρ.le))⟩
  apply disjoint_left.mpr
  rintro _ ⟨θ,hθ,rfl⟩ ⟨φ,hφ,eq⟩
  let p := boundaryCylinderPoint c θ
  let q := boundaryCylinderPoint c φ
  let f := doublingSheets τ d A 0
  let g := doublingSheets τ d A 1
  obtain ⟨hp,h₁⟩ := small 0 θ hθ
  obtain ⟨hq,h₂⟩ := small 1 φ hφ
  rw [← dist_eq_norm,dist_comm] at h₁
  rw [eq,← dist_eq_norm] at h₂
  have hdist : centreDistance p q ≤ Real.sqrt τ / 4 + Real.sqrt τ / 4 :=
    (dist_triangle _ (rimMap A τ d 0 θ) _).trans (add_le_add h₁ h₂)
  have lift : ‖collarLift θ q‖ < ε :=
    (collarLift_le_distance (critical_neck_lower hd hd1) θ q).trans_lt
      (by change 24 * centreDistance p q < ε; linarith)
  have lift' : ‖collarLift θ p‖ < ε := by
    simpa [p,collarLift,boundaryCylinderPoint] using hε
  have hl := H hd hd1.le θ (collarLift θ p,f p) (collarLift θ q,g q)
    (by rw [Prod.norm_def,Real.norm_eq_abs]; exact max_lt lift' hp)
    (by rw [Prod.norm_def,Real.norm_eq_abs]; exact max_lt lift hq)
    (by rw [collarChart_graph,collarChart_graph]; exact congrArg (collarCoord c θ) eq)
  have hv := hl.2
  change |(verticalCollar (edgeMark c θ.toReal,(collarLift θ q,g q))).2 -
    (verticalCollar (edgeMark c θ.toReal,(collarLift θ p,f p))).2 - (g q - f p)| ≤
      1/4 * |g q - f p| at hv
  change outerSheet c g q = outerSheet c f p at eq
  rw [verticalCollar_graph,verticalCollar_graph,eq,sub_self,zero_sub,abs_neg] at hv
  have hlower : 0 < τ * (genusZeroGamma b / (4*d)) :=
    mul_pos ht (div_pos (genusZeroGamma_pos b) (by positivity))
  have hneg : f p < 0 := neg_neg_of_pos (hlower.trans (hpos 0 θ hθ))
  have hplus : 0 < g q := hlower.trans (hpos 1 φ hφ)
  linarith [le_abs_self (g q - f p)]

end SteklovLean.Realization.Finite.BridgeScale
