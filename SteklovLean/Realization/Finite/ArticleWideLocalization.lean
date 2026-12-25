module

public import SteklovLean.Realization.Finite.ArticleCollarFrontier
public import SteklovLean.Realization.Finite.ArticleWideOpen

@[expose] public section

/-! Open bands on the retained sheets and the trace of the original cylinder boundary. -/
noncomputable section
open Set Filter Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SteklovLean.Realization.Finite.BridgeScale
open FraserSargentProperEmbedding (HalfCylinder)
open ForceBallField
variable {c τ d r : ℝ} {U V : Type} [Fintype U] [Fintype V]
variable {A : FiniteDoublingData c U V}


def openOutside (A : FiniteDoublingData c U V) (τ d r : ℝ) :=
  ∃ (h : wideAtlas A τ d r) (ht : 0 < τ) (hs : separateShells A τ), ∀ i j,
    IsOpenEmbedding (h.outside ht hs i j) ∧
    ∀ y : outsideBand (Real.sqrt τ),
      (y.val.1 = 0 ↔ ((h.outside ht hs i j y).val.1 : ℝ) = Real.artanh c)

theorem openOutside_of_small {r : ℝ} (hr : 0 < r) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {d τ : ℝ}, 0 < d → d < 1/2 → 0 < τ → Real.sqrt τ ≤ δ →
    ∀ A : FiniteDoublingData (realizationCriticalParameter d) U V, (∀ i, ContinuousOn
      (outerSheet _ (doublingSheets τ d A i)) (baseAway A (Real.sqrt τ))) →
    separateShells A τ → wideAtlas A τ d r →
    (∀ i, ∀ q ∈ collarSet A (Real.sqrt τ), |doublingSheets τ d A i q| ≤ Real.sqrt τ) →
    openOutside A τ d r := by
  obtain ⟨ε,hε,H⟩ := collar_axis
  refine ⟨min (min ε r/800) (1/800),by positivity,?_⟩
  intro d τ hd hd1 ht hδ A hb hs h hw
  let c := realizationCriticalParameter d
  have hc := realizationCriticalParameter_mem_Ioo (show d ∈ Ioo (0:ℝ) 1 from ⟨hd,by linarith⟩)
  have hn := critical_neck_lower hd hd1
  have hρ := Real.sqrt_pos.mpr ht
  obtain ⟨hs₁,hs₂⟩ := le_min_iff.mp hδ
  rw [le_div_iff₀ (by norm_num)] at hs₁
  obtain ⟨hε',hr'⟩ := le_min_iff.mp hs₁
  refine ⟨h,ht,hs,fun i j => ?_⟩
  let θ := A.boundaryAngle j
  let f := doublingSheets τ d A i
  have loc (q) (ha : q ∈ baseAway A (Real.sqrt τ))
      (hu : centreDistance (boundaryCylinderPoint c θ) q < 16*Real.sqrt τ) :
      q ∈ collarPatch A τ r θ ∧
      let y := collarCoord c θ (outerSheet c f q)
      0 ≤ y.1 ∧ (y.1 = 0 ↔ (q.1 : ℝ) = Real.artanh c) := by
    have hl := collarLift_le_distance hn θ q
    have hx : ‖collarLift θ q‖ ≤ 384*Real.sqrt τ := by linarith
    have ht' := (norm_fst_le _).trans hx
    rw [Real.norm_eq_abs] at ht'
    change |(q.1 : ℝ)-Real.artanh c| ≤ _ at ht'
    have hq : q ∈ collarSet A (Real.sqrt τ) := ⟨ha,by linarith [abs_le.mp ht']⟩
    exact ⟨⟨hq,by linarith⟩,H hd hd1.le θ q f (by linarith) ((hw i q hq).trans_lt (by linarith))⟩
  constructor
  · apply h.outside_open ht hs hc.1 hc.2 i j ((hb i).mono inter_subset_left)
    intro q hq hu
    have Hq := loc q hq.1 hu
    exact ⟨Hq.1,Hq.2.1⟩
  intro y
  obtain ⟨hp,_,hu,e⟩ := h.source_spec i j (outsideBand_wide y.property)
  have Hq := (loc _ hp.1.1 (hu.trans_lt (by linarith))).2.2
  rw [show collarCoord c θ (outerSheet c f (h.source i j y.val)) = y.val from e] at Hq
  exact Hq

theorem window_openOutside {G r : ℝ} (hg : 0 < G) (hr : 0 < r) :
    ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ u : ℝ, u ≤ -G →
      let τ := finiteDoublingWaistScale u d
      ∀ A : FiniteDoublingData (realizationCriticalParameter d) U V,
      (∀ k, ((A.fullPole k).val.1 : ℝ) ≤ realizationCriticalHeight d + 2) →
      smallWindow d τ 1 A → properCutPair τ d A →
      separateShells A τ → wideAtlas A τ d r → openOutside A τ d r := by
  obtain ⟨δ,hδ,H⟩ := openOutside_of_small (U := U) (V := V) hr
  filter_upwards [baseAway_separated (U := U) (V := V) hg,waist_eventually_small hg hδ,
    self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0:ℝ)<1/2)).filter_mono nhdsWithin_le_nhds]
    with d b hs hd hd1 u hu τ A ha hw hp hsep h
  change 0 < d at hd
  have hc := realizationCriticalParameter_mem_Ioo (show d ∈ Ioo (0:ℝ) 1 from ⟨hd,by linarith⟩)
  have ht : 0 < τ := finiteDoublingWaistScale_pos _ _
  have hh := b u hu A ha
  refine H hd hd1 ht (hs u hu) A (fun i => (hp i _ (baseAway_closed hc.1 hc.2 A _) hh).1) hsep h ?_
  intro i q hq
  have htime : (q.1 : ℝ) ≤ realizationCriticalHeight d + 2 := by
    rw [realizationCriticalHeight]
    linarith [hq.2,Real.log_nonneg ((one_le_div hd).mpr (show d ≤ 1 by linarith))]
  have hq' := hw q htime (hh q hq.1)
  unfold doublingSheets
  split <;> simpa only [abs_neg,one_mul] using hq'

theorem matched_openOutside (γ b : ℕ) [NeZero γ] [NeZero b] :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ F : IndependentDoublingForces γ b, ‖F‖ ≤ d^2 →
      ∃ z : AdmissibleCriticalDoublingCoordinates γ b d,
        z.val = input γ b (branchRadius γ b) d F ∧ criticalDoublingResidualMap d z = (0,0,F) ∧
        let A := ForceBallField.referenceData γ b d z
        let τ := ForceBallField.referenceWaist γ b d
        openOutside A τ d r := by
  obtain ⟨r,hr,H⟩ := matched_wideAtlas γ b
  obtain ⟨_,rfl,_,W⟩ := matched_window_height γ b
  obtain ⟨_,_,rfl,_,_,P⟩ := matched_proper_cuts_weights γ b
  refine ⟨r,hr,?_⟩
  filter_upwards [H,W 1 1 one_pos one_pos,P,matched_rimIncidence γ b,
    window_openOutside (U := ZMod γ) (V := ZMod b)
      (half_pos (doublingSourceGamma_pos γ b)) hr] with d h w p m g F hF
  obtain ⟨z,hz,heq,_,_,hw,hv,ha⟩ := w F hF
  obtain ⟨u,hu,_,hh⟩ := h F hF
  obtain ⟨v,hv',_,_,hp,_⟩ := p F hF
  obtain ⟨y,hy,_,hi⟩ := m F hF
  have eu : u = z := Subtype.ext (hu.trans hz.symm)
  have ev : v = z := Subtype.ext (hv'.trans hz.symm)
  have ey : y = z := Subtype.ext (hy.trans hz.symm)
  subst u v y
  exact ⟨z,hz,heq,g _ hv _ ha hw hp hi.1 hh⟩

theorem genusZero_openOutside (b : ℕ) [NeZero b] :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ d : ℝ in 𝓝[>] 0,
      openOutside (genusZeroNativeData b d) (genusZeroWaist b d) d r := by
  obtain ⟨r,hr,H⟩ := genusZero_wideAtlas b
  refine ⟨r,hr,?_⟩
  filter_upwards [H,genusZero_window_height b one_pos one_pos,genusZero_proper_cuts b,
    genusZero_rimIncidence b,
    window_openOutside (U := Fin 0) (V := ZMod b) (genusZeroGamma_pos b) hr]
    with d h w p m g
  exact g _ le_rfl _ (fun k => Fin.elim0 k) w.2.2 p.2 m.1 h

end SteklovLean.Realization.Finite.BridgeScale
