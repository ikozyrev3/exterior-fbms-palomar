module

public import SteklovLean.Realization.Finite.ArticleRimBand

@[expose] public section

/-! Inactivity of the auxiliary radial cutoffs on the matched sheets. -/
noncomputable section
open Set Filter Topology
set_option autoImplicit false
namespace SteklovLean.Realization.Finite.BridgeScale
open FraserSargentProperEmbedding (HalfCylinder)
open ForceBallField

variable {c : ℝ} {U V : Type} [Fintype U] [Fintype V]

def sheetBands (A : FiniteDoublingData c U V) (τ d : ℝ) : Prop :=
  ∀ (i : Fin 2) j q, Real.sqrt τ ≤ centreDistance (seamPole A j) q →
    centreDistance (seamPole A j) q ≤ 16*Real.sqrt τ →
    let Z := outerSheet c (doublingSheets τ d A i) q
    cutChartValid A j Z ∧
    (centreDistance (seamPole A j) q ≤ 2*Real.sqrt τ → ¬ verticalCutTest A (Real.sqrt τ) j Z) ∧
    (15*Real.sqrt τ ≤ centreDistance (seamPole A j) q → verticalCutTest A (Real.sqrt τ) j Z)

theorem window_sheet_bands {G ε : ℝ} (hg : 0 < G) (he : 0 < ε) (he1 : ε ≤ 1) :
    ∃ δ κ : ℝ, 0 < δ ∧ 0 < κ ∧ ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ v : ℝ, v ≤ -G →
      let τ := finiteDoublingWaistScale v d
      ∀ A : FiniteDoublingData (realizationCriticalParameter d) U V, seamGap A ε →
        Real.sqrt τ ≤ δ → smallWindow d τ κ A → sheetBands A τ d := by
  obtain ⟨δ,κ,hδ,hκ,H⟩ := vertical_cut_band (U := U) (V := V)
  refine ⟨δ,κ,hδ,hκ,?_⟩
  filter_upwards [ambient_shell_separation (U := U) (V := V) hg he he1,self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0:ℝ)<1/2)).filter_mono nhdsWithin_le_nhds]
    with d h hd hd1 v hv τ A ha hs hw i j q hlo hhi
  change 0 < d at hd
  have hc := realizationCriticalParameter_mem_Ioo (show d ∈ Ioo (0:ℝ) 1 from ⟨hd,by linarith⟩)
  obtain ⟨hp,ht⟩ := h v hv A ha j q hlo hhi
  refine H hc.1 hc.2 (critical_neck_lower hd hd1)
    (Real.sqrt_pos.mpr (finiteDoublingWaistScale_pos v d)) hs A j q _ ?_ hhi
  unfold doublingSheets
  split <;> simpa only [abs_neg] using hw q ht hp

theorem matched_sheet_bands (γ b : ℕ) [NeZero γ] [NeZero b] :
    ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ F : IndependentDoublingForces γ b, ‖F‖ ≤ d^2 →
      ∃ z : AdmissibleCriticalDoublingCoordinates γ b d,
        z.val = input γ b (branchRadius γ b) d F ∧ criticalDoublingResidualMap d z = (0,0,F) ∧
        let A := ForceBallField.referenceData γ b d z
        let τ := ForceBallField.referenceWaist γ b d
        sheetBands A τ d := by
  obtain ⟨ε,he,he1,E⟩ := matched_seam_gap γ b
  obtain ⟨δ,κ,hδ,hκ,H⟩ := window_sheet_bands (U := ZMod γ) (V := ZMod b)
    (half_pos (doublingSourceGamma_pos γ b)) he he1
  obtain ⟨r,rfl,_,W⟩ := matched_window_height γ b
  filter_upwards [E,H,W δ κ hδ hκ] with d e h w F hF
  obtain ⟨z,hz,heq,hs,_,hw,hv,_⟩ := w F hF
  exact ⟨z,hz,heq,h _ hv _ (e F hF z hz).1 hs hw⟩

theorem genusZero_sheet_bands (b : ℕ) [NeZero b] :
    ∀ᶠ d : ℝ in 𝓝[>] 0, sheetBands (genusZeroNativeData b d) (genusZeroWaist b d) d := by
  obtain ⟨ε,he,he1,E⟩ := genusZero_seam_gap b
  obtain ⟨δ,κ,hδ,hκ,H⟩ := window_sheet_bands (U := Fin 0) (V := ZMod b)
    (genusZeroGamma_pos b) he he1
  filter_upwards [E,H,genusZero_window_height b hδ hκ] with d e h w
  exact h _ le_rfl _ e.1 w.1 w.2.2

def cutMargin (A : FiniteDoublingData c U V) (ρ : ℝ) (j : U ⊕ V) (Z : ExteriorAmbient) :=
  Sum.elim (fun u => fullHorizontalRadius (A.fullPole u).val Z - 4*ρ)
    (fun v =>
      let X := articleAnnulusInverseFrameLinear c (Real.Angle.toReal (A.boundaryAngle v)) 0 Z
      (2 * (‖X‖^2-1))^2 + (4 * X.ofLp 1)^2 - (4*ρ * ‖X + sphereChartXAxis‖^2)^2) j

omit [Fintype U] [Fintype V] in
theorem cutMargin_continuous (A : FiniteDoublingData c U V) (ρ : ℝ) (j : U ⊕ V) :
    Continuous (cutMargin A ρ j) := by
  cases j <;> unfold cutMargin <;> simp only [Sum.elim_inl,Sum.elim_inr,fullHorizontalRadius] <;> fun_prop

omit [Fintype U] [Fintype V] in
theorem cutMargin_test (A : FiniteDoublingData c U V) (ρ : ℝ) (j : U ⊕ V) (Z : ExteriorAmbient) :
    0 ≤ cutMargin A ρ j Z ↔ verticalCutTest A ρ j Z := by
  cases j <;> exact sub_nonneg

theorem sheetBands.frontier {A : FiniteDoublingData c U V} {τ d : ℝ}
    (hb : sheetBands A τ d) (hc : 0 < c) (hc1 : c < 1) (ht : 0 < τ)
    (i : Fin 2) (hf : ContinuousOn (outerSheet c (doublingSheets τ d A i)) (baseAway A (Real.sqrt τ)))
    (q : HalfCylinder (Real.artanh c)) (hq : q ∈ frontier (verticalSheets A τ d i)) :
    ∃ j, 2*Real.sqrt τ < centreDistance (seamPole A j) q ∧
      centreDistance (seamPole A j) q ≤ 15*Real.sqrt τ ∧
      cutChartValid A j (outerSheet c (doublingSheets τ d A i) q) ∧
      cutMargin A (Real.sqrt τ) j (outerSheet c (doublingSheets τ d A i) q) = 0 := by
  let ρ := Real.sqrt τ
  let f := outerSheet c (doublingSheets τ d A i)
  let D := fun j => centreDistance (seamPole A j)
  have hr : 0 < ρ := Real.sqrt_pos.mpr ht
  have hx : q ∈ verticalSheets A τ d i :=
    closure_minimal (Subset.rfl) (verticalDomain_closed hc hc1 A _ _ hf) hq.1
  have htest (j) (hj : D j q < 16*ρ) : verticalCutTest A ρ j (f q) :=
    (mem_iInter.mp hx.2 j).resolve_left hj.not_ge
  have hlo (j) : 2*ρ < D j q := by
    by_contra! h
    have hu : D j q < 16*ρ := by linarith
    exact (hb i j q (hx.1 j) hu.le).2.1 h (htest j hu)
  have hD (j) : Continuous (D j) := centreDistance_continuous hc hc1 _
  have hbase : baseAway A ρ ∈ 𝓝 q := by
    have H : ∀ᶠ y in 𝓝 q, ∀ j, ρ < D j y :=
      eventually_all.mpr fun j => (hD j).continuousAt.eventually
        (Ioi_mem_nhds (by linarith [hlo j] : ρ < D j q))
    exact H.mono fun y hy j => (hy j).le
  have hfq : ContinuousAt f q := (hf q hx.1).continuousAt hbase
  by_contra! h
  apply hq.2
  rw [mem_interior_iff_mem_nhds]
  have H : ∀ᶠ y in 𝓝 q, ∀ j, 16*ρ ≤ D j y ∨ verticalCutTest A ρ j (f y) := by
    apply eventually_all.mpr
    intro j
    by_cases hh : 15*ρ < D j q
    · filter_upwards [(hD j).continuousAt.eventually (Ioi_mem_nhds hh),
        show ∀ᶠ y in 𝓝 q, y ∈ baseAway A ρ from hbase] with y hy hyb
      exact or_iff_not_imp_left.mpr fun h' =>
        (hb i j y (hyb j) (le_of_not_ge h')).2.2 (le_of_lt hy)
    have hu := le_of_not_gt hh
    have hm := (cutMargin_test A ρ j (f q)).mpr (htest j (by linarith))
    have hv := (hb i j q (hx.1 j) (by change D j q ≤ 16*ρ; linarith)).1
    have hp := lt_of_le_of_ne hm (Ne.symm (h j (hlo j) hu hv))
    have hcont := (cutMargin_continuous A ρ j).continuousAt.comp hfq
    filter_upwards [hcont.eventually (Ioi_mem_nhds hp)] with y hy
    exact Or.inr ((cutMargin_test _ _ _ _).mp (le_of_lt hy))
  filter_upwards [H,show ∀ᶠ y in 𝓝 q, y ∈ baseAway A ρ from hbase] with y hy hyb
  exact ⟨hyb,mem_iInter.mpr (fun j => hy j)⟩

def onHorizontalLevel (A : FiniteDoublingData c U V) (ρ : ℝ) (j : U ⊕ V) (Z : ExteriorAmbient) :=
  Sum.elim (fun u => fullHorizontalRadius (A.fullPole u).val Z = 4*ρ)
    (fun v =>
      let X := articleAnnulusInverseFrameLinear c (Real.Angle.toReal (A.boundaryAngle v)) 0 Z
      X + sphereChartXAxis ≠ 0 ∧
      (sphereChartInverse X).ofLp 0 ^ 2 + (sphereChartInverse X).ofLp 1 ^ 2 = (4*ρ)^2) j

omit [Fintype U] [Fintype V] in
theorem cutMargin_zero {A : FiniteDoublingData c U V} {ρ : ℝ} {j : U ⊕ V}
    {Z : ExteriorAmbient} (hv : cutChartValid A j Z) (hz : cutMargin A ρ j Z = 0) :
    onHorizontalLevel A ρ j Z := by
  cases j with
  | inl u => exact sub_eq_zero.mp hz
  | inr v =>
    let X := articleAnnulusInverseFrameLinear c (Real.Angle.toReal (A.boundaryAngle v)) 0 Z
    change X + sphereChartXAxis ≠ 0 at hv
    change (2 * (‖X‖^2-1))^2 + (4 * X.ofLp 1)^2 - (4*ρ * ‖X + sphereChartXAxis‖^2)^2 = 0 at hz
    refine ⟨hv,?_⟩
    change (sphereChartInverse X).ofLp 0 ^ 2 + (sphereChartInverse X).ofLp 1 ^ 2 = (4*ρ)^2
    rw [sphereChartInverse_axis_coord,sphereChartInverse_first_transverse_coord]
    have hp := norm_pos_iff.mpr hv
    field_simp
    linarith

def horizontalFrontier (A : FiniteDoublingData c U V) (τ d : ℝ) :=
  ∀ i, ∀ q ∈ frontier (verticalSheets A τ d i),
    ∃ j, 2*Real.sqrt τ < centreDistance (seamPole A j) q ∧
      centreDistance (seamPole A j) q ≤ 15*Real.sqrt τ ∧
      onHorizontalLevel A (Real.sqrt τ) j (outerSheet c (doublingSheets τ d A i) q)

theorem horizontalFrontier_of_bands {τ d : ℝ} {A : FiniteDoublingData c U V}
    (hc : 0 < c) (hc1 : c < 1) (ht : 0 < τ) (hp : properCutPair τ d A)
    (hsep : ∀ q ∈ baseAway A (Real.sqrt τ), poleSeparated A τ q)
    (hb : sheetBands A τ d) : horizontalFrontier A τ d := by
  intro i q hq
  obtain ⟨j,hl,hu,hv,hz⟩ := hb.frontier hc hc1 ht i
    (hp i _ (baseAway_closed hc hc1 A _) hsep).1 q hq
  exact ⟨j,hl,hu,cutMargin_zero hv hz⟩

theorem matched_horizontalFrontier (γ b : ℕ) [NeZero γ] [NeZero b] :
    ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ F : IndependentDoublingForces γ b, ‖F‖ ≤ d^2 →
      ∃ z : AdmissibleCriticalDoublingCoordinates γ b d,
        z.val = input γ b (branchRadius γ b) d F ∧ criticalDoublingResidualMap d z = (0,0,F) ∧
        let A := ForceBallField.referenceData γ b d z
        let τ := ForceBallField.referenceWaist γ b d
        horizontalFrontier A τ d := by
  obtain ⟨r,L,rfl,_,_,H⟩ := matched_proper_cuts_weights γ b
  filter_upwards [H,baseAway_separated (U := ZMod γ) (V := ZMod b)
    (half_pos (doublingSourceGamma_pos γ b)),self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0:ℝ)<1)).filter_mono nhdsWithin_le_nhds,
    matched_sheet_bands γ b] with d h he hd hd1 hb F hF
  have hc := realizationCriticalParameter_mem_Ioo (show d ∈ Ioo (0:ℝ) 1 from ⟨hd,hd1⟩)
  obtain ⟨z,hz,heq,_,hp,hv,_,_,_,hw⟩ := h F hF
  obtain ⟨w,hw',_,hband⟩ := hb F hF
  have ew : w = z := Subtype.ext (hw'.trans hz.symm)
  subst w
  exact ⟨z,hz,heq,horizontalFrontier_of_bands hc.1 hc.2
    (finiteDoublingWaistScale_pos _ _) hp (he _ hv _ hw) hband⟩

theorem genusZero_horizontalFrontier (b : ℕ) [NeZero b] :
    ∀ᶠ d : ℝ in 𝓝[>] 0, horizontalFrontier (genusZeroNativeData b d) (genusZeroWaist b d) d := by
  filter_upwards [genusZero_proper_cuts b,baseAway_separated (U := Fin 0) (V := ZMod b)
    (genusZeroGamma_pos b),self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0:ℝ)<1)).filter_mono nhdsWithin_le_nhds,
    genusZero_sheet_bands b] with d h he hd hd1 hb
  have hc := realizationCriticalParameter_mem_Ioo (show d ∈ Ioo (0:ℝ) 1 from ⟨hd,hd1⟩)
  exact horizontalFrontier_of_bands hc.1 hc.2 (genusZeroWaist_pos _ _) h.2
    (he _ le_rfl _ (fun i => Fin.elim0 i)) hb

end SteklovLean.Realization.Finite.BridgeScale
