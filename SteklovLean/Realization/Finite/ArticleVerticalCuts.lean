module

public import SteklovLean.Realization.Finite.ActualAnnulusChartDifferential
public import SteklovLean.Realization.Finite.AnnulusSmooth
public import SteklovLean.Realization.Finite.ArticleAmbientChord
public import SteklovLean.Realization.Finite.ArticleVerticalRims

@[expose] public section

/-! Retained domains defined directly by horizontal radius on the auxiliary graphs.
The local test is made in the ambient shell between rho and 16 rho. -/
noncomputable section
open Set Filter Topology Metric
set_option autoImplicit false
namespace SteklovLean.Realization.Finite.BridgeScale
open FraserSargentProperEmbedding (HalfCylinder)
open CompactComplementEnds ForceBallField

variable {c : ℝ} {U V : Type}

/-- Clear the denominator in the horizontal radius test for the sphere chart. -/
def halfCutTest (ρ : ℝ) (X : ExteriorAmbient) : Prop :=
  (4*ρ * ‖X + sphereChartXAxis‖^2)^2 ≤
    (2 * (‖X‖^2-1))^2 + (4 * X.ofLp 1)^2

theorem halfCutTest_iff {ρ : ℝ} {X : ExteriorAmbient} (h : X + sphereChartXAxis ≠ 0) :
    halfCutTest ρ X ↔ (4*ρ)^2 ≤ (sphereChartInverse X).ofLp 0 ^ 2 +
      (sphereChartInverse X).ofLp 1 ^ 2 := by
  rw [halfCutTest,sphereChartInverse_axis_coord,sphereChartInverse_first_transverse_coord]
  have hp := norm_pos_iff.mpr h
  field_simp
  constructor <;> intro H <;> linarith

def verticalCutTest (A : FiniteDoublingData c U V) (ρ : ℝ) (j : U ⊕ V)
    (Z : ExteriorAmbient) : Prop :=
  Sum.elim (fun u => 4*ρ ≤ fullHorizontalRadius (A.fullPole u).val Z)
    (fun v => halfCutTest ρ (articleAnnulusInverseFrameLinear c
      (Real.Angle.toReal (A.boundaryAngle v)) 0 Z)) j

theorem verticalCutTest_closed (A : FiniteDoublingData c U V) (ρ : ℝ) (j : U ⊕ V) :
    IsClosed {Z | verticalCutTest A ρ j Z} := by
  cases j with
  | inl u =>
    apply isClosed_le continuous_const
    unfold fullHorizontalRadius
    fun_prop
  | inr v =>
    simp only [verticalCutTest,Sum.elim_inr,halfCutTest]
    apply isClosed_le <;> fun_prop

def baseAway (A : FiniteDoublingData c U V) (ρ : ℝ) :=
  {q | ∀ j, ρ ≤ centreDistance (seamPole A j) q}

def verticalDomain (A : FiniteDoublingData c U V) (ρ : ℝ)
    (f : HalfCylinder (Real.artanh c) → ℝ) :=
  baseAway A ρ ∩ ⋂ j, ({q | 16*ρ ≤ centreDistance (seamPole A j) q} ∪
    outerSheet c f ⁻¹' {Z | verticalCutTest A ρ j Z})

theorem centreDistance_continuous (hc : 0 < c) (hc1 : c < 1)
    (p : HalfCylinder (Real.artanh c)) : Continuous (centreDistance p) :=
  continuous_const.dist (annulusCylinderPosition_continuous hc hc1)

theorem baseAway_closed (hc : 0 < c) (hc1 : c < 1) (A : FiniteDoublingData c U V) (ρ : ℝ) :
    IsClosed (baseAway A ρ) := by
  unfold baseAway
  rw [ofPred_forall]
  exact isClosed_iInter fun j =>
    isClosed_le continuous_const (centreDistance_continuous hc hc1 (seamPole A j))

theorem closed_restricted_tests {X Y J : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {S : Set X} (hs : IsClosed S) {f : X → Y} (hf : ContinuousOn f S)
    (D : J → Set X) (K : J → Set Y) (hd : ∀ j, IsClosed (D j)) (hk : ∀ j, IsClosed (K j)) :
    IsClosed (S ∩ ⋂ j, (D j ∪ f ⁻¹' K j)) := by
  apply isClosed_iff_forall_filter.mpr
  intro x l hl h hx
  have htend : Tendsto id l (𝓝 x) := tendsto_id.mono_left hx
  have hmem : ∀ᶠ y in l, y ∈ S ∩ ⋂ j, (D j ∪ f ⁻¹' K j) := le_principal_iff.mp h
  have ha : ∀ᶠ y in l, y ∈ S := hmem.mono fun _ hy => hy.1
  have hxb := hs.mem_of_tendsto htend ha
  refine ⟨hxb,mem_iInter.mpr fun j => ?_⟩
  by_cases he : x ∈ D j
  · exact Or.inl he
  have ht := (hf x hxb).tendsto.mono_left (show l ≤ 𝓝[S] x from
    le_inf hx (le_principal_iff.mpr ha))
  apply Or.inr
  apply (hk j).mem_of_tendsto ht
  filter_upwards [hmem,hx ((hd j).isOpen_compl.mem_nhds he)] with y hy hy'
  exact (mem_iInter.mp hy.2 j).resolve_left hy'

theorem verticalDomain_closed (hc : 0 < c) (hc1 : c < 1)
    (A : FiniteDoublingData c U V) (ρ : ℝ) (f : HalfCylinder (Real.artanh c) → ℝ)
    (hf : ContinuousOn (outerSheet c f) (baseAway A ρ)) : IsClosed (verticalDomain A ρ f) := by
  exact closed_restricted_tests (baseAway_closed hc hc1 A ρ) hf
    (fun j => {q | 16*ρ ≤ centreDistance (seamPole A j) q})
    (fun j => {Z | verticalCutTest A ρ j Z})
    (fun j => isClosed_le continuous_const (centreDistance_continuous hc hc1 _))
    (verticalCutTest_closed A ρ)

variable [Fintype U] [Fintype V]

theorem verticalDomain_cocompact (hc : 0 < c) (hc1 : c < 1)
    (A : FiniteDoublingData c U V) {ρ : ℝ} (hρ : 0 < ρ)
    (f : HalfCylinder (Real.artanh c) → ℝ) :
    IsCompact (closure ((verticalDomain A ρ f)ᶜ)) := by
  let K := fun j => annulusCylinderPosition c ⁻¹'
    closedBall (annulusCylinderPosition c (seamPole A j)) (16*ρ)
  have hk : IsCompact (⋃ j, K j) := isCompact_iUnion fun j =>
    (annulusCylinderPosition_isClosedEmbedding hc hc1).isProperMap.isCompact_preimage
      (isCompact_closedBall _ _)
  apply hk.of_isClosed_subset isClosed_closure
  apply closure_minimal _ hk.isClosed
  intro x hx
  by_contra h
  have hu (j) : 16*ρ ≤ centreDistance (seamPole A j) x := by
    have he : x ∉ K j := fun e => h (mem_iUnion.mpr ⟨j,e⟩)
    unfold K at he
    rw [mem_preimage,mem_closedBall,dist_comm] at he
    exact (not_le.mp he).le
  exact hx ⟨fun j => le_trans (by linarith) (hu j),mem_iInter.mpr (fun j => Or.inl (hu j))⟩

omit [Fintype U] [Fintype V] in
theorem baseAway_separated {G : ℝ} (hg : 0 < G) :
    ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ v : ℝ, v ≤ -G →
      let τ := finiteDoublingWaistScale v d
      ∀ A : FiniteDoublingData (realizationCriticalParameter d) U V,
      (∀ i, ((A.fullPole i).val.1 : ℝ) ≤ realizationCriticalHeight d + 2) →
      ∀ q ∈ baseAway A (Real.sqrt τ), poleSeparated A τ q := by
  filter_upwards [waist_chord_ambient hg,self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0:ℝ)<1)).filter_mono nhdsWithin_le_nhds]
    with d H hd hd1 v hv τ A ha q hq
  change 0 < d at hd
  refine ⟨fun i => le_of_not_gt fun h => (H _ hv _ _ (ha i) h.le).not_ge (hq (.inl i)),
    fun j => le_of_not_gt fun h => (H _ hv _ _ ?_ h.le).not_ge (hq (.inr j))⟩
  change Real.artanh (realizationCriticalParameter d) ≤ _
  unfold realizationCriticalHeight
  linarith [Real.log_nonneg ((one_le_div hd).mpr hd1.le)]

def verticalSheets (A : FiniteDoublingData c U V) (τ d : ℝ) (i : Fin 2) :=
  verticalDomain A (Real.sqrt τ) (doublingSheets τ d A i)

def verticalUnion (A : FiniteDoublingData c U V) (τ d : ℝ) (P : U ⊕ V → Set ExteriorAmbient) :=
  cutSheetUnion (doublingSheets τ d A) (verticalSheets A τ d) P

theorem verticalUnion_geometry {τ d : ℝ} {A : FiniteDoublingData c U V}
    (hc : 0 < c) (hc1 : c < 1) (hk : criticality c ≠ 0) (ht : 0 < τ)
    (hs : 0 < doublingSlope τ d A) (hp : properCutPair τ d A)
    (hsep : ∀ q ∈ baseAway A (Real.sqrt τ), poleSeparated A τ q)
    (P : U ⊕ V → Set ExteriorAmbient) (hP : ∀ j, IsCompact (P j)) :
    IsClosed (verticalUnion A τ d P) ∧ Nat.card (SourceEnd ↥(verticalUnion A τ d P)) = 2 := by
  have hd (i) : IsClosed (verticalSheets A τ d i) :=
    verticalDomain_closed hc hc1 A _ _
      (hp i _ (baseAway_closed hc hc1 A _) hsep).1
  have h (i) (q) (hq : q ∈ verticalSheets A τ d i) := hsep q hq.1
  refine ⟨?_,properCutPair_two_ends hc hc1 hk hp hs _ P hd
    (fun i => verticalDomain_cocompact hc hc1 A (Real.sqrt_pos.mpr ht) _) h hP⟩
  exact (isClosed_iUnion_of_finite (fun i => (hp i _ (hd i) (h i)).2.2.1)).union
    (isCompact_iUnion hP).isClosed

theorem matched_vertical_union (γ b : ℕ) [NeZero γ] [NeZero b] :
    ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ F : IndependentDoublingForces γ b, ‖F‖ ≤ d^2 →
      ∃ z : AdmissibleCriticalDoublingCoordinates γ b d,
        z.val = input γ b (branchRadius γ b) d F ∧ criticalDoublingResidualMap d z = (0,0,F) ∧
        let A := ForceBallField.referenceData γ b d z
        let τ := ForceBallField.referenceWaist γ b d
        ∀ P : ZMod γ ⊕ ZMod b → Set ExteriorAmbient, (∀ j, IsCompact (P j)) →
        IsClosed (verticalUnion A τ d P) ∧ Nat.card (SourceEnd ↥(verticalUnion A τ d P)) = 2 := by
  obtain ⟨r,L,rfl,_,_,H⟩ := matched_proper_cuts_weights γ b
  filter_upwards [H,baseAway_separated (U := ZMod γ) (V := ZMod b)
    (half_pos (doublingSourceGamma_pos γ b)),self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0:ℝ)<1)).filter_mono nhdsWithin_le_nhds]
    with d h he hd hd1 F hF
  change 0 < d at hd
  have hc := realizationCriticalParameter_mem_Ioo (show d ∈ Ioo (0:ℝ) 1 from ⟨hd,hd1⟩)
  obtain ⟨z,hz,heq,hs,hp,hv,_,_,_,hw⟩ := h F hF
  exact ⟨z,hz,heq,verticalUnion_geometry hc.1 hc.2
    ((realizationCriticalParameter_criticality hd1.le).trans_ne hd.ne')
    (finiteDoublingWaistScale_pos _ _) hs hp (he _ hv _ hw)⟩

theorem genusZero_vertical_union (b : ℕ) [NeZero b] :
    ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ P : Fin 0 ⊕ ZMod b → Set ExteriorAmbient, (∀ j, IsCompact (P j)) →
      let S := verticalUnion (genusZeroNativeData b d) (genusZeroWaist b d) d P
      IsClosed S ∧ Nat.card (SourceEnd ↥S) = 2 := by
  filter_upwards [genusZero_proper_cuts b,baseAway_separated (U := Fin 0) (V := ZMod b)
    (genusZeroGamma_pos b),self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0:ℝ)<1)).filter_mono nhdsWithin_le_nhds]
    with d h he hd hd1
  change 0 < d at hd
  have hc := realizationCriticalParameter_mem_Ioo (show d ∈ Ioo (0:ℝ) 1 from ⟨hd,hd1⟩)
  exact verticalUnion_geometry hc.1 hc.2
    ((realizationCriticalParameter_criticality hd1.le).trans_ne hd.ne')
    (genusZeroWaist_pos _ _) h.1 h.2 (he _ le_rfl _ (fun i => Fin.elim0 i))

end SteklovLean.Realization.Finite.BridgeScale
