module

public import SteklovLean.Realization.Finite.ArticleDoublingEnds
public import SteklovLean.Realization.Finite.ArticleReferenceWaist
public import SteklovLean.Realization.Finite.ArticleRelativeField

@[expose] public section

/-! Proper sheets and two ends on one matched branch, uniformly on the force ball. -/
noncomputable section
open Set Topology Filter
set_option autoImplicit false
namespace SteklovLean.Realization.Finite.BridgeScale
open FraserSargentProperEmbedding (HalfCylinder)
open CompactComplementEnds ForceBallField

theorem relative_small {G L η : ℝ} (hg : 0 < G) (hl : 0 < L) (he : 0 < η) :
    ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ v : ℝ, v ≤ -G →
      let τ := finiteDoublingWaistScale v d
      τ ≤ 1 ∧ |τ| * (L * (34/d + 3*(|Real.log τ| + modeConstant))) ≤ η := by
  let C := L*(34/G + 3*(1+modeConstant))
  have hm := modeConstant_nonneg
  have hp : 0 < C := by unfold C; positivity
  filter_upwards [self_mem_nhdsWithin,
    (eventually_lt_nhds (div_pos hg (by positivity : 0 < 1+2*C/η))).filter_mono
      nhdsWithin_le_nhds] with d hd hsmall v hv
  have hd' : 0 < d := hd
  let s := -(v/d)
  have hs : 1+2*C/η ≤ s := by
    unfold s
    rw [← neg_div,le_div_iff₀ hd']
    linarith [(lt_div_iff₀ (by positivity : 0 < 1+2*C/η)).mp hsmall]
  have hs1 : 1 ≤ s := by linarith [show 0 < 2*C/η by positivity]
  have hs0 : 0 < s := by linarith
  have hD : 34/d ≤ 34/G*s := by
    unfold s
    rw [← neg_div, ← mul_div_assoc,div_le_div_iff_of_pos_right hd',div_mul_eq_mul_div,
      le_div_iff₀ hg]
    linarith
  have hB : L * (34/d + 3*(s + modeConstant)) ≤ C*s := by
    unfold C
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hl.le
    linarith [le_mul_of_one_le_right hm hs1]
  have hpow := Real.pow_div_factorial_le_exp s hs0.le 2
  norm_num at hpow
  have hC : C ≤ s*η/2 := by linarith [(div_le_iff₀ he).mp (show 2*C/η ≤ s by linarith)]
  change Real.exp (v/d) ≤ 1 ∧ _
  refine ⟨Real.exp_le_one_iff.mpr (by unfold s at hs0; linarith),?_⟩
  simp only [finiteDoublingWaistScale,Real.log_exp,abs_of_pos (Real.exp_pos _),
    abs_of_nonpos (show v/d ≤ 0 by unfold s at hs0; linarith)]
  rw [show Real.exp (v/d) = (Real.exp s)⁻¹ by rw [← Real.exp_neg]; simp [s],
    inv_mul_le_iff₀ (Real.exp_pos _)]
  exact hB.trans ((mul_le_mul_of_nonneg_right hC hs0.le).trans
    (by linarith [mul_le_mul_of_nonneg_right hpow he.le]))

theorem critical_neck_lower {d : ℝ} (hd : 0 < d) (hd1 : d < 1/2) :
    1/4 ≤ neckScale (realizationCriticalParameter d) := by
  let c := realizationCriticalParameter d
  have hhalf : 1/2 ≤ c := realizationCriticalParameter_ge_half hd1.le
  have hsq : c^2 = (1-d)/2 := Real.sq_sqrt (by linarith)
  have hh : 1/2 ≤ Real.sqrt (1-c^2) := Real.le_sqrt_of_sq_le (by linarith)
  exact (show (1:ℝ)/4 = 1/2 * (1/2) by norm_num).le.trans
    (mul_le_mul hhalf hh (by norm_num) (by linarith))

def properCutPair {c : ℝ} {I J : Type} [Fintype I] [Fintype J] (τ d : ℝ)
    (A : FiniteDoublingData c I J) : Prop :=
  ∀ (i : Fin 2) (D : Set (HalfCylinder (Real.artanh c))), IsClosed D →
    (∀ x ∈ D, poleSeparated A τ x) →
    let f := outerSheet c (doublingSheets τ d A i)
    ContinuousOn f D ∧ IsProperMap (D.domRestrict f) ∧ IsClosed (f '' D) ∧
    ∀ x ∈ D, ∀ y, AnnulusGraph.ExpEndpoint (annulusCylinderPosition c x)
      (articleAnnulusCylinderNormal c x) (doublingSheets τ d A i x) y ↔ f x = y

theorem properCutPair_two_ends {c τ d : ℝ} {I J E : Type} [Fintype I] [Fintype J] [Finite E]
    {A : FiniteDoublingData c I J} (hc : 0 < c) (hc1 : c < 1) (hk : criticality c ≠ 0)
    (hp : properCutPair τ d A) (hs : 0 < doublingSlope τ d A)
    (D : Fin 2 → Set (HalfCylinder (Real.artanh c))) (P : E → Set ExteriorAmbient)
    (hD : ∀ i, IsClosed (D i)) (hb : ∀ i, IsCompact (closure ((D i)ᶜ)))
    (hsep : ∀ i, ∀ x ∈ D i, poleSeparated A τ x) (hP : ∀ e, IsCompact (P e)) :
    Nat.card (SourceEnd ↥(cutSheetUnion (doublingSheets τ d A) D P)) = 2 :=
  cutSheetUnion_end_count _ D P hD hb (fun i => (hp i _ (hD i) (hsep i)).1) hP
    (doubling_ends hc hc1 hk τ d A hs)

/-- The slope at infinity does not depend on the normalization. -/
theorem doublingSlope_rescale {c : ℝ} {I J : Type} [Fintype I] [Fintype J]
    (A : FiniteDoublingData c I J) (d : ℝ) {s t : ℝ} (hs : s ≠ 0) :
    doublingSlope s d (A.rescale (t/s)) = doublingSlope t d A := by
  have e : ∑ i, (A.rescale (t/s)).fullWeight i * radialW ((A.rescale (t/s)).fullPole i).val.1 =
      t/s * ∑ i, A.fullWeight i * radialW (A.fullPole i).val.1 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => mul_assoc _ _ _
  unfold doublingSlope
  rw [e]
  change s * (t/s * A.background / d * _ + _) = _
  field_simp

theorem matched_proper_cuts_weights (γ b : ℕ) [NeZero γ] [NeZero b] :
    ∃ r L : ℝ, r = branchRadius γ b ∧ 0 < r ∧ 0 < L ∧ ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ F : IndependentDoublingForces γ b, ‖F‖ ≤ d^2 →
      ∃ z : AdmissibleCriticalDoublingCoordinates γ b d,
        z.val = input γ b r d F ∧ criticalDoublingResidualMap d z = (0,0,F) ∧
        let A := ForceBallField.referenceData γ b d z
        let τ := ForceBallField.referenceWaist γ b d
        0 < doublingSlope τ d A ∧ properCutPair τ d A ∧
        doublingVarsigma (ForceBallField.input γ b (ForceBallField.branchRadius γ b) d 0) ≤ -(doublingSourceGamma γ b / 2) ∧
        |A.background| ≤ L ∧ (∑ j, |A.boundaryWeight j|) ≤ L ∧
        (∑ i, |A.fullWeight i|) ≤ L ∧
        ∀ i, ((A.fullPole i).val.1 : ℝ) ≤ realizationCriticalHeight d + 2 := by
  obtain ⟨η,hη,H⟩ := doubling_outer_proper
  let r := branchRadius γ b
  obtain ⟨L',hL',W⟩ := referenceData_window γ b
  obtain ⟨L,hr,hL,e,he,data⟩ := Classical.choose_spec (estimates γ b)
  generalize hx : Classical.choose (estimates γ b) = x at data hr
  have hxr : x = r := hx.symm
  rw [hxr] at data hr
  let G := doublingSourceGamma γ b / 2
  have gp : 0 < G := half_pos (doublingSourceGamma_pos γ b)
  let X := {p : ℝ × IndependentDoublingForces γ b // ‖p.2‖ ≤ p.1^2}
  let d := fun x : X => x.val.1
  let l := comap d (𝓝[>] 0)
  let y := fun x : X => input γ b r (d x) x.val.2
  have hd : Tendsto d l (𝓝[>] 0) := tendsto_comap
  have hy : Tendsto y l (𝓝 (regularPolygonDoublingCoordinates γ b)) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) ?_ (he.comp hd)
    filter_upwards [hd.eventually data] with x hx
    exact (hx x.val.2 x.property).2.1
  have hp := (outgoingRatio_limit γ b hd hy).eventually
    (lt_mem_nhds (show 0 < ((γ:ℝ)+1)/2 by positivity))
  refine ⟨r,L',rfl,hr,hL',?_⟩
  filter_upwards [data,W,eventually_comap.mp hp,
    relative_small gp hL' hη,self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0:ℝ) < 1/2)).filter_mono nhdsWithin_le_nhds]
    with a ha win hpos hsmall ha0 ha1 F hF
  obtain ⟨_,hdev,z,hz,heq,hwindow,_⟩ := ha F hF
  obtain ⟨hv,win⟩ := win
  obtain ⟨hg,hb,hf⟩ := win F hF z hz
  refine ⟨z,hz,heq,?_⟩
  intro A τ
  constructor
  · have e1 : doublingSlope τ a A = doublingSlope (finiteDoublingWaistScale (doublingVarsigma z.val) a) a
        (criticalFiniteDoublingData a z.val z.property.2.2) :=
      doublingSlope_rescale _ _ (referenceWaist_pos γ b a).ne'
    rw [e1,doublingSlope_critical γ b z,hz]
    exact mul_pos (finiteDoublingWaistScale_pos _ _) (hpos ⟨(a,F),hF⟩ rfl)
  obtain ⟨ht,hs⟩ := hsmall _ hv
  have hc := realizationCriticalParameter_mem_Ioo (show a ∈ Ioo (0:ℝ) 1 from ⟨ha0,by linarith⟩)
  refine ⟨?_,hv,hg,hb,hf,fun i => ?_⟩
  · exact H (realizationCriticalParameter_ge_half ha1.le) hc.2 (critical_neck_lower ha0 ha1)
      ha0 (realizationCriticalParameter_criticality (by linarith)) (finiteDoublingWaistScale_pos _ _)
      ht hs A hg hb hf
  · have hw := (abs_le.mp (hwindow i)).2
    change ((A.fullPole i).val.1 : ℝ) - _ ≤ 1 at hw
    linarith


theorem genusZero_proper_cuts (b : ℕ) [NeZero b] :
    ∀ᶠ d : ℝ in 𝓝[>] 0, 0 < doublingSlope (genusZeroWaist b d) d (genusZeroNativeData b d) ∧
      properCutPair (genusZeroWaist b d) d (genusZeroNativeData b d) := by
  obtain ⟨η,hη,H⟩ := doubling_outer_proper
  let L := |(-genusZeroGamma b)| + b + 1
  have hl : 0 < L := by unfold L; positivity
  have hlim := (genusZeroBackground_tendsto b).abs.eventually_lt_const
    (show |(-genusZeroGamma b)| < L by unfold L; linarith [Nat.cast_nonneg (α := ℝ) b])
  filter_upwards [genusZeroBackground_eventually_neg b,hlim,
    relative_small (genusZeroGamma_pos b) hl hη,self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0:ℝ) < 1/2)).filter_mono nhdsWithin_le_nhds]
    with d hneg hbg hsmall hd hd1
  change 0 < d at hd
  have hc := realizationCriticalParameter_mem_Ioo (show d ∈ Ioo (0:ℝ) 1 from ⟨hd,by linarith⟩)
  have he := realizationCriticalParameter_criticality (show d ≤ 1 by linarith)
  constructor
  · simp only [doublingSlope,genusZeroNativeData,he,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
    exact mul_pos (genusZeroWaist_pos b d)
      (mul_pos_of_neg_of_neg (div_neg_of_neg_of_pos hneg hd) (neg_neg_of_pos hd))
  obtain ⟨ht,hs⟩ := hsmall _ le_rfl
  refine H (realizationCriticalParameter_ge_half hd1.le) hc.2 (critical_neck_lower hd hd1)
    hd he (genusZeroWaist_pos b d) ht hs (genusZeroNativeData b d) hbg.le ?_ ?_
  · simp [genusZeroNativeData,ZMod.card]
    unfold L
    linarith [abs_nonneg (-genusZeroGamma b)]
  · simpa [genusZeroNativeData] using hl.le

end SteklovLean.Realization.Finite.BridgeScale
