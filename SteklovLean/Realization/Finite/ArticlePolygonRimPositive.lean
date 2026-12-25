module

public import SteklovLean.Realization.Finite.ArticlePolygonSectorDistance

@[expose] public section

/-! Positivity of the actual doubling field along the retained polygon rim. -/
noncomputable section
open Set Filter Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SteklovLean.Realization.Finite.BridgeScale
open ForceBallField
variable {b : ℕ} [NeZero b] {c d ε : ℝ}

theorem rim_pole_lower (hc : 1/2 ≤ c) (hc1 : c < 1) (he : 0 < ε) (he1 : ε ≤ 1)
    (φ θ : Real.Angle) (hs : ε ≤ cylinderPoleChordSeparation
      (boundaryCylinderPoint c φ) (boundaryCylinderPoint c θ)) :
    c / (2 * criticality c) - (|Real.log ε| + modeConstant) ≤
      boundaryCylinderPoleFieldExtension c φ (boundaryCylinderPoint c θ) := by
  have h0 : 0 < c := by linarith
  let q := boundaryCylinderPoint c θ
  have ne : q ≠ boundaryCylinderPoint c φ :=
    mt (cylinderPoleChordSeparation_eq_zero_iff _ _).mpr (he.trans_le hs).ne'
  have H := greenAngleNonzeroSum_away_log_uniform_bound_of_half_le hc hc1
    le_rfl he he1 q.1 (q.2 - (show AddCircle (2*Real.pi) from φ)) q.1.property hs
  change _ ≤ boundaryCylinderPoleFieldExtension c φ q
  unfold boundaryCylinderPoleFieldExtension
  rw [dite_eq_right ne,boundaryCylinderPoleField,
    (boundaryCylinderPoleField_modes_hasSum h0 hc1 φ ⟨q,ne⟩).tsum_eq]
  change _ ≤ radialW (Real.artanh c) / (2 * criticality c) - (-1/2 : ℝ) *
    greenAngleNonzeroSum c q.1 (Real.artanh c) (q.2 - (show AddCircle (2*Real.pi) from φ))
  rw [radialW_boundary h0 hc1]
  unfold modeConstant
  linarith [(abs_le.mp H).1]

theorem polygon_rim_lower (hd : 0 < d) (hd1 : d < 1/2)
    (he : 0 < ε) (he1 : ε ≤ 1) (hg : seamGap (genusZeroNativeData b d) ε)
    (hw : Real.sqrt (genusZeroWaist b d) ≤ 1) (i : Fin 2)
    (θ : Real.Angle) (hθ : θ ∈ parameterRim (genusZeroNativeData b d) (genusZeroWaist b d) d i) :
    let A := genusZeroNativeData b d
    let c := realizationCriticalParameter d
    let q := boundaryCylinderPoint c θ
    genusZeroMeanBoundaryValue b d / genusZeroWaist b d -
      b * (|Real.log ε| + modeConstant) - |Real.log (Real.sqrt (genusZeroWaist b d))| ≤
        normalizedFiniteDoublingField d A q := by
  intro A c q
  let ρ := Real.sqrt (genusZeroWaist b d)
  have hp := Real.sqrt_pos.mpr (genusZeroWaist_pos b d)
  have hc := realizationCriticalParameter_mem_Ioo (show d ∈ Ioo (0:ℝ) 1 from ⟨hd,by linarith⟩)
  have hc2 := realizationCriticalParameter_ge_half hd1.le
  let D (j : ZMod b) := cylinderPoleChordSeparation (seamPole A (.inr j)) q
  obtain ⟨j,_,hj⟩ := Finset.exists_min_image Finset.univ D Finset.univ_nonempty
  have away (k : ZMod b) (hne : k ≠ j) : ε ≤ D k := by
    have l := hg.2 (.inr j) (.inr k) (by simpa using hne.symm)
    have u := cylinder_chord_triangle (seamPole A (.inr j)) (seamPole A (.inr k)) q
    change _ ≤ 3 * (D j + D k) at u
    linarith [hj k (Finset.mem_univ k)]
  have near : ρ ≤ D j := by
    have hh : ρ ≤ centreDistance (seamPole A (.inr j)) q := hθ.1 (.inr j)
    rw [show seamPole A (.inr j) = boundaryCylinderPoint c (A.boundaryAngle j) from rfl,
      boundary_chord hc.1 hc.2] at hh
    unfold D cylinderPoleChordSeparation
    change ρ ≤ |Real.artanh c - Real.artanh c| +
      angleChord (q.2 - A.boundaryAngle j)
    rw [sub_self,abs_zero,zero_add]
    exact hh.trans (mul_le_of_le_one_left (norm_nonneg _) hc.2.le)
  let K := |Real.log ε| + modeConstant
  have L (k : ZMod b) :
      c / (2*d) - K - (if k = j then |Real.log ρ| else 0) ≤
        boundaryCylinderPoleFieldExtension c (A.boundaryAngle k) q := by
    have hcrit : criticality c = d := realizationCriticalParameter_criticality (by linarith)
    by_cases h : k = j
    · subst k
      rw [ite_eq_left rfl]
      have l := rim_pole_lower hc2 hc.2 hp hw (A.boundaryAngle j) θ near
      rw [hcrit] at l
      unfold K
      linarith [abs_nonneg (Real.log ε)]
    rw [ite_eq_right h,sub_zero]
    have l := rim_pole_lower hc2 hc.2 he he1 (A.boundaryAngle k) θ (away k h)
    rw [hcrit] at l
    exact l
  have H := Finset.sum_le_sum (s := Finset.univ) (fun k _ => L k)
  rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.sum_ite_eq',ite_eq_left (Finset.mem_univ j),
    Finset.card_univ,ZMod.card,nsmul_eq_mul] at H
  unfold normalizedFiniteDoublingField
  simp only [Finset.univ_eq_empty,Finset.sum_empty,add_zero]
  change _ ≤ genusZeroBackground b d / d * upsilon c (Real.artanh c) +
    ∑ k, 1 * boundaryCylinderPoleFieldExtension c (A.boundaryAngle k) q
  simp only [one_mul]
  rw [upsilon_boundary (show 0 < c from hc.1) hc.2,mul_one]
  refine le_trans ?_ (add_le_add_right H _)
  unfold genusZeroBackground K ρ c
  field_simp [hd.ne',(genusZeroWaist_pos b d).ne']
  exact le_of_eq (by ring)

theorem genusZero_rim_positive (b : ℕ) [NeZero b] :
    ∀ᶠ d : ℝ in 𝓝[>] 0, let A := genusZeroNativeData b d
      let τ := genusZeroWaist b d
      ∀ i, ∀ θ ∈ parameterRim A τ d i,
        τ * (genusZeroGamma b / (4*d)) <
          finiteDoublingField τ d A (boundaryCylinderPoint (realizationCriticalParameter d) θ) := by
  obtain ⟨ε,he,he1,H⟩ := genusZero_seam_gap b
  let K := b * (|Real.log ε| + modeConstant)
  have hg := genusZeroGamma_pos b
  have ht := (genusZeroMeanBoundaryValue_scaled_tendsto b).sub
    ((show Tendsto (fun d : ℝ => d) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds).mul_const K)
  rw [zero_mul,sub_zero] at ht
  filter_upwards [H,ht.eventually_const_lt (show 3*genusZeroGamma b/4 < genusZeroGamma b by linarith),
    genusZero_window_height b one_pos one_pos,self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0:ℝ)<1/2)).filter_mono nhdsWithin_le_nhds]
    with d he' hb hw hd hd1 A τ i θ hθ
  change 0 < d at hd
  have h := polygon_rim_lower hd hd1 he he1 he'.1 hw.1 i θ hθ
  have hp := genusZeroWaist_pos b d
  have hl : |Real.log (Real.sqrt τ)| = genusZeroGamma b / (2*d) := by
    unfold τ
    rw [Real.log_sqrt hp.le,genusZeroWaist_log,abs_of_neg (div_neg_of_neg_of_pos
      (div_neg_of_neg_of_pos (neg_neg_of_pos hg) hd) (by norm_num))]
    ring
  unfold finiteDoublingField
  apply mul_lt_mul_of_pos_left _ hp
  refine lt_of_lt_of_le ?_ h
  change _ < genusZeroMeanBoundaryValue b d / τ - K - |Real.log (Real.sqrt τ)|
  rw [hl]
  change _ < d * genusZeroMeanBoundaryValue b d / τ - d*K at hb
  apply (mul_lt_mul_iff_right₀ hd).mp
  rw [mul_sub,mul_sub,← mul_div_assoc d (genusZeroMeanBoundaryValue b d)]
  have heq (a : ℝ) (ha : a ≠ 0) : d * (genusZeroGamma b / (a*d)) = genusZeroGamma b / a := by
    field_simp
  rw [heq 4 (by norm_num),heq 2 (by norm_num)]
  linarith

end SteklovLean.Realization.Finite.BridgeScale
