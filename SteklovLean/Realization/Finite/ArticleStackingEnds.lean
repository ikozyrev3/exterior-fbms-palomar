module

public import SteklovLean.Realization.Finite.ArticleSheetEnds
public import SteklovLean.Realization.Finite.PoleFieldContinuity
public import SteklovLean.Realization.Finite.StackingEndGrowth
public import SteklovLean.Realization.Finite.StackingPositiveHeight

@[expose] public section

/-! Uniform end growth on the native circle, and end counts for the
original stacking fields on the auxiliary normal exponential sheets. -/
noncomputable section
open Set Filter Topology
set_option autoImplicit false
namespace SteklovLean.Realization.Finite.BridgeScale
open FraserSargentProperEmbedding (HalfCylinder)
open CompactComplementEnds

def cylinderInfinity (c : ℝ) :=
  comap (fun q : HalfCylinder (Real.artanh c) => (q.1 : ℝ)) atTop

theorem pole_uniform_growth {c : ℝ} (hc : 0 < c) (hc1 : c < 1) (φ : Real.Angle) :
    Tendsto (fun q => boundaryCylinderPoleFieldExtension c φ q / (q.1 : ℝ))
      (cylinderInfinity c) (𝓝 0) := by
  obtain ⟨C,hC⟩ := boundaryCylinderPoleField_bounded hc hc1 φ
  have ht : Tendsto (fun q : HalfCylinder (Real.artanh c) => (q.1 : ℝ))
      (cylinderInfinity c) atTop := tendsto_comap
  have H : ∀ᶠ q in cylinderInfinity c, |boundaryCylinderPoleFieldExtension c φ q| ≤ C := by
    filter_upwards [ht.eventually (eventually_ge_atTop (Real.artanh c+1))] with q hq
    have ne : q ≠ boundaryCylinderPoint c φ := by
      rintro rfl
      change Real.artanh c+1 ≤ Real.artanh c at hq
      linarith
    unfold boundaryCylinderPoleFieldExtension
    rw [dite_eq_right ne]
    exact hC ⟨q,ne⟩ hq
  exact tendsto_bdd_div_atTop_nhds_zero (H.mono (fun _ h => (abs_le.mp h).1))
    (H.mono (fun _ h => (abs_le.mp h).2)) ht

theorem auxiliaryEnds_of_slopes {c : ℝ} (hc : 0 < c) (hc1 : c < 1)
    {m : ℕ} (v : Fin (m+1) → HalfCylinder (Real.artanh c) → ℝ)
    (L : Fin (m+1) → ℝ) (hL : StrictMono L)
    (hg : ∀ i, Tendsto (fun q => v i q / (q.1 : ℝ)) (cylinderInfinity c) (𝓝 (L i)))
    (hv : ∀ i, ∀ᶠ q in cylinderInfinity c, ContinuousAt (v i) q) :
    ∀ᶠ T : ℝ in atTop, ∀ hT : Real.artanh c ≤ T, ∀ C : Set ExteriorAmbient, IsCompact C →
      Nat.card (SourceEnd ↥(sheetUnion
        (fun i => auxiliaryTail hT (v i ∘ tubeBase hT)) C)) = m+1 := by
  obtain ⟨B,hB⟩ := (finite_range (fun i => |L i|)).bddAbove
  let K := |B|+1
  have hK : 0 < K := by unfold K; positivity
  have ht : Tendsto (fun q : HalfCylinder (Real.artanh c) => (q.1 : ℝ))
      (cylinderInfinity c) atTop := tendsto_comap
  have grow : ∀ᶠ q in cylinderInfinity c, ∀ i, |v i q| ≤ K*(1+(q.1 : ℝ)) := by
    apply eventually_all.mpr
    intro i
    have hlt : |L i| < K := by
      have H : |L i| ≤ B := hB (mem_range_self i)
      unfold K
      linarith [le_abs_self B]
    filter_upwards [(hg i).abs.eventually (gt_mem_nhds hlt),
      ht.eventually (eventually_gt_atTop 0)] with q hq hp
    change |v i q / (q.1 : ℝ)| < K at hq
    rw [abs_div,abs_of_pos hp,div_lt_iff₀ hp] at hq
    linarith
  have ord : ∀ᶠ q in cylinderInfinity c, StrictMono (fun i => v i q) := by
    simp only [Fin.strictMono_iff_lt_succ]
    apply eventually_all.mpr
    intro i
    filter_upwards [(hg i.castSucc).eventually_lt (hg i.succ) (hL i.castSucc_lt_succ),
      ht.eventually (eventually_gt_atTop 0)] with q hq hp
    exact lt_of_mul_lt_mul_right (by simpa [div_eq_mul_inv] using hq)
      (inv_nonneg.mpr hp.le)
  obtain ⟨u,hu⟩ := eventually_atTop.mp (eventually_comap.mp
    (grow.and (ord.and (eventually_all.mpr hv))))
  filter_upwards [eventually_ge_atTop u,eventually_ge_atTop (1:ℝ),
    eventually_gt_atTop (8*(3+4*K)/neckScale c)] with T htu h1 hlarge
  intro hT C hC
  have H (q : HalfCylinder T) := hu (q.1 : ℝ) (htu.trans q.1.property) (tubeBase hT q) rfl
  have hbase : Continuous (tubeBase hT) :=
    ((continuous_subtype_val.comp continuous_fst).subtype_mk _).prodMk continuous_snd
  rw [auxiliaryTail_end_count hc hc1 hT _
    (fun i => continuous_iff_continuousAt.mpr (fun q => ((H q).2.2 i).comp hbase.continuousAt))
    (fun q => (H q).2.1.injective) hK h1 hlarge (fun i q => (H q).1 i) hC]
  simp

variable (ell : ℕ) (n : ℕ → ℕ) (angle : (i : ℕ) → Fin (n i) → Real.Angle)
    (waist : (i : ℕ) → Fin (n i) → ℝ) (alpha : ℕ → ℝ)

theorem interface_uniform_growth (i : ℕ) :
    Tendsto (fun q => stackingInterfaceField ell n angle waist i q / (q.1 : ℝ))
      (cylinderInfinity (4/5)) (𝓝 0) := by
  unfold stackingInterfaceField
  split_ifs
  · have H := tendsto_finsetSum Finset.univ (fun j _ =>
      (pole_uniform_growth (by norm_num : (0:ℝ)<4/5) (by norm_num) (angle i j)).const_mul
        (waist i j))
    simpa only [Finset.sum_const_zero,mul_zero,Finset.sum_div,mul_div_assoc] using H
  · simp only [zero_div]
    exact tendsto_const_nhds

theorem stacking_uniform_growth (k : ℕ) :
    Tendsto (fun q => stackingSheetField ell n angle waist alpha k q / (q.1 : ℝ))
      (cylinderInfinity (4/5)) (𝓝 (alpha k * (-criticality (4/5)))) := by
  have ht : Tendsto (fun q : HalfCylinder (Real.artanh (4/5:ℝ)) => (q.1 : ℝ))
      (cylinderInfinity (4/5)) atTop := tendsto_comap
  have H := ((((stacking_upsilon_div_tendsto (4/5)).comp ht).const_mul (alpha k)).add
    (interface_uniform_growth ell n angle waist (k-1))).sub
    (interface_uniform_growth ell n angle waist k)
  simpa only [Function.comp_apply,stackingSheetField,add_div,sub_div,mul_div_assoc,
    add_zero,sub_zero] using H

theorem stacking_continuous_tail (k : ℕ) :
    ∀ᶠ q in cylinderInfinity (4/5), ContinuousAt (stackingSheetField ell n angle waist alpha k) q := by
  have ht : Tendsto (fun q : HalfCylinder (Real.artanh (4/5:ℝ)) => (q.1 : ℝ))
      (cylinderInfinity (4/5)) atTop := tendsto_comap
  filter_upwards [ht.eventually (eventually_gt_atTop (Real.artanh (4/5)))] with q hq
  have H (i) : ContinuousAt (stackingInterfaceField ell n angle waist i) q := by
    unfold stackingInterfaceField
    split_ifs
    · apply tendsto_finsetSum
      intro j _
      refine (boundaryCylinderPoleFieldExtension_continuousAt (by norm_num : (0:ℝ)<4/5)
        (by norm_num) (angle i j) q ?_).const_mul _
      rintro rfl
      exact (lt_irrefl _ hq)
    · exact continuousAt_const
  have ht' : Continuous (fun p : HalfCylinder (Real.artanh (4/5:ℝ)) => (p.1 : ℝ)) :=
    continuous_subtype_val.comp continuous_fst
  exact ((continuousAt_const.mul (((upsilon_contDiff (4/5)).continuous.comp ht').continuousAt)).add
    (H (k-1))).sub (H k)

/-- For the physical stacking heights all angular variables and all
interfaces admit the same truncation. The compact core may depend on T. -/
theorem stacking_ends (m : ℕ)
    (v : (i : ℕ) → Fin (n i+1) → Real.Angle) (p : StackingNormalizedHeightInput n m)
    (q tau s : ℝ) (hq : 0 < q) (hs : ‖p.2.2‖ < s) :
    let α := stackingPhysicalRadialGrowth (m+2) (fun r => q^(r-1))
      (stackingPhysicalHeightOffset n m v p) s
    let f := fun i : Fin (m+2) => stackingSheetField (m+2) (stackingHeightSourceCount n)
      (stackingPhysicalAngle n m v p) (stackingPhysicalWaist n m v q tau p) α (i.val+1)
    ∀ᶠ T : ℝ in atTop, ∀ hT : Real.artanh (4/5) ≤ T, ∀ C : Set ExteriorAmbient, IsCompact C →
      Nat.card (SourceEnd ↥(sheetUnion
        (fun i => auxiliaryTail hT (f i ∘ tubeBase hT)) C)) = m+2 := by
  intro α f
  refine auxiliaryEnds_of_slopes (by norm_num : (0:ℝ)<4/5) (by norm_num) f
    (fun i => α (i.val+1) * (-criticality (4/5))) ?_
    (fun i => stacking_uniform_growth _ _ _ _ _ _) (fun i => stacking_continuous_tail _ _ _ _ _ _)
  apply Fin.strictMono_iff_lt_succ.mpr
  intro i
  have H : 0 < stackingHalfGapHeight α (i.val+1) :=
    stackingPhysicalRadialGrowth_halfGap_pos n m v p q s hq hs i
  unfold stackingHalfGapHeight at H
  change α (i.val+1) * (-criticality (4/5)) < α (i.val+1+1) * (-criticality (4/5))
  exact mul_lt_mul_of_pos_right (by linarith) (by norm_num [criticality])

end SteklovLean.Realization.Finite.BridgeScale
