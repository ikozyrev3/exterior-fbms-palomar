module

public import SteklovLean.Realization.Finite.ArticleAuxiliaryOmegaAngularDerivative
public import SteklovLean.Realization.Finite.ArticleCollarExclusion
public import SteklovLean.Realization.Finite.ArticlePolygonRimImage

@[expose] public section

/-! No additional sphere contacts of the retained vertical sheets. -/
noncomputable section
open Set Filter Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SteklovLean.Realization.Finite.BridgeScale
open ForceBallField
open FraserSargentProperEmbedding (HalfCylinder)

theorem cylinder_height_bound {c : ℝ} (hc : 0 < c) (hc1 : c < 1)
    (hn : 1/4 ≤ neckScale c) (q : HalfCylinder (Real.artanh c)) :
    1 + ((q.1 : ℝ) - Real.artanh c)^2 / 16 ≤ ‖annulusCylinderPosition c q‖^2 := by
  rcases q with ⟨t,φ⟩
  obtain ⟨a,rfl⟩ := Quotient.exists_rep φ
  rw [annulusCylinderPosition_coe,annulusPosition_norm_sq c hc hc1]
  have ht := sub_nonneg.mpr (mem_Ici.mp t.property)
  have hh : Real.sqrt (1-c^2) + ((t : ℝ) - Real.artanh c)/4 ≤ annulusHeight c t := by
    unfold annulusHeight
    linarith [mul_le_mul_of_nonneg_right hn ht]
  have ha := annulusRadius_ge_boundary_radius hc hc1 t.property
  have hs := Real.sqrt_nonneg (1-c^2)
  have H := pow_le_pow_left₀ (by positivity) hh 2
  dsimp only
  nlinarith [Real.sq_sqrt (show 0 ≤ 1-c^2 by nlinarith),
    mul_nonneg hs ht, pow_le_pow_left₀ hc.le ha 2]

theorem genusZero_sheet_exterior (b : ℕ) [NeZero b] :
    ∀ᶠ d : ℝ in 𝓝[>] 0, let A := genusZeroNativeData b d
      let τ := genusZeroWaist b d
      let c := realizationCriticalParameter d
      ∀ i, ∀ q ∈ verticalSheets A τ d i,
      let Z := outerSheet c (doublingSheets τ d A i) q
      1 ≤ ‖Z‖ ∧ (‖Z‖ = 1 ↔ (q.1 : ℝ) = Real.artanh c) := by
  obtain ⟨ε,hε,E⟩ := collar_axis
  let L := |(-genusZeroGamma b)| + b + 1
  have hl : 0 < L := by unfold L; positivity
  have hlim := (genusZeroBackground_tendsto b).abs.eventually_lt_const
    (show |(-genusZeroGamma b)| < L by unfold L; linarith [Nat.cast_nonneg (α := ℝ) b])
  filter_upwards [hlim,genusZero_rimMap b,
    bounded_sheet_shift (U := Fin 0) (V := ZMod b) (genusZeroGamma_pos b) hl,
    genusZero_window_height b (show 0 < min (1/16) (min (ε/2) (ε^2/16)) by positivity) one_pos,
    baseAway_separated (U := Fin 0) (V := ZMod b) (genusZeroGamma_pos b),self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0:ℝ)<1/2)).filter_mono nhdsWithin_le_nhds]
    with d hbg hR H hw G hd hd1 A τ c i q hq Z
  change 0 < d at hd
  by_cases hb : (q.1 : ℝ) = Real.artanh c
  · have e : q = boundaryCylinderPoint c q.2 := Prod.ext (Subtype.ext hb) rfl
    have hZ : ‖Z‖ = 1 := by
      unfold Z
      rw [e]
      exact (hR i).2.2 _ (show boundaryCylinderPoint c q.2 ∈ verticalSheets A τ d i from e ▸ hq)
    exact ⟨hZ.ge,iff_of_true hZ hb⟩
  suffices hz : 1 < ‖Z‖ from ⟨hz.le,iff_of_false hz.ne' hb⟩
  by_contra! hZ
  have hc := realizationCriticalParameter_mem_Ioo (show d ∈ Ioo (0:ℝ) 1 from ⟨hd,by linarith⟩)
  have sep := G _ le_rfl A (fun j => Fin.elim0 j) q hq.1
  have hB : (∑ j, |A.boundaryWeight j|) ≤ L := by
    simp [A,genusZeroNativeData,ZMod.card]
    unfold L
    linarith [abs_nonneg (-genusZeroGamma b)]
  have hF : (∑ j, |A.fullWeight j|) ≤ L := by simpa [A,genusZeroNativeData] using hl.le
  have hshift : ‖Z-annulusCylinderPosition c q‖ ≤ Real.sqrt τ/4 :=
    H _ le_rfl A hbg.le hB hF i q sep (hZ.trans (by norm_num))
  have hnorm : ‖annulusCylinderPosition c q‖ ≤ 1 + Real.sqrt τ/4 := by
    rw [norm_sub_rev] at hshift
    linarith [norm_sub_norm_le (annulusCylinderPosition c q) Z]
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  have hheight := cylinder_height_bound hc.1 hc.2 (critical_neck_lower hd hd1) q
  obtain ⟨h₁,h₂,h₃⟩ : Real.sqrt τ ≤ 1/16 ∧ Real.sqrt τ ≤ ε/2 ∧ Real.sqrt τ ≤ ε^2/16 := by
    simpa only [le_min_iff] using hw.1
  have ht : (q.1 : ℝ) - Real.artanh c < min ε 1 := by
    have hρ := Real.sqrt_nonneg τ
    have aux : ((q.1 : ℝ) - Real.artanh c)^2 ≤ 9 * Real.sqrt τ := by
      nlinarith [mul_le_mul_of_nonneg_left (show Real.sqrt τ ≤ 1 by linarith) hρ]
    apply lt_min
    · nlinarith
    · nlinarith
  have ht' : (q.1 : ℝ) ≤ realizationCriticalHeight d + 2 := by
    unfold realizationCriticalHeight
    linarith [(lt_min_iff.mp ht).2,Real.log_nonneg ((one_le_div hd).mpr (by linarith : d ≤ 1))]
  have hf : |doublingSheets τ d A i q| < ε := by
    have hu := hw.2.2 q ht' sep
    unfold doublingSheets
    split <;> (try rw [abs_neg]) <;> linarith
  have hq' : ‖collarLift q.2 q‖ < ε := by
    simp [collarLift,Prod.norm_def,abs_of_nonneg (sub_nonneg.mpr (mem_Ici.mp q.1.property)),hε]
    exact (lt_min_iff.mp ht).1
  obtain ⟨hpos,he⟩ := E hd hd1.le q.2 q (doublingSheets τ d A i) hq' hf
  have hstrict := lt_of_le_of_ne hpos (Ne.symm (mt he.mp hb))
  change 0 < (sphereChartInverse (rimFrame c q.2 Z)).ofLp 0 at hstrict
  rw [sphereChartInverse_axis_coord,rimFrame_norm] at hstrict
  exact hstrict.not_ge (mul_nonpos_of_nonneg_of_nonpos (by positivity)
    (by nlinarith [norm_nonneg Z]))

theorem genusZero_sheet_slice (b : ℕ) [NeZero b] :
    ∀ᶠ d : ℝ in 𝓝[>] 0, let A := genusZeroNativeData b d
      let τ := genusZeroWaist b d
      retainedSheets A τ d ⊆ {X | 1 ≤ ‖X‖} ∧
      retainedSheets A τ d ∩ {X | ‖X‖ = 1} =
        ⋃ i, rimMap A τ d i '' parameterRim A τ d i := by
  filter_upwards [genusZero_sheet_exterior b] with d H A τ
  constructor
  · intro X hX
    obtain ⟨i,q,hq,rfl⟩ := mem_iUnion.mp hX
    exact (H i q hq).1
  ext X
  constructor
  · rintro ⟨hX,h⟩
    obtain ⟨i,q,hq,rfl⟩ := mem_iUnion.mp hX
    have e : q = boundaryCylinderPoint (realizationCriticalParameter d) q.2 :=
      Prod.ext (Subtype.ext ((H i q hq).2.mp h)) rfl
    refine mem_iUnion.mpr ⟨i,q.2,?_,?_⟩
    · change boundaryCylinderPoint _ _ ∈ verticalSheets A τ d i
      rw [← e]
      exact hq
    · unfold rimMap
      rw [← e]
  intro h
  obtain ⟨i,θ,hθ,rfl⟩ := mem_iUnion.mp h
  exact ⟨mem_iUnion.mpr ⟨i,_,hθ,rfl⟩,(H i _ hθ).2.mpr rfl⟩

end SteklovLean.Realization.Finite.BridgeScale
