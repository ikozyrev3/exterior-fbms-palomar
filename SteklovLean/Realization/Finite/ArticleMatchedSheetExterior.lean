module

public import Mathlib.Analysis.Calculus.DifferentialForm.Basic
public import SteklovLean.Realization.Finite.ArticlePolygonSheetExterior

@[expose] public section

/-! Exteriority of both retained sheets throughout the matched force ball. -/
noncomputable section
open Set Filter Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SteklovLean.Realization.Finite.BridgeScale
open ForceBallField
open FraserSargentProperEmbedding (HalfCylinder)


def sheetExterior {c : ℝ} {U V : Type} [Fintype U] [Fintype V]
    (A : FiniteDoublingData c U V) (τ d : ℝ) :=
  ∀ i, ∀ q ∈ verticalSheets A τ d i,
    let Z := outerSheet c (doublingSheets τ d A i) q
    1 ≤ ‖Z‖ ∧ (‖Z‖ = 1 ↔ (q.1 : ℝ) = Real.artanh c)

theorem matched_sheet_exterior (γ b : ℕ) [NeZero γ] [NeZero b] :
    ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ F : IndependentDoublingForces γ b, ‖F‖ ≤ d^2 →
      ∃ z : AdmissibleCriticalDoublingCoordinates γ b d,
        z.val = input γ b (branchRadius γ b) d F ∧ criticalDoublingResidualMap d z = (0,0,F) ∧
        let A := ForceBallField.referenceData γ b d z
        let τ := ForceBallField.referenceWaist γ b d
        sheetExterior A τ d := by
  obtain ⟨ε,hε,E⟩ := collar_axis
  obtain ⟨δ,hδ,S⟩ := outerSheet_sphere
  obtain ⟨_,L,rfl,_,hl,P⟩ := matched_proper_cuts_weights γ b
  obtain ⟨_,rfl,_,W⟩ := matched_window_height γ b
  have hg := half_pos (doublingSourceGamma_pos γ b)
  filter_upwards [P,W (min (δ/2) (min (1/16) (min (ε/2) (ε^2/16)))) 1 (by positivity) one_pos,
    bounded_sheet_shift (U := ZMod γ) (V := ZMod b) hg hl,
    baseAway_separated (U := ZMod γ) (V := ZMod b) hg,self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0:ℝ)<1/2)).filter_mono nhdsWithin_le_nhds]
    with d p w H G hd hd1 F hF
  change 0 < d at hd
  obtain ⟨z,hz,heq,_,_,hv,hbg,hB,hF',ha⟩ := p F hF
  obtain ⟨u,hu,_,hw,_,hsmall,_⟩ := w F hF
  have eu : u = z := Subtype.ext (hu.trans hz.symm)
  subst u
  refine ⟨z,hz,heq,?_⟩
  intro A τ i q hq Z
  let c := realizationCriticalParameter d
  have hc := realizationCriticalParameter_mem_Ioo (show d ∈ Ioo (0:ℝ) 1 from ⟨hd,by linarith⟩)
  have sep := G _ hv A ha q hq.1
  have hbnd := le_min_iff.mp hw
  by_cases hb : (q.1 : ℝ) = Real.artanh c
  · have e : q = boundaryCylinderPoint c q.2 := Prod.ext (Subtype.ext hb) rfl
    have ht : (q.1 : ℝ) ≤ realizationCriticalHeight d + 2 := by
      unfold realizationCriticalHeight
      linarith [Real.log_nonneg ((one_le_div hd).mpr (by linarith : d ≤ 1))]
    have hh : |doublingSheets τ d A i q| < δ := by
      have h := hsmall q ht sep
      have hτ : Real.sqrt τ ≤ δ/2 := hbnd.1
      change |finiteDoublingField τ d A q| ≤ 1 * Real.sqrt τ at h
      unfold doublingSheets
      split <;> simpa only [abs_neg,one_mul] using h.trans_lt (show 1*Real.sqrt τ < δ by linarith)
    have he : ‖Z‖ = 1 := by
      unfold Z
      rw [e] at hh ⊢
      exact S hc.1 hc.2 _ _ hh
    exact ⟨he.ge,iff_of_true he hb⟩
  suffices hz : 1 < ‖Z‖ from ⟨hz.le,iff_of_false hz.ne' hb⟩
  by_contra! hZ
  have hshift : ‖Z-annulusCylinderPosition c q‖ ≤ Real.sqrt τ/4 :=
    H _ hv A hbg hB hF' i q sep (hZ.trans (by norm_num))
  have hnorm : ‖annulusCylinderPosition c q‖ ≤ 1 + Real.sqrt τ/4 := by
    rw [norm_sub_rev] at hshift
    linarith [norm_sub_norm_le (annulusCylinderPosition c q) Z]
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  have hheight := cylinder_height_bound hc.1 hc.2 (critical_neck_lower hd hd1) q
  obtain ⟨h₁,h₂,h₃⟩ : Real.sqrt τ ≤ 1/16 ∧ Real.sqrt τ ≤ ε/2 ∧ Real.sqrt τ ≤ ε^2/16 := by
    simpa only [le_min_iff] using hbnd.2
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
    have hu := hsmall q ht' sep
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

theorem sheetExterior.slice {c τ d : ℝ} {U V : Type} [Fintype U] [Fintype V]
    {A : FiniteDoublingData c U V} (H : sheetExterior A τ d) :
      retainedSheets A τ d ⊆ {X | 1 ≤ ‖X‖} ∧
      retainedSheets A τ d ∩ {X | ‖X‖ = 1} =
        ⋃ i, rimMap A τ d i '' parameterRim A τ d i := by
  constructor
  · intro X hX
    obtain ⟨i,q,hq,rfl⟩ := mem_iUnion.mp hX
    exact (H i q hq).1
  ext X
  constructor
  · rintro ⟨hX,h⟩
    obtain ⟨i,q,hq,rfl⟩ := mem_iUnion.mp hX
    have e : q = boundaryCylinderPoint c q.2 :=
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
