module

public import SteklovLean.CatenoidFourierSynthesis
public import SteklovLean.Realization.Finite.BoundaryCosinePowerHigher
public import SteklovLean.Realization.Finite.BoundaryVerticalModeWeight
public import SteklovLean.Realization.Finite.ScaledHolderTranslation

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite
open ScaledHolder
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

/-- The boundary time is a separate parameter so the principal part
extends smoothly through the zero of criticality. -/
def separatedPrincipal (y : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ :=
  let c := y.1.1
  let t := y.1.2+y.2.1
  let P := fun m => boundaryDampedCosinePowerSeries m y.2.1 y.2.2
  let T := fun m => signedCubicModeWeight m c t * P (m+2)
  radialW t / 2 + criticality c * (dampedLogKernel y.2.1 y.2.2 +
    (2*c-radialW t)*P 2 + T 1 + T 2 + T 3 + T 4)

theorem separatedPrincipal_identity {c : ℝ} (hc : 1/2 ≤ c) (hc1 : c < 1)
    (hd : criticality c ≠ 0) (v : AddCircle (2*Real.pi))
    (q : ℝ × ℝ) (hq : 0 ≤ q.1) (hφ : (q.2 : Real.Angle) ≠ 0) :
    criticality c * boundaryCylinderPolePullback c v (Real.artanh c+q.1) q.2 =
      separatedPrincipal ((c,Real.artanh c),q) +
      criticality c * boundaryPoleCubicSeventhResidual c q.1 q.2 := by
  rw [boundaryPolePullback_twoVariable_series_decomposition_closed hc hc1 hq (.inr hφ),
    boundaryPoleCubicSeries_fourth_decomposition hc hc1 hq,
    boundaryPoleCubicFifthResidual_sixth_decomposition hc hc1 hq]
  norm_num [separatedPrincipal,signedCubicModeWeight,boundaryDampedCosinePowerSeries_two]
  field_simp
  ring

theorem separatedAngle_nonzero {a b φ : ℝ} (ha : 0 < a) (hb : b < 2*Real.pi)
    (h : φ ∈ Icc a b) : (φ : Real.Angle) ≠ 0 := by
  intro hz
  exact (ha.trans_le h.1).ne' ((AddCircle.coe_eq_zero_iff_of_mem_Ico (p := 2*Real.pi)
    ⟨ha.le.trans h.1,h.2.trans_lt hb⟩).mp hz)

theorem separatedPrincipal_smooth {a b : ℝ} (ha : 0 < a) (hb : b < 2*Real.pi) :
    ContDiffOn ℝ ∞ separatedPrincipal
      ((univ : Set (ℝ × ℝ)) ×ˢ (Icc (0:ℝ) 1 ×ˢ Icc a b)) := by
  let S := (univ : Set (ℝ × ℝ)) ×ˢ (Icc (0:ℝ) 1 ×ˢ Icc a b)
  let X := (ℝ × ℝ) × (ℝ × ℝ)
  have hlog : ContDiffOn ℝ ∞ (fun y : X => dampedLogKernel y.2.1 y.2.2) S := by
    intro y hy
    have hh : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => dampedLogKernel q.1 q.2) y.2 := by
      rcases hy.2.1.1.eq_or_lt with hz | hz
      · rw [show y.2 = (0,y.2.2) from Prod.ext hz.symm rfl]
        exact dampedLogKernel_contDiffAt_boundary_regular (separatedAngle_nonzero ha hb hy.2.2)
      exact dampedLogKernel_contDiffAt_of_pos hz
    exact (hh.comp y contDiffAt_snd).contDiffWithinAt
  have hpow (m : ℕ) (hm : 2 ≤ m) :
      ContDiffOn ℝ ∞ (fun y : X => boundaryDampedCosinePowerSeries m y.2.1 y.2.2) S := by
    apply (boundaryDampedPowerSeries_closed_contDiffOn hm).1.comp contDiffOn_snd
    intro y hy
    refine ⟨hy.2.1.1,?_⟩
    change dampedComplexPhase y.2 ∈ Complex.slitPlane
    rcases hy.2.1.1.eq_or_lt with hz | hz
    · rw [Complex.mem_slitPlane_iff]
      left
      have hcos := boundary_cos_lt_one (ha.trans_le hy.2.2.1) (hy.2.2.2.trans_lt hb)
      simpa [dampedComplexPhase,← hz,Complex.exp_mul_I,← Complex.ofReal_cos] using sub_pos.mpr hcos
    exact dampedComplexPhase_mem_slitPlane hz
  have ht : ContDiffOn ℝ ∞ (fun y : X => y.1.2+y.2.1) S := by fun_prop
  have hc : ContDiffOn ℝ ∞ (fun y : X => y.1.1) S := by fun_prop
  have hr := radialW_contDiff.comp_contDiffOn ht
  have hterm (m : ℕ) : ContDiffOn ℝ ∞ (fun y : X =>
      signedCubicModeWeight m y.1.1 (y.1.2+y.2.1) *
        boundaryDampedCosinePowerSeries (m+2) y.2.1 y.2.2) S :=
    ((signedCubicModeWeight_smooth m).comp_contDiffOn (hc.prodMk ht)).mul (hpow _ (by omega))
  have hd : ContDiffOn ℝ ∞ (fun y : X => criticality y.1.1) S := by
    unfold criticality
    fun_prop
  exact (hr.div_const 2).add (hd.mul (((((hlog.add
    (((contDiffOn_const.mul hc).sub hr).mul (hpow 2 le_rfl))).add
      (hterm 1)).add (hterm 2)).add (hterm 3)).add (hterm 4)))

/-- Restrict joint derivatives to a parameter slice without losing
control at the boundary of the observation rectangle. -/
theorem separated_slice_jet_le {S : Set (ℝ × ℝ)} (hs : UniqueDiffOn ℝ S)
    {F : (ℝ × ℝ) × (ℝ × ℝ) → ℝ}
    (hF : ContDiffOn ℝ ∞ F (univ ×ˢ S)) (p x : ℝ × ℝ) (hx : x ∈ S) (n : ℕ) :
    ‖iteratedFDerivWithin ℝ n (fun y => F (p,y)) S x‖ ≤
      ‖iteratedFDerivWithin ℝ n F (univ ×ˢ S) (p,x)‖ := by
  let L := ContinuousLinearMap.inr ℝ (ℝ × ℝ) (ℝ × ℝ)
  let T := (univ : Set (ℝ × ℝ)) ×ˢ S
  let v := (p,(0:ℝ × ℝ))
  let A := (fun y => v+y) ⁻¹' T
  have ht : UniqueDiffOn ℝ T := uniqueDiffOn_univ.prod hs
  have ha : UniqueDiffOn ℝ A := (uniqueDiffOn_translation_iff T v).mpr ht
  have he : L ⁻¹' A = S := by ext y; simp [L,A,v,T]
  have hL : UniqueDiffOn ℝ (L ⁻¹' A) := he.symm ▸ hs
  have hG : ContDiffOn ℝ ∞ (fun y => F (v+y)) A :=
    hF.comp (contDiffOn_const.add contDiffOn_id) (mapsTo_preimage _ _)
  have hm : L x ∈ A := show x ∈ L ⁻¹' A by rwa [he]
  have hh := L.iteratedFDerivWithin_comp_right hG ha hL hm (show (n:ℕ∞ω) ≤ ∞ by simp)
  have heq : (fun y => F (v+y)) ∘ L = fun y => F (p,y) := by
    funext y
    simp [L,v]
  rw [heq,he,show A = (fun y => v+y) ⁻¹' T from rfl,iteratedFDerivWithin_translation] at hh
  rw [hh]
  apply ((iteratedFDerivWithin ℝ n F T (v+L x)).norm_compContinuousLinearMap_le (fun _ => L)).trans
  have hnorm : ‖L‖ ≤ 1 := ContinuousLinearMap.norm_inr_le_one ..
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  apply (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hnorm)).trans
  simp [v,L,T]

theorem separatedPrincipal_uniform_jets {a b : ℝ}
    (ha : 0 < a) (hab : a < b) (hb : b < 2*Real.pi) (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ c ∈ Icc (1/2:ℝ) (3/4),
      let S := Icc (0:ℝ) 1 ×ˢ Icc a b
      let F := fun q => separatedPrincipal ((c,Real.artanh c),q)
      ContDiffOn ℝ ∞ F S ∧ ∀ q ∈ S, ‖iteratedFDerivWithin ℝ n F S q‖ ≤ C := by
  let S := Icc (0:ℝ) 1 ×ˢ Icc a b
  let T := (univ : Set (ℝ × ℝ)) ×ˢ S
  let K := (Icc (1/2:ℝ) (3/4) ×ˢ Icc (0:ℝ) (Real.artanh (3/4))) ×ˢ S
  have hk : IsCompact K := (isCompact_Icc.prod isCompact_Icc).prod (isCompact_Icc.prod isCompact_Icc)
  have hs : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_Icc hab)
  have ht : UniqueDiffOn ℝ T := uniqueDiffOn_univ.prod hs
  have hf := separatedPrincipal_smooth ha hb
  have hsub : K ⊆ T := fun y hy => ⟨mem_univ _,hy.2⟩
  have hj := hf.continuousOn_iteratedFDerivWithin (show (n:ℕ∞ω) ≤ ∞ by simp) ht
  obtain ⟨B,hB⟩ := hk.exists_bound_of_continuousOn (hj.mono hsub)
  refine ⟨|B|+1,by positivity,?_⟩
  intro c hc S' F
  let p := (c,Real.artanh c)
  have hp : Real.artanh c ∈ Icc 0 (Real.artanh (3/4)) :=
    ⟨Real.artanh_nonneg (by linarith [hc.1]),
      Real.artanh_le_artanh (by linarith [hc.1]) (by norm_num) hc.2⟩
  refine ⟨hf.comp (contDiffOn_const.prodMk contDiffOn_id) (fun x hx => ⟨mem_univ _,hx⟩),?_⟩
  intro q hq
  exact (separated_slice_jet_le hs hf p q hq n).trans
    ((hB (p,q) ⟨⟨hc,hp⟩,hq⟩).trans ((le_abs_self _).trans (le_add_of_nonneg_right one_pos.le)))


end SteklovLean.Realization.Finite
