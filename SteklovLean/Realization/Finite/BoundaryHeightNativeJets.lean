module

public import SteklovLean.Realization.Finite.BoundaryTraceSmoothness
public import SteklovLean.Realization.Finite.ScaledBoundaryKernelJets

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology
namespace SteklovLean.Realization.Finite
set_option backward.isDefEq.respectTransparency false

/-- The OTHER original boundary field equals the article kernel on its
positive punctured circle chart, with arbitrary original native source angle. -/
theorem boundaryCylinderPoleFieldExtension_positive_chart {c t : ℝ}
    (hc : 0 < c) (hc1 : c < 1) (ht : t ∈ Ioo (0 : ℝ) (2*Real.pi))
    (v : AddCircle (2*Real.pi)) :
    boundaryCylinderPoleFieldExtension c v
      (boundaryCylinderPoint c (v+(t : AddCircle (2*Real.pi)))) = boundaryArticleKernel c t := by
  have hn : (t : Real.Angle) ≠ 0 := by
    intro hz
    have hh : Real.cos t = 1 := by
      simpa only [Real.Angle.cos_coe,Real.Angle.cos_zero] using congrArg Real.Angle.cos hz
    linarith [boundary_cos_lt_one ht.1 ht.2]
  have hq : boundaryCylinderPoint c (v+(t : AddCircle (2*Real.pi))) ≠ boundaryCylinderPoint c v := by
    intro he
    have ha := congrArg Prod.snd he
    change v+(t : AddCircle (2*Real.pi)) = v at ha
    exact hn (add_left_cancel (show v+(t : AddCircle (2*Real.pi)) = v+0 by simpa using ha))
  rw [boundaryCylinderPoleFieldExtension,dite_eq_right hq,
    boundaryCylinderPoleField_eq_shiftKernel hc hc1 v _ rfl]
  apply boundaryArticleKernel_eq_of_coe_eq
  rw [Real.Angle.coe_toReal]
  change (v+(t : AddCircle (2*Real.pi)))-v = (t : AddCircle (2*Real.pi))
  abel

/-- Genuine all-orders angular transfer to the original scaled native field,
with no derivative evaluated at an assigned singular extension value. -/
theorem boundaryHeightNative_iteratedDeriv_eq (n : ℕ) {c t : ℝ}
    (hc : 0 < c) (hc1 : c < 1) (ht : t ∈ Ioo (0 : ℝ) (2*Real.pi))
    (v : AddCircle (2*Real.pi)) (d L : ℝ) :
    iteratedDeriv n (fun u : ℝ => d*boundaryCylinderPoleFieldExtension c v
      (boundaryCylinderPoint c (v+(u : AddCircle (2*Real.pi))))-L) t =
      iteratedDeriv n (fun u : ℝ => d*boundaryArticleKernel c u-L) t := by
  have he : (fun u : ℝ => d*boundaryCylinderPoleFieldExtension c v
      (boundaryCylinderPoint c (v+(u : AddCircle (2*Real.pi))))-L) =ᶠ[𝓝 t]
      (fun u : ℝ => d*boundaryArticleKernel c u-L) := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with u hu
    rw [boundaryCylinderPoleFieldExtension_positive_chart hc hc1 hu]
  exact (he.iteratedDeriv n).eq_of_nhds

/-- Every angular jet of the actual original boundary height interaction
has a uniform O(d) error on compact punctured charts, for ALL source angles. -/
theorem criticalBoundaryHeightNative_allOrders_linear_rate (n : ℕ)
    {K : Set ℝ} (hK : IsCompact K) (hsub : K ⊆ Ioo (0 : ℝ) (2*Real.pi)) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ v : AddCircle (2*Real.pi), ∀ t ∈ K,
      |iteratedDeriv n (fun u : ℝ => d*boundaryCylinderPoleFieldExtension (realizationCriticalParameter d) v
        (boundaryCylinderPoint (realizationCriticalParameter d) (v+(u : AddCircle (2*Real.pi))))-
          realizationCriticalParameter 0/2) t| ≤ A*d := by
  obtain ⟨A,hA,hbound⟩ := boundaryArticleKernel_scaled_allOrders_linear_rate n hK hsub
  refine ⟨A,hA,?_⟩
  filter_upwards [hbound,self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1/2)).filter_mono nhdsWithin_le_nhds]
      with d hb hdpos hdhalf
  intro v t ht
  have hc := realizationCriticalParameter_mem_Ioo
    (show d ∈ Ioo (0 : ℝ) 1 from ⟨hdpos,by linarith⟩)
  rw [boundaryHeightNative_iteratedDeriv_eq n hc.1 hc.2 (hsub ht)]
  exact hb t ht


end SteklovLean.Realization.Finite


