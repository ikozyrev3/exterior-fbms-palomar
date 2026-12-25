module

public import SteklovLean.Realization.Finite.ArticleFullPoleLower
public import SteklovLean.Realization.Finite.ArticleMatchedChord
public import SteklovLean.Realization.Finite.ArticlePolygonFieldPositive

@[expose] public section

/-! A single shrinking logarithmic loss across both families of poles. -/
noncomputable section
open Set Filter Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SteklovLean.Realization.Finite.BridgeScale
open ForceBallField
open FraserSargentProperEmbedding (HalfCylinder)

variable {U V : Type} [Fintype U] [Fintype V] {d ε δ : ℝ}
variable {A : FiniteDoublingData (realizationCriticalParameter d) U V}

def doublingModeLower {c : ℝ} (A : FiniteDoublingData c U V) (d t : ℝ) :=
  A.background / d * upsilon c t +
    ∑ j, A.boundaryWeight j * (radialW t / (2*d)) +
    ∑ i, A.fullWeight i * zeroGrowth (A.fullPole i).val.1 t

theorem matched_mode_sum [Nonempty V] (hd : 0 < d) (hd1 : d < 1/2)
    (he : 0 < ε) (he1 : ε ≤ 1) (hg : seamGap A ε)
    (hh : ∀ i, Real.artanh (realizationCriticalParameter d) + 1/2 ≤ ((A.fullPole i).val.1 : ℝ))
    (hb : ∀ j, A.boundaryWeight j ∈ Icc (0:ℝ) (11/10))
    (hf : ∀ i, A.fullWeight i ∈ Icc (0:ℝ) (11/10))
    (hp : 0 < δ) (hp1 : δ ≤ 1) (q : HalfCylinder (Real.artanh (realizationCriticalParameter d)))
    (hsep : ∀ k, δ ≤ cylinderPoleChordSeparation (seamPole A k) q) :
    doublingModeLower A d q.1 -
      (Fintype.card (U ⊕ V) * (11/10 * (|Real.log ε| + 2*modeConstant)) +
        11/10 * |Real.log δ|) ≤ normalizedFiniteDoublingField d A q := by
  classical
  let c := realizationCriticalParameter d
  have hc := realizationCriticalParameter_mem_Ioo (show d ∈ Ioo (0:ℝ) 1 from ⟨hd,by linarith⟩)
  have hc2 := realizationCriticalParameter_ge_half hd1.le
  have hcrit : criticality c = d := realizationCriticalParameter_criticality (by linarith)
  obtain ⟨j,hj⟩ := hg.nearest q
  let w := Sum.elim A.fullWeight A.boundaryWeight
  let m := Sum.elim (fun i => zeroGrowth (A.fullPole i).val.1 q.1)
    (fun _ : V => radialW q.1 / (2*d))
  let f := Sum.elim (fun i => interiorCylinderPoleFieldExtension c (A.fullPole i) q)
    (fun k => boundaryCylinderPoleFieldExtension c (A.boundaryAngle k) q)
  have lower (k : U ⊕ V) {u : ℝ} (hu : 0 < u) (hu1 : u ≤ 1)
      (hs : u ≤ cylinderPoleChordSeparation (seamPole A k) q) :
      w k * m k - 11/10 * (|Real.log u| + 2*modeConstant) ≤ w k * f k := by
    have hw : w k ∈ Icc (0:ℝ) (11/10) := by cases k with
      | inl i => exact hf i
      | inr l => exact hb l
    have hl : m k - (|Real.log u| + 2*modeConstant) ≤ f k := by
      cases k with
      | inl i =>
        exact high_pole_lower hc2 hc.2 (hcrit.symm ▸ hd.ne' : criticality c ≠ 0)
          _ (hh i) _ hu hu1 hs
      | inr l =>
        have h := polygon_pole_lower hc2 hc.2 hu hu1 (A.boundaryAngle l) q hs
        rw [show criticality (realizationCriticalParameter d) = d from hcrit] at h
        exact le_trans (sub_le_sub_left (by linarith [modeConstant_nonneg]) _) h
    have hv := mul_le_mul_of_nonneg_left hl hw.1
    have ht := mul_le_mul_of_nonneg_right hw.2
      (show 0 ≤ |Real.log u| + 2*modeConstant by linarith [abs_nonneg (Real.log u),modeConstant_nonneg])
    linarith only [hv,ht]
  have H (k : U ⊕ V) :
      w k * m k - (11/10 * (|Real.log ε| + 2*modeConstant) +
        (if k = j then 11/10 * |Real.log δ| else 0)) ≤ w k * f k := by
    by_cases hk : k = j
    · rw [ite_eq_left hk]
      linarith only [lower k hp hp1 (hsep k),abs_nonneg (Real.log ε)]
    rw [ite_eq_right hk,add_zero]
    exact lower k he he1 (hj k hk)
  have h := Finset.sum_le_sum (s := Finset.univ) (fun k _ => H k)
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_const,
    Finset.sum_ite_eq',ite_eq_left (Finset.mem_univ j),Finset.card_univ,nsmul_eq_mul,
    Fintype.sum_sum_type,Fintype.sum_sum_type] at h
  simp only [w,m,f,Sum.elim_inl,Sum.elim_inr] at h
  unfold doublingModeLower normalizedFiniteDoublingField
  unfold c at h
  linarith only [h]

end SteklovLean.Realization.Finite.BridgeScale
