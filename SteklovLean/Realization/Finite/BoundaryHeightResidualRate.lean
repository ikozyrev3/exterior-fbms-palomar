module

public import SteklovLean.Realization.Finite.BoundaryHeightNativeJets
public import SteklovLean.Realization.Finite.BoundaryMatchingLogJets
public import SteklovLean.Realization.Finite.BoundaryRegularDiagonalNative
public import SteklovLean.Realization.Finite.CriticalHeightErrorDecomposition

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology BigOperators
namespace SteklovLean.Realization.Finite
set_option backward.isDefEq.respectTransparency false

/-- Actual interior sources observed at the boundary have a uniform scaled
linear bound, with original moving height and punctured carrier retained. -/
theorem criticalInteriorAtBoundary_scaled_linear_rate {M : ℝ} (hM : 0 ≤ M) :
    ∀ᶠ d : ℝ in 𝓝[>] 0,
      ∀ p : InteriorCylinderPole (realizationCriticalParameter d),
      |(p.1.1 : ℝ)-realizationCriticalHeight d| ≤ M → ∀ v : AddCircle (2*Real.pi),
      |d*interiorCylinderPoleFieldExtension (realizationCriticalParameter d) p
        (boundaryCylinderPoint (realizationCriticalParameter d) v)| ≤ (8*Real.exp M)*d := by
  filter_upwards [interiorCylinderPoleField_boundary_critical_eventually_bound hM,self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1)).filter_mono nhdsWithin_le_nhds]
      with d hb hdpos hd1
  intro p hp v
  have hd : 0 < d := hdpos
  have hh := hb ((p.1.1 : ℝ)-realizationCriticalHeight d) hp p (by ring) v
  rw [interiorCylinderPoleFieldExtension,dite_eq_right
    (boundaryCylinderPoint_ne_interiorPole (realizationCriticalParameter d) p v),abs_mul,abs_of_pos hd]
  have hpow : d^(10 : ℕ) ≤ 1 := pow_le_one₀ hd.le hd1.le
  have hC : 0 ≤ 8*Real.exp M := by positivity
  have hraw : |interiorCylinderPoleField (realizationCriticalParameter d) p
      ⟨boundaryCylinderPoint (realizationCriticalParameter d) v,
        boundaryCylinderPoint_ne_interiorPole (realizationCriticalParameter d) p v⟩| ≤ 8*Real.exp M :=
    hh.trans (by nlinarith)
  nlinarith [mul_le_mul_of_nonneg_left hraw hd.le]

/-- The COMPLETE original boundary height residual has the source rate,
uniformly over bounded moving offsets/weights and compact separated boundary
angles. No residual bound, regularity, or equation is an input hypothesis. -/
theorem criticalBoundaryHeightResidual_uniform_source_rate
    {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J]
    {M W : ℝ} (hM : 0 ≤ M) (hW : 0 ≤ W)
    {K L : Set ℝ} (hK : IsCompact K) (hsep : K ⊆ Ioo (0 : ℝ) (2*Real.pi))
    (hL : IsCompact L) (hpos : ∀ w ∈ L, 0 < w) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℝ in 𝓝[>] 0,
      ∀ A : FiniteDoublingData (realizationCriticalParameter d) I J,
      (∀ i, |(A.fullPole i).1.1-realizationCriticalHeight d| ≤ M) →
      (∀ i, |A.fullWeight i| ≤ W) → (∀ j, |A.boundaryWeight j| ≤ W) →
      (∀ j, A.boundaryWeight j ∈ L) →
      ∀ j : J, (∀ k, k ≠ j → ∃ t ∈ K, A.boundaryAngle j = A.boundaryAngle k+(t : AddCircle (2*Real.pi))) →
      ∀ sigma : ℝ,
      |finiteDoublingBoundaryHeightResidual sigma d A j-
        (sigma*A.boundaryWeight j+A.background+
          realizationCriticalParameter 0*(∑ k, A.boundaryWeight k)/2)| ≤ C*d*Real.log (1/d) := by
  obtain ⟨B,hB,hboundary⟩ := criticalBoundaryHeightNative_allOrders_linear_rate 0 hK hsep
  obtain ⟨D,hD,hdiagonal⟩ := criticalBoundaryRegularPart_self_linear_rate
  obtain ⟨E,hE,hlogarithm⟩ := criticalBoundaryMatchingLog_allOrders_source_rate 0 hL hpos
  let H := 8*Real.exp M
  let Q := (Fintype.card J : ℝ)*W*B+(Fintype.card I : ℝ)*W*H+W*D
  have hH : 0 < H := by dsimp [H]; positivity
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  refine ⟨Q+E,by positivity,?_⟩
  have hlog : ∀ᶠ d : ℝ in 𝓝[>] 0, 1 ≤ Real.log (1/d) := by
    filter_upwards [Real.tendsto_log_nhdsGT_zero.eventually_le_atBot (-1)] with d hd
    rw [one_div,Real.log_inv]
    linarith
  filter_upwards [hboundary,hdiagonal,hlogarithm,criticalInteriorAtBoundary_scaled_linear_rate hM,
    hlog,self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1/2)).filter_mono nhdsWithin_le_nhds]
      with d hb hdiag hlogterm hi hLd hdpos hdhalf
  intro A hoff hfw hbw hweights j hangle sigma
  have hd : 0 < d := hdpos
  have hc := realizationCriticalParameter_mem_Ioo (show d ∈ Ioo (0 : ℝ) 1 from ⟨hd,by linarith⟩)
  have he := finiteBoundaryHeight_error_decomposition hc.1 hc.2 hd.ne' sigma
    (realizationCriticalParameter 0/2) A j
  have hnorm : realizationCriticalParameter 0*(∑ k, A.boundaryWeight k)/2 =
      (realizationCriticalParameter 0/2)*(∑ k, A.boundaryWeight k) := by ring
  rw [hnorm,he]
  have hbs : |∑ k ∈ Finset.univ.erase j, A.boundaryWeight k*
      (d*boundaryCylinderPoleFieldExtension (realizationCriticalParameter d) (A.boundaryAngle k)
        (boundaryCylinderPoint (realizationCriticalParameter d) (A.boundaryAngle j))-realizationCriticalParameter 0/2)| ≤
      (Fintype.card J : ℝ)*W*B*d := by
    calc
      _ ≤ ∑ k ∈ Finset.univ.erase j, |A.boundaryWeight k*
        (d*boundaryCylinderPoleFieldExtension (realizationCriticalParameter d) (A.boundaryAngle k)
          (boundaryCylinderPoint (realizationCriticalParameter d) (A.boundaryAngle j))-realizationCriticalParameter 0/2)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.univ.erase j, W*(B*d) := by
        apply Finset.sum_le_sum
        intro k hk
        obtain ⟨t,ht,ha⟩ := hangle k (Finset.mem_erase.mp hk).1
        have hh := hb (A.boundaryAngle k) t ht
        simp only [iteratedDeriv_zero] at hh
        rw [abs_mul,ha]
        exact mul_le_mul (hbw k) hh (abs_nonneg _) hW
      _ ≤ ∑ k : J, W*(B*d) := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.erase_subset _ _) (fun _ _ _ => by positivity)
      _ = _ := by simp; ring
  have his : |∑ i, A.fullWeight i*(d*interiorCylinderPoleFieldExtension (realizationCriticalParameter d)
      (A.fullPole i) (boundaryCylinderPoint (realizationCriticalParameter d) (A.boundaryAngle j)))| ≤
      (Fintype.card I : ℝ)*W*H*d := by
    calc
      _ ≤ ∑ i, |A.fullWeight i*(d*interiorCylinderPoleFieldExtension (realizationCriticalParameter d)
        (A.fullPole i) (boundaryCylinderPoint (realizationCriticalParameter d) (A.boundaryAngle j)))| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : I, W*(H*d) := by
        apply Finset.sum_le_sum
        intro i _
        rw [abs_mul]
        exact mul_le_mul (hfw i) (hi (A.fullPole i) (hoff i) _) (abs_nonneg _) hW
      _ = _ := by simp; ring
  have hds : |A.boundaryWeight j*(d*boundaryCylinderPoleRegularPart (realizationCriticalParameter d)
      (A.boundaryAngle j) (boundaryCylinderPoint (realizationCriticalParameter d) (A.boundaryAngle j))-
        realizationCriticalParameter 0/2)| ≤ W*D*d := by
    rw [abs_mul]
    exact (mul_le_mul (hbw j) (hdiag _) (abs_nonneg _) hW).trans_eq (by ring)
  have hls := hlogterm (A.boundaryWeight j) (hweights j)
  simp only [iteratedDeriv_zero] at hls
  have ht1 := abs_add_le
    (∑ k ∈ Finset.univ.erase j, A.boundaryWeight k*(d*boundaryCylinderPoleFieldExtension
      (realizationCriticalParameter d) (A.boundaryAngle k)
      (boundaryCylinderPoint (realizationCriticalParameter d) (A.boundaryAngle j))-realizationCriticalParameter 0/2))
    (∑ i, A.fullWeight i*(d*interiorCylinderPoleFieldExtension (realizationCriticalParameter d)
      (A.fullPole i) (boundaryCylinderPoint (realizationCriticalParameter d) (A.boundaryAngle j))))
  have ht2 := abs_add_le
    ((∑ k ∈ Finset.univ.erase j, A.boundaryWeight k*(d*boundaryCylinderPoleFieldExtension
      (realizationCriticalParameter d) (A.boundaryAngle k)
      (boundaryCylinderPoint (realizationCriticalParameter d) (A.boundaryAngle j))-realizationCriticalParameter 0/2))+
     (∑ i, A.fullWeight i*(d*interiorCylinderPoleFieldExtension (realizationCriticalParameter d)
      (A.fullPole i) (boundaryCylinderPoint (realizationCriticalParameter d) (A.boundaryAngle j)))))
    (A.boundaryWeight j*(d*boundaryCylinderPoleRegularPart (realizationCriticalParameter d)
      (A.boundaryAngle j) (boundaryCylinderPoint (realizationCriticalParameter d) (A.boundaryAngle j))-
        realizationCriticalParameter 0/2))
  have ht3 := abs_sub
    (((∑ k ∈ Finset.univ.erase j, A.boundaryWeight k*(d*boundaryCylinderPoleFieldExtension
      (realizationCriticalParameter d) (A.boundaryAngle k)
      (boundaryCylinderPoint (realizationCriticalParameter d) (A.boundaryAngle j))-realizationCriticalParameter 0/2))+
     (∑ i, A.fullWeight i*(d*interiorCylinderPoleFieldExtension (realizationCriticalParameter d)
      (A.fullPole i) (boundaryCylinderPoint (realizationCriticalParameter d) (A.boundaryAngle j)))))+
     A.boundaryWeight j*(d*boundaryCylinderPoleRegularPart (realizationCriticalParameter d)
      (A.boundaryAngle j) (boundaryCylinderPoint (realizationCriticalParameter d) (A.boundaryAngle j))-
        realizationCriticalParameter 0/2))
    (d*A.boundaryWeight j*Real.log (2*realizationCriticalParameter d/A.boundaryWeight j))
  have hscale : Q*d ≤ Q*d*Real.log (1/d) := by nlinarith [mul_nonneg hQ hd.le]
  dsimp [Q] at hscale ⊢
  nlinarith

/-- Exact source-coordinate specialization: the literal boundary-height
component of M_d differs from the literal M_0 height by the source rate. -/
theorem criticalBoundaryHeightResidual_coordinates_source_rate
    {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J]
    {M W : ℝ} (hM : 0 ≤ M) (hW : 0 ≤ W)
    {K L : Set ℝ} (hK : IsCompact K) (hsep : K ⊆ Ioo (0 : ℝ) (2*Real.pi))
    (hL : IsCompact L) (hpos : ∀ w ∈ L, 0 < w) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℝ in 𝓝[>] 0,
      ∀ y : FiniteDoublingCoordinates I J,
      ∀ hdom : ∀ i, Real.artanh (realizationCriticalParameter d) <
        realizationCriticalHeight d+doublingOffset y i,
      (∀ i, |doublingOffset y i| ≤ M) →
      (∀ i, |doublingFullWeight y i| ≤ W) → (∀ j, |doublingBoundaryWeight y j| ≤ W) →
      (∀ j, doublingBoundaryWeight y j ∈ L) →
      ∀ j : J, (∀ k, k ≠ j → ∃ t ∈ K,
        (doublingBoundaryAngle y j : AddCircle (2*Real.pi)) =
          (doublingBoundaryAngle y k : AddCircle (2*Real.pi))+(t : AddCircle (2*Real.pi))) →
      |finiteDoublingBoundaryHeightResidual (doublingVarsigma y) d (criticalFiniteDoublingData d y hdom) j-
        limitingDoublingBoundaryHeight y j| ≤ C*d*Real.log (1/d) := by
  obtain ⟨C,hC,hbound⟩ := criticalBoundaryHeightResidual_uniform_source_rate (I := I) (J := J) hM hW hK hsep hL hpos
  refine ⟨C,hC,?_⟩
  filter_upwards [hbound] with d hd
  intro y hdom hoff hfw hbw hweights j hangle
  have hheight : ∀ i, |((criticalFiniteDoublingData d y hdom).fullPole i).1.1-
      realizationCriticalHeight d| ≤ M := by
    intro i
    change |realizationCriticalHeight d+doublingOffset y i-realizationCriticalHeight d| ≤ M
    simpa only [add_sub_cancel_left] using hoff i
  exact hd (criticalFiniteDoublingData d y hdom) hheight hfw hbw hweights j hangle (doublingVarsigma y)

end SteklovLean.Realization.Finite


