module

public import SteklovLean.Realization.Finite.BoundaryForceNativeRate
public import SteklovLean.Realization.Finite.BoundaryKernelFrechetRate

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite
set_option backward.isDefEq.respectTransparency false

/-- A constant change of angular representative preserves the same sharp
scalar-to-joint operator estimate. Smoothness is needed only on the open carrier. -/
theorem scalarAffinePullback_iteratedFDeriv_bound {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (L : E →L[ℝ] ℝ) (a : ℝ)
    {f : ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U)
    (hf : ContDiffOn ℝ ∞ f U) (n : ℕ) {x : E} (hx : a+L x ∈ U) :
    ‖iteratedFDeriv ℝ n (fun y => f (a+L y)) x‖ ≤
      |iteratedDeriv n f (a+L x)| * ‖L‖^n := by
  have hop : IsOpen ((fun t : ℝ => a+t) ⁻¹' U) := hU.preimage (by fun_prop)
  have hc : ContDiffOn ℝ ∞ (fun t : ℝ => f (a+t)) ((fun t : ℝ => a+t) ⁻¹' U) :=
    hf.comp (contDiff_const.add contDiff_id).contDiffOn (fun _ ht => ht)
  have he := scalarLinearPullback_iteratedFDeriv_bound L hop hc n hx
  simpa only [iteratedDeriv_comp_const_add, Function.comp_apply] using he

/-- All scalar angular jets of the ORIGINAL force kernel error. The divergent
constant is genuinely differentiated away before the joint pullback. -/
theorem boundaryArticleKernel_forceJet_allOrders_linear_rate (n : ℕ)
    {K : Set ℝ} (hK : IsCompact K) (hsub : K ⊆ Ioo (0 : ℝ) (2*Real.pi)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ theta ∈ K,
      |iteratedDeriv n (fun t => deriv (boundaryArticleKernel (realizationCriticalParameter d)) t-
        deriv boundaryStarKernel t) theta| ≤ C*d := by
  obtain ⟨C,hC,hbound⟩ := boundaryArticleKernel_centered_allOrders_linear_rate (n+1) hK hsub
  refine ⟨C,hC,?_⟩
  filter_upwards [hbound,self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1/2)).filter_mono nhdsWithin_le_nhds]
    with d hd hdpos hdhalf
  intro theta ht
  have hc := realizationCriticalParameter_mem_Ioo
    (show d ∈ Ioo (0 : ℝ) 1 from ⟨hdpos,by linarith⟩)
  have hs : ContDiffAt ℝ ∞ boundaryStarKernel theta :=
    contDiffAt_const.mul ((boundaryShiftKernel_contDiffAt (by norm_num : (-1 : ℝ) < 0) (hsub ht).1 (hsub ht).2).add
      (boundaryShiftKernel_contDiffAt (by linarith [Real.sqrt_nonneg (2 : ℝ)] : -1 < Real.sqrt 2) (hsub ht).1 (hsub ht).2))
  have h1 : ContDiffAt ℝ ∞ (deriv (boundaryArticleKernel (realizationCriticalParameter d))) theta :=
    (boundaryArticleKernel_contDiffAt hc.1 hc.2 (hsub ht)).derivWithin (m := ∞) (by simp)
  have h2 : ContDiffAt ℝ ∞ (deriv boundaryStarKernel) theta :=
    hs.derivWithin (m := ∞) (by simp)
  rw [iteratedDeriv_fun_sub (h1.of_le (by simp)) (h2.of_le (by simp))]
  simpa only [iteratedDeriv_succ',deriv_sub_const_fun] using hd theta ht

/-- Every genuine JOINT Frechet derivative of the original boundary-force
kernel error, pulled back by an arbitrary angular linear map, has rate O(d)
on compact separated angle carriers. No derivative estimate is assumed. -/
theorem criticalBoundaryForceKernel_affinePullback_allOrders_source_rate
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E →L[ℝ] ℝ) (a : ℝ) (n : ℕ) {K : Set ℝ} (hK : IsCompact K)
    (hsub : K ⊆ Ioo (0 : ℝ) (2*Real.pi)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ x : E, a+L x ∈ K →
      ‖iteratedFDeriv ℝ n (fun y : E =>
        deriv (boundaryArticleKernel (realizationCriticalParameter d)) (a+L y)-deriv boundaryStarKernel (a+L y)) x‖ ≤ C*d := by
  obtain ⟨A,hA,hbound⟩ := boundaryArticleKernel_forceJet_allOrders_linear_rate n hK hsub
  refine ⟨A*(‖L‖^n+1),by positivity,?_⟩
  filter_upwards [hbound,self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1/2)).filter_mono nhdsWithin_le_nhds]
    with d hd hdpos hdhalf
  intro x hx
  have hd0 : 0 < d := hdpos
  have hc := realizationCriticalParameter_mem_Ioo
    (show d ∈ Ioo (0 : ℝ) 1 from ⟨hd0,by linarith⟩)
  have hs (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) (2*Real.pi)) :
      ContDiffAt ℝ ∞ boundaryStarKernel t :=
    contDiffAt_const.mul ((boundaryShiftKernel_contDiffAt (by norm_num : (-1 : ℝ) < 0) ht.1 ht.2).add
      (boundaryShiftKernel_contDiffAt (by linarith [Real.sqrt_nonneg (2 : ℝ)] : -1 < Real.sqrt 2) ht.1 ht.2))
  have hf : ContDiffOn ℝ ∞ (fun t => deriv (boundaryArticleKernel (realizationCriticalParameter d)) t-
      deriv boundaryStarKernel t) (Ioo (0 : ℝ) (2*Real.pi)) := by
    intro t ht
    have h1 : ContDiffAt ℝ ∞ (deriv (boundaryArticleKernel (realizationCriticalParameter d))) t :=
      (boundaryArticleKernel_contDiffAt hc.1 hc.2 ht).derivWithin (m := ∞) (by simp)
    have h2 : ContDiffAt ℝ ∞ (deriv boundaryStarKernel) t :=
      (hs t ht).derivWithin (m := ∞) (by simp)
    exact (h1.sub h2).contDiffWithinAt
  have hb := scalarAffinePullback_iteratedFDeriv_bound L a isOpen_Ioo hf n (hsub hx)
  exact hb.trans ((mul_le_mul_of_nonneg_right (hd (a+L x) hx)
    (pow_nonneg (norm_nonneg L) n)).trans (by nlinarith only [mul_pos hA hd0]))
/-- The previous operator estimate applied to the LITERAL original seven-group
coordinate space: source and target boundary angles both vary, together with
all remaining parameters. This is a joint derivative, not a frozen-source jet. -/
theorem criticalBoundaryForceKernel_originalCoordinates_allOrders_source_rate
    {I J : Type*} [Fintype I] [Fintype J] (j k : J) (a : ℝ) (n : ℕ)
    {K : Set ℝ} (hK : IsCompact K) (hsub : K ⊆ Ioo (0 : ℝ) (2*Real.pi)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℝ in 𝓝[>] 0,
      ∀ x : FiniteDoublingCoordinates I J,
      a+(doublingBoundaryAngle x j-doublingBoundaryAngle x k) ∈ K →
      ‖iteratedFDeriv ℝ n (fun y : FiniteDoublingCoordinates I J =>
        deriv (boundaryArticleKernel (realizationCriticalParameter d))
          (a+(doublingBoundaryAngle y j-doublingBoundaryAngle y k))-
        deriv boundaryStarKernel (a+(doublingBoundaryAngle y j-doublingBoundaryAngle y k))) x‖ ≤ C*d := by
  let L : FiniteDoublingCoordinates I J →L[ℝ] ℝ :=
    { toLinearMap :=
        { toFun := fun y => doublingBoundaryAngle y j-doublingBoundaryAngle y k
          map_add' := by intros; simp [doublingBoundaryAngle]; ring
          map_smul' := by intros; simp [doublingBoundaryAngle, mul_sub] }
      cont := by unfold doublingBoundaryAngle; fun_prop }
  exact criticalBoundaryForceKernel_affinePullback_allOrders_source_rate L a n hK hsub

/-- Joint source/target Frechet jets of the ACTUAL original boundary-field
force coefficient. The constant representative shift is required to vanish
on the original circle; local equality transfers every derivative. -/
theorem criticalBoundaryOtherSourceForce_originalCoordinates_allOrders_source_rate
    {I J : Type*} [Fintype I] [Fintype J] (j k : J) (a : ℝ)
    (ha : (a : AddCircle (2*Real.pi)) = 0) (n : ℕ)
    {K : Set ℝ} (hK : IsCompact K) (hsub : K ⊆ Ioo (0 : ℝ) (2*Real.pi)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℝ in 𝓝[>] 0,
      ∀ x : FiniteDoublingCoordinates I J,
      a+(doublingBoundaryAngle x j-doublingBoundaryAngle x k) ∈ K →
      ‖iteratedFDeriv ℝ n (fun y : FiniteDoublingCoordinates I J =>
        deriv (fun phi : ℝ => boundaryCylinderPoleFieldExtension (realizationCriticalParameter d)
          (doublingBoundaryAngle y k : AddCircle (2*Real.pi))
          (boundaryCylinderPoint (realizationCriticalParameter d)
            ((doublingBoundaryAngle y j : AddCircle (2*Real.pi))+(phi : AddCircle (2*Real.pi))))) 0-
        deriv boundaryStarKernel (doublingBoundaryAngle y j-doublingBoundaryAngle y k)) x‖ ≤ C*d := by
  obtain ⟨C,hC,hbound⟩ := criticalBoundaryForceKernel_originalCoordinates_allOrders_source_rate
    (I := I) j k a n hK hsub
  refine ⟨C,hC,?_⟩
  filter_upwards [hbound,self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1/2)).filter_mono nhdsWithin_le_nhds]
    with d hd hdpos hdhalf
  intro x hx
  have hc := realizationCriticalParameter_mem_Ioo
    (show d ∈ Ioo (0 : ℝ) 1 from ⟨hdpos,by linarith⟩)
  have hcont : ContinuousAt (fun y : FiniteDoublingCoordinates I J =>
      a+(doublingBoundaryAngle y j-doublingBoundaryAngle y k)) x := by
    unfold doublingBoundaryAngle; fun_prop
  have he : (fun y : FiniteDoublingCoordinates I J =>
        deriv (fun phi : ℝ => boundaryCylinderPoleFieldExtension (realizationCriticalParameter d)
          (doublingBoundaryAngle y k : AddCircle (2*Real.pi))
          (boundaryCylinderPoint (realizationCriticalParameter d)
            ((doublingBoundaryAngle y j : AddCircle (2*Real.pi))+(phi : AddCircle (2*Real.pi))))) 0-
        deriv boundaryStarKernel (doublingBoundaryAngle y j-doublingBoundaryAngle y k)) =ᶠ[𝓝 x]
      (fun y => deriv (boundaryArticleKernel (realizationCriticalParameter d))
        (a+(doublingBoundaryAngle y j-doublingBoundaryAngle y k))-
        deriv boundaryStarKernel (a+(doublingBoundaryAngle y j-doublingBoundaryAngle y k))) := by
    filter_upwards [hcont.eventually (isOpen_Ioo.mem_nhds (hsub hx))] with y hy
    have hangle : ((a+(doublingBoundaryAngle y j-doublingBoundaryAngle y k) : ℝ) :
        AddCircle (2*Real.pi)) = (doublingBoundaryAngle y j : AddCircle (2*Real.pi))-
        (doublingBoundaryAngle y k : AddCircle (2*Real.pi)) := by
      simp only [AddCircle.coe_add,AddCircle.coe_sub,ha,zero_add]
    have hw : (doublingBoundaryAngle y j : AddCircle (2*Real.pi)) =
        (doublingBoundaryAngle y k : AddCircle (2*Real.pi))+
          ((a+(doublingBoundaryAngle y j-doublingBoundaryAngle y k) : ℝ) : AddCircle (2*Real.pi)) := by
      rw [hangle]; abel
    rw [boundaryOtherSource_trace_deriv_eq hc.1 hc.2 hy _ _ hw]
    have hs : ((doublingBoundaryAngle y j-doublingBoundaryAngle y k : ℝ) : Real.Angle) =
        ((a+(doublingBoundaryAngle y j-doublingBoundaryAngle y k) : ℝ) : Real.Angle) := by
      have heq : ((a+(doublingBoundaryAngle y j-doublingBoundaryAngle y k) : ℝ) : Real.Angle) =
          ((doublingBoundaryAngle y j-doublingBoundaryAngle y k : ℝ) : Real.Angle) := by
        convert! hangle using 1
      exact heq.symm
    rw [boundaryStarKernel_deriv_eq_of_coe_eq _ _ hs]
  rw [(he.iteratedFDeriv ℝ n).eq_of_nhds]
  exact hd x hx

end SteklovLean.Realization.Finite


