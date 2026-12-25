module

public import SteklovLean.Realization.Finite.BoundaryForceDerivativeExpansion
public import SteklovLean.Realization.Finite.BoundaryHeightNativeJets
public import SteklovLean.Realization.Finite.BoundaryKernelParameterRate
public import SteklovLean.Realization.Finite.FullForceResidualRate

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology BigOperators
namespace SteklovLean.Realization.Finite
set_option backward.isDefEq.respectTransparency false

/-- Exact derivative of the ORIGINAL other-boundary trace at a native
observation point, for ANY positive punctured representative of its separation. -/
theorem boundaryOtherSource_trace_deriv_eq {c theta : ℝ}
    (hc : 0 < c) (hc1 : c < 1) (ht : theta ∈ Ioo (0 : ℝ) (2*Real.pi))
    (v w : AddCircle (2*Real.pi)) (hw : w = v+(theta : AddCircle (2*Real.pi))) :
    deriv (fun phi : ℝ => boundaryCylinderPoleFieldExtension c v
      (boundaryCylinderPoint c (w+(phi : AddCircle (2*Real.pi))))) 0 =
      deriv (boundaryArticleKernel c) theta := by
  have hcont : ContinuousAt (fun phi : ℝ => theta+phi) 0 := by fun_prop
  have htheta : theta+(0 : ℝ) ∈ Ioo (0 : ℝ) (2*Real.pi) := by simpa only [add_zero] using ht
  have he : (fun phi : ℝ => boundaryCylinderPoleFieldExtension c v
      (boundaryCylinderPoint c (w+(phi : AddCircle (2*Real.pi))))) =ᶠ[𝓝 (0 : ℝ)]
      (fun phi => boundaryArticleKernel c (theta+phi)) := by
    filter_upwards [hcont.eventually (isOpen_Ioo.mem_nhds htheta)] with phi hphi
    have ha : w+(phi : AddCircle (2*Real.pi)) = v+((theta+phi : ℝ) : AddCircle (2*Real.pi)) := by
      rw [hw,AddCircle.coe_add]
      abel
    rw [ha,boundaryCylinderPoleFieldExtension_positive_chart hc hc1 hphi]
  calc
    _ = deriv (fun phi : ℝ => boundaryArticleKernel c (theta+phi)) 0 := he.deriv_eq
    _ = _ := by
      have hh := congrFun (iteratedDeriv_comp_const_add 1 (boundaryArticleKernel c) theta) 0
      simpa only [iteratedDeriv_one,add_zero] using hh

/-- Actual boundary-force coefficient error in ORIGINAL native fields and
ORIGINAL real angle differences; all representative changes are proved. -/
theorem criticalBoundaryOtherSourceForce_linear_rate
    {K : Set ℝ} (hK : IsCompact K) (hsub : K ⊆ Ioo (0 : ℝ) (2*Real.pi)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ v w : ℝ,
      ∀ theta ∈ K, (w : AddCircle (2*Real.pi)) = (v : AddCircle (2*Real.pi))+(theta : AddCircle (2*Real.pi)) →
      |deriv (fun phi : ℝ => boundaryCylinderPoleFieldExtension (realizationCriticalParameter d)
        (v : AddCircle (2*Real.pi)) (boundaryCylinderPoint (realizationCriticalParameter d)
          ((w : AddCircle (2*Real.pi))+(phi : AddCircle (2*Real.pi))))) 0-
            deriv boundaryStarKernel (w-v)| ≤ C*d := by
  obtain ⟨C,hC,hbound⟩ := boundaryArticleKernel_deriv_linear_rate hK hsub
  refine ⟨C,hC,?_⟩
  filter_upwards [hbound,self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1/2)).filter_mono nhdsWithin_le_nhds]
      with d hd hdpos hdhalf
  intro v w theta ht hw
  have hc := realizationCriticalParameter_mem_Ioo
    (show d ∈ Ioo (0 : ℝ) 1 from ⟨hdpos,by linarith⟩)
  have ha : (theta : AddCircle (2*Real.pi)) =
      (w : AddCircle (2*Real.pi))-(v : AddCircle (2*Real.pi)) := by rw [hw]; abel
  have hangle : (theta : Real.Angle) = ((w-v : ℝ) : Real.Angle) := by
    rw [Real.Angle.coe_sub]
    convert! ha using 1
  rw [boundaryOtherSource_trace_deriv_eq hc.1 hc.2 (hsub ht) _ _ hw,
    ← boundaryStarKernel_deriv_eq_of_coe_eq theta (w-v) hangle]
  exact hd theta ht

/-- The ENTIRE erased weighted other-boundary force error has O(d),
uniform for bounded original waists and compact separated angle representatives. -/
theorem criticalBoundaryOtherSourceForce_finite_sum_linear_rate {J : Type*}
    [Fintype J] [DecidableEq J] {W : ℝ} (hW : 0 ≤ W)
    {K : Set ℝ} (hK : IsCompact K) (hsub : K ⊆ Ioo (0 : ℝ) (2*Real.pi)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ angle weight : J → ℝ,
      (∀ k, |weight k| ≤ W) → ∀ j : J,
      (∀ k, k ≠ j → ∃ theta ∈ K,
        (angle j : AddCircle (2*Real.pi)) = (angle k : AddCircle (2*Real.pi))+(theta : AddCircle (2*Real.pi))) →
      |∑ k ∈ Finset.univ.erase j, weight k*
        (deriv (fun phi : ℝ => boundaryCylinderPoleFieldExtension (realizationCriticalParameter d)
          (angle k : AddCircle (2*Real.pi)) (boundaryCylinderPoint (realizationCriticalParameter d)
            ((angle j : AddCircle (2*Real.pi))+(phi : AddCircle (2*Real.pi))))) 0-
              deriv boundaryStarKernel (angle j-angle k))| ≤ C*d := by
  obtain ⟨B,hB,hbound⟩ := criticalBoundaryOtherSourceForce_linear_rate hK hsub
  refine ⟨((Fintype.card J : ℝ)*W+1)*B,by positivity,?_⟩
  filter_upwards [hbound,self_mem_nhdsWithin] with d hb hdpos
  intro angle weight hw j hangle
  have hd : 0 < d := hdpos
  calc
    _ ≤ ∑ k ∈ Finset.univ.erase j, |weight k*
        (deriv (fun phi : ℝ => boundaryCylinderPoleFieldExtension (realizationCriticalParameter d)
          (angle k : AddCircle (2*Real.pi)) (boundaryCylinderPoint (realizationCriticalParameter d)
            ((angle j : AddCircle (2*Real.pi))+(phi : AddCircle (2*Real.pi))))) 0-
              deriv boundaryStarKernel (angle j-angle k))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Finset.univ.erase j, W*(B*d) := by
      apply Finset.sum_le_sum
      intro k hk
      obtain ⟨theta,ht,ha⟩ := hangle k (Finset.mem_erase.mp hk).1
      rw [abs_mul]
      exact mul_le_mul (hw k) (hb (angle k) (angle j) theta ht ha) (abs_nonneg _) hW
    _ ≤ ∑ k : J, W*(B*d) := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.erase_subset _ _) (fun _ _ _ => by positivity)
    _ = (Fintype.card J : ℝ)*(W*(B*d)) := by simp
    _ ≤ ((Fintype.card J : ℝ)*W+1)*B*d := by nlinarith [mul_pos hB hd]

variable {I J : Type*} [Fintype I] [Fintype J]
local instance localInstance_28b30759_1 : DecidableEq J := Classical.decEq J

/-- COMPLETE original boundary force error after its prescribed odd-part
self cancellation, with the original own boundary waist retained. -/
theorem criticalBoundaryForce_error_decomposition {d : ℝ} (hd : d ∈ Ioo (0 : ℝ) (1/2))
    (y : FiniteDoublingCoordinates I J)
    (hdom : ∀ i, Real.artanh (realizationCriticalParameter d) < realizationCriticalHeight d+doublingOffset y i)
    (hinj : Function.Injective (fun j => (doublingBoundaryAngle y j : AddCircle (2*Real.pi))))
    (hfar : ∀ i, Real.artanh (realizationCriticalParameter d)+1 ≤ realizationCriticalHeight d+doublingOffset y i)
    (j : J) :
    let A := criticalFiniteDoublingData d y hdom
    finiteDoublingBoundaryForce d A j-limitingDoublingBoundaryForce y j =
      ((∑ k ∈ Finset.univ.erase j, doublingBoundaryWeight y k*
        (deriv (fun phi : ℝ => boundaryCylinderPoleFieldExtension (realizationCriticalParameter d)
          (A.boundaryAngle k) (boundaryCylinderPoint (realizationCriticalParameter d)
            (A.boundaryAngle j+(phi : AddCircle (2*Real.pi))))) 0-
              deriv boundaryStarKernel (doublingBoundaryAngle y j-doublingBoundaryAngle y k)))+
       (∑ i, doublingFullWeight y i*deriv (fun phi : ℝ => interiorCylinderPoleFieldExtension
          (realizationCriticalParameter d) (A.fullPole i) (boundaryCylinderPoint (realizationCriticalParameter d)
            (A.boundaryAngle j+(phi : AddCircle (2*Real.pi))))) 0))/doublingBoundaryWeight y j := by
  dsimp only
  have hc := realizationCriticalParameter_mem_Ioo (show d ∈ Ioo (0 : ℝ) 1 from ⟨hd.1,by linarith [hd.2]⟩)
  rw [finiteDoublingBoundaryForce_derivative_sum (realizationCriticalParameter_ge_half hd.2.le) hc.2
    d _ hinj hfar j]
  unfold limitingDoublingBoundaryForce
  simp only [criticalFiniteDoublingData]
  simp_rw [mul_sub,Finset.sum_sub_distrib]
  ring

/-- The COMPLETE ORIGINAL normalized boundary angular force has O(d),
uniform on bounded moving offsets/weights, compact positive own waists,
and compact separated relative angles. All source contributions are included. -/
theorem criticalBoundaryForce_uniform_linear_rate {M W : ℝ} (hM : 0 ≤ M) (hW : 0 ≤ W)
    {K L : Set ℝ} (hK : IsCompact K) (hsub : K ⊆ Ioo (0 : ℝ) (2*Real.pi))
    (hL : IsCompact L) (hpos : ∀ w ∈ L, 0 < w) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℝ in 𝓝[>] 0,
      ∀ y : FiniteDoublingCoordinates I J,
      ∀ hdom : ∀ i, Real.artanh (realizationCriticalParameter d) <
        realizationCriticalHeight d+doublingOffset y i,
      Function.Injective (fun j => (doublingBoundaryAngle y j : AddCircle (2*Real.pi))) →
      (∀ i, |doublingOffset y i| ≤ M) →
      (∀ i, |doublingFullWeight y i| ≤ W) → (∀ k, |doublingBoundaryWeight y k| ≤ W) →
      (∀ k, doublingBoundaryWeight y k ∈ L) → ∀ j : J,
      (∀ k, k ≠ j → ∃ theta ∈ K, (doublingBoundaryAngle y j : AddCircle (2*Real.pi)) =
        (doublingBoundaryAngle y k : AddCircle (2*Real.pi))+(theta : AddCircle (2*Real.pi))) →
      |finiteDoublingBoundaryForce d (criticalFiniteDoublingData d y hdom) j-
        limitingDoublingBoundaryForce y j| ≤ C*d := by
  obtain ⟨P,hP,hboundary⟩ := criticalBoundaryOtherSourceForce_finite_sum_linear_rate (J := J) hW hK hsub
  obtain ⟨F,hF,hinterior⟩ := criticalInteriorSourceBoundaryForce_finite_sum_linear_rate (T := I) hM hW
  obtain ⟨B,hB,hinverse⟩ := positiveCompactWaists_inverse_bound hL hpos
  obtain ⟨D,hD,hgeometry⟩ := selfForceR1_allOrders_critical_eventually_uniform_bound 0
  refine ⟨(P+F)*B,by positivity,?_⟩
  filter_upwards [hboundary,hinterior,hgeometry M hM,self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1/2)).filter_mono nhdsWithin_le_nhds]
      with d hb hf hgeom hdpos hdhalf
  intro y hdom hinj hoff hfw hbw hweights j hangle
  have hd : d ∈ Ioo (0 : ℝ) (1/2) := ⟨hdpos,hdhalf⟩
  have hd0 : 0 < d := hd.1
  let A := criticalFiniteDoublingData d y hdom
  have hfar : ∀ i, Real.artanh (realizationCriticalParameter d)+1 ≤ realizationCriticalHeight d+doublingOffset y i :=
    fun i => (hgeom (doublingOffset y i) (hoff i)).1.le
  have hheight : ∀ i, |((A.fullPole i).1.1 : ℝ)-realizationCriticalHeight d| ≤ M := by
    intro i
    change |realizationCriticalHeight d+doublingOffset y i-realizationCriticalHeight d| ≤ M
    simpa only [add_sub_cancel_left] using hoff i
  have hbd := hb (doublingBoundaryAngle y) (doublingBoundaryWeight y) hbw j hangle
  have hfd := hf A.fullPole hheight (doublingFullWeight y) hfw (A.boundaryAngle j)
  have hi := hinverse (doublingBoundaryWeight y j) (hweights j)
  rw [criticalBoundaryForce_error_decomposition hd y hdom hinj hfar j,div_eq_mul_inv,abs_mul]
  have hsum := abs_add_le
    (∑ k ∈ Finset.univ.erase j, doublingBoundaryWeight y k*
      (deriv (fun phi : ℝ => boundaryCylinderPoleFieldExtension (realizationCriticalParameter d)
        (A.boundaryAngle k) (boundaryCylinderPoint (realizationCriticalParameter d)
          (A.boundaryAngle j+(phi : AddCircle (2*Real.pi))))) 0-
            deriv boundaryStarKernel (doublingBoundaryAngle y j-doublingBoundaryAngle y k)))
    (∑ i, doublingFullWeight y i*deriv (fun phi : ℝ => interiorCylinderPoleFieldExtension
      (realizationCriticalParameter d) (A.fullPole i) (boundaryCylinderPoint (realizationCriticalParameter d)
        (A.boundaryAngle j+(phi : AddCircle (2*Real.pi))))) 0)
  have hn : |(∑ k ∈ Finset.univ.erase j, doublingBoundaryWeight y k*
      (deriv (fun phi : ℝ => boundaryCylinderPoleFieldExtension (realizationCriticalParameter d)
        (A.boundaryAngle k) (boundaryCylinderPoint (realizationCriticalParameter d)
          (A.boundaryAngle j+(phi : AddCircle (2*Real.pi))))) 0-
            deriv boundaryStarKernel (doublingBoundaryAngle y j-doublingBoundaryAngle y k)))+
    (∑ i, doublingFullWeight y i*deriv (fun phi : ℝ => interiorCylinderPoleFieldExtension
      (realizationCriticalParameter d) (A.fullPole i) (boundaryCylinderPoint (realizationCriticalParameter d)
        (A.boundaryAngle j+(phi : AddCircle (2*Real.pi))))) 0)| ≤ (P+F)*d := by
    dsimp only [A,criticalFiniteDoublingData] at hsum hfd ⊢
    linarith only [hsum,hbd,hfd]
  exact (mul_le_mul hn hi (abs_nonneg _) (by positivity)).trans_eq (by ring)

end SteklovLean.Realization.Finite


