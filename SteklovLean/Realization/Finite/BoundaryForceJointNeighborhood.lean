module

public import SteklovLean.Realization.Finite.BoundaryForceKernelFrechetRate

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology BigOperators
namespace SteklovLean.Realization.Finite
set_option backward.isDefEq.respectTransparency false

/-- Actual original native boundary force coefficient error, before weights
and division by the observation waist. Source and target are both variables. -/
def doublingBoundaryPairForceError {I J : Type*} (d : ℝ) (j k : J)
    (y : FiniteDoublingCoordinates I J) : ℝ :=
  deriv (fun phi : ℝ => boundaryCylinderPoleFieldExtension (realizationCriticalParameter d)
    (doublingBoundaryAngle y k : AddCircle (2*Real.pi))
    (boundaryCylinderPoint (realizationCriticalParameter d)
      ((doublingBoundaryAngle y j : AddCircle (2*Real.pi))+(phi : AddCircle (2*Real.pi))))) 0-
    deriv boundaryStarKernel (doublingBoundaryAngle y j-doublingBoundaryAngle y k)

/-- Native separation alone supplies a FIXED open original-coordinate
neighborhood for every joint derivative order of one actual coefficient. -/
theorem doublingBoundaryPairForceError_open_allOrders_rate
    {I J : Type*} [Fintype I] [Fintype J] (j k : J)
    (y0 : FiniteDoublingCoordinates I J)
    (hne : (doublingBoundaryAngle y0 j : AddCircle (2*Real.pi)) ≠
      (doublingBoundaryAngle y0 k : AddCircle (2*Real.pi))) :
    ∃ U : Set (FiniteDoublingCoordinates I J), IsOpen U ∧ y0 ∈ U ∧
      ∀ n : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℝ in 𝓝[>] 0,
        ∀ x ∈ U, ‖iteratedFDeriv ℝ n (doublingBoundaryPairForceError d j k) x‖ ≤ C*d := by
  obtain ⟨theta,ht,he⟩ := angle_exists_positive_representative
    ((doublingBoundaryAngle y0 j : Real.Angle)-(doublingBoundaryAngle y0 k : Real.Angle))
    (sub_ne_zero.mpr hne)
  let a := theta-(doublingBoundaryAngle y0 j-doublingBoundaryAngle y0 k)
  have ha : (a : AddCircle (2*Real.pi)) = 0 := by
    change (a : Real.Angle) = 0
    dsimp [a]
    simp only [he,sub_self]
  let lo := theta/2
  let hi := (theta+2*Real.pi)/2
  let U : Set (FiniteDoublingCoordinates I J) :=
    {x | a+(doublingBoundaryAngle x j-doublingBoundaryAngle x k) ∈ Ioo lo hi}
  have hopen : IsOpen U := isOpen_Ioo.preimage (by
    unfold doublingBoundaryAngle; fun_prop)
  have hpoint : y0 ∈ U := by
    change a+(doublingBoundaryAngle y0 j-doublingBoundaryAngle y0 k) ∈ Ioo lo hi
    dsimp [a,lo,hi]
    constructor <;> linarith [ht.1,ht.2]
  have hsub : Icc lo hi ⊆ Ioo (0 : ℝ) (2*Real.pi) := by
    intro t htm
    dsimp [lo,hi] at htm
    constructor <;> linarith [ht.1,ht.2,htm.1,htm.2]
  refine ⟨U,hopen,hpoint,?_⟩
  intro n
  obtain ⟨C,hC,hbound⟩ := criticalBoundaryOtherSourceForce_originalCoordinates_allOrders_source_rate
    (I := I) j k a ha n isCompact_Icc hsub
  refine ⟨C,hC,?_⟩
  filter_upwards [hbound] with d hd
  intro x hx
  exact hd x ⟨hx.1.le,hx.2.le⟩

/-- A SINGLE fixed open neighborhood supports ALL pairs and ALL joint
Frechet orders of the actual native coefficient errors. The only geometric
input is native injectivity at the basepoint. Constants may depend on order. -/
theorem doublingBoundaryPairForces_open_allOrders_rate
    {I J : Type*} [Fintype I] [Fintype J]
    (y0 : FiniteDoublingCoordinates I J)
    (hinj : Function.Injective (fun j => (doublingBoundaryAngle y0 j : AddCircle (2*Real.pi)))) :
    ∃ U : Set (FiniteDoublingCoordinates I J), IsOpen U ∧ y0 ∈ U ∧
      ∀ n : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℝ in 𝓝[>] 0,
        ∀ x ∈ U, ∀ j k : J, j ≠ k →
          ‖iteratedFDeriv ℝ n (doublingBoundaryPairForceError d j k) x‖ ≤ C*d := by
  classical
  let P := {p : J × J // p.1 ≠ p.2}
  have hp : ∀ p : P, ∃ U : Set (FiniteDoublingCoordinates I J), IsOpen U ∧ y0 ∈ U ∧
      ∀ n : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℝ in 𝓝[>] 0,
        ∀ x ∈ U, ‖iteratedFDeriv ℝ n (doublingBoundaryPairForceError d p.1.1 p.1.2) x‖ ≤ C*d := by
    intro p
    exact doublingBoundaryPairForceError_open_allOrders_rate _ _ y0 (fun h => p.2 (hinj h))
  choose U hU hy0 hr using hp
  refine ⟨⋂ p : P, U p,isOpen_iInter_of_finite hU,mem_iInter.mpr hy0,?_⟩
  intro n
  choose C hC hb using (fun p : P => hr p n)
  have hsum : 0 ≤ ∑ p : P, C p := Finset.sum_nonneg (fun p _ => (hC p).le)
  refine ⟨(∑ p : P, C p)+1,by linarith,?_⟩
  filter_upwards [Filter.eventually_all.mpr hb,self_mem_nhdsWithin] with d hd hdpos
  intro x hx j k hjk
  let p : P := ⟨(j,k),hjk⟩
  have hh := hd p x (mem_iInter.mp hx p)
  have hle : C p ≤ ∑ q : P, C q := Finset.single_le_sum
    (fun q _ => (hC q).le) (Finset.mem_univ p)
  exact hh.trans (mul_le_mul_of_nonneg_right (by linarith) (show 0 ≤ d from le_of_lt hdpos))


end SteklovLean.Realization.Finite


