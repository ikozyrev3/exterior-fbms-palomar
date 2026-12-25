module

public import SteklovLean.Realization.Finite.DoublingFieldRegularization
public import SteklovLean.Realization.Finite.NativeTwoPointCoordinates

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology
namespace SteklovLean.Realization.Finite
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 200000

/-- The literal seven source groups (varsigma, background, omega, kappa,
x, theta, vartheta), in a standard finite-dimensional product space.
Circle angles are real local lifts; their original quotients are retained
by the native-data constructor below. No geometric conclusion is data. -/
abbrev FiniteDoublingCoordinates (I J : Type*) :=
  ℝ × ℝ × (I → ℝ) × (J → ℝ) × (I → ℝ) × (I → ℝ) × (J → ℝ)

variable {I J : Type*}
def doublingVarsigma (y : FiniteDoublingCoordinates I J) : ℝ := y.1
def doublingBackground (y : FiniteDoublingCoordinates I J) : ℝ := y.2.1
def doublingFullWeight (y : FiniteDoublingCoordinates I J) : I → ℝ := y.2.2.1
def doublingBoundaryWeight (y : FiniteDoublingCoordinates I J) : J → ℝ := y.2.2.2.1
def doublingOffset (y : FiniteDoublingCoordinates I J) : I → ℝ := y.2.2.2.2.1
def doublingAngle (y : FiniteDoublingCoordinates I J) : I → ℝ := y.2.2.2.2.2.1
def doublingBoundaryAngle (y : FiniteDoublingCoordinates I J) : J → ℝ := y.2.2.2.2.2.2

/-- The source complex point z_i, BEFORE the common critical height shift. -/
def doublingComplexPoint (y : FiniteDoublingCoordinates I J) (i : I) : ℂ :=
  Complex.exp ((doublingOffset y i : ℂ)+(doublingAngle y i : ℂ)*Complex.I)

/-- Original native source data with EXACT critical parameter and moving
heights. The only dependent input certifies the ORIGINAL strict carrier. -/
def criticalFiniteDoublingData (d : ℝ) (y : FiniteDoublingCoordinates I J)
    (hdom : ∀ i, Real.artanh (realizationCriticalParameter d) < realizationCriticalHeight d+doublingOffset y i) :
    FiniteDoublingData (realizationCriticalParameter d) I J where
  fullPole i := ⟨(⟨realizationCriticalHeight d+doublingOffset y i,(hdom i).le⟩,
    (doublingAngle y i : AddCircle (2*Real.pi))),hdom i⟩
  boundaryAngle j := (doublingBoundaryAngle y j : AddCircle (2*Real.pi))
  fullWeight := doublingFullWeight y
  boundaryWeight := doublingBoundaryWeight y
  background := doublingBackground y

/-- Exact original positions and original angle carriers; no clipped height
or different cylinder is silently used by the coordinate specialization. -/
theorem criticalFiniteDoublingData_full_coordinates (d : ℝ) (y : FiniteDoublingCoordinates I J)
    (hdom : ∀ i, Real.artanh (realizationCriticalParameter d) < realizationCriticalHeight d+doublingOffset y i)
    (i : I) :
    (((criticalFiniteDoublingData d y hdom).fullPole i).1.1 : ℝ) = realizationCriticalHeight d+doublingOffset y i ∧
    ((criticalFiniteDoublingData d y hdom).fullPole i).1.2 = (doublingAngle y i : AddCircle (2*Real.pi)) := ⟨rfl,rfl⟩

/-- The article's ORIGINAL complex separation proves injectivity of the
ACTUAL native moving centres, at all admissible source heights. -/
theorem criticalFiniteDoublingData_full_injective (d : ℝ) (y : FiniteDoublingCoordinates I J)
    (hdom : ∀ i, Real.artanh (realizationCriticalParameter d) < realizationCriticalHeight d+doublingOffset y i)
    (hsep : Function.Injective (doublingComplexPoint y)) :
    Function.Injective (fun i => ((criticalFiniteDoublingData d y hdom).fullPole i).1) := by
  intro i i' he
  apply hsep
  by_contra hne
  have hs := (twoAngleComplexPoints_ne_iff_relative (doublingOffset y i) (doublingOffset y i')
    (doublingAngle y i) (doublingAngle y i')).mp hne
  have hr : realizationCriticalHeight d+doublingOffset y i = realizationCriticalHeight d+doublingOffset y i' :=
    congrArg (fun p => (p.1 : ℝ)) he
  have hx : doublingOffset y i = doublingOffset y i' := by linarith
  have ha : (doublingAngle y i : AddCircle (2*Real.pi)) = (doublingAngle y i' : AddCircle (2*Real.pi)) :=
    congrArg Prod.snd he
  rcases (cylinderComplexPoint_ne_iff_native_separation _ _ _).mp hs with h | h
  · exact h hx
  · apply h
    change ((doublingAngle y i-doublingAngle y i' : ℝ) : AddCircle (2*Real.pi)) = 0
    rw [AddCircle.coe_sub,ha,sub_self]


variable [Fintype I] [Fintype J]

/-- Each ORIGINAL height offset is controlled by the canonical product norm,
so compact neighborhoods control ALL centres simultaneously. -/
theorem doublingOffset_abs_le_norm (y : FiniteDoublingCoordinates I J) (i : I) :
    |doublingOffset y i| ≤ ‖y‖ := by
  calc
    _ = ‖doublingOffset y i‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖y.2.2.2.2.1‖ := norm_le_pi_norm _ i
    _ ≤ ‖y.2.2.2.2‖ := norm_fst_le _
    _ ≤ ‖y.2.2.2‖ := norm_snd_le _
    _ ≤ ‖y.2.2‖ := norm_snd_le _
    _ ≤ ‖y.2‖ := norm_snd_le _
    _ ≤ ‖y‖ := norm_snd_le _

/-- Actual eventual far-tail membership, simultaneously for EVERY coordinate
in ANY compact finite-data set and EVERY original full centre. -/
theorem criticalDoublingCoordinates_eventually_far {K : Set (FiniteDoublingCoordinates I J)}
    (hK : IsCompact K) :
    ∀ᶠ d : ℝ in 𝓝[>] (0 : ℝ), ∀ y ∈ K, ∀ i,
      Real.artanh (realizationCriticalParameter d)+1 < realizationCriticalHeight d+doublingOffset y i := by
  obtain ⟨M,hM⟩ := hK.bddAbove_image continuous_norm.continuousOn
  obtain ⟨C,hC,hgeometry⟩ := selfForceR1_allOrders_critical_eventually_uniform_bound 0
  filter_upwards [hgeometry (max M 0) (le_max_right _ _)] with d hd
  intro y hy i
  have hx : |doublingOffset y i| ≤ max M 0 :=
    (doublingOffset_abs_le_norm y i).trans ((hM (mem_image_of_mem _ hy)).trans (le_max_left _ _))
  exact (hd _ hx).1


end SteklovLean.Realization.Finite


