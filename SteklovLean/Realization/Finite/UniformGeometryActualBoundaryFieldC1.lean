module

public import SteklovLean.Realization.Finite.UniformGeometryBoundaryFiniteJets

@[expose] public section

/-! A C1 estimate for the actual finite boundary-pole contribution, expressed
through native half-cylinder evaluation rather than only its Fourier pullback.
The coordinate lift is local to the true physical half-cylinder; below its
boundary it is set to zero only to make a total function on the coordinate
plane. -/

noncomputable section
open Filter Set
open scoped Topology BigOperators
namespace SteklovLean.Realization.Finite
open FraserSargentProperEmbedding (HalfCylinder)

/-- The actual weighted boundary-pole sum on its native moving half-cylinder,
written in target coordinates relative to the finite-doubling height. The
real-angle coordinate is sent to its genuine quotient-circle point. -/
def finiteDoublingBoundaryPoleSumLift {J : Type*} [Fintype J]
    (d : ℝ) (v : J → AddCircle (2 * Real.pi)) (w : J → ℝ)
    (x : ℝ × ℝ) : ℝ := by
  classical
  exact if h : Real.artanh (realizationCriticalParameter d) ≤
      realizationCriticalHeight d + x.1 then
    ∑ j, w j * boundaryCylinderPoleFieldExtension
      (realizationCriticalParameter d) (v j)
      ⟨⟨realizationCriticalHeight d + x.1, h⟩, (x.2 : AddCircle (2 * Real.pi))⟩
  else 0


/-- Pointwise identity between the moving boundary chart sum and the original
totalized boundary extensions on the native half-cylinder. The chart target
floor is explicit; above the physical boundary this is an exact adapter, not
a separately chosen Fourier model. -/
theorem finiteDoublingBoundaryPoleSumLift_eq_native_extensions
    {J : Type*} [Fintype J] {d : ℝ}
    (v : J → AddCircle (2 * Real.pi)) (w : J → ℝ) (x : ℝ × ℝ)
    (hfar : Real.artanh (realizationCriticalParameter d) + 1 <
      realizationCriticalHeight d + x.1) :
    finiteDoublingBoundaryPoleSumLift d v w x =
      ∑ j, w j * boundaryCylinderPoleFieldExtension
        (realizationCriticalParameter d) (v j)
        (⟨⟨realizationCriticalHeight d + x.1,
          (by linarith [hfar] :
            Real.artanh (realizationCriticalParameter d) ≤
              realizationCriticalHeight d+x.1)⟩,
          (x.2 : AddCircle (2 * Real.pi))⟩ :
          HalfCylinder (Real.artanh (realizationCriticalParameter d))) := by
  let c := realizationCriticalParameter d
  let T := realizationCriticalHeight d
  let beta : J → ℝ := fun j => Real.Angle.toReal (v j : Real.Angle)
  have hrep (j : J) : (beta j : AddCircle (2 * Real.pi)) = v j :=
    Real.Angle.coe_toReal (v j : Real.Angle)
  have hnative := finiteBoundaryTwoAnglePolePullbackSum_eq_native_extensions
    (d := d) (x := x.1) (theta := x.2) v beta w hrep (by
      simpa [c, T] using hfar)
  have hphysical : Real.artanh c < T + x.1 := by
    dsimp [c, T] at hfar ⊢
    linarith
  rw [finiteDoublingBoundaryPoleSumLift,
    dite_eq_left (le_of_lt hphysical)]

/-- Every finite-order Frechet jet of the actual weighted boundary-pole sum
on the native moving half-cylinder obeys the same compact-window bound.
The real-angle lift is used only through its exact quotient-circle identity,
so this controls the original boundary fields and not a separately chosen
Fourier model. -/
theorem eventually_finiteDoublingBoundaryPoleSumLift_iteratedFDeriv_bound
    (n : ℕ) {J : Type*} [Fintype J] {K : Set (ℝ × ℝ)} (hK : IsCompact K) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℝ in 𝓝[>] 0,
      d < 1 / 2 ∧
      ∀ v : J → AddCircle (2 * Real.pi), ∀ w : J → ℝ, ∀ x ∈ K,
        ‖iteratedFDeriv ℝ n (finiteDoublingBoundaryPoleSumLift d v w) x‖ ≤
          (C / d) * (∑ j, |w j|) := by
  obtain ⟨C, hC, hjet⟩ :=
    finiteBoundaryTwoAnglePolePullbackSum_joint_allOrders_critical_compact_bound
      (J := J) n (hK.image continuous_fst)
  obtain ⟨B, hB⟩ := hK.bddAbove_image
    (continuous_abs.comp continuous_fst).continuousOn
  let M : ℝ := max B 0
  have hM : 0 ≤ M := le_max_right _ _
  have hlog : ∀ᶠ d : ℝ in 𝓝[>] (0 : ℝ),
      M + 3 ≤ 10 * Real.log (1 / d) := by
    filter_upwards [Real.tendsto_log_nhdsGT_zero.eventually_le_atBot (-(M + 3) / 10)]
      with d hd
    rw [one_div, Real.log_inv]
    linarith
  have hhalf : ∀ᶠ d : ℝ in 𝓝[>] (0 : ℝ), d < 1 / 2 :=
    (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 2)).filter_mono
      nhdsWithin_le_nhds
  refine ⟨C, hC, ?_⟩
  filter_upwards [hjet, hlog, hhalf, self_mem_nhdsWithin]
    with d hjetD hlogD hdhalf hdpos
  refine ⟨hdhalf, ?_⟩
  intro v w x hx
  have hxb : |x.1| ≤ M := by
    dsimp [M]
    exact (hB (mem_image_of_mem (fun y : ℝ × ℝ => |y.1|) hx)).trans
      (le_max_left _ _)
  let c := realizationCriticalParameter d
  let T := realizationCriticalHeight d
  have hd : 0 < d := by simpa using hdpos
  have hdmem : d ∈ Ioo (0 : ℝ) 1 := ⟨hd, by linarith [hdhalf]⟩
  have hfar : Real.artanh c + 1 < T + x.1 := by
    dsimp [T, realizationCriticalHeight]
    have hxlow : -M ≤ x.1 := (abs_le.mp hxb).1
    linarith [hlogD]
  let beta : J → ℝ := fun j => Real.Angle.toReal (v j : Real.Angle)
  have hrep (j : J) : (beta j : AddCircle (2 * Real.pi)) = v j :=
    Real.Angle.coe_toReal (v j : Real.Angle)
  have hlocal : finiteDoublingBoundaryPoleSumLift d v w =ᶠ[𝓝 x]
      finiteBoundaryTwoAnglePolePullbackSum d v beta w := by
    have hnear : {y : ℝ × ℝ | Real.artanh c + 1 < T + y.1} ∈ 𝓝 x :=
      (isOpen_Ioi.preimage (continuous_const.add continuous_fst)).mem_nhds hfar
    filter_upwards [hnear] with y hy
    have hnative := finiteBoundaryTwoAnglePolePullbackSum_eq_native_extensions
      (d := d) (x := y.1) (theta := y.2) v beta w hrep
      (by simpa [c, T] using hy)
    have hyphysical : Real.artanh c < T + y.1 := by linarith [hy]
    rw [finiteDoublingBoundaryPoleSumLift,
      dite_eq_left (le_of_lt hyphysical)]
    simpa [c, T] using hnative.symm
  have hjetEq := (hlocal.iteratedFDeriv ℝ n).eq_of_nhds
  rw [hjetEq]
  exact hjetD v beta w hrep x.1 (mem_image_of_mem Prod.fst hx) x.2

end SteklovLean.Realization.Finite


