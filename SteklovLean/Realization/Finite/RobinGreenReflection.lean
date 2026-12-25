module

public import SteklovLean.Realization.Finite.RobinGreenModes

@[expose] public section

/-! The reflection coefficient in §4 is forced by the actual Robin operator. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace SteklovLean.Realization.Finite

theorem jacobiExponentialMode_robin {c : ℝ} (hc : 0 < c) (hc1 : c < 1) (a : ℝ) :
    radialRobin c (jacobiExponentialMode a (Real.artanh c)) =
      a ^ 2 - 2 * c * a - criticality c := by
  rw [radialRobin, (jacobiExponentialMode_derivative a _ _).deriv]
  simp only [jacobiExponentialMode, sub_self, mul_zero, Real.exp_zero, one_mul,
    radialW_boundary hc hc1]
  dsimp [criticality]
  ring

/-- A boundary solution constructed from the actual growing and decaying
modes with the source reflection coefficient. -/
def greenRobinSolution (c : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  jacobiExponentialMode (n : ℝ) (Real.artanh c) t +
    greenModeReflection c n * greenDecayingMode c n t

theorem greenRobinSolution_derivative (c : ℝ) (n : ℕ) (t : ℝ) :
    HasDerivAt (greenRobinSolution c n)
      (deriv (jacobiExponentialMode (n : ℝ) (Real.artanh c)) t +
        greenModeReflection c n * deriv (greenDecayingMode c n) t) t := by
  rw [(jacobiExponentialMode_derivative (n : ℝ) _ _).deriv,
    (greenDecayingMode_derivative c n t).deriv]
  exact (jacobiExponentialMode_derivative (n : ℝ) _ _).add
    ((greenDecayingMode_derivative c n t).const_mul (greenModeReflection c n))

/-- The prescribed coefficient cancels the Robin residual exactly. -/
theorem greenRobinSolution_robin {c : ℝ} (hc : 0 < c) (hc1 : c < 1)
    {n : ℕ} (hn : 1 ≤ n) : radialRobin c (greenRobinSolution c n) = 0 := by
  have he : radialRobin c (greenRobinSolution c n) =
      radialRobin c (jacobiExponentialMode (n : ℝ) (Real.artanh c)) +
      greenModeReflection c n * radialRobin c (greenDecayingMode c n) := by
    rw [radialRobin, (greenRobinSolution_derivative c n _).deriv]
    dsimp only [radialRobin, greenRobinSolution]
    ring
  rw [he, jacobiExponentialMode_robin hc hc1, greenDecayingMode_robin hc hc1]
  dsimp [greenModeReflection]
  field_simp [ne_of_gt (greenModeNu_pos hc hn)]
  ring

/-- Exact Wronskian of the Robin-normalized solution and source decaying
mode, with the sign needed for the Green derivative jump. -/
theorem greenRobinSolution_wronskian (c : ℝ) (n : ℕ) (t : ℝ) :
    greenRobinSolution c n t * deriv (greenDecayingMode c n) t -
      deriv (greenRobinSolution c n) t * greenDecayingMode c n t =
        -2 * (n : ℝ) * ((n : ℝ) ^ 2 - 1) := by
  have hy : deriv (greenDecayingMode c n) t =
      -deriv (jacobiExponentialMode (-(n : ℝ)) (Real.artanh c)) t := by
    rw [(greenDecayingMode_derivative c n t).deriv,
      (jacobiExponentialMode_derivative (-(n : ℝ)) _ _).deriv]
    ring
  rw [(greenRobinSolution_derivative c n t).deriv]
  calc
    _ = -(jacobiExponentialMode (n : ℝ) (Real.artanh c) t *
        deriv (jacobiExponentialMode (-(n : ℝ)) (Real.artanh c)) t -
        deriv (jacobiExponentialMode (n : ℝ) (Real.artanh c)) t *
        jacobiExponentialMode (-(n : ℝ)) (Real.artanh c) t) := by
      rw [hy]
      dsimp only [greenRobinSolution, greenDecayingMode]
      ring
    _ = _ := by rw [jacobiExponentialMode_wronskian]; ring

theorem greenModeWronskian_ne_zero {n : ℕ} (hn : 2 ≤ n) :
    2 * (n : ℝ) * ((n : ℝ) ^ 2 - 1) ≠ 0 := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hs : (0 : ℝ) < (n : ℝ) ^ 2 - 1 := by nlinarith
  exact ne_of_gt (mul_pos (by linarith) hs)

end SteklovLean.Realization.Finite


