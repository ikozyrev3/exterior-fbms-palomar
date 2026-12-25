module

public import SteklovLean.Realization.Finite.FourierJacobiCalculus
public import SteklovLean.Realization.Finite.FourierJacobiWronskian

@[expose] public section

/-! The exceptional frequency-one solutions, constructed from literal
hyperbolic functions with the source normalization. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace SteklovLean.Realization.Finite

def radialSech (t : ℝ) : ℝ := 1 / Real.cosh t

theorem radialSech_derivative (t : ℝ) :
    HasDerivAt radialSech (-radialSech t * radialW t) t := by
  have h := (hasDerivAt_const t (1 : ℝ)).div (Real.hasDerivAt_cosh t) (Real.cosh_pos t).ne'
  change HasDerivAt (fun x => 1 / Real.cosh x) _ t
  convert h using 1 <;> (try rfl)
  dsimp only [radialSech, radialW]
  rw [Real.tanh_eq_sinh_div_cosh]
  field_simp
  ring

theorem radialSech_derivative2 (t : ℝ) :
    HasDerivAt (deriv radialSech) (radialSech t * (2 * radialW t ^ 2 - 1)) t := by
  have he : deriv radialSech = fun x => -radialSech x * radialW x :=
    funext (fun x => (radialSech_derivative x).deriv)
  rw [he]
  have h := ((radialSech_derivative t).neg).mul (radialW_derivative t)
  convert h using 1 <;> (try rfl)
  simp only [Pi.neg_apply]
  ring

theorem radialSech_equation (t : ℝ) : fourierJacobi 1 radialSech t = 0 := by
  rw [fourierJacobi, radialJacobi, (radialSech_derivative2 t).deriv]
  rw [show 2 / Real.cosh t ^ 2 = 2 * (1 - radialW t ^ 2) by rw [radialW_potential]; ring]
  ring

theorem radialSech_mul_sinh (t : ℝ) : radialSech t * Real.sinh t = radialW t := by
  dsimp only [radialSech, radialW]
  rw [Real.tanh_eq_sinh_div_cosh]
  ring

/-- The second independent frequency-one solution. -/
def firstModeGrowing (T t : ℝ) : ℝ := (t - T) * radialSech t + Real.sinh t

theorem firstModeGrowing_derivative (T t : ℝ) :
    HasDerivAt (firstModeGrowing T)
      (radialSech t - (t - T) * radialSech t * radialW t + Real.cosh t) t := by
  have h := ((((hasDerivAt_id t).sub_const T).mul (radialSech_derivative t)).add
    (Real.hasDerivAt_sinh t))
  change HasDerivAt (fun x => (x - T) * radialSech x + Real.sinh x) _ t
  convert h using 1 <;> (try rfl)
  simp only [id_eq, Pi.sub_apply, Pi.mul_apply]
  ring

theorem firstModeGrowing_derivative2 (T t : ℝ) :
    HasDerivAt (deriv (firstModeGrowing T))
      ((t - T) * radialSech t * (2 * radialW t ^ 2 - 1) -
        2 * radialSech t * radialW t + Real.sinh t) t := by
  have he : deriv (firstModeGrowing T) = fun x =>
      radialSech x - (x - T) * radialSech x * radialW x + Real.cosh x :=
    funext (fun x => (firstModeGrowing_derivative T x).deriv)
  rw [he]
  have h := ((radialSech_derivative t).sub
    ((((hasDerivAt_id t).sub_const T).mul (radialSech_derivative t)).mul
      (radialW_derivative t))).add (Real.hasDerivAt_cosh t)
  convert h using 1 <;> (try rfl)
  simp only [id_eq, Pi.sub_apply, Pi.mul_apply]
  ring

theorem firstModeGrowing_equation (T t : ℝ) :
    fourierJacobi 1 (firstModeGrowing T) t = 0 := by
  rw [fourierJacobi, radialJacobi, (firstModeGrowing_derivative2 T t).deriv]
  rw [show 2 / Real.cosh t ^ 2 = 2 * radialSech t ^ 2 by dsimp [radialSech]; ring]
  have hp : radialSech t ^ 2 = 1 - radialW t ^ 2 := by
    rw [radialW_potential]
    dsimp [radialSech]
    ring
  dsimp only [firstModeGrowing]
  calc
    _ = (t - T) * radialSech t * (2 * (radialW t ^ 2 + radialSech t ^ 2) - 2) +
        2 * radialSech t * (radialSech t * Real.sinh t - radialW t) := by ring
    _ = 0 := by rw [radialSech_mul_sinh, hp]; ring

/-- The literal source ỹ_1, expressed in a proved two-solution basis. -/
def greenFirstRobin (c t : ℝ) : ℝ :=
  Real.sqrt (1 - c ^ 2) * (radialSech t + c * firstModeGrowing (Real.artanh c) t)

theorem greenFirstRobin_source_formula (c t : ℝ) :
    greenFirstRobin c t = Real.sqrt (1 - c ^ 2) *
      ((1 + c * (t - Real.artanh c)) / Real.cosh t + c * Real.sinh t) := by
  dsimp only [greenFirstRobin, firstModeGrowing, radialSech]
  ring

theorem greenFirstRobin_derivative (c t : ℝ) :
    HasDerivAt (greenFirstRobin c)
      (Real.sqrt (1 - c ^ 2) * (deriv radialSech t +
        c * deriv (firstModeGrowing (Real.artanh c)) t)) t := by
  rw [(radialSech_derivative t).deriv, (firstModeGrowing_derivative _ t).deriv]
  exact ((radialSech_derivative t).add
    ((firstModeGrowing_derivative _ t).const_mul c)).const_mul _

theorem greenFirstRobin_equation (c t : ℝ) : fourierJacobi 1 (greenFirstRobin c) t = 0 := by
  change fourierJacobi 1 (fun x => Real.sqrt (1 - c ^ 2) *
    (radialSech x + c * firstModeGrowing (Real.artanh c) x)) t = 0
  rw [fourierJacobi_const_mul, fourierJacobi_add_const_mul _ _ _ _
    (fun x => (radialSech_derivative x).differentiableAt)
    (fun x => (firstModeGrowing_derivative _ x).differentiableAt)
    (fun x => (radialSech_derivative2 x).differentiableAt)
    (fun x => (firstModeGrowing_derivative2 _ x).differentiableAt),
    radialSech_equation, firstModeGrowing_equation, mul_zero, add_zero, mul_zero]

theorem radialSech_boundary {c : ℝ} (hc : 0 < c) (hc1 : c < 1) :
    radialSech (Real.artanh c) = Real.sqrt (1 - c ^ 2) := by
  rw [radialSech, Real.cosh_artanh ⟨by linarith, hc1⟩]
  simp

theorem greenFirstRobin_boundary {c : ℝ} (hc : 0 < c) (hc1 : c < 1) :
    greenFirstRobin c (Real.artanh c) = 1 := by
  have hm : c ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith, hc1⟩
  have hs : Real.sqrt (1 - c ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by nlinarith)).ne'
  have hsq := Real.sq_sqrt (show 0 ≤ 1 - c ^ 2 by nlinarith)
  simp only [greenFirstRobin, firstModeGrowing, sub_self, zero_mul, zero_add,
    radialSech_boundary hc hc1, Real.sinh_artanh hm]
  field_simp [hs]
  nlinarith

theorem greenFirstRobin_boundary_derivative {c : ℝ} (hc : 0 < c) (hc1 : c < 1) :
    deriv (greenFirstRobin c) (Real.artanh c) = c := by
  have hm : c ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith, hc1⟩
  have hs : Real.sqrt (1 - c ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by nlinarith)).ne'
  rw [(greenFirstRobin_derivative c _).deriv, (radialSech_derivative _).deriv,
    (firstModeGrowing_derivative _ _).deriv, radialSech_boundary hc hc1,
    radialW_boundary hc hc1, Real.cosh_artanh hm]
  simp only [sub_self, zero_mul, sub_zero]
  field_simp [hs]
  ring

theorem greenFirstRobin_robin {c : ℝ} (hc : 0 < c) (hc1 : c < 1) :
    radialRobin c (greenFirstRobin c) = 0 := by
  rw [radialRobin, greenFirstRobin_boundary_derivative hc hc1,
    greenFirstRobin_boundary hc hc1, mul_one, sub_self]

theorem greenFirstRobin_deriv_differentiable (c : ℝ) :
    Differentiable ℝ (deriv (greenFirstRobin c)) := by
  have he : deriv (greenFirstRobin c) = fun x =>
      Real.sqrt (1 - c ^ 2) * (deriv radialSech x +
        c * deriv (firstModeGrowing (Real.artanh c)) x) :=
    funext (fun x => (greenFirstRobin_derivative c x).deriv)
  rw [he]
  intro t
  exact ((radialSech_derivative2 t).differentiableAt.add
    ((firstModeGrowing_derivative2 _ t).differentiableAt.const_mul c)).const_mul _

/-- Source frequency-one normalization, including the exact Wronskian sign. -/
theorem greenFirstRobin_wronskian {c : ℝ} (hc : 0 < c) (hc1 : c < 1) (t : ℝ) :
    greenFirstRobin c t * deriv (greenDecayingMode c 1) t -
      deriv (greenFirstRobin c) t * greenDecayingMode c 1 t = -greenModeNu c 1 := by
  have hw := fourierJacobi_wronskian_constant 1 (greenFirstRobin c) (greenDecayingMode c 1)
    (fun x => (greenFirstRobin_derivative c x).differentiableAt)
    (fun x => (greenDecayingMode_derivative c 1 x).differentiableAt)
    (greenFirstRobin_deriv_differentiable c) (greenDecayingMode_deriv_differentiable c 1)
    (greenFirstRobin_equation c) (fun x => by simpa only [Nat.cast_one] using greenDecayingMode_equation c 1 x) t (Real.artanh c)
  rw [hw, greenFirstRobin_boundary hc hc1, greenFirstRobin_boundary_derivative hc hc1, one_mul]
  exact greenDecayingMode_robin hc hc1 1

end SteklovLean.Realization.Finite


