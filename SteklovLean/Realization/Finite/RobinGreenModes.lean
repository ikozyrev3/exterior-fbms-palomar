module

public import SteklovLean.Realization.Finite.RadialJacobi

@[expose] public section

/-! Exact Fourier-mode solutions for the Robin Green construction of §4.
The distributional Green identity and uniform kernel bounds are separate
obligations; no such conclusion is an input to these mode calculations. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Topology
namespace SteklovLean.Realization.Finite

/-- The literal separated Jacobi operator for angular frequency n. -/
def fourierJacobi (n : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ := radialJacobi f t - n ^ 2 * f t

/-- A single signed-frequency formula covers both exponential solutions. -/
def jacobiExponentialMode (a T t : ℝ) : ℝ := Real.exp (a * (t - T)) * (a - radialW t)

theorem jacobiExponentialMode_derivative (a T t : ℝ) :
    HasDerivAt (jacobiExponentialMode a T)
      (Real.exp (a * (t - T)) * (a * (a - radialW t) - (1 - radialW t ^ 2))) t := by
  have h := ((((hasDerivAt_id t).sub_const T).const_mul a).exp).mul
    ((hasDerivAt_const t a).sub (radialW_derivative t))
  change HasDerivAt (fun x => Real.exp (a * (x - T)) * (a - radialW x)) _ t
  convert h using 1 <;> (try rfl) <;>
    ((try simp only [id_eq, Pi.mul_apply, Pi.sub_apply, Pi.pow_apply]); ring)

theorem jacobiExponentialMode_derivative2 (a T t : ℝ) :
    HasDerivAt (deriv (jacobiExponentialMode a T))
      (Real.exp (a * (t - T)) * (a ^ 2 * (a - radialW t) -
        2 * a * (1 - radialW t ^ 2) + 2 * radialW t * (1 - radialW t ^ 2))) t := by
  have he : deriv (jacobiExponentialMode a T) = fun x =>
      Real.exp (a * (x - T)) * (a * (a - radialW x) - (1 - radialW x ^ 2)) :=
    funext (fun x => (jacobiExponentialMode_derivative a T x).deriv)
  rw [he]
  have h := ((((hasDerivAt_id t).sub_const T).const_mul a).exp).mul
    ((((hasDerivAt_const t a).sub (radialW_derivative t)).const_mul a).sub
      ((hasDerivAt_const t 1).sub ((radialW_derivative t).pow 2)))
  convert h using 1 <;> (try rfl) <;>
    ((try simp only [id_eq, Pi.mul_apply, Pi.sub_apply, Pi.pow_apply]); ring)

theorem jacobiExponentialMode_equation (a T t : ℝ) :
    fourierJacobi a (jacobiExponentialMode a T) t = 0 := by
  rw [fourierJacobi, radialJacobi, (jacobiExponentialMode_derivative2 a T t).deriv]
  rw [show 2 / Real.cosh t ^ 2 = 2 * (1 - radialW t ^ 2) by rw [radialW_potential]; ring]
  dsimp [jacobiExponentialMode]
  ring

/-- Exact Wronskian, including sign and shift normalization. -/
theorem jacobiExponentialMode_wronskian (a T t : ℝ) :
    jacobiExponentialMode a T t * deriv (jacobiExponentialMode (-a) T) t -
      deriv (jacobiExponentialMode a T) t * jacobiExponentialMode (-a) T t =
        2 * a * (a ^ 2 - 1) := by
  rw [(jacobiExponentialMode_derivative (-a) T t).deriv,
    (jacobiExponentialMode_derivative a T t).deriv]
  have he : Real.exp (a * (t - T)) * Real.exp (-a * (t - T)) = 1 := by
    rw [← Real.exp_add, show a * (t - T) + -a * (t - T) = 0 by ring, Real.exp_zero]
  dsimp [jacobiExponentialMode]
  calc
    _ = (Real.exp (a * (t - T)) * Real.exp (-a * (t - T))) *
        (2 * a * (a ^ 2 - 1)) := by ring
    _ = _ := by rw [he, one_mul]

/-- ν_n from the pinned source, with the actual criticality d=1-2c². -/
def greenModeNu (c : ℝ) (n : ℕ) : ℝ := (n : ℝ) ^ 2 + 2 * c * n - criticality c

def greenModeReflection (c : ℝ) (n : ℕ) : ℝ :=
  ((n : ℝ) ^ 2 - 2 * c * n - criticality c) / greenModeNu c n

/-- The actual y_n of equation (modes), not a supplied ODE solution. -/
def greenDecayingMode (c : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  -jacobiExponentialMode (-(n : ℝ)) (Real.artanh c) t

theorem greenDecayingMode_formula (c : ℝ) (n : ℕ) (t : ℝ) :
    greenDecayingMode c n t =
      Real.exp (-(n : ℝ) * (t - Real.artanh c)) * ((n : ℝ) + radialW t) := by
  dsimp [greenDecayingMode, jacobiExponentialMode]
  ring

theorem greenDecayingMode_derivative (c : ℝ) (n : ℕ) (t : ℝ) :
    HasDerivAt (greenDecayingMode c n)
      (Real.exp (-(n : ℝ) * (t - Real.artanh c)) *
        ((1 - radialW t ^ 2) - (n : ℝ) * ((n : ℝ) + radialW t))) t := by
  have h := (jacobiExponentialMode_derivative (-(n : ℝ)) (Real.artanh c) t).neg
  change HasDerivAt (fun x => -jacobiExponentialMode (-(n : ℝ)) (Real.artanh c) x) _ t
  convert h using 1 <;> (try rfl) <;>
    ((try simp only [id_eq, Pi.mul_apply, Pi.sub_apply, Pi.pow_apply]); ring)

theorem greenDecayingMode_equation (c : ℝ) (n : ℕ) (t : ℝ) :
    fourierJacobi (n : ℝ) (greenDecayingMode c n) t = 0 := by
  have h := jacobiExponentialMode_equation (-(n : ℝ)) (Real.artanh c) t
  dsimp [fourierJacobi, radialJacobi] at h ⊢
  change deriv (deriv (-jacobiExponentialMode (-(n : ℝ)) (Real.artanh c))) t +
    2 / Real.cosh t ^ 2 * (-jacobiExponentialMode (-(n : ℝ)) (Real.artanh c) t) -
    (n : ℝ) ^ 2 * (-jacobiExponentialMode (-(n : ℝ)) (Real.artanh c) t) = 0
  simp only [deriv.neg', deriv.fun_neg]
  nlinarith [h]

theorem greenDecayingMode_boundary {c : ℝ} (hc : 0 < c) (hc1 : c < 1) (n : ℕ) :
    greenDecayingMode c n (Real.artanh c) = (n : ℝ) + c := by
  rw [greenDecayingMode_formula, sub_self, mul_zero, Real.exp_zero, one_mul,
    radialW_boundary hc hc1]

theorem greenDecayingMode_robin {c : ℝ} (hc : 0 < c) (hc1 : c < 1) (n : ℕ) :
    radialRobin c (greenDecayingMode c n) = -greenModeNu c n := by
  rw [radialRobin, (greenDecayingMode_derivative c n _).deriv,
    greenDecayingMode_boundary hc hc1, radialW_boundary hc hc1]
  simp only [sub_self, mul_zero, Real.exp_zero, one_mul]
  dsimp [greenModeNu, criticality]
  ring

theorem greenModeNu_one (c : ℝ) : greenModeNu c 1 = 2 * c * (1 + c) := by
  dsimp [greenModeNu, criticality]
  norm_num
  ring

theorem greenModeNu_pos {c : ℝ} (hc : 0 < c) {n : ℕ} (hn : 1 ≤ n) :
    0 < greenModeNu c n := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hcn : 0 < c * (n : ℝ) := mul_pos hc (by linarith)
  dsimp [greenModeNu, criticality]
  nlinarith [sq_nonneg c, sq_nonneg ((n : ℝ) - 1)]

theorem greenModeNu_lower_bound {c : ℝ} (hc : 0 ≤ c) {n : ℕ} (hn : 1 ≤ n)
    (hd : criticality c ≤ 2 * c) : (n : ℝ) ^ 2 ≤ greenModeNu c n := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  dsimp [greenModeNu]
  nlinarith [mul_nonneg hc (sub_nonneg.mpr hn')]

theorem radialW_abs_le_one (t : ℝ) : |radialW t| ≤ 1 := by
  have hp : 0 < 1 - radialW t ^ 2 := by
    rw [radialW_potential]
    positivity
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg (radialW t + 1), sq_nonneg (radialW t - 1)]

/-- A literal global exponential bound, with no hidden t-dependent constant. -/
theorem greenDecayingMode_bound (c : ℝ) (n : ℕ) (t : ℝ) :
    |greenDecayingMode c n t| ≤
      Real.exp (-(n : ℝ) * (t - Real.artanh c)) * ((n : ℝ) + 1) := by
  rw [greenDecayingMode_formula, abs_mul, abs_of_pos (Real.exp_pos _)]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  calc
    |(n : ℝ) + radialW t| ≤ |(n : ℝ)| + |radialW t| := abs_add_le _ _
    _ ≤ (n : ℝ) + 1 := by
      rw [abs_of_nonneg (Nat.cast_nonneg n)]
      linarith [radialW_abs_le_one t]

/-- The actual source y_n tends to zero for every positive integer mode. -/
theorem greenDecayingMode_tendsto_zero (c : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    Tendsto (greenDecayingMode c n) atTop (𝓝 0) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hn)
  have hshift : Tendsto (fun t : ℝ => t - Real.artanh c) atTop atTop := by
    apply tendsto_atTop.2
    intro R
    filter_upwards [eventually_ge_atTop (R + Real.artanh c)] with t ht
    linarith
  have he : Tendsto (fun t : ℝ => Real.exp (-(n : ℝ) * (t - Real.artanh c))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp
      (hshift.const_mul_atTop_of_neg (neg_lt_zero.mpr hn'))
  apply squeeze_zero_norm
  · intro t
    simpa only [Real.norm_eq_abs] using greenDecayingMode_bound c n t
  · simpa only [zero_mul] using he.mul_const ((n : ℝ) + 1)

theorem greenModeNu_half_square {c : ℝ} (hc : 0 ≤ c) {n : ℕ} (hn : 2 ≤ n) :
    (n : ℝ) ^ 2 / 2 ≤ greenModeNu c n := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  dsimp [greenModeNu, criticality]
  nlinarith [sq_nonneg c, mul_nonneg hc (Nat.cast_nonneg n), sq_nonneg ((n : ℝ) - 2)]

theorem greenModeReflection_sub_one {c : ℝ} (hc : 0 < c) {n : ℕ} (hn : 1 ≤ n) :
    greenModeReflection c n - 1 = -(4 * c * (n : ℝ)) / greenModeNu c n := by
  dsimp [greenModeReflection]
  field_simp [ne_of_gt (greenModeNu_pos hc hn)]
  dsimp [greenModeNu]
  ring

/-- A numerical uniform version of κ_n=1+O(1/n), valid for all n≥2 and
all parameters in the actual source interval (0,1). -/
theorem greenModeReflection_bound {c : ℝ} (hc : 0 < c) (hc1 : c < 1)
    {n : ℕ} (hn : 2 ≤ n) : |greenModeReflection c n - 1| ≤ 8 / (n : ℝ) := by
  have hn1 : 1 ≤ n := by omega
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hn1)
  have hν := greenModeNu_pos hc hn1
  have hcn : 0 < 4 * c * (n : ℝ) := by positivity
  rw [greenModeReflection_sub_one hc hn1, abs_div,
    abs_of_neg (neg_lt_zero.mpr hcn), abs_of_pos hν]
  apply (div_le_div_iff₀ hν hnpos).mpr
  have hhalf := greenModeNu_half_square hc.le hn
  nlinarith [mul_nonneg (sub_nonneg.mpr hc1.le) (sq_nonneg (n : ℝ))]

end SteklovLean.Realization.Finite


