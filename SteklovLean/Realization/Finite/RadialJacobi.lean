module

public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Tactic

@[expose] public section

/-! Explicit radial fields of Lemma `lem:radial` (source lines 388–409).
The operator below is the radial expression; its geometric identification is
part of the outstanding annulus lemma. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace SteklovLean.Realization.Finite

def criticality (c : ℝ) : ℝ := 1 - 2 * c ^ 2
def radialW (t : ℝ) : ℝ := Real.tanh t
def upsilon (c t : ℝ) : ℝ :=
  criticality c + (2 * c - criticality c * (t - Real.artanh c)) * radialW t

theorem radialW_derivative (t : ℝ) :
    HasDerivAt radialW (1 - radialW t ^ 2) t := by
  have h := (Real.hasDerivAt_sinh t).div (Real.hasDerivAt_cosh t) (ne_of_gt (Real.cosh_pos t))
  have he : (Real.cosh t * Real.cosh t - Real.sinh t * Real.sinh t) /
      Real.cosh t ^ 2 = 1 - radialW t ^ 2 := by
    dsimp [radialW]
    rw [Real.tanh_eq_sinh_div_cosh]
    field_simp
  rw [he] at h
  have hf : radialW = Real.sinh / Real.cosh := by
    funext x
    exact Real.tanh_eq_sinh_div_cosh x
  rw [← hf] at h
  exact h

theorem upsilon_derivative (c t : ℝ) :
    HasDerivAt (upsilon c)
      (-criticality c * radialW t +
        (2 * c - criticality c * (t - Real.artanh c)) * (1 - radialW t ^ 2)) t := by
  have h := (((hasDerivAt_const t (2 * c)).sub
    (((hasDerivAt_id t).sub_const (Real.artanh c)).const_mul (criticality c))).mul
    (radialW_derivative t)).const_add (criticality c)
  change HasDerivAt (fun x => criticality c +
    (2 * c - criticality c * (x - Real.artanh c)) * radialW x) _ t
  simpa [add_comm] using h


theorem radial_difference_identity (c t t' : ℝ) :
    upsilon c t * radialW t' - radialW t * upsilon c t' =
      criticality c * (radialW t' - radialW t + (t' - t) * radialW t * radialW t') := by
  dsimp [upsilon]
  ring

theorem radial_wronskian_w (c t : ℝ) :
    upsilon c t * deriv radialW t - deriv (upsilon c) t * radialW t = criticality c := by
  rw [(radialW_derivative t).deriv, (upsilon_derivative c t).deriv]
  dsimp [upsilon, criticality]
  ring


def radialRobin (c : ℝ) (f : ℝ → ℝ) : ℝ :=
  deriv f (Real.artanh c) - c * f (Real.artanh c)

theorem radialW_boundary {c : ℝ} (hc : 0 < c) (hc1 : c < 1) :
    radialW (Real.artanh c) = c :=
  Real.tanh_artanh ⟨by linarith, hc1⟩

theorem upsilon_boundary {c : ℝ} (hc : 0 < c) (hc1 : c < 1) :
    upsilon c (Real.artanh c) = 1 := by
  simp [upsilon, radialW_boundary hc hc1, criticality]
  ring


theorem upsilon_robin {c : ℝ} (hc : 0 < c) (hc1 : c < 1) :
    radialRobin c (upsilon c) = 0 := by
  rw [radialRobin, (upsilon_derivative c _).deriv, upsilon_boundary hc hc1,
    radialW_boundary hc hc1]
  dsimp [criticality]
  ring

/-- Positive derivative of tanh, also identifying 1-w² with sech². -/
theorem radialW_potential (t : ℝ) :
    1 - radialW t ^ 2 = 1 / Real.cosh t ^ 2 := by
  dsimp [radialW]
  rw [Real.tanh_eq_sinh_div_cosh]
  field_simp
  nlinarith [Real.cosh_sq_sub_sinh_sq t]

def radialJacobi (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  deriv (deriv f) t + (2 / Real.cosh t ^ 2) * f t

/-- General linear combination of the translation and dilation solutions. -/
def radialAffine (a b t : ℝ) : ℝ := a + (b - a * t) * radialW t

theorem radialAffine_derivative (a b t : ℝ) :
    HasDerivAt (radialAffine a b)
      (-a * radialW t + (b - a * t) * (1 - radialW t ^ 2)) t := by
  have h := (((hasDerivAt_const t b).sub ((hasDerivAt_id t).const_mul a)).mul
    (radialW_derivative t)).const_add a
  change HasDerivAt (fun x => a + (b - a * x) * radialW x) _ t
  simpa [add_comm] using h

theorem radialAffine_equation (a b t : ℝ) : radialJacobi (radialAffine a b) t = 0 := by
  have he : deriv (radialAffine a b) = fun x =>
      -a * radialW x + (b - a * x) * (1 - radialW x ^ 2) :=
    funext (fun x => (radialAffine_derivative a b x).deriv)
  have h := ((radialW_derivative t).const_mul (-a)).add
    (((hasDerivAt_const t b).sub ((hasDerivAt_id t).const_mul a)).mul
      ((hasDerivAt_const t 1).sub ((radialW_derivative t).pow 2)))
  change HasDerivAt (fun x => -a * radialW x +
    (b - a * x) * (1 - radialW x ^ 2)) _ t at h
  dsimp [radialJacobi]
  rw [he, h.deriv]
  rw [show 2 / Real.cosh t ^ 2 = 2 * (1 - radialW t ^ 2) by
    rw [radialW_potential]; ring]
  dsimp [radialAffine]
  ring

theorem radialW_equation (t : ℝ) : radialJacobi radialW t = 0 := by
  have he : radialAffine 0 1 = radialW := by
    funext x
    simp [radialAffine]
  rw [← he]
  exact radialAffine_equation 0 1 t

theorem upsilon_equation (c t : ℝ) : radialJacobi (upsilon c) t = 0 := by
  have he : upsilon c = radialAffine (criticality c) (2 * c + criticality c * Real.artanh c) := by
    funext x
    dsimp [upsilon, radialAffine]
    ring
  rw [he]
  exact radialAffine_equation _ _ t


theorem radialW_strictMono : StrictMono radialW := by
  apply strictMono_of_deriv_pos
  intro t
  rw [(radialW_derivative t).deriv, radialW_potential]
  exact one_div_pos.mpr (sq_pos_of_pos (Real.cosh_pos t))

theorem upsilon_derivative_pos {c t : ℝ} (hc : 0 < c) (hc1 : c < 1)
    (hd : criticality c < 0) (ht : Real.artanh c ≤ t) :
    0 < deriv (upsilon c) t := by
  have hw : 0 < radialW t := lt_of_lt_of_le hc
    (by simpa [radialW_boundary hc hc1] using radialW_strictMono.monotone ht)
  have hcoef : 0 < 2 * c - criticality c * (t - Real.artanh c) := by
    have := mul_nonpos_of_nonpos_of_nonneg hd.le (sub_nonneg.mpr ht)
    linarith
  rw [(upsilon_derivative c t).deriv]
  exact add_pos (mul_pos (neg_pos.mpr hd) hw)
    (mul_pos hcoef (by rw [radialW_potential]; positivity))

theorem upsilon_strictMonoOn {c : ℝ} (hc : 0 < c) (hc1 : c < 1)
    (hd : criticality c < 0) :
    StrictMonoOn (upsilon c) (Set.Ici (Real.artanh c)) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici _)
    (fun t _ => (upsilon_derivative c t).continuousAt.continuousWithinAt)
  intro t ht
  exact upsilon_derivative_pos hc hc1 hd (interior_subset ht)

theorem upsilon_ge_one {c t : ℝ} (hc : 0 < c) (hc1 : c < 1)
    (hd : criticality c < 0) (ht : Real.artanh c ≤ t) : 1 ≤ upsilon c t := by
  have h := (upsilon_strictMonoOn hc hc1 hd).monotoneOn
    (Set.self_mem_Ici) ht ht
  simpa [upsilon_boundary hc hc1] using h

end SteklovLean.Realization.Finite


