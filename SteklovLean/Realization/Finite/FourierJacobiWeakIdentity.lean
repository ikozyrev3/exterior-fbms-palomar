module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import SteklovLean.Realization.Finite.RobinGreenModes

@[expose] public section

/-! Genuine finite-interval weak identities obtained by integration of the
actual Lagrange flux. Unit jumps alone are not defined to mean a weak PDE. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Topology MeasureTheory
open scoped Interval
open scoped ContDiff
namespace SteklovLean.Realization.Finite

theorem fourierJacobi_continuous (a : ℝ) {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    Continuous (fourierJacobi a φ) := by
  have hdφ := (contDiff_infty_iff_deriv.mp hφ).2
  have hddφ := (contDiff_infty_iff_deriv.mp hdφ).2
  have hpot : Continuous (fun t : ℝ => 2 / Real.cosh t ^ 2) :=
    continuous_const.div (Real.continuous_cosh.pow 2) (fun t => pow_ne_zero _ (Real.cosh_pos t).ne')
  exact (hddφ.continuous.add (hpot.mul hφ.continuous)).sub (continuous_const.mul hφ.continuous)

/-- Integrating the ACTUAL differential operator gives the boundary
Lagrange flux when f is a homogeneous solution. -/
theorem fourierJacobi_lagrange_integral (a : ℝ) {f φ : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hφ : ContDiff ℝ ∞ φ)
    (hODE : ∀ t, fourierJacobi a f t = 0) (l r : ℝ) :
    (∫ t in l..r, f t * fourierJacobi a φ t) =
      (f r * deriv φ r - deriv f r * φ r) -
        (f l * deriv φ l - deriv f l * φ l) := by
  have hdf := (contDiff_infty_iff_deriv.mp hf).2
  have hdφ := (contDiff_infty_iff_deriv.mp hφ).2
  have hflux (t : ℝ) : HasDerivAt (fun x => f x * deriv φ x - deriv f x * φ x)
      (f t * fourierJacobi a φ t) t := by
    have h : HasDerivAt (fun x => f x * deriv φ x - deriv f x * φ x)
        ((deriv f t * deriv φ t + f t * deriv (deriv φ) t) -
          (deriv (deriv f) t * φ t + deriv f t * deriv φ t)) t :=
      (((contDiff_infty_iff_deriv.mp hf).1 t).hasDerivAt.mul
        ((contDiff_infty_iff_deriv.mp hdφ).1 t).hasDerivAt).sub
        (((contDiff_infty_iff_deriv.mp hdf).1 t).hasDerivAt.mul
          ((contDiff_infty_iff_deriv.mp hφ).1 t).hasDerivAt)
    apply h.congr_deriv
    have he := hODE t
    dsimp only [fourierJacobi, radialJacobi] at he ⊢
    linear_combination -(φ t) * he
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hflux t)
    ((hf.continuous.mul (fourierJacobi_continuous a hφ)).intervalIntegrable l r)

/-- The sum of the two ordinary integrals gives evaluation at the pole.
This conclusion is PROVED by FTC, continuity and the unit derivative jump. -/
theorem fourierJacobi_split_weak_integral (a : ℝ) {L R φ : ℝ → ℝ}
    (hL : ContDiff ℝ ∞ L) (hR : ContDiff ℝ ∞ R) (hφ : ContDiff ℝ ∞ φ)
    (hLODE : ∀ t, fourierJacobi a L t = 0) (hRODE : ∀ t, fourierJacobi a R t = 0)
    (l s r : ℝ) (hc : L s = R s) (hj : deriv R s - deriv L s = 1)
    (hφl : φ l = 0) (hφr : φ r = 0) (hdφl : deriv φ l = 0) (hdφr : deriv φ r = 0) :
    (∫ t in l..s, L t * fourierJacobi a φ t) +
      (∫ t in s..r, R t * fourierJacobi a φ t) = φ s := by
  rw [fourierJacobi_lagrange_integral a hL hφ hLODE,
    fourierJacobi_lagrange_integral a hR hφ hRODE,
    hφl, hφr, hdφl, hdφr]
  rw [hc]
  linear_combination (φ s) * hj

/-- A continuous kernel with the proved smooth branches and actual unit
trace jump satisfies the genuine finite-interval weak evaluation identity. -/
theorem fourierJacobi_patched_weak_integral (a : ℝ) {K L R φ : ℝ → ℝ}
    (hK : Continuous K) (hL : ContDiff ℝ ∞ L) (hR : ContDiff ℝ ∞ R) (hφ : ContDiff ℝ ∞ φ)
    (hLODE : ∀ t, fourierJacobi a L t = 0) (hRODE : ∀ t, fourierJacobi a R t = 0)
    {l s r : ℝ} (hl : l ≤ s) (hr : s ≤ r)
    (hleft : ∀ t, t ≤ s → K t = L t) (hright : ∀ t, s ≤ t → K t = R t)
    (hj : derivWithin K (Ici s) s - derivWithin K (Iic s) s = 1)
    (hφl : φ l = 0) (hφr : φ r = 0) (hdφl : deriv φ l = 0) (hdφr : deriv φ r = 0) :
    (∫ t in l..r, K t * fourierJacobi a φ t) = φ s := by
  have hc : L s = R s := (hleft s le_rfl).symm.trans (hright s le_rfl)
  have hdL := (((contDiff_infty_iff_deriv.mp hL).1 s).hasDerivAt.hasDerivWithinAt
    (s := Iic s)).congr (fun t ht => hleft t ht) (hleft s le_rfl)
  have hdR := (((contDiff_infty_iff_deriv.mp hR).1 s).hasDerivAt.hasDerivWithinAt
    (s := Ici s)).congr (fun t ht => hright t ht) (hright s le_rfl)
  have hj' : deriv R s - deriv L s = 1 := by
    rw [← hdR.derivWithin (uniqueDiffWithinAt_Ici s),
      ← hdL.derivWithin (uniqueDiffWithinAt_Iic s)]
    exact hj
  have hkl : (∫ t in l..s, K t * fourierJacobi a φ t) =
      ∫ t in l..s, L t * fourierJacobi a φ t := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hl] at ht
    change K t * fourierJacobi a φ t = L t * fourierJacobi a φ t
    rw [hleft t ht.2]
  have hkr : (∫ t in s..r, K t * fourierJacobi a φ t) =
      ∫ t in s..r, R t * fourierJacobi a φ t := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hr] at ht
    change K t * fourierJacobi a φ t = R t * fourierJacobi a φ t
    rw [hright t ht.1]
  have hI (b d : ℝ) : IntervalIntegrable (fun t => K t * fourierJacobi a φ t) volume b d :=
    (hK.mul (fourierJacobi_continuous a hφ)).intervalIntegrable b d
  calc
    _ = (∫ t in l..s, K t * fourierJacobi a φ t) + (∫ t in s..r, K t * fourierJacobi a φ t) :=
      (intervalIntegral.integral_add_adjacent_intervals (hI l s) (hI s r)).symm
    _ = (∫ t in l..s, L t * fourierJacobi a φ t) + (∫ t in s..r, R t * fourierJacobi a φ t) := by
      rw [hkl, hkr]
    _ = φ s := fourierJacobi_split_weak_integral a hL hR hφ hLODE hRODE
      l s r hc hj' hφl hφr hdφl hdφr

end SteklovLean.Realization.Finite


