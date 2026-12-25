module

public import SteklovLean.Realization.Analytic.ArticleDoublingFullGreenLimit
public import SteklovLean.Realization.Analytic.FilledGreenImageDecomposition

@[expose] public section

/-! Exact formula adapter for the full-centre pole field in §4 and its
zero-mode shift from §7.  The article subtracts `w(t_p) Υ/d` when defining
`I_p`; adding this homogeneous term back gives exactly `2π` times the literal
filled Green kernel.  The regular-value formula below is still at the explicit
Fourier-kernel level; identifying this kernel with the conjugated geometric
operator on the actual filled sheet remains a separate obligation.
-/

noncomputable section
namespace Steklov.Realization.Analytic
open Holder Neck MeasureTheory Set

/-- The full-centre interior pole field `I_p` from the article's Fourier
formula, with pole `(s, φ)` and observation point `(t, θ)`. -/
def articleFullInteriorPoleField (c d a t s : ℝ)
    (θ φ : AddCircle (2 * Real.pi)) : ℝ :=
  filledZeroGreen c d a t s - zeroField s * filledRadialField c d a t / d +
    2 * filledFirstGreen c a t s *
      circleCosine (2 * Real.pi) 1 (θ - φ) +
    2 * (∑' n : ℕ,
      filledHigherGreen ((n + 2 : ℕ) : ℝ) c d a t s *
        circleCosine (2 * Real.pi) (n + 2) (θ - φ))

/-- The full-centre pole formula after adding back the article's homogeneous
zero-mode term. Boundedness at the end is not asserted by this definition. -/
def articleFullBoundedPoleField (c d a t s : ℝ)
    (θ φ : AddCircle (2 * Real.pi)) : ℝ :=
  articleFullInteriorPoleField c d a t s θ φ +
    zeroField s * filledRadialField c d a t / d

/-- The source's pole-field formula plus its exact homogeneous normalization
is the raw (`2π`-scaled) full Green kernel. -/
theorem articleFullBoundedPoleField_eq_two_pi_filledFullGreenKernel
    (c d a t s : ℝ) (θ φ : AddCircle (2 * Real.pi)) :
    articleFullBoundedPoleField c d a t s θ φ =
      2 * Real.pi * filledFullGreenKernel c d a t s θ φ := by
  unfold articleFullBoundedPoleField articleFullInteriorPoleField
    filledFullGreenKernel
  field_simp [Real.pi_ne_zero]
  ring


/-- Away from the pole's vertical line, the normalized full pole field is
the direct logarithmic singularity plus the continuous regular part from the
filled kernel. -/
theorem articleFullBoundedPoleField_eq_log_singular_add_regularPart
    {c d a t s : ℝ} (hc : 1 / 2 ≤ c) (hc1 : c ≤ 1)
    (hd : d ≤ 1 / 2) (ht : a ≤ t) (hs : a ≤ s) (hts : t ≠ s)
    (θ φ : AddCircle (2 * Real.pi)) :
    articleFullBoundedPoleField c d a t s θ φ =
      filledGreenLogSingularOnCircle t s (θ - φ) +
        filledGreenLogRegularPartOnCircle c d a t s (θ - φ) := by
  rw [articleFullBoundedPoleField_eq_two_pi_filledFullGreenKernel]
  rw [filledFullGreenKernel_direct_reflected_log_decomposition_circle
    hc hc1 hd ht hs hts]
  rw [filledGreenLogRegularPartOnCircle_eq_reflected_singular_add_continuous ht hs]
  field_simp [Real.pi_ne_zero]
  ring

/-- The formula-level physical regular coefficient for the normalized
full-centre pole field: the conformal regular part with the diagonal physical
radius correction required by `eq:monopole`. -/
noncomputable def articleFullPhysicalRegularCoefficient (c d a t s : ℝ)
    (θ : AddCircle (2 * Real.pi))
    (diagonal : Prop) : ℝ := by
  classical
  exact filledGreenLogRegularPartOnCircle c d a t s θ -
    if diagonal then Real.log (filledDoublingScale d t) else 0

/-- On full centres this coefficient is exactly the candidate used in the
positive-genus Green-matrix limit. -/
theorem articleDoublingFullFullPhysicalCoefficient_eq_candidate
    {γ : ℕ}
    (data : Steklov.Realization.Analytic.Interface.ExactDoublingCentreOffsets
      (Fin γ))
    (angles : Steklov.Realization.Analytic.Interface.ExactDoublingFullCentreAngles γ)
    (d : ℝ) (i j : Fin γ) :
    articleFullPhysicalRegularCoefficient (filledDoublingC d) d
        (filledDoublingA d)
        (articleDoublingFullCentreHeight data d i)
        (articleDoublingFullCentreHeight data d j)
        (angles.angle d i - angles.angle d j) (i = j) =
      articleDoublingFullFullRegularConstant data angles d i j := by
  simp [articleFullPhysicalRegularCoefficient,
    articleDoublingFullFullRegularConstant]

end Steklov.Realization.Analytic
