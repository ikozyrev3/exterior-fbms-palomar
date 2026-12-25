module

public import SteklovLean.Realization.Analytic.ArticleDoublingBoundaryPoleFieldLimit
public import SteklovLean.Realization.Analytic.BoundaryPoleLerch

@[expose] public section

/-! The boundary pole field `P_ϑ` of def:poles extends across the boundary circle `t = t₀`, away
from its pole, to a smooth function: with `α = c-ĉ`, `β = c+ĉ`, `z = exp(-(t-t₀)+iθ)`,
`P = w/(2d) - ((w-α) Re F_α(z) + (β-w) Re F_β(z))/(β-α)`. The extension solves `𝓛 P = 0` on its
whole domain and satisfies the Robin condition `∂ₜ P = c P` on `t = t₀` away from the pole. Here
`c = tanh t₀`, `ĉ = sech t₀`, `d = 1-2c²`, and `θ` is the angle relative to the pole. -/

noncomputable section
open scoped Topology
namespace Steklov.Realization.Analytic
open Set Filter Complex Neck

/-- `z = exp(-(t-a)+iθ)`. -/
def articlePoleVariable (a t θ : ℝ) : ℂ := cexp (((-(t - a) : ℝ) : ℂ) + (θ : ℂ) * I)

/-- `c - ĉ` and `c + ĉ`. -/
def articlePoleExponentLow (a : ℝ) : ℝ := Real.tanh a - (Real.cosh a)⁻¹
def articlePoleExponentHigh (a : ℝ) : ℝ := Real.tanh a + (Real.cosh a)⁻¹

/-- The extended pole field; `θ` is relative to the pole. -/
def articleBoundaryPoleExtension (a t θ : ℝ) : ℝ :=
  Real.tanh t / (2 * (1 - 2 * Real.tanh a ^ 2)) -
    ((Real.tanh t - articlePoleExponentLow a) *
        (articleLerch (articlePoleExponentLow a) (articlePoleVariable a t θ)).re +
      (articlePoleExponentHigh a - Real.tanh t) *
        (articleLerch (articlePoleExponentHigh a) (articlePoleVariable a t θ)).re) /
      (2 * (Real.cosh a)⁻¹)

/-- The domain of the extension. -/
def articlePoleDomain (a : ℝ) : Set (ℝ × ℝ) :=
  {p | articlePoleVariable a p.1 p.2 ∈ articleLerchDomain}

theorem articlePoleVariable_contDiff (a : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun p : ℝ × ℝ => articlePoleVariable a p.1 p.2) := by
  unfold articlePoleVariable
  refine Complex.contDiff_exp.comp (ContDiff.add ?_ (ContDiff.mul ?_ contDiff_const))
  · exact Complex.ofRealCLM.contDiff.comp (contDiff_fst.sub contDiff_const).neg
  · exact Complex.ofRealCLM.contDiff.comp contDiff_snd


theorem articlePoleVariable_norm (a t θ : ℝ) :
    ‖articlePoleVariable a t θ‖ = Real.exp (-(t - a)) := by
  simp [articlePoleVariable, Complex.norm_exp]


/-- Interior points `t > t₀` are in the domain. -/
theorem articlePoleDomain_interior {a t : ℝ} (h : a < t) (θ : ℝ) :
    (t, θ) ∈ articlePoleDomain a := by
  have h1 : ‖articlePoleVariable a t θ‖ < 1 := by
    rw [articlePoleVariable_norm]; exact Real.exp_lt_one_iff.mpr (by linarith)
  refine mem_slitPlane_iff.mpr (Or.inl ?_)
  rw [sub_re, one_re]
  linarith [(le_abs_self _).trans (abs_re_le_norm (articlePoleVariable a t θ))]

/-- Points of the edge other than the pole are in the domain. -/
theorem articlePoleDomain_edge {a θ : ℝ} (h : Real.cos θ ≠ 1) : (a, θ) ∈ articlePoleDomain a := by
  refine mem_slitPlane_iff.mpr (Or.inl ?_)
  change 0 < (1 - articlePoleVariable a a θ).re
  have e : (articlePoleVariable a a θ).re = Real.cos θ := by
    simp [articlePoleVariable, Complex.exp_ofReal_mul_I_re]
  rw [sub_re, one_re, e]
  linarith [lt_of_le_of_ne (Real.cos_le_one θ) h]

theorem exponents (a : ℝ) (ha : 0 < a) :
    -1 < articlePoleExponentLow a ∧ -1 < articlePoleExponentHigh a := by
  have h1 : 0 < Real.tanh a := by
    rw [Real.tanh_eq_sinh_div_cosh]; exact div_pos (Real.sinh_pos_iff.mpr ha) (Real.cosh_pos a)
  have h2 : (Real.cosh a)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_cosh a)
  have h3 : 0 < (Real.cosh a)⁻¹ := inv_pos.mpr (Real.cosh_pos a)
  constructor <;> simp only [articlePoleExponentLow, articlePoleExponentHigh] <;> linarith

/-- The extension is smooth on its domain. -/
theorem articleBoundaryPoleExtension_contDiffAt {a : ℝ} (ha : 0 < a) {p : ℝ × ℝ}
    (hp : p ∈ articlePoleDomain a) {n : WithTop ℕ∞} (hn : n ≤ ((⊤ : ℕ∞) : WithTop ℕ∞)) :
    ContDiffAt ℝ n (fun p : ℝ × ℝ => articleBoundaryPoleExtension a p.1 p.2) p := by
  refine ContDiffAt.of_le ?_ hn
  have hF : ∀ {α : ℝ}, -1 < α → ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun p : ℝ × ℝ => (articleLerch α (articlePoleVariable a p.1 p.2)).re) p := fun hα =>
    Complex.reCLM.contDiff.contDiffAt.comp p (((articleLerch_contDiffAt hα hp).restrict_scalars
      ℝ).comp p (articlePoleVariable_contDiff a).contDiffAt)
  have ht : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p : ℝ × ℝ => Real.tanh p.1) p := by
    have e : (fun p : ℝ × ℝ => Real.tanh p.1) = fun p => Real.sinh p.1 / Real.cosh p.1 := by
      funext p; exact Real.tanh_eq_sinh_div_cosh _
    rw [e]
    exact ((Real.contDiff_sinh.comp contDiff_fst).contDiffAt).div
      ((Real.contDiff_cosh.comp contDiff_fst).contDiffAt) (Real.cosh_pos _).ne'
  unfold articleBoundaryPoleExtension
  exact (ht.div_const _).sub ((((ht.sub contDiffAt_const).mul (hF (exponents a ha).1)).add
    ((contDiffAt_const.sub ht).mul (hF (exponents a ha).2))).div_const _)

/-! ### Derivatives -/


section
variable {a : ℝ}


/-- For `t > t₀` the extension is the Fourier series `P_ϑ` of def:poles. -/
theorem articleBoundaryPoleExtension_eq (ha : 0 < a) {t : ℝ} (ht : a < t) (θ : ℝ) :
    articleBoundaryPoleExtension a t θ =
      articleDoublingBoundaryPoleField (Real.tanh a) (1 - 2 * Real.tanh a ^ 2) a t
        (θ : AddCircle (2 * Real.pi)) := by
  obtain ⟨hα, hβ⟩ := exponents a ha
  set z := articlePoleVariable a t θ with hz
  have hz1 : ‖z‖ < 1 := by rw [articlePoleVariable_norm]; exact Real.exp_lt_one_iff.mpr (by linarith)
  have hs0 : (Real.cosh a)⁻¹ ≠ 0 := (inv_pos.mpr (Real.cosh_pos a)).ne'
  have hs : (Real.cosh a)⁻¹ ^ 2 = 1 - Real.tanh a ^ 2 := by
    have hc := (Real.cosh_pos a).ne'
    rw [Real.tanh_eq_sinh_div_cosh]
    field_simp
    linarith [Real.cosh_sq a]
  have hre : ∀ {α : ℝ}, -1 < α →
      HasSum (fun n : ℕ => (z ^ (n + 1)).re / ((n : ℝ) + 1 + α)) (articleLerch α z).re := by
    intro α hα
    have k := Complex.reCLM.hasSum (articleLerch_hasSum hα hz1)
    have e' : (fun n : ℕ => (z ^ (n + 1)).re / ((n : ℝ) + 1 + α)) =
        fun n : ℕ => (z ^ (n + 1) / ((n : ℂ) + 1 + α)).re := by
      funext n
      have e : (n : ℂ) + 1 + α = (((n : ℝ) + 1 + α : ℝ) : ℂ) := by push_cast; rfl
      rw [e, Complex.div_ofReal_re]
    rw [e']
    exact k
  have hzn : ∀ n : ℕ, (z ^ (n + 1)).re =
      Real.exp (-((n + 1 : ℕ) : ℝ) * (t - a)) * Real.cos (((n + 1 : ℕ) : ℝ) * θ) := fun n => by
    rw [hz, articlePoleVariable, ← Complex.exp_nat_mul]
    have e : ((n + 1 : ℕ) : ℂ) * (((-(t - a) : ℝ) : ℂ) + (θ : ℂ) * I) =
        ((-((n + 1 : ℕ) : ℝ) * (t - a) : ℝ) : ℂ) + ((((n + 1 : ℕ) : ℝ) * θ : ℝ) : ℂ) * I := by
      push_cast; ring
    rw [e, Complex.exp_add, ← Complex.ofReal_exp, re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  have hcos : ∀ n : ℕ, Holder.circleCosine (2 * Real.pi) ((n : ℤ) + 1)
      (θ : AddCircle (2 * Real.pi)) = Real.cos (((n + 1 : ℕ) : ℝ) * θ) := fun n => by
    rw [Holder.circleCosine, fourier_coe_apply]
    have e : 2 * (Real.pi : ℂ) * I * (((n : ℤ) + 1 : ℤ) : ℂ) * (θ : ℂ) / ((2 * Real.pi : ℝ) : ℂ) =
        ((((n + 1 : ℕ) : ℝ) * θ : ℝ) : ℂ) * I := by
      have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      push_cast
      field_simp
    rw [e, Complex.exp_ofReal_mul_I_re]
  have hsum := (((hre hα).mul_left (Real.tanh t - articlePoleExponentLow a)).add
    ((hre hβ).mul_left (articlePoleExponentHigh a - Real.tanh t))).div_const
      (2 * (Real.cosh a)⁻¹)
  have hterm : ∀ n : ℕ, articleDoublingBoundaryPoleMode (Real.tanh a)
      (1 - 2 * Real.tanh a ^ 2) a t n * Holder.circleCosine (2 * Real.pi) ((n : ℤ) + 1)
        (θ : AddCircle (2 * Real.pi)) =
      ((Real.tanh t - articlePoleExponentLow a) *
          ((z ^ (n + 1)).re / ((n : ℝ) + 1 + articlePoleExponentLow a)) +
        (articlePoleExponentHigh a - Real.tanh t) *
          ((z ^ (n + 1)).re / ((n : ℝ) + 1 + articlePoleExponentHigh a))) /
        (2 * (Real.cosh a)⁻¹) := fun n => by
    have hn := n.cast_nonneg (α := ℝ)
    have p1 : (n : ℝ) + 1 + articlePoleExponentLow a ≠ 0 := by linarith
    have p2 : (n : ℝ) + 1 + articlePoleExponentHigh a ≠ 0 := by linarith
    have hden : filledModeDenominator ((n + 1 : ℕ) : ℝ) (Real.tanh a) (1 - 2 * Real.tanh a ^ 2) =
        ((n : ℝ) + 1 + articlePoleExponentLow a) * ((n : ℝ) + 1 + articlePoleExponentHigh a) := by
      simp only [filledModeDenominator, articlePoleExponentLow, articlePoleExponentHigh]
      push_cast
      linear_combination hs
    rw [hcos, hzn]
    simp only [articleDoublingBoundaryPoleMode, zeroField]
    rw [hden]
    have e : articlePoleExponentHigh a = articlePoleExponentLow a + 2 * (Real.cosh a)⁻¹ := by
      simp only [articlePoleExponentLow, articlePoleExponentHigh]; ring
    rw [e] at p2 ⊢
    generalize Real.exp (-((n + 1 : ℕ) : ℝ) * (t - a)) = E
    generalize Real.cos (((n + 1 : ℕ) : ℝ) * θ) = K
    push_cast
    generalize (Real.cosh a)⁻¹ = s at hs0 p2 ⊢
    generalize articlePoleExponentLow a = α at p1 p2 ⊢
    field_simp
    ring
  rw [articleDoublingBoundaryPoleField, articleDoublingBoundaryPoleHigherSum, tsum_congr hterm,
    hsum.tsum_eq]
  rfl

end


end Steklov.Realization.Analytic
