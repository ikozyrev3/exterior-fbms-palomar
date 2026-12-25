module

public import Mathlib.Analysis.Calculus.Deriv.Abs
public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.NumberTheory.Harmonic.Bounds
public import Mathlib.NumberTheory.ZetaValues
public import Mathlib.RingTheory.RootsOfUnity.Lemmas
public import Mathlib.Topology.MetricSpace.HolderNorm
public import SteklovLean.Realization.Finite.BoundaryPoleTwoVariableModes

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000

/-- Imaginary part of the actual complex logarithmic Fourier series, with
strictly positive damping. -/
theorem hasSum_dampedSine_arg {h : ℝ} (hh : 0 < h) (φ : ℝ) :
    HasSum (fun k : ℕ => Real.exp (-(((k+1:ℕ):ℝ))*h) *
      Real.sin (((k+1:ℕ):ℝ)*φ) / (((k+1:ℕ):ℝ)))
      (-Complex.arg (1 - (Real.exp (-h) : ℂ) * Complex.exp ((φ:ℂ)*Complex.I))) := by
  let z : ℂ := (Real.exp (-h) : ℂ) * Complex.exp ((φ:ℂ)*Complex.I)
  have hz : ‖z‖ < 1 := by
    rw [show z = (Real.exp (-h) : ℂ) * Complex.exp ((φ:ℂ)*Complex.I) from rfl,
      norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),
      Complex.norm_exp_ofReal_mul_I,mul_one]
    exact Real.exp_lt_one_iff.mpr (neg_neg_of_pos hh)
  have hseries := Complex.hasSum_im (Complex.hasSum_taylorSeries_neg_log' hz)
  have heterm (k : ℕ) : (z^(k+1)/(k+1:ℂ)).im =
      Real.exp (-(((k+1:ℕ):ℝ))*h) * Real.sin (((k+1:ℕ):ℝ)*φ) / (((k+1:ℕ):ℝ)) := by
    rw [show (k+1:ℂ) = (((k+1:ℕ):ℝ):ℂ) by push_cast; rfl,Complex.div_ofReal_im]
    dsimp [z]
    rw [mul_pow,← Complex.exp_nat_mul]
    have he : (((k+1:ℕ):ℂ)) * ((φ:ℂ)*Complex.I) = (((((k+1:ℕ):ℝ)*φ):ℝ):ℂ)*Complex.I := by push_cast; ring
    rw [he,← Complex.ofReal_pow,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
      zero_mul,add_zero,Complex.exp_ofReal_mul_I_im,← Real.exp_nat_mul]
    congr 1
    ring
  have heval : (-Complex.log (1-z)).im = -Complex.arg (1-z) := by simp [Complex.log_im]
  rw [heval] at hseries
  rw [funext heterm] at hseries
  exact hseries

/-- The square-series angular derivative is exactly the principal argument
of the actual damped Fourier phase and is uniformly bounded by pi. -/
theorem boundaryDampedSquareSeries_angular_hasDerivAt {h : ℝ} (hh : 0 < h) (φ : ℝ) :
    HasDerivAt (boundaryDampedSquareSeries h)
      (Complex.arg (1 - (Real.exp (-h) : ℂ) * Complex.exp ((φ:ℂ)*Complex.I))) φ ∧
    |deriv (boundaryDampedSquareSeries h) φ| ≤ Real.pi := by
  let n : ℕ → ℝ := fun k => ((k+1:ℕ):ℝ)
  let f : ℕ → ℝ → ℝ := fun k t => Real.exp (-(n k)*h)*Real.cos ((n k)*t)/(n k)^2
  let f' : ℕ → ℝ → ℝ := fun k t => -Real.exp (-(n k)*h)*Real.sin ((n k)*t)/(n k)
  let u : ℕ → ℝ := fun k => Real.exp (-h*(n k))
  have hu : Summable u := by
    have hs := (Real.summable_exp_nat_mul_iff.mpr (neg_neg_of_pos hh)).comp_injective Nat.succ_injective
    have he : (fun k : ℕ => Real.exp (((k+1:ℕ):ℝ)*(-h))) = u := by
      funext k
      dsimp [u,n]
      congr 1
      ring
    simpa only [Function.comp_def,he] using hs
  have hd (k : ℕ) (t : ℝ) (_ : t ∈ (Set.univ : Set ℝ)) : HasDerivAt (f k) (f' k t) t := by
    have hn : n k ≠ 0 := by dsimp [n]; positivity
    have hi := ((hasDerivAt_id t).const_mul (n k)).cos
    have hh' := (hi.const_mul (Real.exp (-(n k)*h))).div_const ((n k)^2)
    convert hh' using 1 <;> simp only [f,f',id_eq] <;> try rfl
    field_simp
  have hb (k : ℕ) (t : ℝ) (_ : t ∈ (Set.univ : Set ℝ)) : ‖f' k t‖ ≤ u k := by
    have hn : 1 ≤ n k := by dsimp [n]; exact_mod_cast Nat.succ_le_succ (Nat.zero_le k)
    have hn0 : 0 < n k := by linarith
    change |-Real.exp (-(n k)*h)*Real.sin ((n k)*t)/(n k)| ≤ Real.exp (-h*(n k))
    rw [abs_div,abs_mul,abs_neg,abs_of_pos (Real.exp_pos _),abs_of_pos hn0]
    calc
      _ ≤ Real.exp (-(n k)*h)/(n k) := div_le_div_of_nonneg_right
        (mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_sin_le_one _)) hn0.le
      _ ≤ Real.exp (-(n k)*h) := div_le_self (Real.exp_pos _).le hn
      _ = _ := by congr 1; ring
  have hs : Summable (fun k => f k φ) :=
    (boundaryPole_twoVariable_series_summable (c := (1/2:ℝ)) (by norm_num) (by norm_num) hh.le φ).1
  have hf := hasDerivAt_tsum_of_isPreconnected hu isOpen_univ isPreconnected_univ hd hb
    (mem_univ φ) hs (mem_univ φ)
  have hsum : (∑' k, f' k φ) =
      Complex.arg (1 - (Real.exp (-h) : ℂ) * Complex.exp ((φ:ℂ)*Complex.I)) := by
    have hseries := (hasSum_dampedSine_arg hh φ).neg
    have he : (fun k => -(Real.exp (-(((k+1:ℕ):ℝ))*h) * Real.sin (((k+1:ℕ):ℝ)*φ) /
      (((k+1:ℕ):ℝ)))) = fun k => f' k φ := by
      funext k
      dsimp [f',n]
      ring
    rw [he] at hseries
    simpa using hseries.tsum_eq
  rw [hsum] at hf
  have he : (fun t => ∑' k, f k t) = boundaryDampedSquareSeries h := by
    funext t
    rfl
  rw [he] at hf
  exact ⟨hf,by rw [hf.deriv]; exact Complex.abs_arg_le_pi _⟩

/-- Joint derivative of the actual damped square series. Its radial entry
is the real logarithmic kernel and its angular entry is the principal
argument of the same phase. -/
theorem boundaryDampedSquareSeries_joint_hasFDerivAt {h φ : ℝ} (hh : 0 < h) :
    HasFDerivAt (fun q : ℝ × ℝ => boundaryDampedSquareSeries q.1 q.2)
      (dampedLogKernel h φ • ContinuousLinearMap.fst ℝ ℝ ℝ +
        Complex.arg (1-(Real.exp (-h):ℂ)*Complex.exp ((φ:ℂ)*Complex.I)) •
          ContinuousLinearMap.snd ℝ ℝ ℝ) (h,φ) := by
  let ε := h/2
  have hε : 0 < ε := by dsimp [ε]; linarith
  let n : ℕ → ℝ := fun k => ((k+1:ℕ):ℝ)
  let f : ℕ → ℝ × ℝ → ℝ := fun k q => Real.exp (-(n k)*q.1)*Real.cos ((n k)*q.2)/(n k)^2
  let R : ℕ → ℝ × ℝ → ℝ := fun k q => -Real.exp (-(n k)*q.1)*Real.cos ((n k)*q.2)/(n k)
  let A : ℕ → ℝ × ℝ → ℝ := fun k q => -Real.exp (-(n k)*q.1)*Real.sin ((n k)*q.2)/(n k)
  let G : ℕ → ℝ × ℝ → ((ℝ × ℝ) →L[ℝ] ℝ) := fun k q =>
    R k q • ContinuousLinearMap.fst ℝ ℝ ℝ + A k q • ContinuousLinearMap.snd ℝ ℝ ℝ
  let u : ℕ → ℝ := fun k => 2*Real.exp (-ε*(n k))
  have hu : Summable u := by
    have hs := (Real.summable_exp_nat_mul_iff.mpr (neg_neg_of_pos hε)).comp_injective Nat.succ_injective
    have he : (fun k : ℕ => Real.exp (((k+1:ℕ):ℝ)*(-ε))) = fun k => Real.exp (-ε*(n k)) := by
      funext k
      dsimp [n]
      congr 1
      ring
    have hs' : Summable (fun k : ℕ => Real.exp (((k+1:ℕ):ℝ)*(-ε))) := by
      simpa only [Function.comp_def] using hs
    rw [he] at hs'
    exact hs'.mul_left 2
  have hd (k : ℕ) (q : ℝ × ℝ) : HasFDerivAt (f k) (G k q) q := by
    have hn : n k ≠ 0 := by dsimp [n]; positivity
    have he := ((hasDerivAt_id q.1).const_mul (-(n k))).exp
    have ha := ((hasDerivAt_id q.2).const_mul (n k)).cos
    have hh' := ((he.comp_hasFDerivAt q (hasFDerivAt_fst (𝕜 := ℝ) (p := q))).mul
      (ha.comp_hasFDerivAt q (hasFDerivAt_snd (𝕜 := ℝ) (p := q)))).mul
        (hasFDerivAt_const ((n k)^2)⁻¹ q)
    convert hh' using 1
    · funext x
      rfl
    · apply ContinuousLinearMap.ext
      intro x
      simp only [G,R,A,Function.comp_apply,id_eq,add_apply,smul_apply,zero_apply,zero_mul,zero_add]
      field_simp [hn]
      ring_nf
      field_simp [hn]
  have hb (k : ℕ) (q : ℝ × ℝ) (hq : q ∈ Ioi ε ×ˢ (univ : Set ℝ)) : ‖G k q‖ ≤ u k := by
    have hn : 1 ≤ n k := by dsimp [n]; exact_mod_cast Nat.succ_le_succ (Nat.zero_le k)
    have hn0 : 0 < n k := by linarith
    have hexp : Real.exp (-(n k)*q.1) ≤ Real.exp (-ε*(n k)) := Real.exp_le_exp.mpr (by
      nlinarith [mul_nonneg hn0.le (sub_nonneg.mpr hq.1.le)])
    have hterm (v : ℝ) (hv : |v| ≤ 1) :
        |-Real.exp (-(n k)*q.1)*v/(n k)| ≤ Real.exp (-ε*(n k)) := by
      rw [abs_div,abs_mul,abs_neg,abs_of_pos (Real.exp_pos _),abs_of_pos hn0]
      calc
        _ ≤ Real.exp (-(n k)*q.1)/(n k) := div_le_div_of_nonneg_right
          (mul_le_of_le_one_right (Real.exp_pos _).le hv) hn0.le
        _ ≤ Real.exp (-(n k)*q.1) := div_le_self (Real.exp_pos _).le hn
        _ ≤ _ := hexp
    have hr : |R k q| ≤ Real.exp (-ε*(n k)) := hterm _ (Real.abs_cos_le_one _)
    have ha : |A k q| ≤ Real.exp (-ε*(n k)) := hterm _ (Real.abs_sin_le_one _)
    calc
      _ ≤ ‖R k q • ContinuousLinearMap.fst ℝ ℝ ℝ‖+
          ‖A k q • ContinuousLinearMap.snd ℝ ℝ ℝ‖ := norm_add_le _ _
      _ ≤ |R k q|+|A k q| := by
        simp only [norm_smul,Real.norm_eq_abs]
        exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) (ContinuousLinearMap.norm_fst_le ..))
          (mul_le_of_le_one_right (abs_nonneg _) (ContinuousLinearMap.norm_snd_le ..))
      _ ≤ u k := by dsimp [u]; linarith
  have hmem : (h,φ) ∈ Ioi ε ×ˢ (univ : Set ℝ) := ⟨by change ε < h; dsimp [ε]; linarith,mem_univ _⟩
  have hs : Summable (fun k => f k (h,φ)) :=
    (boundaryPole_twoVariable_series_summable (c := (1/2:ℝ)) (by norm_num) (by norm_num) hh.le φ).1
  have hj := hasFDerivAt_tsum_of_isPreconnected hu (isOpen_Ioi.prod isOpen_univ)
    ((convex_Ioi ε).isPreconnected.prod isPreconnected_univ) (fun k q _ => hd k q) hb hmem hs hmem
  have hR : HasSum (fun k => R k (h,φ)) (dampedLogKernel h φ) := hasSum_dampedCosine_log hh φ
  have hA : HasSum (fun k => A k (h,φ))
      (Complex.arg (1-(Real.exp (-h):ℂ)*Complex.exp ((φ:ℂ)*Complex.I))) := by
    have hh' := (hasSum_dampedSine_arg hh φ).neg
    convert hh' using 1 <;> simp only [A,n,neg_neg]
    funext k
    ring
  have hG : (∑' k, G k (h,φ)) =
      dampedLogKernel h φ • ContinuousLinearMap.fst ℝ ℝ ℝ +
        Complex.arg (1-(Real.exp (-h):ℂ)*Complex.exp ((φ:ℂ)*Complex.I)) •
          ContinuousLinearMap.snd ℝ ℝ ℝ := by
    dsimp only [G]
    rw [(hR.summable.smul_const _).tsum_add (hA.summable.smul_const _),
      hR.summable.tsum_smul_const,hA.summable.tsum_smul_const,hR.tsum_eq,hA.tsum_eq]
  have hf : (fun q : ℝ × ℝ => ∑' k, f k q) = fun q => boundaryDampedSquareSeries q.1 q.2 := by
    funext q
    rfl
  rw [hf,hG] at hj
  exact hj

/-- The norm of the actual joint square-series derivative is controlled
by the logarithmic kernel plus the universal angular bound. -/
theorem boundaryDampedSquareSeries_joint_gradient_bound {h φ : ℝ} (hh : 0 < h) :
    ‖fderiv ℝ (fun q : ℝ × ℝ => boundaryDampedSquareSeries q.1 q.2) (h,φ)‖ ≤
      |dampedLogKernel h φ| + Real.pi := by
  rw [(boundaryDampedSquareSeries_joint_hasFDerivAt hh).fderiv]
  calc
    _ ≤ ‖dampedLogKernel h φ • ContinuousLinearMap.fst ℝ ℝ ℝ‖ +
        ‖Complex.arg (1-(Real.exp (-h):ℂ)*Complex.exp ((φ:ℂ)*Complex.I)) •
          ContinuousLinearMap.snd ℝ ℝ ℝ‖ := norm_add_le _ _
    _ ≤ |dampedLogKernel h φ| +
        |Complex.arg (1-(Real.exp (-h):ℂ)*Complex.exp ((φ:ℂ)*Complex.I))| := by
      simp only [norm_smul,Real.norm_eq_abs]
      exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) (ContinuousLinearMap.norm_fst_le ..))
        (mul_le_of_le_one_right (abs_nonneg _) (ContinuousLinearMap.norm_snd_le ..))
    _ ≤ _ := add_le_add (le_refl _) (Complex.abs_arg_le_pi _)

end SteklovLean.Realization.Finite


