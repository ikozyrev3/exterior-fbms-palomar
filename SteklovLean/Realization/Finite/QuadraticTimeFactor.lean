module

public import Mathlib.Analysis.Calculus.TaylorIntegral
public import SteklovLean.Realization.Finite.SmoothIntervalAverage

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
open Set MeasureTheory
open scoped ContDiff Topology
namespace SteklovLean.Realization.Finite
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- The integral coefficient of the second time derivative. -/
def quadraticTimeCoefficient (f : E × ℝ → F) (p : E × ℝ) : F :=
  ∫ s in Icc (0 : ℝ) 1, (1-s) •
    ((fderiv ℝ (fderiv ℝ f) (p.1,s*p.2)) (0,1)) (0,1)

/-- Smoothness of the integral coefficient follows on every product
neighborhood where all the rescaled times are defined. -/
theorem quadraticTimeCoefficient_smooth
    {W D : Set (E × ℝ)} {V : Set ℝ} (hW : IsOpen W) (hD : IsOpen D)
    (hV : IsOpen V) (hIV : Icc (0 : ℝ) 1 ⊆ V)
    (hm : ∀ p ∈ D, ∀ s ∈ V, (p.1,s*p.2) ∈ W)
    {f : E × ℝ → F} (hf : ContDiffOn ℝ ∞ f W) :
    ContDiffOn ℝ ∞ (quadraticTimeCoefficient f) D := by
  let g := fun z : (E × ℝ) × ℝ => (z.1.1,z.2*z.1.2)
  have hg : ContDiffOn ℝ ∞ g (D ×ˢ V) := by dsimp [g]; fun_prop
  have hgW : MapsTo g (D ×ˢ V) W := fun z hz => hm z.1 hz.1 z.2 hz.2
  have h1 : ContDiffOn ℝ ∞ (fderiv ℝ f) W := hf.fderiv_of_isOpen hW (by simp)
  have hh : ContDiffOn ℝ ∞ (fderiv ℝ (fderiv ℝ f)) W := h1.fderiv_of_isOpen hW (by simp)
  have hcomp := hh.comp hg hgW
  have hterm : ContDiffOn ℝ ∞ (fun z : (E × ℝ) × ℝ =>
      (1-z.2) • ((fderiv ℝ (fderiv ℝ f) (g z)) (0,1)) (0,1)) (D ×ˢ V) :=
    (contDiffOn_const.sub (by fun_prop : ContDiffOn ℝ ∞ (fun z : (E × ℝ) × ℝ => z.2) _)).smul
      ((hcomp.clm_apply contDiffOn_const).clm_apply contDiffOn_const)
  exact intervalAverage_contDiffOn hD hV hIV hterm

omit [FiniteDimensional ℝ E] in
/-- The second joint derivative evaluated in the time direction twice. -/
theorem iteratedFDeriv_two_time (f : E × ℝ → F) (p : E × ℝ) (t : ℝ) :
    (iteratedFDeriv ℝ 2 f p) (fun _ => (0,t)) =
      t^2 • (((fderiv ℝ (fderiv ℝ f) p) (0,1)) (0,1)) := by
  rw [iteratedFDeriv_succ_apply_right, iteratedFDeriv_one_apply]
  have he : (0,t) = t • ((0,1) : E × ℝ) := by simp
  rw [he]
  have hi : (Fin.init (fun _ : Fin 2 => t • ((0,1) : E × ℝ))) =
      (fun _ : Fin 1 => t • ((0,1) : E × ℝ)) := rfl
  rw [hi, map_smul]
  simp only [smul_apply]
  change t • ((fderiv ℝ (fderiv ℝ f) p) (t • (0,1))) (0,1) = _
  simp only [map_smul, smul_apply, smul_smul, pow_two]

omit [FiniteDimensional ℝ E] in
/-- Exact quadratic time factorization on the original flow domain. -/
theorem quadraticTimeCoefficient_eq
    {W : Set (E × ℝ)} (hW : IsOpen W) {f : E × ℝ → F}
    (hf : ContDiffOn ℝ ∞ f W) (q : E) (t : ℝ)
    (hm : ∀ s ∈ Icc (0 : ℝ) 1, (q,s*t) ∈ W) :
    f (q,t) - f (q,0) - (fderiv ℝ f (q,0)) (0,t) =
      t^2 • quadraticTimeCoefficient f (q,t) := by
  have hp (s : ℝ) : ((q,0) : E × ℝ) + s • (0,t) = (q,s*t) := by simp
  have hd (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      ContDiffAt ℝ (1+1) f (((q,0) : E × ℝ) + s • (0,t)) := by
    rw [hp]
    exact (hf.contDiffAt (hW.mem_nhds (hm s hs))).of_le (by simp)
  have hh := map_add_eq_sum_add_integral_iteratedFDeriv (n := 1) hd
  have hsum : (∑ k ∈ Finset.range (1+1), (k.factorial : ℝ)⁻¹ •
      (iteratedFDeriv ℝ k f (q,0)) (fun _ => ((0,t) : E × ℝ))) =
      f (q,0) + (fderiv ℝ f (q,0)) (0,t) := by
    simp [Finset.sum_range_succ, iteratedFDeriv_one_apply]
  have hi : (∫ s in (0:ℝ)..1, (1-s)^1 •
      (iteratedFDeriv ℝ (1+1) f (((q,0) : E × ℝ) + s • (0,t))) (fun _ => (0,t))) =
      t^2 • quadraticTimeCoefficient f (q,t) := by
    rw [intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1),
      ← integral_Icc_eq_integral_Ioc]
    unfold quadraticTimeCoefficient
    rw [← integral_smul]
    apply setIntegral_congr_fun measurableSet_Icc
    intro s hs
    dsimp only [Prod.fst, Prod.snd]
    rw [hp, pow_one, iteratedFDeriv_two_time]
    simp only [smul_smul]
    rw [mul_comm]
  simp only [show ((q,0) : E × ℝ) + (0,t) = (q,t) by simp, hsum,
    Nat.factorial_one, Nat.cast_one, inv_one, one_smul] at hh
  rw [hi] at hh
  rw [hh]
  abel

end SteklovLean.Realization.Finite
