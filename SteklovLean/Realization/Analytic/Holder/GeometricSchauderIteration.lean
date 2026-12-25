module

public import Mathlib.Tactic

@[expose] public section

/-! A quantitative absorption iteration with explicit terminal growth.
The growth hypothesis is needed: recurrence alone cannot discard the
terminal remainder. This lemma is independent of any geometric model. -/
noncomputable section
open scoped BigOperators Topology
namespace Steklov.Realization.Analytic.Holder
open Filter

theorem geometric_schauder_iteration_finite {q b C : ℝ}
    (hq : 0≤q) (hqb : q*b<1) (F : ℕ→ℝ)
    (hstep : ∀ n, F n≤q*F (n+1)+C*b^n) (n : ℕ) :
    F 0≤q^n*F n+(C/(1-q*b))*(1-(q*b)^n) := by
  let K : ℝ := C/(1-q*b)
  have hne : 1-q*b≠0 := by linarith
  have hC : C=K*(1-q*b) := by dsimp [K]; field_simp
  change F 0≤q^n*F n+K*(1-(q*b)^n)
  induction n with
  | zero => simp only [pow_zero,one_mul,sub_self,mul_zero,add_zero,le_refl]
  | succ n ih =>
    calc
      F 0≤q^n*F n+K*(1-(q*b)^n) := ih
      _ ≤ q^n*(q*F (n+1)+C*b^n)+K*(1-(q*b)^n) :=
        add_le_add (mul_le_mul_of_nonneg_left (hstep n) (pow_nonneg hq n)) le_rfl
      _ = _ := by rw [hC,pow_succ,pow_succ,mul_pow]; ring

theorem geometric_schauder_iteration {q b d C M : ℝ}
    (hq : 0≤q) (hb : 0≤b) (hd : 0≤d) (hC : 0≤C)
    (hqb : q*b<1) (hqd : q*d<1) (F : ℕ→ℝ)
    (hstep : ∀ n, F n≤q*F (n+1)+C*b^n)
    (hgrowth : ∀ n, F n≤M*d^n) : F 0≤C/(1-q*b) := by
  let K : ℝ := C/(1-q*b)
  have hK : 0≤K := by dsimp [K]; exact div_nonneg hC (by linarith)
  have hbound (n : ℕ) : F 0≤M*(q*d)^n+K := by
    have hf := geometric_schauder_iteration_finite hq hqb F hstep n
    have hg := mul_le_mul_of_nonneg_left (hgrowth n) (pow_nonneg hq n)
    have ht : K*(1-(q*b)^n)≤K := by
      nlinarith only [mul_nonneg hK (pow_nonneg (mul_nonneg hq hb) n)]
    have he : q^n*(M*d^n)=M*(q*d)^n := by rw [mul_pow]; ring
    rw [he] at hg
    exact hf.trans (add_le_add hg ht)
  have hlim : Tendsto (fun n : ℕ => M*(q*d)^n+K) atTop (𝓝 K) := by
    simpa only [mul_zero,zero_add] using
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (mul_nonneg hq hd) hqd).const_mul M).add_const K
  exact ge_of_tendsto hlim (Eventually.of_forall hbound)

end Steklov.Realization.Analytic.Holder
