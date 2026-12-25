module

public import Mathlib.Analysis.Calculus.DerivativeTest
public import SteklovLean.Realization.Analytic.NeckHigherFinite

@[expose] public section

/-! # Sharp scalar higher-mode Dirichlet sup estimate
The compact-interval maximum argument yields |u|≤Q/(k²−2), uniformly in the
neck length. The local second-derivative test is proved, not assumed.
-/

open scoped Topology
noncomputable section
namespace Steklov.Realization.Analytic.Neck

theorem second_deriv_nonpos_of_localMax {f : ℝ → ℝ} {x : ℝ}
    (hf : IsLocalMax f x) (hc : ContinuousAt f x) : deriv (deriv f) x ≤ 0 := by
  by_contra hn
  have hpos : 0 < deriv (deriv f) x := by linarith
  have hmin := isLocalMin_of_deriv_deriv_pos hpos hf.deriv_eq_zero hc
  have heq : f =ᶠ[𝓝 x] (fun _ => f x) := by
    filter_upwards [hf, hmin] with y hmax hmin
    exact le_antisymm hmax hmin
  have hz : deriv (deriv f) x = 0 := by simpa using heq.deriv.deriv_eq
  linarith

theorem mode_zero_dirichlet_upper {k S Q : ℝ} (hk : 2 ≤ k) (hS : 0 < S) (hQ : 0 ≤ Q)
    {u q : ℝ → ℝ} (hu : ContDiff ℝ 2 u)
    (heq : ∀ t ∈ Set.Icc (-S) S, modeJacobi k u t = q t)
    (hq : ∀ t ∈ Set.Icc (-S) S, |q t| ≤ Q)
    (hleft : u (-S) = 0) (hright : u S = 0) :
    ∀ t ∈ Set.Icc (-S) S, u t ≤ Q / (k ^ 2 - 2) := by
  have hden : 0 < k ^ 2 - 2 := by nlinarith
  have hM : 0 ≤ Q / (k ^ 2 - 2) := div_nonneg hQ hden.le
  obtain ⟨c, hc, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.mpr (show -S ≤ S by linarith)) hu.continuous.continuousOn
  intro t ht
  by_contra hn
  have hval : Q / (k ^ 2 - 2) < u c := lt_of_lt_of_le (lt_of_not_ge hn) (hmax ht)
  have hcl : -S < c := by
    by_contra hn
    have he : c = -S := by linarith [hc.1]
    rw [he, hleft] at hval
    linarith
  have hcr : c < S := by
    by_contra hn
    have he : c = S := by linarith [hc.2]
    rw [he, hright] at hval
    linarith
  have hlocal := hmax.isLocalMax (Icc_mem_nhds hcl hcr)
  have hsecond := second_deriv_nonpos_of_localMax hlocal hu.continuous.continuousAt
  have hsource := (abs_le.mp (hq c hc)).1
  have hcoef := (le_abs_self (neckPotential c)).trans (abs_neckPotential_le c)
  have hpositive : 0 ≤ u c := by linarith
  have hmul := mul_nonneg (show 0 ≤ 1 - neckPotential c by linarith) hpositive
  have hlarge := (div_lt_iff₀ hden).mp hval
  have hode := heq c hc
  dsimp [modeJacobi] at hode
  nlinarith

theorem modeJacobi_neg (k : ℝ) {u : ℝ → ℝ} (hu : ContDiff ℝ 2 u) (t : ℝ) :
    modeJacobi k (fun x => -u x) t = -modeJacobi k u t := by
  have h := modeJacobi_sub k (u := fun _ => (0 : ℝ)) (v := u) contDiff_const hu t
  simpa [modeJacobi] using h

/-- The scalar sup estimate used for n≥2 in the proof of lem:neckpart. -/
theorem abs_mode_zero_dirichlet_le {k S Q : ℝ} (hk : 2 ≤ k) (hS : 0 < S) (hQ : 0 ≤ Q)
    {u q : ℝ → ℝ} (hu : ContDiff ℝ 2 u)
    (heq : ∀ t ∈ Set.Icc (-S) S, modeJacobi k u t = q t)
    (hq : ∀ t ∈ Set.Icc (-S) S, |q t| ≤ Q)
    (hleft : u (-S) = 0) (hright : u S = 0) :
    ∀ t ∈ Set.Icc (-S) S, |u t| ≤ Q / (k ^ 2 - 2) := by
  have hupper := mode_zero_dirichlet_upper hk hS hQ hu heq hq hleft hright
  have hlower := mode_zero_dirichlet_upper hk hS hQ hu.neg
    (q := fun x => -q x)
    (fun t ht => by rw [modeJacobi_neg k hu, heq t ht])
    (fun t ht => by simpa only [abs_neg] using hq t ht)
    (by simp only [hleft, neg_zero]) (by simp only [hright, neg_zero])
  intro t ht
  exact abs_le.mpr ⟨by linarith [hlower t ht], hupper t ht⟩

theorem abs_finiteModeSolution_zero_boundary_le {k S Q : ℝ} (hk : 2 ≤ k) (hS : 0 < S) (hQ : 0 ≤ Q)
    {q : Set.Icc (-S) S → ℝ} (hq : Continuous q) (hbound : ∀ t, |q t| ≤ Q)
    (t : Set.Icc (-S) S) : |finiteModeSolution k hS.le q 0 0 t| ≤ Q / (k ^ 2 - 2) := by
  apply abs_mode_zero_dirichlet_le hk hS hQ (contDiff_two_finiteModeSolution hk hS.le hq 0 0)
    (q := extendNeckSource hS.le q)
    (fun x hx => (finiteModeSolution_equation hk hS.le hq 0 0 ⟨x, hx⟩).trans
      (extendNeckSource_on_neck hS.le q ⟨x, hx⟩).symm)
    (fun x _ => abs_extendNeckSource_le hS.le hbound x)
    (finiteModeSolution_left hk hS q 0 0) (finiteModeSolution_right hk hS q 0 0) t t.property

/-- A second-derivative bound with no neck-length or frequency loss. -/
theorem abs_second_deriv_mode_zero_dirichlet_le {k S Q : ℝ}
    (hk : 2 ≤ k) (hS : 0 < S) (hQ : 0 ≤ Q)
    {u q : ℝ → ℝ} (hu : ContDiff ℝ 2 u)
    (heq : ∀ t ∈ Set.Icc (-S) S, modeJacobi k u t = q t)
    (hq : ∀ t ∈ Set.Icc (-S) S, |q t| ≤ Q)
    (hleft : u (-S) = 0) (hright : u S = 0) :
    ∀ t ∈ Set.Icc (-S) S, |deriv (deriv u) t| ≤ 3 * Q := by
  intro t ht
  have hsup := abs_mode_zero_dirichlet_le hk hS hQ hu heq hq hleft hright t ht
  have hden : 0 < k ^ 2 - 2 := by nlinarith
  have hcoef : |k ^ 2 - 2 * neckPotential t| ≤ k ^ 2 := by
    rw [abs_of_pos (modeCoercivePotential_pos hk t)]
    linarith [neckPotential_nonneg t]
  have hm := mul_le_mul hcoef hsup (abs_nonneg _) (sq_nonneg k)
  have hratio : k ^ 2 * (Q / (k ^ 2 - 2)) ≤ 2 * Q := by
    rw [← mul_div_assoc]
    apply (div_le_iff₀ hden).2
    nlinarith [mul_nonneg hQ (show 0 ≤ k ^ 2 - 4 by nlinarith)]
  have hode := heq t ht
  dsimp [modeJacobi] at hode
  have hd : deriv (deriv u) t = q t + (k ^ 2 - 2 * neckPotential t) * u t := by linarith
  rw [hd]
  have htri := abs_add_le (q t) ((k ^ 2 - 2 * neckPotential t) * u t)
  rw [abs_mul] at htri
  linarith [hq t ht]


end Steklov.Realization.Analytic.Neck
