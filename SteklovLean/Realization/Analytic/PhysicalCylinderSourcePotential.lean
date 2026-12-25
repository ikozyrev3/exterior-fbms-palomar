module

public import SteklovLean.Realization.Analytic.PhysicalCylinderDistance
public import SteklovLean.Realization.Analytic.PhysicalShiftedLogPotential

@[expose] public section

/-! An original-source bound for the genuine cylinder logarithmic potential,
including angular wrapping and the explicit physical centre scale. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Set MeasureTheory

theorem physical_cylinder_log_source_potential_bound {α : ℝ≥0} (q : Source ℂ α)
    (hint : Integrable (fun z : ℂ => |values q z|) volume)
    {S : Set ℂ} (hS : MeasurableSet S) {R C N M k : ℝ}
    (hR : 0<R) (hC : 0≤C) (hN : 0≤N) (hk : 0<k) (hL : 3≤2*Real.pi*k)
    (hq : ∀ z, |values q z|≤(C/R)*N)
    (hzero : ∀ z∈S, 2≤‖z‖ → values q z=0)
    (hmass : (∫ z in S, |values q z| ∂volume)≤M)
    (base : ℝ×ℝ) (x : ℂ) (hx : ‖x‖≤2) :
    let K := physicalCylinderLogWeight k base (physicalCentreCylinderProjection k base x)
    let B := Real.pi*C*R*(3+|Real.log R|)*N+
      (1+|Real.log R|+Real.log (4+2*Real.pi*k))*M
    IntegrableOn (fun z => K z*|values q z|) S volume ∧
      (∫ z in S, K z*|values q z| ∂volume)≤3*B+(|Real.log k|+Real.log 2)*M := by
  let I := Finset.Icc (-1 : ℤ) 1
  let L := 2*Real.pi*k
  let K := physicalCylinderLogWeight k base (physicalCentreCylinderProjection k base x)
  let A := |Real.log k|+Real.log 2
  let T (n : ℤ) (z : ℂ) :=
    (1+|Real.log ‖x+(((n : ℝ)*L : ℝ) : ℂ)*Complex.I-z‖|)*|values q z|
  let B := Real.pi*C*R*(3+|Real.log R|)*N+(1+|Real.log R|+Real.log (4+L))*M
  have hA : 0≤A := by dsimp only [A]; positivity
  have hT (n : ℤ) (hn : n∈I) : IntegrableOn (T n) S volume ∧
      (∫ z in S, T n z ∂volume)≤B :=
    physical_neighbor_log_source_potential_bound q hint hS hR hC hN (by dsimp only [L]; linarith)
      hq hzero hmass x hx n hn
  have hiSum : IntegrableOn (fun z => ∑ n∈I, T n z) S volume :=
    integrable_finsetSum I (fun n hn => (hT n hn).1)
  have hiMass : IntegrableOn (fun z => |values q z|) S volume := hint.integrableOn
  have hiMaj := hiSum.add (hiMass.const_mul A)
  have hdom : ∀ z∈S, K z*|values q z|≤(∑ n∈I, T n z)+A*|values q z| := by
    intro z hz
    by_cases hzn : ‖z‖≤2
    · have hb := physicalCylinderLogWeight_three_lifts_le hk hL base x z hx hzn
      have hbq := mul_le_mul_of_nonneg_right hb (abs_nonneg (values q z))
      have hs : (∑ n∈I, |Real.log ‖x+(((n : ℝ)*L : ℝ) : ℂ)*Complex.I-z‖|)*|values q z|≤
          ∑ n∈I, T n z := by
        rw [Finset.sum_mul]
        apply Finset.sum_le_sum
        intro n hn
        dsimp only [T]
        nlinarith [abs_nonneg (values q z)]
      change K z≤_ at hb
      dsimp only [K,L,A] at *
      nlinarith
    · have hqz := hzero z hz (le_of_not_ge hzn)
      simp only [hqz,abs_zero,mul_zero,T,Finset.sum_const_zero,add_zero,le_refl]
  have hmeas : Measurable (fun z => K z*|values q z|) :=
    (measurable_physicalCylinderLogWeight k base _).mul (values q).continuous.abs.measurable
  have hif : IntegrableOn (fun z => K z*|values q z|) S volume := by
    apply hiMaj.mono' hmeas.aestronglyMeasurable
    filter_upwards [ae_restrict_mem hS] with z hz
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (physicalCylinderLogWeight_nonneg k base _ z)
      (abs_nonneg (values q z)))]
    exact hdom z hz
  have hInt := integral_mono_ae hif hiMaj (by
    filter_upwards [ae_restrict_mem hS] with z hz
    exact hdom z hz)
  simp only [Pi.add_apply] at hInt
  rw [integral_add hiSum (hiMass.const_mul A),integral_finsetSum I (fun n hn => (hT n hn).1),
    integral_const_mul] at hInt
  have hsum : (∑ n∈I, ∫ z in S, T n z ∂volume)≤3*B := by
    calc
      _ ≤ ∑ n∈I, B := Finset.sum_le_sum (fun n hn => (hT n hn).2)
      _ = _ := by rw [Finset.sum_const,show I.card=3 by decide]; simp only [nsmul_eq_mul,Nat.cast_ofNat]
  refine ⟨hif, hInt.trans ?_⟩
  exact add_le_add hsum (mul_le_mul_of_nonneg_left hmass hA)

end Steklov.Realization.Analytic
