module

public import SteklovLean.Realization.Analytic.PhysicalCylinderDistance
public import SteklovLean.Realization.Analytic.PhysicalGlobalLogPotential

@[expose] public section

/-! Three angular lifts suffice for arbitrary REAL observation coordinate
when its imaginary coordinate is canonical. No bound on norm(x). -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Set MeasureTheory

theorem physical_shortest_shift_index_bound_canonical {k : ℝ} (hL : 3≤2*Real.pi*k)
    (x z : ℂ) (hx : |x.im|≤Real.pi*k) (hz : ‖z‖≤2) (n : ℤ)
    (hn : |(x+(((n : ℝ)*(2*Real.pi*k) : ℝ) : ℂ)*Complex.I).im-z.im|≤Real.pi*k) :
    n∈Finset.Icc (-1 : ℤ) 1 := by
  have ha : |x.im-z.im|≤Real.pi*k+2 := by
    have h := abs_sub x.im z.im
    linarith [Complex.abs_im_le_norm z]
  have hb : |(x.im-z.im)+(n : ℝ)*(2*Real.pi*k)|≤(2*Real.pi*k)/2 := by
    have he : (x+(((n : ℝ)*(2*Real.pi*k) : ℝ) : ℂ)*Complex.I).im-z.im=
        (x.im-z.im)+(n : ℝ)*(2*Real.pi*k) := by
      simp
      <;> ring
    rw [he] at hn
    convert hn using 1 <;> ring
  have hlo := (abs_le.mp ha).1
  have hhi := (abs_le.mp ha).2
  have hnl := (abs_le.mp hb).1
  have hnu := (abs_le.mp hb).2
  have hnup : (n : ℝ)<2 := by
    by_contra h
    have hh := mul_le_mul_of_nonneg_right (le_of_not_gt h) (by linarith : 0≤2*Real.pi*k)
    nlinarith
  have hnlo : (-2 : ℝ)<(n : ℝ) := by
    by_contra h
    have hh := mul_le_mul_of_nonneg_right (le_of_not_gt h) (by linarith : 0≤2*Real.pi*k)
    nlinarith
  have hu : n<2 := by exact_mod_cast hnup
  have hl : (-2 : ℤ)<n := by exact_mod_cast hnlo
  exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩

theorem physicalCylinderLogWeight_three_lifts_le_canonical {k : ℝ} (hk : 0<k)
    (hL : 3≤2*Real.pi*k) (base : ℝ×ℝ) (x z : ℂ) (hx : |x.im|≤Real.pi*k) (hz : ‖z‖≤2) :
    physicalCylinderLogWeight k base (physicalCentreCylinderProjection k base x) z≤
      (∑ n∈Finset.Icc (-1 : ℤ) 1,
        |Real.log ‖x+(((n : ℝ)*(2*Real.pi*k) : ℝ) : ℂ)*Complex.I-z‖|)+
      |Real.log k|+Real.log 2 := by
  obtain ⟨n,hn,hlog⟩ := exists_physicalCylinderLogWeight_shift_bound hk base x z
  have hmem := physical_shortest_shift_index_bound_canonical hL x z hx hz n hn
  have hsum : |Real.log ‖x+(((n : ℝ)*(2*Real.pi*k) : ℝ) : ℂ)*Complex.I-z‖|≤
      ∑ m∈Finset.Icc (-1 : ℤ) 1,
        |Real.log ‖x+(((m : ℝ)*(2*Real.pi*k) : ℝ) : ℂ)*Complex.I-z‖| :=
    Finset.single_le_sum (f := fun m : ℤ =>
      |Real.log ‖x+(((m : ℝ)*(2*Real.pi*k) : ℝ) : ℂ)*Complex.I-z‖|)
      (fun m hm => abs_nonneg _) hmem
  linarith


theorem physical_neighbor_log_source_potential_bound_global {α : ℝ≥0} (q : Source ℂ α)
    (hint : Integrable (fun z : ℂ => |values q z|) volume)
    {S : Set ℂ} (hS : MeasurableSet S) {R C N M L : ℝ}
    (hR : 0<R) (hC : 0≤C) (hN : 0≤N) (hL : 0≤L)
    (hq : ∀ z, |values q z|≤(C/R)*N)
    (hzero : ∀ z∈S, 2≤‖z‖ → values q z=0)
    (hmass : (∫ z in S, |values q z| ∂volume)≤M)
    (x : ℂ) (n : ℤ) (hn : n∈Finset.Icc (-1 : ℤ) 1) :
    let y := x+(((n : ℝ)*L : ℝ) : ℂ)*Complex.I
    IntegrableOn (fun z => (1+|Real.log ‖y-z‖|)*|values q z|) S volume ∧
      (∫ z in S, (1+|Real.log ‖y-z‖|)*|values q z| ∂volume)≤
        Real.pi*C*R*(3+|Real.log R|)*N+(1+|Real.log R|+Real.log (‖x‖+L+2))*M := by
  let y := x+(((n : ℝ)*L : ℝ) : ℂ)*Complex.I
  obtain ⟨hi,hb⟩ := physical_log_source_potential_bound_global q hint hS hR hC hN hq hzero hmass y
  have hM : 0≤M := (integral_nonneg (fun z => abs_nonneg (values q z))).trans hmass
  have hn1 : |(n : ℝ)|≤1 := by
    exact_mod_cast (abs_le.mpr (Finset.mem_Icc.mp hn) : |n|≤(1 : ℤ))
  have hy0 : ‖y‖≤‖x‖+L := by
    have ht := norm_add_le x ((((n : ℝ)*L : ℝ) : ℂ)*Complex.I)
    rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_nonneg hL] at ht
    exact ht.trans (add_le_add (le_refl ‖x‖) (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hn1 hL))
  have hlog := Real.log_le_log (by linarith [norm_nonneg y] : 0<‖y‖+2)
    (show ‖y‖+2≤‖x‖+L+2 by linarith)
  refine ⟨hi,hb.trans ?_⟩
  nlinarith [mul_le_mul_of_nonneg_right hlog hM]

end Steklov.Realization.Analytic
