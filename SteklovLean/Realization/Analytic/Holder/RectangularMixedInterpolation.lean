module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

/-! Mixed derivative interpolation using a forward rectangle. The radial
edge may lie on a closed half-line boundary; no reflected extension is used. -/
namespace Steklov.Realization.Analytic.Holder
open Set

theorem mixed_derivative_forward_modulus_bound {f g k : ℝ → ℝ → ℝ}
    {a t θ h A B : ℝ} (ht : a≤t) (hh : 0<h) (hB : 0≤B)
    (hf : ∀ x, a≤x → ∀ y, HasDerivWithinAt (fun s => f s y) (g x y) (Ici a) x)
    (hg : ∀ x, a≤x → ∀ y, HasDerivAt (g x) (k x y) y)
    (hvalue : ∀ x∈Icc t (t+h), ∀ y∈Icc θ (θ+h), |f x y|≤A)
    (hmod : ∀ x∈Icc t (t+h), ∀ y∈Icc θ (θ+h), |k x y-k t θ|≤B) :
    h^2*|k t θ|≤4*A+B*h^2 := by
  let F := fun x : ℝ => f x (θ+h)-f x θ
  let G := fun x : ℝ => g x (θ+h)-g x θ
  have hsub : Icc t (t+h)⊆Ici a := fun x hx => ht.trans hx.1
  have hfd (x : ℝ) (hx : a≤x) : HasDerivWithinAt F (G x) (Ici a) x :=
    (hf x hx (θ+h)).sub (hf x hx θ)
  have hcont : ContinuousOn F (Icc t (t+h)) := by
    intro x hx
    exact ((hfd x (hsub hx)).mono hsub).continuousWithinAt
  have hder : ∀ x∈Ioo t (t+h), HasDerivAt F (G x) x := by
    intro x hx
    exact (hfd x (ht.trans hx.1.le)).hasDerivAt (Ici_mem_nhds (ht.trans_lt hx.1))
  obtain ⟨c,hc,hcSlope⟩ := exists_hasDerivAt_eq_slope F G (by linarith : t<t+h) hcont hder
  have hca : a≤c := ht.trans hc.1.le
  have hgc : ContinuousOn (g c) (Icc θ (θ+h)) := fun y hy => (hg c hca y).continuousAt.continuousWithinAt
  obtain ⟨v,hv,hvSlope⟩ := exists_hasDerivAt_eq_slope (g c) (k c)
    (by linarith : θ<θ+h) hgc (fun y hy => hg c hca y)
  have hid : h^2*k c v=f (t+h) (θ+h)-f (t+h) θ-f t (θ+h)+f t θ := by
    simp only [add_sub_cancel_left] at hcSlope hvSlope
    dsimp only [F,G] at hcSlope
    rw [hvSlope,hcSlope]
    field_simp
    <;> ring
  have hc' : c∈Icc t (t+h) := ⟨hc.1.le,hc.2.le⟩
  have hv' : v∈Icc θ (θ+h) := ⟨hv.1.le,hv.2.le⟩
  have ht' : t∈Icc t (t+h) := ⟨le_rfl,by linarith⟩
  have hth : t+h∈Icc t (t+h) := ⟨by linarith,le_rfl⟩
  have hθ : θ∈Icc θ (θ+h) := ⟨le_rfl,by linarith⟩
  have hθh : θ+h∈Icc θ (θ+h) := ⟨by linarith,le_rfl⟩
  have h00 := abs_le.mp (hvalue t ht' θ hθ)
  have h01 := abs_le.mp (hvalue t ht' (θ+h) hθh)
  have h10 := abs_le.mp (hvalue (t+h) hth θ hθ)
  have h11 := abs_le.mp (hvalue (t+h) hth (θ+h) hθh)
  have hcv : |h^2*k c v|≤4*A := abs_le.mpr ⟨by nlinarith,by nlinarith⟩
  have htri : |k t θ|≤|k c v|+B := by
    have h := abs_add_le (k t θ-k c v) (k c v)
    simp only [sub_add_cancel] at h
    have hm := hmod c hc' v hv'
    rw [abs_sub_comm] at hm
    nlinarith
  have hscaled := mul_le_mul_of_nonneg_left htri (sq_nonneg h)
  rw [abs_mul,abs_of_nonneg (sq_nonneg h)] at hcv
  nlinarith

theorem mixed_derivative_forward_holder_bound {f g k : ℝ → ℝ → ℝ}
    {a t θ h A H α : ℝ} (ht : a≤t) (hh : 0<h) (hH : 0≤H) (hα : 0≤α)
    (hf : ∀ x, a≤x → ∀ y, HasDerivWithinAt (fun s => f s y) (g x y) (Ici a) x)
    (hg : ∀ x, a≤x → ∀ y, HasDerivAt (g x) (k x y) y)
    (hvalue : ∀ x∈Icc t (t+h), ∀ y∈Icc θ (θ+h), |f x y|≤A)
    (hholder : ∀ x∈Icc t (t+h), ∀ y∈Icc θ (θ+h),
      |k x y-k t θ|≤H*(max |x-t| |y-θ|)^α) :
    h^2*|k t θ|≤4*A+H*h^2*h^α := by
  have he := mixed_derivative_forward_modulus_bound ht hh
    (mul_nonneg hH (Real.rpow_nonneg hh.le α)) hf hg hvalue (by
      intro x hx y hy
      have hx' : |x-t|≤h := abs_le.mpr ⟨by linarith [hx.1],by linarith [hx.2]⟩
      have hy' : |y-θ|≤h := abs_le.mpr ⟨by linarith [hy.1],by linarith [hy.2]⟩
      exact (hholder x hx y hy).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (le_max_of_le_left (abs_nonneg _)) (max_le hx' hy') hα) hH))
  exact he.trans_eq (by ring)

end Steklov.Realization.Analytic.Holder
