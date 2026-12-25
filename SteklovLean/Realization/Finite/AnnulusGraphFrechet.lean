module

public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import SteklovLean.Realization.Finite.AnnulusGraphHeight

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace SteklovLean.Realization.Finite.ForceBallField
end SteklovLean.Realization.Finite.ForceBallField
namespace SteklovLean.Realization.Finite.RegularField
end SteklovLean.Realization.Finite.RegularField

@[expose] public section

noncomputable section
namespace SteklovLean.Realization.Finite.AnnulusGraph
open Filter
open scoped Topology ContDiff
set_option backward.isDefEq.respectTransparency false
variable {u : ℝ × ℝ → ℝ} {t θ : ℝ}

theorem direction {x v : ℝ × ℝ} {z : ℝ} {g : ℝ → ℝ × ℝ}
    (h : DifferentiableAt ℝ u x) (hg : HasDerivAt g v z) (he : g z = x)
    (hv : ‖v‖ = 1) :
    HasDerivAt (fun y => u (g y)) (fderiv ℝ u x v) z ∧
      |fderiv ℝ u x v| ≤ ‖iteratedFDeriv ℝ 1 u x‖ := by
  subst x
  refine ⟨h.hasFDerivAt.comp_hasDerivAt z hg,?_⟩
  rw [norm_iteratedFDeriv_one]
  simpa [hv] using (fderiv ℝ u (g z)).le_opNorm v

theorem second_direction {x v w : ℝ × ℝ} {z : ℝ} {g : ℝ → ℝ × ℝ}
    (h : ContDiffAt ℝ 2 u x) (hg : HasDerivAt g v z) (he : g z = x)
    (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) {b : ℝ → ℝ}
    (hb : b =ᶠ[𝓝 z] fun y => fderiv ℝ u (g y) w) :
    DifferentiableAt ℝ b z ∧ |deriv b z| ≤ ‖iteratedFDeriv ℝ 2 u x‖ := by
  subst x
  have hd : ContDiffAt ℝ 1 (fderiv ℝ u) (g z) := h.fderiv_right (by norm_num)
  have ha := (hd.differentiableAt_one.hasFDerivAt.comp_hasDerivAt z hg).clm_apply
    (hasDerivAt_const z w)
  simp only [map_zero,add_zero,Function.comp_apply] at ha
  have hh := ha.congr_of_eventuallyEq hb
  refine ⟨hh.differentiableAt,?_⟩
  rw [hh.deriv,← norm_iteratedFDeriv_fderiv (n := 1),norm_iteratedFDeriv_one]
  let A := fderiv ℝ (fderiv ℝ u) (g z)
  have h1 := (A v).le_opNorm w
  have h2 := A.le_opNorm v
  rw [hw,mul_one] at h1
  rw [hv,mul_one] at h2
  exact h1.trans h2

theorem frechet_outer {c a M r : ℝ} (hc : 0 < c) (hc1 : c < 1)
    (h : ContDiffAt ℝ 2 u (t,θ)) (hr : 0 < r) (hrL : r ≤ annulusRadius c t)
    (hj : ∀ j ≤ 2, r^j * ‖iteratedFDeriv ℝ j u (t,θ)‖ ≤ annulusRadius c t ^ j*M)
    (he : deriv (deriv (fun x => u (x,θ))) t + deriv (deriv (fun y => u (t,y))) θ +
      2*u (t,θ)*(Real.cosh t)⁻¹ ^ 2 = 0)
    (hx : 1 ≤ ‖graph c (fun x y => a*u (x,y)) t θ‖)
    (hl : 1/2 ≤ annulusRadius c t) (hs : |a| *(6*M) ≤ annulusRadius c t / 2)
    (har : |a| ≤ r^2) :
    |source c (fun x y => u (x,y)) t θ (fderiv ℝ u (t,θ) (1,0))
      (fderiv ℝ u (t,θ) (0,1)) a r| ≤ 100*a^2*(4*(6*M)^2+(6*M)^3) := by
  have ht (x : ℝ) := (hasDerivAt_id' x).prodMk (hasDerivAt_const x θ)
  have ha (x y : ℝ) := (hasDerivAt_const y x).prodMk (hasDerivAt_id' y)
  have nt : ‖((1,0) : ℝ × ℝ)‖ = 1 := by simp [Prod.norm_def]
  have na : ‖((0,1) : ℝ × ℝ)‖ = 1 := by simp [Prod.norm_def]
  have hn := (h.eventually (by simp)).mono (fun _ h' => h'.differentiableAt (by simp))
  have ht' := (ht t).continuousAt.eventually hn
  have ha' := (ha t θ).continuousAt.eventually hn
  obtain ⟨hp,hp'⟩ := direction (h.differentiableAt (by simp)) (ht t) rfl nt
  obtain ⟨hq,hq'⟩ := direction (h.differentiableAt (by simp)) (ha t θ) rfl na
  obtain ⟨htt,htt'⟩ := second_direction h (ht t) rfl nt nt
    (b := deriv fun x => u (x,θ)) (ht'.mono fun x h' => (direction h' (ht x) rfl nt).1.deriv)
  obtain ⟨haa,haa'⟩ := second_direction h (ha t θ) rfl na na
    (b := deriv fun y => u (t,y)) (ha'.mono fun y h' => (direction h' (ha t y) rfl na).1.deriv)
  obtain ⟨hm,hm'⟩ := second_direction h (ht t) rfl nt na
    (b := fun x => deriv (fun y => u (x,y)) θ)
    (ht'.mono fun x h' => (direction h' (ha x θ) rfl na).1.deriv)
  have h1 := hj 1 (by decide)
  simp only [pow_one] at h1
  exact scalar_outer (f := fun x y => u (x,y)) hc hc1 hp hq
    (ht'.mono fun x h' => (direction h' (ht x) rfl nt).1.differentiableAt)
    (ha'.mono fun y h' => (direction h' (ha t y) rfl na).1.differentiableAt)
    (ht'.mono fun x h' => (direction h' (ha x θ) rfl na).1.differentiableAt)
    hm htt haa hr hrL (by simpa [norm_iteratedFDeriv_zero] using hj 0 (by decide))
    ((mul_le_mul_of_nonneg_left hp' hr.le).trans h1)
    ((mul_le_mul_of_nonneg_left hq' hr.le).trans h1)
    ((mul_le_mul_of_nonneg_left htt' (sq_nonneg r)).trans (hj 2 le_rfl))
    ((mul_le_mul_of_nonneg_left haa' (sq_nonneg r)).trans (hj 2 le_rfl))
    ((mul_le_mul_of_nonneg_left hm' (sq_nonneg r)).trans (hj 2 le_rfl))
    he hx hl hs har

open ForceBallField RegularField


