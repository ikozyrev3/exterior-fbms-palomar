module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp

@[expose] public section

/-! Actual scalar even and odd reflection of one-sided derivatives. -/
noncomputable section
open scoped Topology
namespace Steklov.Realization.Analytic.Holder
open Set Filter

def halfLineEvenExtension (a : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  if a ≤ x then f x else f (2*a-x)

def halfLineOddExtension (a : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  if a ≤ x then f x else -f (2*a-x)

theorem halfLineEvenExtension_derivative_boundary {a : ℝ} {f : ℝ → ℝ}
    (hf : HasDerivWithinAt f 0 (Ici a) a) :
    HasDerivAt (halfLineEvenExtension a f) 0 a := by
  have hr : HasDerivWithinAt (halfLineEvenExtension a f) 0 (Ici a) a :=
    hf.congr (fun x hx => by simp [halfLineEvenExtension,(show a ≤ x from hx)]) (by simp [halfLineEvenExtension])
  have hi : HasDerivWithinAt (fun x : ℝ => 2*a-x) (-1) (Iic a) a :=
    ((hasDerivAt_id a).const_sub (2*a)).hasDerivWithinAt
  have hm : MapsTo (fun x : ℝ => 2*a-x) (Iic a) (Ici a) := fun x hx => by
    change a ≤ 2*a-x
    linarith only [show x ≤ a from hx]
  have hl0 : HasDerivWithinAt (fun x => f (2*a-x)) 0 (Iic a) a := by
    simpa only [zero_mul,Function.comp_def] using! hf.comp_of_eq a hi hm (by ring)
  have hl : HasDerivWithinAt (halfLineEvenExtension a f) 0 (Iic a) a := by
    apply hl0.congr
    · intro x hx
      by_cases he : a ≤ x
      · have hxa : x=a := le_antisymm hx he
        subst x
        simp [halfLineEvenExtension,show 2*a-a=a by ring]
      · simp [halfLineEvenExtension,he]
    · simp [halfLineEvenExtension,show 2*a-a=a by ring]
  have hu := hl.union hr
  rw [Iic_union_Ici] at hu
  exact hu.hasDerivAt (by simp)

theorem halfLineOddExtension_derivative_boundary {a k : ℝ} {f : ℝ → ℝ}
    (hf : HasDerivWithinAt f k (Ici a) a) (hf0 : f a=0) :
    HasDerivAt (halfLineOddExtension a f) k a := by
  have hr : HasDerivWithinAt (halfLineOddExtension a f) k (Ici a) a :=
    hf.congr (fun x hx => by simp [halfLineOddExtension,(show a ≤ x from hx)]) (by simp [halfLineOddExtension])
  have hi : HasDerivWithinAt (fun x : ℝ => 2*a-x) (-1) (Iic a) a :=
    ((hasDerivAt_id a).const_sub (2*a)).hasDerivWithinAt
  have hm : MapsTo (fun x : ℝ => 2*a-x) (Iic a) (Ici a) := fun x hx => by
    change a ≤ 2*a-x
    linarith only [show x ≤ a from hx]
  have hl0 : HasDerivWithinAt (fun x => -f (2*a-x)) k (Iic a) a := by
    simpa only [mul_neg_one,neg_neg,Function.comp_def] using! (hf.comp_of_eq a hi hm (by ring)).neg
  have hl : HasDerivWithinAt (halfLineOddExtension a f) k (Iic a) a := by
    apply hl0.congr
    · intro x hx
      by_cases he : a ≤ x
      · have hxa : x=a := le_antisymm hx he
        subst x
        simp [halfLineOddExtension,show 2*a-a=a by ring,hf0]
      · simp [halfLineOddExtension,he]
    · simp [halfLineOddExtension,show 2*a-a=a by ring,hf0]
  have hu := hl.union hr
  rw [Iic_union_Ici] at hu
  exact hu.hasDerivAt (by simp)

theorem halfLineEvenExtension_hasDerivAt {a : ℝ} {f g : ℝ → ℝ}
    (hf : ∀ x, a ≤ x → HasDerivWithinAt f (g x) (Ici a) x) (hg0 : g a=0) (x : ℝ) :
    HasDerivAt (halfLineEvenExtension a f) (halfLineOddExtension a g x) x := by
  rcases lt_trichotomy x a with hx | heq | hx
  · have hpoint : a < 2*a-x := by linarith
    have hd := (hf (2*a-x) hpoint.le).hasDerivAt (Ici_mem_nhds hpoint)
    have hi := (hasDerivAt_id x).const_sub (2*a)
    have he := hd.comp x hi
    have hloc : halfLineEvenExtension a f =ᶠ[𝓝 x] (fun y => f (2*a-y)) := by
      filter_upwards [Iio_mem_nhds hx] with y hy
      simp [halfLineEvenExtension,not_le.mpr (show y<a from hy)]
    simpa only [halfLineOddExtension,if_neg (not_le.mpr hx),mul_neg_one] using!
      he.congr_of_eventuallyEq hloc
  · subst x
    simpa only [halfLineOddExtension,le_refl,if_true,hg0] using
      halfLineEvenExtension_derivative_boundary (by simpa only [hg0] using hf a le_rfl)
  · have hloc : halfLineEvenExtension a f =ᶠ[𝓝 x] f := by
      filter_upwards [Ioi_mem_nhds hx] with y hy
      simp [halfLineEvenExtension,(show a<y from hy).le]
    simpa only [halfLineOddExtension,if_pos hx.le] using!
      ((hf x hx.le).hasDerivAt (Ici_mem_nhds hx)).congr_of_eventuallyEq hloc

theorem halfLineOddExtension_hasDerivAt {a : ℝ} {f g : ℝ → ℝ}
    (hf : ∀ x, a ≤ x → HasDerivWithinAt f (g x) (Ici a) x) (hf0 : f a=0) (x : ℝ) :
    HasDerivAt (halfLineOddExtension a f) (halfLineEvenExtension a g x) x := by
  rcases lt_trichotomy x a with hx | heq | hx
  · have hpoint : a < 2*a-x := by linarith
    have hd := (hf (2*a-x) hpoint.le).hasDerivAt (Ici_mem_nhds hpoint)
    have hi := (hasDerivAt_id x).const_sub (2*a)
    have he := (hd.comp x hi).neg
    have hloc : halfLineOddExtension a f =ᶠ[𝓝 x] (fun y => -f (2*a-y)) := by
      filter_upwards [Iio_mem_nhds hx] with y hy
      simp [halfLineOddExtension,not_le.mpr (show y<a from hy)]
    simpa only [halfLineEvenExtension,if_neg (not_le.mpr hx),mul_neg_one,neg_neg] using!
      he.congr_of_eventuallyEq hloc
  · subst x
    simpa only [halfLineEvenExtension,le_refl,if_true] using
      halfLineOddExtension_derivative_boundary (hf a le_rfl) hf0
  · have hloc : halfLineOddExtension a f =ᶠ[𝓝 x] f := by
      filter_upwards [Ioi_mem_nhds hx] with y hy
      simp [halfLineOddExtension,(show a<y from hy).le]
    simpa only [halfLineEvenExtension,if_pos hx.le] using!
      ((hf x hx.le).hasDerivAt (Ici_mem_nhds hx)).congr_of_eventuallyEq hloc

theorem halfLineEvenExtension_eq_abs (a : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    halfLineEvenExtension a f x = f (a+|x-a|) := by
  by_cases hx : a ≤ x
  · rw [halfLineEvenExtension,if_pos hx]
    rw [abs_of_nonneg (sub_nonneg.mpr hx)]
    simp
  · simp only [halfLineEvenExtension,if_neg hx,abs_of_neg (sub_neg.mpr (lt_of_not_ge hx))]
    congr 1
    ring


end Steklov.Realization.Analytic.Holder
