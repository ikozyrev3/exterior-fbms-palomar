module

public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import SteklovLean.Realization.Finite.ScaledHolderNorm

@[expose] public section

noncomputable section
open Set
open scoped ENNReal Topology BigOperators
set_option autoImplicit false
namespace SteklovLean.Realization.Finite.ScaledHolder
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem ofReal_norm_le_eSupNormOn (s : Set E) (f : E → F) (x : E) (hx : x ∈ s) :
    ENNReal.ofReal ‖f x‖ ≤ eSupNormOn s f :=
  le_iSup (fun z : s => ENNReal.ofReal ‖f z‖) ⟨x,hx⟩

theorem ofReal_holderQuotient_le (s : Set E) (a : ℝ) (f : E → F)
    (x y : E) (hx : x ∈ s) (hy : y ∈ s) :
    ENNReal.ofReal (‖f x-f y‖ / dist x y ^ a) ≤ eHolderSeminormOn s a f := by
  exact le_iSup_of_le (⟨x,hx⟩ : s) (le_iSup (fun z : s =>
    ENNReal.ofReal (‖f x-f z‖ / dist x z ^ a)) ⟨y,hy⟩)

theorem eSupNormOn_add_le (s : Set E) (f g : E → F) :
    eSupNormOn s (fun x => f x+g x) ≤ eSupNormOn s f + eSupNormOn s g := by
  apply iSup_le
  intro x
  calc
    ENNReal.ofReal ‖f x+g x‖ ≤ ENNReal.ofReal (‖f x‖+‖g x‖) := ENNReal.ofReal_le_ofReal (norm_add_le _ _)
    _ ≤ ENNReal.ofReal ‖f x‖+ENNReal.ofReal ‖g x‖ := ENNReal.ofReal_add_le
    _ ≤ _ := add_le_add (ofReal_norm_le_eSupNormOn s f x x.property) (ofReal_norm_le_eSupNormOn s g x x.property)

theorem eHolderSeminormOn_add_le (s : Set E) (a : ℝ) (f g : E → F) :
    eHolderSeminormOn s a (fun x => f x+g x) ≤ eHolderSeminormOn s a f + eHolderSeminormOn s a g := by
  apply iSup_le
  intro x
  apply iSup_le
  intro y
  have hn : ‖(f x+g x)-(f y+g y)‖ ≤ ‖f x-f y‖+‖g x-g y‖ := by
    convert norm_add_le (f x-f y) (g x-g y) using 1 <;> abel
  calc
    ENNReal.ofReal (‖(f x+g x)-(f y+g y)‖ / dist (x : E) y ^ a) ≤
        ENNReal.ofReal ((‖f x-f y‖+‖g x-g y‖) / dist (x : E) y ^ a) :=
      ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hn (Real.rpow_nonneg dist_nonneg _))
    _ ≤ ENNReal.ofReal (‖f x-f y‖ / dist (x : E) y ^ a) +
        ENNReal.ofReal (‖g x-g y‖ / dist (x : E) y ^ a) := by rw [add_div]; exact ENNReal.ofReal_add_le
    _ ≤ _ := add_le_add (ofReal_holderQuotient_le s a f x y x.property y.property)
      (ofReal_holderQuotient_le s a g x y x.property y.property)

/-- The actual product supremum estimate on the SAME original domain. -/
theorem eSupNormOn_mul_le (s : Set E) (f g : E → ℝ) :
    eSupNormOn s (fun x => f x*g x) ≤ eSupNormOn s f * eSupNormOn s g := by
  apply iSup_le
  intro x
  rw [norm_mul,ENNReal.ofReal_mul (norm_nonneg _)]
  exact mul_le_mul' (ofReal_norm_le_eSupNormOn s f x x.property) (ofReal_norm_le_eSupNormOn s g x x.property)

/-- Product Holder estimate with both genuine increment terms retained;
all point pairs belong to the original domain, even at a boundary edge. -/
theorem eHolderSeminormOn_mul_le (s : Set E) (a : ℝ) (f g : E → ℝ) :
    eHolderSeminormOn s a (fun x => f x*g x) ≤
      eSupNormOn s f * eHolderSeminormOn s a g +
        eHolderSeminormOn s a f * eSupNormOn s g := by
  apply iSup_le
  intro x
  apply iSup_le
  intro y
  have hn : ‖f x*g x-f y*g y‖ ≤ ‖f x‖*‖g x-g y‖+‖f x-f y‖*‖g y‖ := by
    calc
      _ = ‖f x*(g x-g y)+(f x-f y)*g y‖ := by congr 1; ring
      _ ≤ _ := by simpa only [norm_mul] using norm_add_le (f x*(g x-g y)) ((f x-f y)*g y)
  have hd : 0 ≤ dist (x : E) y ^ a := Real.rpow_nonneg dist_nonneg _
  calc
    ENNReal.ofReal (‖f x*g x-f y*g y‖ / dist (x : E) y ^ a) ≤
        ENNReal.ofReal ((‖f x‖*‖g x-g y‖+‖f x-f y‖*‖g y‖) / dist (x : E) y ^ a) :=
      ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hn hd)
    _ ≤ ENNReal.ofReal (‖f x‖*‖g x-g y‖ / dist (x : E) y ^ a) +
        ENNReal.ofReal (‖f x-f y‖*‖g y‖ / dist (x : E) y ^ a) := by
      rw [add_div]; exact ENNReal.ofReal_add_le
    _ = ENNReal.ofReal ‖f x‖ * ENNReal.ofReal (‖g x-g y‖ / dist (x : E) y ^ a) +
        ENNReal.ofReal (‖f x-f y‖ / dist (x : E) y ^ a) * ENNReal.ofReal ‖g y‖ := by
      rw [mul_div_assoc,ENNReal.ofReal_mul (norm_nonneg _),mul_div_right_comm,
        ENNReal.ofReal_mul (div_nonneg (norm_nonneg _) hd)]
    _ ≤ _ := add_le_add (mul_le_mul' (ofReal_norm_le_eSupNormOn s f x x.property)
      (ofReal_holderQuotient_le s a g x y x.property y.property))
      (mul_le_mul' (ofReal_holderQuotient_le s a f x y x.property y.property)
        (ofReal_norm_le_eSupNormOn s g y y.property))

/-- The zeroth true jet is an isometric reading of the original values. -/
theorem eSupNormOn_jet_zero (s : Set E) (u : E → F) :
    eSupNormOn s (iteratedFDerivWithin ℝ 0 u s) = eSupNormOn s u := by
  unfold eSupNormOn
  simp only [norm_iteratedFDerivWithin_zero]

theorem eHolderSeminormOn_jet_zero (s : Set E) (a : ℝ) (u : E → F) :
    eHolderSeminormOn s a (iteratedFDerivWithin ℝ 0 u s) = eHolderSeminormOn s a u := by
  unfold eHolderSeminormOn
  simp only [← dist_eq_norm,dist_iteratedFDerivWithin_zero]

/-- Exact original k=0 expression, not a separately defined surrogate norm. -/
theorem eScaledHolderNorm_zero_order (s : Set E) (a r : ℝ) (u : E → F) :
    eScaledHolderNorm s 0 a r u = eSupNormOn s u + ENNReal.ofReal (r^a) * eHolderSeminormOn s a u := by
  simp only [eScaledHolderNorm,Nat.zero_add,Finset.range_one,Finset.sum_singleton,pow_zero,
    ENNReal.ofReal_one,one_mul,Nat.cast_zero,zero_add,eSupNormOn_jet_zero,eHolderSeminormOn_jet_zero]

/-- Full scaled product bound at order zero, with constant EXACTLY one. -/
theorem eScaledHolderNorm_zero_order_mul_le (s : Set E) (a r : ℝ) (f g : E → ℝ) :
    eScaledHolderNorm s 0 a r (fun x => f x*g x) ≤
      eScaledHolderNorm s 0 a r f * eScaledHolderNorm s 0 a r g := by
  simp only [eScaledHolderNorm_zero_order]
  calc
    _ ≤ eSupNormOn s f * eSupNormOn s g + ENNReal.ofReal (r^a) *
        (eSupNormOn s f * eHolderSeminormOn s a g + eHolderSeminormOn s a f * eSupNormOn s g) :=
      add_le_add (eSupNormOn_mul_le s f g) (mul_le_mul' le_rfl (eHolderSeminormOn_mul_le s a f g))
    _ ≤ (eSupNormOn s f * eSupNormOn s g + ENNReal.ofReal (r^a) *
        (eSupNormOn s f * eHolderSeminormOn s a g + eHolderSeminormOn s a f * eSupNormOn s g)) +
        (ENNReal.ofReal (r^a) * eHolderSeminormOn s a f) *
          (ENNReal.ofReal (r^a) * eHolderSeminormOn s a g) := le_self_add
    _ = _ := by ring

/-- Actual weighted Leibniz estimate for EVERY derivative order; the powers
are the source r^j weights, and the jets are true within-domain jets. -/
theorem weighted_jet_mul_le (s : Set E) (hs : UniqueDiffOn ℝ s) (k : ℕ)
    {f g : E → ℝ} (hf : ContDiffOn ℝ k f s) (hg : ContDiffOn ℝ k g s)
    {r : ℝ} (hr : 0 ≤ r) {n : ℕ} (hn : n ≤ k) {x : E} (hx : x ∈ s) :
    r^n * ‖iteratedFDerivWithin ℝ n (fun y => f y*g y) s x‖ ≤
      ∑ i ∈ Finset.range (n+1), (n.choose i : ℝ) *
        (r^i * ‖iteratedFDerivWithin ℝ i f s x‖) *
        (r^(n-i) * ‖iteratedFDerivWithin ℝ (n-i) g s x‖) := by
  have h := mul_le_mul_of_nonneg_left (norm_iteratedFDerivWithin_mul_le hf hg hs hx (mod_cast hn))
    (pow_nonneg hr n)
  apply h.trans_eq
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  have hp : r^n = r^i*r^(n-i) := by rw [← pow_add,Nat.add_sub_of_le hi']
  rw [hp]
  ring

/-- Products stay in the original finite zero-order Holder class, with
continuity and finiteness DERIVED from those of the actual factors. -/
theorem MemScaledHolder.mul_zero_order (s : Set E) (a r : ℝ) {f g : E → ℝ}
    (hf : MemScaledHolder s 0 a r f) (hg : MemScaledHolder s 0 a r g) :
    MemScaledHolder s 0 a r (fun x => f x*g x) := by
  refine ⟨hf.1,hf.2.1,hf.2.2.1,hf.2.2.2.1.mul hg.2.2.2.1,?_⟩
  exact lt_of_le_of_lt (eScaledHolderNorm_zero_order_mul_le s a r f g)
    (ENNReal.mul_lt_top hf.2.2.2.2 hg.2.2.2.2)

/-- The real-valued ORIGINAL scaled norm is submultiplicative at order zero.
Both factors retain all source regularity, alpha, scale and finiteness data. -/
theorem scaledHolderNorm_zero_order_mul_le (s : Set E) (a r : ℝ) {f g : E → ℝ}
    (hf : MemScaledHolder s 0 a r f) (hg : MemScaledHolder s 0 a r g) :
    scaledHolderNorm s 0 a r (fun x => f x*g x) ≤
      scaledHolderNorm s 0 a r f * scaledHolderNorm s 0 a r g := by
  have h := ENNReal.toReal_mono (ne_of_lt (ENNReal.mul_lt_top hf.2.2.2.2 hg.2.2.2.2))
    (eScaledHolderNorm_zero_order_mul_le s a r f g)
  simpa only [scaledHolderNorm,ENNReal.toReal_mul] using h

end SteklovLean.Realization.Finite.ScaledHolder


