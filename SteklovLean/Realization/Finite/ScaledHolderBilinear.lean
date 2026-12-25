module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import SteklovLean.Realization.Finite.ScaledHolderProducts

@[expose] public section

noncomputable section
open Set
open scoped ENNReal Topology BigOperators
set_option autoImplicit false
namespace SteklovLean.Realization.Finite.ScaledHolder
variable {E F G H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Actual continuous bilinear maps obey the full original supremum bound. -/
theorem eSupNormOn_bilinear_le (s : Set E) (B : F →L[ℝ] G →L[ℝ] H) (f : E → F) (g : E → G) :
    eSupNormOn s (fun x => B (f x) (g x)) ≤
      ENNReal.ofReal ‖B‖ * (eSupNormOn s f * eSupNormOn s g) := by
  apply iSup_le
  intro x
  calc
    ENNReal.ofReal ‖B (f x) (g x)‖ ≤ ENNReal.ofReal (‖B‖ * ‖f x‖ * ‖g x‖) :=
      ENNReal.ofReal_le_ofReal (B.le_opNorm₂ _ _)
    _ = ENNReal.ofReal ‖B‖ * (ENNReal.ofReal ‖f x‖ * ENNReal.ofReal ‖g x‖) := by
      rw [ENNReal.ofReal_mul (mul_nonneg (norm_nonneg B) (norm_nonneg (f x))),
        ENNReal.ofReal_mul (norm_nonneg B),mul_assoc]
    _ ≤ _ := mul_le_mul' le_rfl (mul_le_mul' (ofReal_norm_le_eSupNormOn s f x x.property)
      (ofReal_norm_le_eSupNormOn s g x x.property))

/-- The genuine two-increment Holder estimate for ANY actual bounded
bilinear operation, including scalar multiplication of derivative tensors. -/
theorem eHolderSeminormOn_bilinear_le (s : Set E) (a : ℝ)
    (B : F →L[ℝ] G →L[ℝ] H) (f : E → F) (g : E → G) :
    eHolderSeminormOn s a (fun x => B (f x) (g x)) ≤ ENNReal.ofReal ‖B‖ *
      (eSupNormOn s f * eHolderSeminormOn s a g + eHolderSeminormOn s a f * eSupNormOn s g) := by
  apply iSup_le
  intro x
  apply iSup_le
  intro y
  have he : B (f x) (g x)-B (f y) (g y) = B (f x) (g x-g y)+B (f x-f y) (g y) := by
    simp only [map_sub,ContinuousLinearMap.sub_apply]
    abel
  have hn : ‖B (f x) (g x)-B (f y) (g y)‖ ≤
      ‖B‖*‖f x‖*‖g x-g y‖+‖B‖*‖f x-f y‖*‖g y‖ := by
    rw [he]
    exact (norm_add_le _ _).trans (add_le_add (B.le_opNorm₂ _ _) (B.le_opNorm₂ _ _))
  have hd : 0 ≤ dist (x : E) y ^ a := Real.rpow_nonneg dist_nonneg _
  calc
    ENNReal.ofReal (‖B (f x) (g x)-B (f y) (g y)‖ / dist (x : E) y ^ a) ≤
      ENNReal.ofReal ((‖B‖*‖f x‖*‖g x-g y‖+‖B‖*‖f x-f y‖*‖g y‖) / dist (x : E) y ^ a) :=
      ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hn hd)
    _ ≤ ENNReal.ofReal (‖B‖*‖f x‖*‖g x-g y‖ / dist (x : E) y ^ a) +
        ENNReal.ofReal (‖B‖*‖f x-f y‖*‖g y‖ / dist (x : E) y ^ a) := by
      rw [add_div]; exact ENNReal.ofReal_add_le
    _ = ENNReal.ofReal ‖B‖ *
        (ENNReal.ofReal ‖f x‖ * ENNReal.ofReal (‖g x-g y‖ / dist (x : E) y ^ a) +
        ENNReal.ofReal (‖f x-f y‖ / dist (x : E) y ^ a) * ENNReal.ofReal ‖g y‖) := by
      rw [mul_div_assoc,ENNReal.ofReal_mul (mul_nonneg (norm_nonneg B) (norm_nonneg (f x))),
        ENNReal.ofReal_mul (norm_nonneg B),mul_div_right_comm,
        ENNReal.ofReal_mul (div_nonneg (mul_nonneg (norm_nonneg B) (norm_nonneg (f x-f y))) hd),
        mul_div_assoc,ENNReal.ofReal_mul (norm_nonneg B)]
      ring
    _ ≤ _ := mul_le_mul' le_rfl (add_le_add
      (mul_le_mul' (ofReal_norm_le_eSupNormOn s f x x.property)
        (ofReal_holderQuotient_le s a g x y x.property y.property))
      (mul_le_mul' (ofReal_holderQuotient_le s a f x y x.property y.property)
        (ofReal_norm_le_eSupNormOn s g y y.property)))


/-- The first TRUE iterated jet and actual within Frechet derivative have
identical full supremum norms on the original domain, including boundary. -/
theorem eSupNormOn_jet_one (s : Set E) (hs : UniqueDiffOn ℝ s) (u : E → F) :
    eSupNormOn s (iteratedFDerivWithin ℝ 1 u s) = eSupNormOn s (fderivWithin ℝ u s) := by
  unfold eSupNormOn
  apply iSup_congr
  intro x
  rw [norm_iteratedFDerivWithin_one u (hs x x.property)]

theorem eHolderSeminormOn_jet_one (s : Set E) (hs : UniqueDiffOn ℝ s) (a : ℝ) (u : E → F) :
    eHolderSeminormOn s a (iteratedFDerivWithin ℝ 1 u s) =
      eHolderSeminormOn s a (fderivWithin ℝ u s) := by
  unfold eHolderSeminormOn
  apply iSup_congr
  intro x
  apply iSup_congr
  intro y
  rw [← dist_eq_norm,dist_iteratedFDerivWithin_one u u (hs x x.property) (hs y y.property),dist_eq_norm]


/-- Finiteness of the actual HIGHEST-jet Holder seminorm follows from the
original full norm and positive physical scale. -/
theorem MemScaledHolder.top_holder_lt_top {s : Set E} {k : ℕ} {a r : ℝ} {u : E → F}
    (hu : MemScaledHolder s k a r u) :
    eHolderSeminormOn s a (iteratedFDerivWithin ℝ k u s) < ⊤ := by
  have ht : ENNReal.ofReal (r^((k : ℝ)+a)) *
      eHolderSeminormOn s a (iteratedFDerivWithin ℝ k u s) < ⊤ :=
    lt_of_le_of_lt (le_add_left le_rfl) hu.2.2.2.2
  apply lt_top_iff_ne_top.mpr
  intro he
  rw [he,ENNReal.mul_top ((ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hu.2.2.1 _)).ne')] at ht
  exact (lt_irrefl ⊤) ht


end SteklovLean.Realization.Finite.ScaledHolder


