module

public import SteklovLean.Realization.Finite.ScaledHolderComposition

@[expose] public section

noncomputable section
open Set
open scoped ENNReal NNReal Topology BigOperators ContDiff
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SteklovLean.Realization.Finite.ScaledHolder
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Explicit source composition factor in the dimensionless norm bound z
and dimensionless actual Lipschitz bound L. -/
def compositionConstant (a : ℝ) : ℕ → ℝ → ℝ → ℝ
  | 0, _, L => 1+L^a
  | k+1, z, L => 1+(productConstant k : ℝ)*z*compositionConstant a k (3*z) L

theorem compositionConstant_ge_one (a : ℝ) (k : ℕ) {z L : ℝ} (hz : 0 ≤ z) (hL : 0 ≤ L) :
    1 ≤ compositionConstant a k z L := by
  induction k generalizing z with
  | zero => simpa only [compositionConstant] using le_add_of_nonneg_right (Real.rpow_nonneg hL a)
  | succ k ih =>
    have hh := ih (z := 3*z) (by positivity)
    have hp := mul_nonneg (mul_nonneg (Nat.cast_nonneg (productConstant k)) hz) (zero_le_one.trans hh)
    simpa only [compositionConstant] using le_add_of_nonneg_right hp

theorem scaledHolderNorm_nonneg (s : Set E) (k : ℕ) (a r : ℝ) (u : E → F) :
    0 ≤ scaledHolderNorm s k a r u := ENNReal.toReal_nonneg

/-- Actual operator composition uses its true operator norm<=1 and the
proved full original bilinear norm estimate at EVERY order. -/
theorem scaledHolderNorm_clm_comp_le {s : Set E} (hs : Convex ℝ s) (hsq : UniqueDiffOn ℝ s)
    (k : ℕ) {a r : ℝ} {A : E → F →L[ℝ] G} {D : E → E →L[ℝ] F}
    (hA : MemScaledHolder s k a r A) (hD : MemScaledHolder s k a r D)
    (hd : ∀ x ∈ s, ∀ y ∈ s, dist x y ≤ 2*r) :
    scaledHolderNorm s k a r (fun x => (A x).comp (D x)) ≤
      (productConstant k : ℝ)*scaledHolderNorm s k a r A*scaledHolderNorm s k a r D := by
  letI : NormedAddCommGroup (F →L[ℝ] G) := inferInstance
  letI : NormedSpace ℝ (F →L[ℝ] G) := inferInstance
  letI : NormedAddCommGroup (E →L[ℝ] F) := inferInstance
  letI : NormedSpace ℝ (E →L[ℝ] F) := inferInstance
  letI : NormedAddCommGroup (E →L[ℝ] G) := inferInstance
  letI : NormedSpace ℝ (E →L[ℝ] G) := inferInstance
  have h := scaledHolderNorm_bilinear_le hs hsq k (ContinuousLinearMap.compL ℝ E F G) hA hD hd
  have hc : ‖(ContinuousLinearMap.compL ℝ E F G)‖ ≤ 1 := ContinuousLinearMap.norm_compL_le _ _ _ _
  have hA0 := scaledHolderNorm_nonneg s k a r A
  have hD0 := scaledHolderNorm_nonneg s k a r D
  apply h.trans
  calc
    _ ≤ (productConstant k : ℝ)*1*scaledHolderNorm s k a r A*scaledHolderNorm s k a r D := by gcongr
    _ = _ := by ring

/-- FULL quantitative all-order original composition norm estimate, with
both physical radii and an explicit dimensionless inner norm bound.
Every derivative and composition class is derived from the actual maps. -/
theorem scaledHolderNorm_comp_le {s : Set E} {t : Set F} (hs : Convex ℝ s)
    (hsq : UniqueDiffOn ℝ s) (htq : UniqueDiffOn ℝ t)
    (k : ℕ) (M : ℝ) {a r R : ℝ} {f : F → G} {g : E → F}
    (hf : MemScaledHolder t k a R f) (hg : MemScaledHolder s k a r g)
    {K : ℝ≥0} (hLip : LipschitzOnWith K g s) (hmap : MapsTo g s t)
    (hd : ∀ x ∈ s, ∀ y ∈ s, dist x y ≤ 2*r)
    (hM : 0 ≤ M) (hNorm : scaledHolderNorm s k a r g ≤ M) :
    scaledHolderNorm s k a r (f ∘ g) ≤
      compositionConstant a k (M/R) (r*(K : ℝ)/R) * scaledHolderNorm t k a R f := by
  induction k generalizing G M with
  | zero => simpa only [compositionConstant] using scaledHolderNorm_zero_comp_scaled_le hf hg.2.2.1 hmap hLip
  | succ k ih =>
    have hD : 0 < 2*r := by linarith [hg.2.2.1]
    have hgk := hg.of_order_le (Nat.le_succ k) hs hsq hD hd
    have hDf := hf.fderivWithin htq
    have hDg := hg.fderivWithin hsq
    have hLower : scaledHolderNorm s k a r g ≤ 3*M :=
      (hg.norm_lower_order_le_three (Nat.lt_succ_self k) hs hsq hd).trans
        (mul_le_mul_of_nonneg_left hNorm (by norm_num))
    have hI := ih (3*M) hDf hgk (by positivity) hLower
    rw [show 3*M/R = 3*(M/R) by ring] at hI
    let A := (_root_.fderivWithin ℝ f t) ∘ g
    let Dg := _root_.fderivWithin ℝ g s
    let C := fun x => (A x).comp (Dg x)
    have hA : MemScaledHolder s k a r A := memScaledHolder_comp hs hsq htq hD hd k hDf hgk hLip hmap
    have hC : scaledHolderNorm s k a r C ≤
        (productConstant k : ℝ)*scaledHolderNorm s k a r A*scaledHolderNorm s k a r Dg :=
      scaledHolderNorm_clm_comp_le hs hsq k hA hDg hd
    have he : EqOn (_root_.fderivWithin ℝ (f ∘ g) s) C s := by
      intro x hx
      exact fderivWithin_comp x (hf.2.2.2.1.differentiableOn (by norm_num) (g x) (hmap hx))
        (hg.2.2.2.1.differentiableOn (by norm_num) x hx) hmap (hsq x hx)
    have heNorm : scaledHolderNorm s k a r (_root_.fderivWithin ℝ (f ∘ g) s) = scaledHolderNorm s k a r C :=
      congrArg ENNReal.toReal (eScaledHolderNorm_congr s k a r he)
    let P := compositionConstant a k (3*(M/R)) (r*(K : ℝ)/R)
    have hP : 0 ≤ P := zero_le_one.trans (compositionConstant_ge_one a k
      (mul_nonneg (by norm_num) (div_nonneg hM hf.2.2.1.le))
      (div_nonneg (mul_nonneg hg.2.2.1.le K.coe_nonneg) hf.2.2.1.le))
    have hA0 := scaledHolderNorm_nonneg s k a r A
    have hG0 := scaledHolderNorm_nonneg s k a r Dg
    have hF0 := scaledHolderNorm_nonneg t k a R (_root_.fderivWithin ℝ f t)
    have hC0 : 0 ≤ (productConstant k : ℝ) := Nat.cast_nonneg _
    have hDfBound : scaledHolderNorm t k a R (_root_.fderivWithin ℝ f t) ≤ scaledHolderNorm t (k+1) a R f/R := by
      apply (le_div_iff₀ hf.2.2.1).mpr
      simpa only [mul_comm] using hf.scaled_derivative_le htq
    have hDgBound : r*scaledHolderNorm s k a r Dg ≤ M := (hg.scaled_derivative_le hsq).trans hNorm
    have hWeighted : r*scaledHolderNorm s k a r C ≤
        (productConstant k : ℝ)*(M/R)*P*scaledHolderNorm t (k+1) a R f := by
      calc
        _ ≤ r*((productConstant k : ℝ)*scaledHolderNorm s k a r A*scaledHolderNorm s k a r Dg) :=
          mul_le_mul_of_nonneg_left hC hg.2.2.1.le
        _ = (productConstant k : ℝ)*scaledHolderNorm s k a r A*(r*scaledHolderNorm s k a r Dg) := by ring
        _ ≤ (productConstant k : ℝ)*(P*scaledHolderNorm t k a R (_root_.fderivWithin ℝ f t))*M := by
          apply mul_le_mul
          · exact mul_le_mul_of_nonneg_left hI hC0
          · exact hDgBound
          · exact mul_nonneg hg.2.2.1.le hG0
          · exact mul_nonneg hC0 (mul_nonneg hP hF0)
        _ ≤ (productConstant k : ℝ)*(P*(scaledHolderNorm t (k+1) a R f/R))*M := by gcongr
        _ = _ := by ring
    have hSup : (eSupNormOn s (f ∘ g)).toReal ≤ scaledHolderNorm t (k+1) a R f :=
      ENNReal.toReal_mono hf.2.2.2.2.ne
        ((eSupNormOn_comp_le s t f g hmap).trans (eSupNormOn_le_eScaledHolderNorm t (k+1) a R f))
    have hComp := memScaledHolder_comp hs hsq htq hD hd (k+1) hf hg hLip hmap
    rw [scaledHolderNorm_succ s hsq hComp,heNorm]
    calc
      _ ≤ scaledHolderNorm t (k+1) a R f +
          (productConstant k : ℝ)*(M/R)*P*scaledHolderNorm t (k+1) a R f := add_le_add hSup hWeighted
      _ = _ := by simp only [compositionConstant,P]; ring

/-- The explicit composition factor is monotone in the actual Lipschitz
parameter, enabling its elimination by the ORIGINAL full inner norm. -/
theorem compositionConstant_mono_lipschitz {a : ℝ} (ha : 0 ≤ a) (k : ℕ)
    {z L L' : ℝ} (hz : 0 ≤ z) (hL : 0 ≤ L) (hLL' : L ≤ L') :
    compositionConstant a k z L ≤ compositionConstant a k z L' := by
  induction k generalizing z with
  | zero => exact add_le_add le_rfl (Real.rpow_le_rpow hL hLL' ha)
  | succ k ih =>
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (ih (z := 3*z) (by positivity))
      (mul_nonneg (Nat.cast_nonneg (productConstant k)) hz))

/-- At EVERY positive order the full original norm controls r times the
actual derivative supremum, with no order-reduction loss. -/
theorem MemScaledHolder.weighted_derivative_sup_le {s : Set E} (hsq : UniqueDiffOn ℝ s)
    {k : ℕ} (hk : 1 ≤ k) {a r : ℝ} {u : E → F} (hu : MemScaledHolder s k a r u) :
    r * (eSupNormOn s (_root_.fderivWithin ℝ u s)).toReal ≤ scaledHolderNorm s k a r u := by
  have h := weighted_jet_sup_le_eScaledHolderNorm s k 1 a r u hk
  simp only [pow_one,eSupNormOn_jet_one s hsq] at h
  have hh := ENNReal.toReal_mono hu.2.2.2.2.ne h
  simpa only [scaledHolderNorm,ENNReal.toReal_mul,ENNReal.toReal_ofReal hu.2.2.1.le] using hh

/-- FULL all-positive-order source estimate depends ONLY on the actual
normalized inner norm z=norm(g)/R. No independent Lipschitz constant,
prescribed derivative or output bound remains in the hypotheses. -/
theorem scaledHolderNorm_comp_positive_order_le {s : Set E} {t : Set F}
    (hs : Convex ℝ s) (hsq : UniqueDiffOn ℝ s) (htq : UniqueDiffOn ℝ t)
    {k : ℕ} (hk : 1 ≤ k) {a r R : ℝ} {f : F → G} {g : E → F}
    (hf : MemScaledHolder t k a R f) (hg : MemScaledHolder s k a r g)
    (hmap : MapsTo g s t) (hd : ∀ x ∈ s, ∀ y ∈ s, dist x y ≤ 2*r) :
    let z := scaledHolderNorm s k a r g/R
    scaledHolderNorm s k a r (f ∘ g) ≤ compositionConstant a k z z * scaledHolderNorm t k a R f := by
  dsimp only
  have hD : 0 < 2*r := by linarith [hg.2.2.1]
  have hg1 := hg.of_order_le hk hs hsq hD hd
  have h := scaledHolderNorm_comp_le hs hsq htq k (scaledHolderNorm s k a r g) hf hg
    (hg1.lipschitzOnWith_derivative_sup hs hsq) hmap hd (scaledHolderNorm_nonneg s k a r g) (le_refl _)
  have hz : 0 ≤ scaledHolderNorm s k a r g/R := div_nonneg (scaledHolderNorm_nonneg s k a r g) hf.2.2.1.le
  have hL : 0 ≤ r*(eSupNormOn s (_root_.fderivWithin ℝ g s)).toReal/R :=
    div_nonneg (mul_nonneg hg.2.2.1.le ENNReal.toReal_nonneg) hf.2.2.1.le
  have hLz : r*(eSupNormOn s (_root_.fderivWithin ℝ g s)).toReal/R ≤ scaledHolderNorm s k a r g/R :=
    div_le_div_of_nonneg_right (hg.weighted_derivative_sup_le hsq hk) hf.2.2.1.le
  exact h.trans (mul_le_mul_of_nonneg_right (compositionConstant_mono_lipschitz hf.1.le k hz hL hLz)
    (scaledHolderNorm_nonneg t k a R f))


end SteklovLean.Realization.Finite.ScaledHolder


