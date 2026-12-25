module

public import SteklovLean.Realization.Finite.ScaledHolderDerivative

@[expose] public section

noncomputable section
open Set
open scoped ENNReal Topology BigOperators ContDiff
set_option autoImplicit false
namespace SteklovLean.Realization.Finite.ScaledHolder
variable {E F G H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- The original quantity depends ONLY on the original restriction, for
all genuine within-domain jets, with no extension data. -/
theorem eScaledHolderNorm_congr (s : Set E) (k : ℕ) (a r : ℝ) {f g : E → F}
    (he : EqOn f g s) : eScaledHolderNorm s k a r f = eScaledHolderNorm s k a r g := by
  unfold eScaledHolderNorm
  congr 1
  · apply Finset.sum_congr rfl
    intro j _
    rw [eSupNormOn_congr s (he.iteratedFDerivWithin j)]
  · rw [eHolderSeminormOn_congr s a (he.iteratedFDerivWithin k)]

theorem MemScaledHolder.congr {s : Set E} {k : ℕ} {a r : ℝ} {f g : E → F}
    (hf : MemScaledHolder s k a r f) (he : EqOn f g s) : MemScaledHolder s k a r g := by
  refine ⟨hf.1,hf.2.1,hf.2.2.1,hf.2.2.2.1.congr he.symm,?_⟩
  rw [← eScaledHolderNorm_congr s k a r he]
  exact hf.2.2.2.2

/-- ALL-ORDER closure of the original finite Holder classes under ANY
actual continuous bilinear operator. The induction uses genuine within
Frechet differentiation, original finite norms and actual convex geometry. -/
theorem memScaledHolder_bilinear {s : Set E} (hs : Convex ℝ s) (huq : UniqueDiffOn ℝ s)
    {D : ℝ} (hD : 0 < D) (hd : ∀ x ∈ s, ∀ y ∈ s, dist x y ≤ D)
    (k : ℕ) (B : F →L[ℝ] G →L[ℝ] H) {a r : ℝ} {f : E → F} {g : E → G}
    (hf : MemScaledHolder s k a r f) (hg : MemScaledHolder s k a r g) :
    MemScaledHolder s k a r (fun x => B (f x) (g x)) := by
  induction k generalizing F G H with
  | zero =>
    have hSf : eSupNormOn s f < ⊤ := by
      simpa only [eSupNormOn_jet_zero] using hf.jet_sup_lt_top (le_refl 0)
    have hSg : eSupNormOn s g < ⊤ := by
      simpa only [eSupNormOn_jet_zero] using hg.jet_sup_lt_top (le_refl 0)
    have hHf : eHolderSeminormOn s a f < ⊤ := by
      simpa only [eHolderSeminormOn_jet_zero] using hf.top_holder_lt_top
    have hHg : eHolderSeminormOn s a g < ⊤ := by
      simpa only [eHolderSeminormOn_jet_zero] using hg.top_holder_lt_top
    apply (memScaledHolder_iff_components s _ 0 a r).mpr
    refine ⟨hf.1,hf.2.1,hf.2.2.1,?_,?_,?_⟩
    · exact B.isBoundedBilinearMap.contDiff.comp_contDiffOn (hf.2.2.2.1.prodMk hg.2.2.2.1)
    · intro j hj
      have he : j = 0 := by omega
      subst j
      rw [eSupNormOn_jet_zero]
      exact lt_of_le_of_lt (eSupNormOn_bilinear_le s B f g)
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.mul_lt_top hSf hSg))
    · rw [eHolderSeminormOn_jet_zero]
      exact lt_of_le_of_lt (eHolderSeminormOn_bilinear_le s a B f g)
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
          (ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top hSf hHg,ENNReal.mul_lt_top hHf hSg⟩))
  | succ k ih =>
    have hfk : MemScaledHolder s k a r f := hf.of_order_le (Nat.le_succ k) hs huq hD hd
    have hgk : MemScaledHolder s k a r g := hg.of_order_le (Nat.le_succ k) hs huq hD hd
    have hDf := hf.fderivWithin huq
    have hDg := hg.fderivWithin huq
    have hR : MemScaledHolder s k a r (fun x => B.precompR E (f x) (_root_.fderivWithin ℝ g s x)) :=
      ih (B.precompR E) hfk hDg
    have hL : MemScaledHolder s k a r (fun x => B.precompL E (_root_.fderivWithin ℝ f s x) (g x)) :=
      ih (B.precompL E) hDf hgk
    have hsum := hR.add hL huq
    have he : EqOn (fun x => B.precompR E (f x) (_root_.fderivWithin ℝ g s x) +
        B.precompL E (_root_.fderivWithin ℝ f s x) (g x))
        (_root_.fderivWithin ℝ (fun x => B (f x) (g x)) s) s := by
      intro x hx
      exact (B.fderivWithin_of_bilinear (hf.2.2.2.1.differentiableOn (by norm_num) x hx)
        (hg.2.2.2.1.differentiableOn (by norm_num) x hx) (huq x hx)).symm
    apply (memScaledHolder_succ_iff s huq _ k a hf.2.2.1).mpr
    refine ⟨?_,?_,hsum.congr he⟩
    · exact (B.isBoundedBilinearMap.contDiff.comp_contDiffOn
        (hf.2.2.2.1.prodMk hg.2.2.2.1)).differentiableOn (by norm_num)
    · have hSf : eSupNormOn s f < ⊤ := by
        simpa only [eSupNormOn_jet_zero] using hf.jet_sup_lt_top (Nat.zero_le (k+1))
      have hSg : eSupNormOn s g < ⊤ := by
        simpa only [eSupNormOn_jet_zero] using hg.jet_sup_lt_top (Nat.zero_le (k+1))
      exact lt_of_le_of_lt (eSupNormOn_bilinear_le s B f g)
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.mul_lt_top hSf hSg))

/-- Actual scalar products preserve the original finite class at EVERY k. -/
theorem MemScaledHolder.mul {s : Set E} {D : ℝ} (hs : Convex ℝ s) (huq : UniqueDiffOn ℝ s)
    (hD : 0 < D) (hd : ∀ x ∈ s, ∀ y ∈ s, dist x y ≤ D)
    {k : ℕ} {a r : ℝ} {f g : E → ℝ}
    (hf : MemScaledHolder s k a r f) (hg : MemScaledHolder s k a r g) :
    MemScaledHolder s k a r (fun x => f x*g x) :=
  memScaledHolder_bilinear hs huq hD hd k (ContinuousLinearMap.mul ℝ ℝ) hf hg

/-- Scalar fields times genuine tensor-valued fields at EVERY order. -/
theorem MemScaledHolder.smul {s : Set E} {D : ℝ} (hs : Convex ℝ s) (huq : UniqueDiffOn ℝ s)
    (hD : 0 < D) (hd : ∀ x ∈ s, ∀ y ∈ s, dist x y ≤ D)
    {k : ℕ} {a r : ℝ} {f : E → ℝ} {g : E → F}
    (hf : MemScaledHolder s k a r f) (hg : MemScaledHolder s k a r g) :
    MemScaledHolder s k a r (fun x => f x • g x) :=
  memScaledHolder_bilinear hs huq hD hd k (ContinuousLinearMap.lsmul ℝ ℝ) hf hg


/-- Full ORIGINAL all-order norm triangle inequality, with actual jet
addition derived from original Ck regularity on the same domain. -/
theorem eScaledHolderNorm_add_le (s : Set E) (hs : UniqueDiffOn ℝ s) (k : ℕ) (a r : ℝ)
    {f g : E → F} (hf : ContDiffOn ℝ k f s) (hg : ContDiffOn ℝ k g s) :
    eScaledHolderNorm s k a r (fun x => f x+g x) ≤
      eScaledHolderNorm s k a r f + eScaledHolderNorm s k a r g := by
  have he (j : ℕ) (hj : j ≤ k) : EqOn
      (iteratedFDerivWithin ℝ j (fun x => f x+g x) s)
      (fun x => iteratedFDerivWithin ℝ j f s x + iteratedFDerivWithin ℝ j g s x) s := by
    intro x hx
    exact iteratedFDerivWithin_add_apply ((hf.of_le (by exact_mod_cast hj)) x hx)
      ((hg.of_le (by exact_mod_cast hj)) x hx) hs hx
  have hS (j : ℕ) (hj : j ≤ k) :
      eSupNormOn s (iteratedFDerivWithin ℝ j (fun x => f x+g x) s) ≤
        eSupNormOn s (iteratedFDerivWithin ℝ j f s) + eSupNormOn s (iteratedFDerivWithin ℝ j g s) := by
    rw [eSupNormOn_congr s (he j hj)]
    exact eSupNormOn_add_le s _ _
  have hH : eHolderSeminormOn s a (iteratedFDerivWithin ℝ k (fun x => f x+g x) s) ≤
      eHolderSeminormOn s a (iteratedFDerivWithin ℝ k f s) + eHolderSeminormOn s a (iteratedFDerivWithin ℝ k g s) := by
    rw [eHolderSeminormOn_congr s a (he k (le_refl k))]
    exact eHolderSeminormOn_add_le s a _ _
  unfold eScaledHolderNorm
  calc
    _ ≤ (∑ j ∈ Finset.range (k+1), ENNReal.ofReal (r^j) *
          (eSupNormOn s (iteratedFDerivWithin ℝ j f s) + eSupNormOn s (iteratedFDerivWithin ℝ j g s))) +
        ENNReal.ofReal (r^((k : ℝ)+a)) * (eHolderSeminormOn s a (iteratedFDerivWithin ℝ k f s) +
          eHolderSeminormOn s a (iteratedFDerivWithin ℝ k g s)) :=
      add_le_add (Finset.sum_le_sum (fun j hj => mul_le_mul' le_rfl
        (hS j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))))) (mul_le_mul' le_rfl hH)
    _ = _ := by simp_rw [mul_add]; rw [Finset.sum_add_distrib]; ac_rfl

/-- A genuine partial sum of original weighted jets is bounded by the
original FULL source norm, with no factor depending on derivative order. -/
theorem partial_jet_sum_le_eScaledHolderNorm (s : Set E) (k m : ℕ) (a r : ℝ)
    (u : E → F) (hm : m ≤ k) :
    (∑ j ∈ Finset.range (m+1), ENNReal.ofReal (r^j) * eSupNormOn s (iteratedFDerivWithin ℝ j u s)) ≤
      eScaledHolderNorm s k a r u := by
  apply le_trans _ le_self_add
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono (Nat.succ_le_succ hm)) (fun _ _ _ => zero_le)

/-- Quantitative order reduction with constant THREE, independent of
physical radius, derivative orders and source alpha in (0,1). -/
theorem MemScaledHolder.eNorm_lower_order_le_three {s : Set E} {k m : ℕ} {a r : ℝ}
    {u : E → F} (hu : MemScaledHolder s k a r u) (hm : m < k)
    (hs : Convex ℝ s) (huq : UniqueDiffOn ℝ s)
    (hd : ∀ x ∈ s, ∀ y ∈ s, dist x y ≤ 2*r) :
    eScaledHolderNorm s m a r u ≤ 3 * eScaledHolderNorm s k a r u := by
  have hc : ENNReal.ofReal ((2 : ℝ)^(1-a)) ≤ 2 := by
    rw [ENNReal.ofReal_le_ofNat]
    calc
      _ ≤ (2 : ℝ)^((1 : ℝ)) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [hu.1])
      _ = _ := Real.rpow_one _
  have hH := (hu.weighted_lower_jet_holder_le hs huq hd hm).trans (mul_le_mul' hc le_rfl)
  calc
    eScaledHolderNorm s m a r u ≤ eScaledHolderNorm s k a r u + 2 * eScaledHolderNorm s k a r u :=
      add_le_add (partial_jet_sum_le_eScaledHolderNorm s k m a r u hm.le) hH
    _ = _ := by ring

/-- The same uniform order-reduction estimate for actual finite REAL source
norms; all finiteness needed for real comparison comes from the original class. -/
theorem MemScaledHolder.norm_lower_order_le_three {s : Set E} {k m : ℕ} {a r : ℝ}
    {u : E → F} (hu : MemScaledHolder s k a r u) (hm : m < k)
    (hs : Convex ℝ s) (huq : UniqueDiffOn ℝ s)
    (hd : ∀ x ∈ s, ∀ y ∈ s, dist x y ≤ 2*r) :
    scaledHolderNorm s m a r u ≤ 3 * scaledHolderNorm s k a r u := by
  have h := ENNReal.toReal_mono (ne_of_lt (ENNReal.mul_lt_top (by norm_num : (3 : ℝ≥0∞) < ⊤) hu.2.2.2.2))
    (hu.eNorm_lower_order_le_three hm hs huq hd)
  simpa only [scaledHolderNorm,ENNReal.toReal_mul,ENNReal.toReal_ofNat] using h

end SteklovLean.Realization.Finite.ScaledHolder


