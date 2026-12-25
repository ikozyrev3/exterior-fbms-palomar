module

public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars
public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Analysis.Calculus.FDeriv.Partial
public import Mathlib.Analysis.Calculus.IteratedDeriv.ConvergenceOnBall
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.Calculus.TaylorIntegral
public import Mathlib.Analysis.Complex.OperatorNorm
public import Mathlib.Analysis.FunctionalSpaces.SobolevInequality
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.CategoryTheory.Limits.Types.Pushouts
public import Mathlib.Data.Prod.Lex
public import Mathlib.Data.Sym.Card
public import Mathlib.Geometry.Manifold.IntegralCurve.UniformTime
public import Mathlib.Geometry.Manifold.SmoothApprox
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.NumberTheory.Harmonic.Bounds
public import Mathlib.NumberTheory.ZetaValues
public import Mathlib.Topology.Category.TopCat.Limits.Pullbacks
public import Mathlib.Topology.ContinuousMap.Units
public import Mathlib.Topology.ShrinkingLemma
public import Mathlib.Topology.Subpath
public import Mathlib.Topology.TietzeExtension
public import SteklovLean.Realization.Finite.BridgeLogTail
public import SteklovLean.Realization.Finite.ScaledHolderRadiusComparison

@[expose] public section

/-!
# Gluing scaled Hölder norms

A function whose scaled norms are bounded by `e` on relatively open pieces of a domain, such that any
two points closer than the scale lie in a common piece, has norm at most `(k+3) e` on the whole domain.
In particular the dyadic rings `r ≤ |x| ≤ 2r`, `R ≤ r ≤ 2R`, control the ring `R ≤ |x| ≤ 4R`.
-/

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite.BridgeTail
open ScaledHolder BridgeScale

section Cover
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {s : Set E} {k : ℕ} {a r : ℝ} {u : E → F}

theorem jet_le (h : MemScaledHolder s k a r u) {j : ℕ} (hj : j ≤ k) {x : E} (hx : x ∈ s) :
    r^j*‖iteratedFDerivWithin ℝ j u s x‖ ≤ scaledHolderNorm s k a r u := by
  have H : ENNReal.ofReal (r^j)*ENNReal.ofReal ‖iteratedFDerivWithin ℝ j u s x‖ ≤
      eScaledHolderNorm s k a r u := by
    refine le_trans ?_ le_self_add
    refine le_trans (mul_le_mul' le_rfl ?_) (Finset.single_le_sum
      (f := fun j => ENNReal.ofReal (r^j)*eSupNormOn s (iteratedFDerivWithin ℝ j u s))
      (fun _ _ => zero_le) (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)))
    exact le_iSup (fun y : s => ENNReal.ofReal ‖iteratedFDerivWithin ℝ j u s y‖) ⟨x,hx⟩
  rw [← ENNReal.ofReal_mul (pow_nonneg h.2.2.1.le j)] at H
  exact (ENNReal.ofReal_le_iff_le_toReal h.2.2.2.2.ne).mp H

theorem holder_le (h : MemScaledHolder s k a r u) {x y : E} (hx : x ∈ s) (hy : y ∈ s) :
    r^((k:ℝ)+a)*(‖iteratedFDerivWithin ℝ k u s x-iteratedFDerivWithin ℝ k u s y‖/dist x y^a) ≤
      scaledHolderNorm s k a r u := by
  have H : ENNReal.ofReal (r^((k:ℝ)+a))*ENNReal.ofReal
      (‖iteratedFDerivWithin ℝ k u s x-iteratedFDerivWithin ℝ k u s y‖/dist x y^a) ≤
      eScaledHolderNorm s k a r u := by
    refine le_trans (mul_le_mul' le_rfl ?_) le_add_self
    exact (le_iSup (fun z : s => ENNReal.ofReal (‖iteratedFDerivWithin ℝ k u s x-
      iteratedFDerivWithin ℝ k u s z‖/dist x z^a)) ⟨y,hy⟩).trans
      (le_iSup (fun w : s => ⨆ z : s, ENNReal.ofReal (‖iteratedFDerivWithin ℝ k u s w-
      iteratedFDerivWithin ℝ k u s z‖/dist (w:E) z^a)) ⟨x,hx⟩)
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg h.2.2.1.le _)] at H
  exact (ENNReal.ofReal_le_iff_le_toReal h.2.2.2.2.ne).mp H

/-- Pointwise bounds of the jets and of the top Hölder quotient give the scaled norm. -/
theorem norm_of_pointwise (ha : 0 < a) (ha1 : a < 1) (hr : 0 < r) {A : ℝ} (hA : 0 ≤ A)
    (hu : ContDiffOn ℝ k u s)
    (hj : ∀ j ≤ k, ∀ x ∈ s, r^j*‖iteratedFDerivWithin ℝ j u s x‖ ≤ A)
    (hh : ∀ x ∈ s, ∀ y ∈ s, r^((k:ℝ)+a)*
      (‖iteratedFDerivWithin ℝ k u s x-iteratedFDerivWithin ℝ k u s y‖/dist x y^a) ≤ 2*A) :
    MemScaledHolder s k a r u ∧ scaledHolderNorm s k a r u ≤ (k+3)*A := by
  have H : eScaledHolderNorm s k a r u ≤ ENNReal.ofReal ((k+3)*A) := by
    have h₁ : ∑ j ∈ Finset.range (k+1), ENNReal.ofReal (r^j)*
        eSupNormOn s (iteratedFDerivWithin ℝ j u s) ≤ ENNReal.ofReal ((k+1)*A) := by
      refine (Finset.sum_le_card_nsmul _ _ (ENNReal.ofReal A) fun j hj' => ?_).trans ?_
      · unfold eSupNormOn
        rw [ENNReal.mul_iSup]
        refine iSup_le fun x => ?_
        rw [← ENNReal.ofReal_mul (pow_nonneg hr.le j)]
        exact ENNReal.ofReal_le_ofReal
          (hj j (Nat.le_of_lt_succ (Finset.mem_range.mp hj')) x x.2)
      · rw [Finset.card_range,nsmul_eq_mul,ENNReal.ofReal_mul (by positivity)]
        refine le_of_eq (congrArg (· * _) ?_)
        rw [← Nat.cast_succ,ENNReal.ofReal_natCast]
    have h₂ : ENNReal.ofReal (r^((k:ℝ)+a))*
        eHolderSeminormOn s a (iteratedFDerivWithin ℝ k u s) ≤ ENNReal.ofReal (2*A) := by
      unfold eHolderSeminormOn
      simp only [ENNReal.mul_iSup]
      refine iSup_le fun x => iSup_le fun y => ?_
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _)]
      exact ENNReal.ofReal_le_ofReal (hh x x.2 y y.2)
    refine (add_le_add h₁ h₂).trans_eq ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1; ring
  exact ⟨⟨ha,ha1,hr,hu,H.trans_lt ENNReal.ofReal_lt_top⟩,
    ENNReal.toReal_le_of_le_ofReal (by positivity) H⟩

/-- Gluing over a cover with the Lebesgue number `r`. -/
theorem glue_cover {ι : Type*} (hs : UniqueDiffOn ℝ s) (t : ι → Set E) (ρ : ι → ℝ)
    (ht : ∀ i, UniqueDiffOn ℝ (t i)) (hts : ∀ i, t i ⊆ s) (hr : 0 < r) (hρ : ∀ i, r ≤ ρ i)
    (cover : ∀ x ∈ s, ∃ i, x ∈ t i ∧ t i ∈ 𝓝[s] x)
    (pair : ∀ x ∈ s, ∀ y ∈ s, (∃ i, x ∈ t i ∧ y ∈ t i) ∨ r ≤ dist x y) {A : ℝ} (hA : 0 ≤ A)
    (ha : 0 < a) (ha1 : a < 1)
    (h : ∀ i, MemScaledHolder (t i) k a (ρ i) u ∧ scaledHolderNorm (t i) k a (ρ i) u ≤ A) :
    MemScaledHolder s k a r u ∧ scaledHolderNorm s k a r u ≤ (k+3)*A := by
  have m (i) : MemScaledHolder (t i) k a r u := (h i).1.change_radius hr
  have n (i) : scaledHolderNorm (t i) k a r u ≤ A := by
    have := scaledHolderNorm_radius_le (h i).1 hr (Λ := 1) le_rfl (by simpa using hρ i)
    rw [one_pow,one_mul] at this
    exact this.trans (h i).2
  have hu : ContDiffOn ℝ k u s := fun x hx => by
    obtain ⟨i,xi,ni⟩ := cover x hx
    exact ((m i).2.2.2.1 x xi).mono_of_mem_nhdsWithin ni
  have e (i) (j : ℕ) (hj : j ≤ k) (x) (hx : x ∈ t i) :
      iteratedFDerivWithin ℝ j u (t i) x = iteratedFDerivWithin ℝ j u s x :=
    iteratedFDerivWithin_subset (hts i) (ht i) hs (hu.of_le (by exact_mod_cast hj)) hx
  have jet (j : ℕ) (hj : j ≤ k) (x) (hx : x ∈ s) : r^j*‖iteratedFDerivWithin ℝ j u s x‖ ≤ A := by
    obtain ⟨i,xi,_⟩ := cover x hx
    rw [← e i j hj x xi]
    exact (jet_le (m i) hj xi).trans (n i)
  refine norm_of_pointwise ha ha1 hr hA hu jet fun x hx y hy => ?_
  rcases pair x hx y hy with ⟨i,xi,yi⟩ | far
  · rw [← e i k le_rfl x xi,← e i k le_rfl y yi]
    exact ((holder_le (m i) xi yi).trans (n i)).trans (by linarith)
  · have d : 0 < dist x y := hr.trans_le far
    have p : r^a ≤ dist x y^a := Real.rpow_le_rpow hr.le far ha.le
    have ra : 0 < r^a := Real.rpow_pos_of_pos hr a
    rw [Real.rpow_add hr,Real.rpow_natCast]
    have t₁ := norm_sub_le (iteratedFDerivWithin ℝ k u s x) (iteratedFDerivWithin ℝ k u s y)
    have t₂ := mul_le_mul_of_nonneg_left t₁ (pow_nonneg hr.le k)
    have t₃ : r^k*‖iteratedFDerivWithin ℝ k u s x-iteratedFDerivWithin ℝ k u s y‖ ≤ 2*A := by
      linarith [jet k le_rfl x hx,jet k le_rfl y hy]
    calc _ = r^k*‖iteratedFDerivWithin ℝ k u s x-iteratedFDerivWithin ℝ k u s y‖*
          (r^a/dist x y^a) := by ring
      _ ≤ r^k*‖iteratedFDerivWithin ℝ k u s x-iteratedFDerivWithin ℝ k u s y‖*1 :=
          mul_le_mul_of_nonneg_left ((div_le_one (ra.trans_le p)).mpr p) (by positivity)
      _ ≤ 2*A := by rw [mul_one]; exact t₃
end Cover

/-- The dyadic ring `r ≤ |x| ≤ 2r`, full or half. -/
def dyadicRing (half : Bool) (r : ℝ) : Set ℂ :=
  if half then complexHalfAnnulus r (2*r) else closedAnnulus r (2*r)

theorem mem_dyadicRing {half : Bool} {r : ℝ} {x : ℂ} :
    x ∈ dyadicRing half r ↔ r ≤ ‖x‖ ∧ ‖x‖ ≤ 2*r ∧ (half = true → 0 ≤ x.re) := by
  cases half <;> simp [dyadicRing,complexHalfAnnulus,closedAnnulus,and_assoc]

theorem mem_matchingRing {half : Bool} {r : ℝ} {x : ℂ} :
    x ∈ matchingRing half r ↔ r ≤ ‖x‖ ∧ ‖x‖ ≤ 4*r ∧ (half = true → 0 ≤ x.re) := by
  cases half <;> simp [matchingRing,complexHalfAnnulus,closedAnnulus,and_assoc]

/-- **Gluing over dyadic rings.** -/
theorem glue_ring (half : Bool) {k : ℕ} {α R A : ℝ} {u : ℂ → ℝ} (ha : 0 < α) (ha1 : α < 1)
    (hR : 0 < R) (hA : 0 ≤ A)
    (h : ∀ r ∈ Icc R (2*R), MemScaledHolder (dyadicRing half r) k α r u ∧
      scaledHolderNorm (dyadicRing half r) k α r u ≤ A) :
    MemScaledHolder (matchingRing half R) k α R u ∧
    scaledHolderNorm (matchingRing half R) k α R u ≤ (k+3)*A := by
  have uq (r : ℝ) (hr : 0 < r) : UniqueDiffOn ℝ (dyadicRing half r) := by
    cases half
    · exact closedAnnulus_uniqueDiffOn hr (by linarith)
    · exact complexHalfAnnulus_uniqueDiffOn hr (by linarith)
  refine glue_cover (ι := Icc R (2*R)) (matching_unique half hR) (fun r => dyadicRing half r)
    (fun r => r) (fun r => uq r (hR.trans_le r.2.1)) (fun r x hx => ?_) hR (fun r => r.2.1)
    (fun x hx => ?_) (fun x hx y hy => ?_) hA ha ha1 (fun r => h r r.2)
  · rw [mem_dyadicRing] at hx
    rw [mem_matchingRing]
    exact ⟨r.2.1.trans hx.1,by linarith [hx.2.1,r.2.2],hx.2.2⟩
  · rw [mem_matchingRing] at hx
    -- a dyadic ring which is a relative neighbourhood of `x`
    have key (r : ℝ) (hr : r ∈ Icc R (2*R)) (h₁ : r < ‖x‖ ∨ r = R) (h₂ : ‖x‖ < 2*r ∨ r = 2*R) :
        ∃ i : Icc R (2*R), x ∈ dyadicRing half i ∧ dyadicRing half i ∈ 𝓝[matchingRing half R] x := by
      have b₁ : r ≤ ‖x‖ := h₁.elim le_of_lt fun e => e ▸ hx.1
      have b₂ : ‖x‖ ≤ 2*r := h₂.elim le_of_lt fun e => by rw [e]; linarith [hx.2.1]
      refine ⟨⟨r,hr⟩,mem_dyadicRing.mpr ⟨b₁,b₂,hx.2.2⟩,?_⟩
      have n₁ : ∀ᶠ y in 𝓝[matchingRing half R] x, r ≤ ‖y‖ := by
        rcases h₁ with h₁ | h₁
        · exact ((continuous_norm.tendsto x).eventually (lt_mem_nhds h₁)).filter_mono
            nhdsWithin_le_nhds |>.mono fun _ => le_of_lt
        · filter_upwards [self_mem_nhdsWithin] with y hy
          rw [h₁]; exact (mem_matchingRing.mp hy).1
      have n₂ : ∀ᶠ y in 𝓝[matchingRing half R] x, ‖y‖ ≤ 2*r := by
        rcases h₂ with h₂ | h₂
        · exact ((continuous_norm.tendsto x).eventually (gt_mem_nhds h₂)).filter_mono
            nhdsWithin_le_nhds |>.mono fun _ => le_of_lt
        · filter_upwards [self_mem_nhdsWithin] with y hy
          rw [h₂]; linarith [(mem_matchingRing.mp hy).2.1]
      filter_upwards [n₁,n₂,self_mem_nhdsWithin] with y y₁ y₂ y₃
      exact mem_dyadicRing.mpr ⟨y₁,y₂,(mem_matchingRing.mp y₃).2.2⟩
    rcases lt_trichotomy ‖x‖ (2*R) with g | g | g
    · exact key R ⟨le_rfl,by linarith⟩ (.inr rfl) (.inl g)
    · exact key (3/2*R) ⟨by linarith,by linarith⟩ (.inl (by linarith)) (.inl (by linarith))
    · exact key (2*R) ⟨by linarith,le_rfl⟩ (.inl g) (.inr rfl)
  · rw [mem_matchingRing] at hx hy
    have sym : ∀ x y : ℂ, R ≤ ‖x‖ → ‖y‖ ≤ 4*R → (half = true → 0 ≤ x.re) →
        (half = true → 0 ≤ y.re) → ‖x‖ ≤ ‖y‖ →
        (∃ i : Icc R (2*R), x ∈ dyadicRing half i ∧ y ∈ dyadicRing half i) ∨ R ≤ dist x y := by
      intro x y x₁ y₂ x₃ y₃ hxy
      rcases le_total ‖y‖ (2*‖x‖) with g | g
      · left
        refine ⟨⟨min ‖x‖ (2*R),le_min x₁ (by linarith),min_le_right _ _⟩,?_,?_⟩ <;>
          rw [mem_dyadicRing] <;> dsimp only
        · refine ⟨min_le_left _ _,?_,x₃⟩
          rcases min_cases ‖x‖ (2*R) with ⟨e,_⟩ | ⟨e,_⟩ <;> rw [e] <;> linarith
        · refine ⟨(min_le_left _ _).trans hxy,?_,y₃⟩
          rcases min_cases ‖x‖ (2*R) with ⟨e,_⟩ | ⟨e,_⟩ <;> rw [e] <;> linarith
      · right
        have := norm_sub_norm_le y x
        rw [dist_comm,dist_eq_norm]; linarith
    rcases le_total ‖x‖ ‖y‖ with g | g
    · exact sym x y hx.1 hy.2.1 hx.2.2 hy.2.2 g
    · rcases sym y x hy.1 hx.2.1 hy.2.2 hx.2.2 g with ⟨i,p,q⟩ | far
      · exact .inl ⟨i,q,p⟩
      · exact .inr (by rwa [dist_comm])

end SteklovLean.Realization.Finite.BridgeTail
