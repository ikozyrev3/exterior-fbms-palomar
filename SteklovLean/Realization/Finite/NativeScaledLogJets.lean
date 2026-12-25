module

public import SteklovLean.Realization.Finite.NativeQuadraticLogJets

@[expose] public section

/-! The quadratic-logarithmic part of the normalized Green error. -/
noncomputable section
open Set
open scoped ContDiff Topology
namespace SteklovLean.Realization.Finite

/-- Smooth coefficient left after extracting the vanishing cosh-minus-cos
factor from the normalized error. -/
def nativeScaledLogCoefficient (p : ℝ × ℝ) (q : ArticlePoleCoordinates) : ℝ :=
  -(1 - p.2) * nonreflectedScaledPrefactor p.1 q.1.1 q.1.2

theorem nativeScaledLogCoefficient_contDiffAt (p : ℝ × ℝ) (q : ArticlePoleCoordinates)
    (hp : 0 ≤ p.1) :
    ContDiffAt ℝ ∞ (fun z : (ℝ × ℝ) × ArticlePoleCoordinates =>
      nativeScaledLogCoefficient z.1 z.2) (p,q) := by
  have hm : ContDiff ℝ ∞ (fun z : (ℝ × ℝ) × ArticlePoleCoordinates =>
      (z.1.1, (z.2.1.1,z.2.1.2))) := by fun_prop
  have hh := (nonreflectedScaledPrefactor_contDiffAt (p.1,(q.1.1,q.1.2)) hp).comp
    (p,q) hm.contDiffAt
  have ha : ContDiff ℝ ∞ (fun z : (ℝ × ℝ) × ArticlePoleCoordinates => -(1 - z.1.2)) := by fun_prop
  exact ha.contDiffAt.mul hh

/-- Uniform genuine coordinate jets of the smooth coefficient on a compact
native carrier and the full closed parameter square. -/
theorem nativeScaledLogCoefficient_compact_bound (n : ℕ)
    {K : Set ArticlePoleCoordinates} (hK : IsCompact K) :
    ∃ B : ℝ, 0 < B ∧ ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, ∀ q ∈ K,
      ‖iteratedFDeriv ℝ n (nativeScaledLogCoefficient p) q‖ ≤ B := by
  let S := (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ×ˢ K
  let H := fun z : (ℝ × ℝ) × ArticlePoleCoordinates => nativeScaledLogCoefficient z.1 z.2
  have hS : IsCompact S := (isCompact_Icc.prod isCompact_Icc).prod hK
  have hc : ContinuousOn (fun z => ‖iteratedFDeriv ℝ n H z‖) S := by
    intro z hz
    exact ((nativeScaledLogCoefficient_contDiffAt z.1 z.2 hz.1.1.1).continuousAt_iteratedFDeriv
      (by simp)).norm.continuousWithinAt
  obtain ⟨B, hB⟩ := hS.bddAbove_image hc
  refine ⟨max B 0 + 1, by positivity, ?_⟩
  intro p hp q hq
  have hh := parameterSlice_iteratedFDeriv_norm_le p q n
    (nativeScaledLogCoefficient_contDiffAt p q hp.1.1)
  exact hh.trans ((hB (mem_image_of_mem _ (show (p,q) ∈ S from ⟨hp,hq⟩))).trans
    (by linarith [le_max_left B 0]))

end SteklovLean.Realization.Finite

namespace SteklovLean.Realization.Finite

/-- The exact singular summand of the normalized nonreflected error, with
both native angles and both native heights independent. -/
def nativeScaledLogTerm (p : ℝ × ℝ) (q : ArticlePoleCoordinates) : ℝ :=
  nativeScaledLogCoefficient p q *
    (poleCoshCosFactor (articlePoleRelativePlaneCLM q) *
      interiorFlatLogTarget q.1.1 q.1.2 q.2.1 q.2.2)

theorem nativePole_product_contDiffAt (q : ArticlePoleCoordinates)
    (hne : Complex.exp ((q.1.1 : ℂ) + (q.2.1 : ℂ) * Complex.I) ≠
      Complex.exp ((q.1.2 : ℂ) + (q.2.2 : ℂ) * Complex.I)) :
    ContDiffAt ℝ ∞ (fun y : ArticlePoleCoordinates =>
      poleCoshCosFactor (articlePoleRelativePlaneCLM y) *
        interiorFlatLogTarget y.1.1 y.1.2 y.2.1 y.2.2) q := by
  have hmap : ContDiff ℝ ∞ (fun y : ArticlePoleCoordinates =>
      ((y.1.1,y.2.1),(y.1.2,y.2.2))) := by fun_prop
  have ht := (interiorFlatLogTarget_contDiffAt
    ((q.1.1,q.2.1),(q.1.2,q.2.2)) hne).comp q hmap.contDiffAt
  exact (poleCoshCosFactor_contDiff.contDiffAt.comp q
    articlePoleRelativePlaneCLM.contDiff.contDiffAt).mul ht

/-- All fixed coordinate jets of the singular summand retain the
quadratic vanishing factor on a shrinking punctured pole disk. -/
theorem exists_nativeScaledLogTerm_jet_bound (n : ℕ)
    {K : Set ArticlePoleCoordinates} (hK : IsCompact K) :
    ∃ C : ℝ, 0 < C ∧ ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
      ∀ q ∈ K, 0 < ‖articlePoleRelativePlaneCLM q‖ →
      ‖articlePoleRelativePlaneCLM q‖ ≤ 1 →
      Complex.exp ((q.1.1 : ℂ) + (q.2.1 : ℂ) * Complex.I) ≠
        Complex.exp ((q.1.2 : ℂ) + (q.2.2 : ℂ) * Complex.I) →
      ‖iteratedFDeriv ℝ n (nativeScaledLogTerm p) q‖ ≤
        C * (1 + |Real.log ‖articlePoleRelativePlaneCLM q‖|) *
          ‖articlePoleRelativePlaneCLM q‖^2 / ‖articlePoleRelativePlaneCLM q‖^n := by
  let L := articlePoleRelativePlaneCLM
  let G := fun q : ArticlePoleCoordinates =>
    poleCoshCosFactor (L q) * interiorFlatLogTarget q.1.1 q.1.2 q.2.1 q.2.2
  let B : ℕ → ℝ := fun i => Classical.choose (nativeScaledLogCoefficient_compact_bound i hK)
  have hb (i : ℕ) : 0 < B i ∧ ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, ∀ q ∈ K,
      ‖iteratedFDeriv ℝ i (nativeScaledLogCoefficient p) q‖ ≤ B i :=
    Classical.choose_spec (nativeScaledLogCoefficient_compact_bound i hK)
  let A : ℕ → ℝ := fun i => Classical.choose (exists_nativePole_quadratic_log_jet_bound i)
  have ha (i : ℕ) : 0 < A i ∧ ∀ q : ArticlePoleCoordinates, 0 < ‖L q‖ → ‖L q‖ ≤ 1 →
      Complex.exp ((q.1.1 : ℂ) + (q.2.1 : ℂ) * Complex.I) ≠
        Complex.exp ((q.1.2 : ℂ) + (q.2.2 : ℂ) * Complex.I) →
      ‖iteratedFDeriv ℝ i G q‖ ≤ (A i * ‖L‖^i) *
        (1 + |Real.log ‖L q‖|) * ‖L q‖^2 / ‖L q‖^i :=
    Classical.choose_spec (exists_nativePole_quadratic_log_jet_bound i)
  let D : ℕ → ℝ := fun i => A i * ‖L‖^i
  have hD (i : ℕ) : 0 ≤ D i := mul_nonneg (ha i).1.le (pow_nonneg (norm_nonneg _) _)
  let C := 1 + ∑ i ∈ Finset.range (n+1), (n.choose i : ℝ) * B i * D (n-i)
  have hC : 0 < C := by
    have hh : 0 ≤ ∑ i ∈ Finset.range (n+1), (n.choose i : ℝ) * B i * D (n-i) := by
      apply Finset.sum_nonneg
      intro i hi
      exact mul_nonneg (mul_nonneg (by positivity) (hb i).1.le) (hD _)
    dsimp [C]
    linarith
  refine ⟨C, hC, ?_⟩
  intro p hp q hq hr hr1 hne
  let r := ‖L q‖
  have hr0 : 0 < r := hr
  have hr' : r ≤ 1 := hr1
  let T := (1 + |Real.log r|) * r^2 / r^n
  have ht : 0 ≤ T := by dsimp [T]; positivity
  have hcf : ContDiffAt ℝ ∞ (nativeScaledLogCoefficient p) q :=
    (nativeScaledLogCoefficient_contDiffAt p q hp.1.1).comp q
      (show ContDiffAt ℝ ∞ (fun y : ArticlePoleCoordinates => (p,y)) q by fun_prop)
  have hg := nativePole_product_contDiffAt q hne
  have hprod := iteratedFDeriv_mul_norm_bound_at (nativeScaledLogCoefficient p) G q n hcf hg
  have hgi (i : ℕ) (hi : i ≤ n) : ‖iteratedFDeriv ℝ i G q‖ ≤ D i * T := by
    apply ((ha i).2 q hr hr1 hne).trans
    change (D i * (1 + |Real.log r|) * r^2 / r^i) ≤ D i * T
    have hh : r^n ≤ r^i := pow_le_pow_of_le_one hr0.le hr' hi
    have hh' : 1 / r^i ≤ 1 / r^n := one_div_le_one_div_of_le (pow_pos hr0 _) hh
    dsimp [T]
    calc
      _ = (D i * (1 + |Real.log r|) * r^2) * (1 / r^i) := by ring
      _ ≤ (D i * (1 + |Real.log r|) * r^2) * (1 / r^n) := by
        apply mul_le_mul_of_nonneg_left hh'
        exact mul_nonneg (mul_nonneg (hD i) (by positivity)) (sq_nonneg _)
      _ = _ := by ring
  change ‖iteratedFDeriv ℝ n (fun y => nativeScaledLogCoefficient p y * G y) q‖ ≤ _
  calc
    _ ≤ ∑ i ∈ Finset.range (n+1), (n.choose i : ℝ) *
        ‖iteratedFDeriv ℝ i (nativeScaledLogCoefficient p) q‖ *
          ‖iteratedFDeriv ℝ (n-i) G q‖ := hprod
    _ ≤ ∑ i ∈ Finset.range (n+1), ((n.choose i : ℝ) * B i * D (n-i)) * T := by
      apply Finset.sum_le_sum
      intro i hi
      have h1 := (hb i).2 p hp q hq
      have h2 := hgi (n-i) (Nat.sub_le _ _)
      calc
        _ ≤ ((n.choose i : ℝ) * B i) * (D (n-i) * T) := by
          exact mul_le_mul (mul_le_mul_of_nonneg_left h1 (by positivity))
            h2 (norm_nonneg _) (mul_nonneg (by positivity) (hb i).1.le)
        _ = _ := by ring
    _ = (C-1) * T := by simp [C, Finset.sum_mul]
    _ ≤ _ := by
      have hh : C * (1 + |Real.log ‖articlePoleRelativePlaneCLM q‖|) *
          ‖articlePoleRelativePlaneCLM q‖^2 / ‖articlePoleRelativePlaneCLM q‖^n = C * T := by
        dsimp [T, r, L]
        ring
      rw [hh]
      exact mul_le_mul_of_nonneg_right (by linarith) ht

/-- The normalized error in the four independent original coordinates. -/
def nativeScaledError (p : ℝ × ℝ) (q : ArticlePoleCoordinates) : ℝ :=
  nonreflectedNormalizedFamily p q.1.1 q.1.2 (q.2.1 - q.2.2)

/-- The exact smooth remainder, pulled back to the native angular lifts. -/
def nativeScaledRemainder (p : ℝ × ℝ) (q : ArticlePoleCoordinates) : ℝ :=
  articleScaledSmoothRemainder p (q.1, q.2.1 - q.2.2)

theorem nativeScaledError_decomposition (p : ℝ × ℝ) (q : ArticlePoleCoordinates) :
    nativeScaledError p q = nativeScaledLogTerm p q + nativeScaledRemainder p q := by
  have ht := nonreflectedNormalizedFamily_eq_articleScaledDecomposition p
    (q.1, q.2.1 - q.2.2)
  have hfac : poleCoshCosFactor (articlePoleRelativePlaneCLM q) =
      Real.cosh (q.1.1-q.1.2) - Real.cos (q.2.1-q.2.2) := by
    rw [poleCoshCosFactor_coordinates, relativePlane_coordinates]
  have htar : interiorFlatLogTarget q.1.1 q.1.2 q.2.1 q.2.2 =
      interiorFlatLogTarget q.1.1 q.1.2 (q.2.1-q.2.2) 0 :=
    interiorFlatLogTarget_eq_relative _ _ _ _
  dsimp [nativeScaledError, nativeScaledLogTerm, nativeScaledLogCoefficient,
    nativeScaledRemainder]
  rw [ht, hfac, htar]
  unfold articleScaledTargetMultiplier
  ring

theorem nativeScaledRemainder_contDiffAt (p : ℝ × ℝ) (q : ArticlePoleCoordinates)
    (hp : 0 ≤ p.1) :
    ContDiffAt ℝ ∞ (fun z : (ℝ × ℝ) × ArticlePoleCoordinates =>
      nativeScaledRemainder z.1 z.2) (p,q) := by
  have hm : ContDiff ℝ ∞ (fun z : (ℝ × ℝ) × ArticlePoleCoordinates =>
      (z.1, (z.2.1, z.2.2.1-z.2.2.2))) := by fun_prop
  exact (articleScaledSmoothRemainder_contDiffAt (p,(q.1,q.2.1-q.2.2)) hp).comp
    (p,q) hm.contDiffAt

theorem nativeScaledRemainder_compact_bound (n : ℕ)
    {K : Set ArticlePoleCoordinates} (hK : IsCompact K) :
    ∃ B : ℝ, 0 < B ∧ ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, ∀ q ∈ K,
      ‖iteratedFDeriv ℝ n (nativeScaledRemainder p) q‖ ≤ B := by
  let S := (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ×ˢ K
  let H := fun z : (ℝ × ℝ) × ArticlePoleCoordinates => nativeScaledRemainder z.1 z.2
  have hS : IsCompact S := (isCompact_Icc.prod isCompact_Icc).prod hK
  have hc : ContinuousOn (fun z => ‖iteratedFDeriv ℝ n H z‖) S := by
    intro z hz
    exact ((nativeScaledRemainder_contDiffAt z.1 z.2 hz.1.1.1).continuousAt_iteratedFDeriv
      (by simp)).norm.continuousWithinAt
  obtain ⟨B, hB⟩ := hS.bddAbove_image hc
  refine ⟨max B 0 + 1, by positivity, ?_⟩
  intro p hp q hq
  have hh := parameterSlice_iteratedFDeriv_norm_le p q n
    (nativeScaledRemainder_contDiffAt p q hp.1.1)
  exact hh.trans ((hB (mem_image_of_mem _ (show (p,q) ∈ S from ⟨hp,hq⟩))).trans
    (by linarith [le_max_left B 0]))

/-- The complete normalized nonreflected error has a smooth component and
a quadratically vanishing logarithmic component, uniformly in the closed
parameter square. This bound is on the actual native coordinate jets. -/
theorem exists_nativeScaledError_jet_bound (n : ℕ)
    {K : Set ArticlePoleCoordinates} (hK : IsCompact K) :
    ∃ C : ℝ, 0 < C ∧ ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
      ∀ q ∈ K, 0 < ‖articlePoleRelativePlaneCLM q‖ →
      ‖articlePoleRelativePlaneCLM q‖ ≤ 1 →
      Complex.exp ((q.1.1 : ℂ) + (q.2.1 : ℂ) * Complex.I) ≠
        Complex.exp ((q.1.2 : ℂ) + (q.2.2 : ℂ) * Complex.I) →
      ‖iteratedFDeriv ℝ n (nativeScaledError p) q‖ ≤
        C * (1 + (1 + |Real.log ‖articlePoleRelativePlaneCLM q‖|) *
          ‖articlePoleRelativePlaneCLM q‖^2 / ‖articlePoleRelativePlaneCLM q‖^n) := by
  obtain ⟨A, hA, ha⟩ := exists_nativeScaledLogTerm_jet_bound n hK
  obtain ⟨B, hB, hb⟩ := nativeScaledRemainder_compact_bound n hK
  refine ⟨A+B, by positivity, ?_⟩
  intro p hp q hq hr hr1 hne
  have hl : ContDiffAt ℝ ∞ (nativeScaledLogTerm p) q := by
    have hc := (nativeScaledLogCoefficient_contDiffAt p q hp.1.1).comp q
      (show ContDiffAt ℝ ∞ (fun y : ArticlePoleCoordinates => (p,y)) q by fun_prop)
    exact hc.mul (nativePole_product_contDiffAt q hne)
  have hs : ContDiffAt ℝ ∞ (nativeScaledRemainder p) q :=
    (nativeScaledRemainder_contDiffAt p q hp.1.1).comp q
      (show ContDiffAt ℝ ∞ (fun y : ArticlePoleCoordinates => (p,y)) q by fun_prop)
  have he : nativeScaledError p = nativeScaledLogTerm p + nativeScaledRemainder p := by
    funext y
    exact nativeScaledError_decomposition p y
  rw [he, iteratedFDeriv_add_apply (hl.of_le (by simp)) (hs.of_le (by simp))]
  let D := (1 + |Real.log ‖articlePoleRelativePlaneCLM q‖|) *
    ‖articlePoleRelativePlaneCLM q‖^2 / ‖articlePoleRelativePlaneCLM q‖^n
  have hd : 0 ≤ D := by dsimp [D]; positivity
  have ha' : ‖iteratedFDeriv ℝ n (nativeScaledLogTerm p) q‖ ≤ A * D := by
    simpa only [D, mul_div_assoc, mul_assoc] using ha p hp q hq hr hr1 hne
  calc
    _ ≤ ‖iteratedFDeriv ℝ n (nativeScaledLogTerm p) q‖ +
      ‖iteratedFDeriv ℝ n (nativeScaledRemainder p) q‖ := norm_add_le _ _
    _ ≤ A * D + B := add_le_add ha' (hb p hp q hq)
    _ ≤ (A+B) * (1+D) := by nlinarith [mul_nonneg hB.le hd]

end SteklovLean.Realization.Finite


