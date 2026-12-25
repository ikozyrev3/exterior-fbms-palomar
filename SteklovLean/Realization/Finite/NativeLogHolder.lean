module

public import SteklovLean.Realization.Finite.NativeScaledLogJets
public import SteklovLean.Realization.Finite.ScaledHolderFromJets

@[expose] public section

/-! Radius-scaled Hölder estimates for the actual logarithmic summand. -/
noncomputable section
open Set
open scoped ContDiff
namespace SteklovLean.Realization.Finite

/-- A uniform radius-weighted estimate for the singular summand. -/
theorem exists_nativeScaledLogTerm_radius_jet_bound (j : ℕ)
    {K : Set ArticlePoleCoordinates} (hK : IsCompact K)
    {κ Λ : ℝ} (hκ : 0 < κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
      ∀ q ∈ K, ∀ r : ℝ, 0 < r →
      κ*r ≤ ‖articlePoleRelativePlaneCLM q‖ →
      ‖articlePoleRelativePlaneCLM q‖ ≤ 1 →
      ‖articlePoleRelativePlaneCLM q‖ ≤ Λ*r →
      Complex.exp ((q.1.1 : ℂ) + (q.2.1 : ℂ)*Complex.I) ≠
        Complex.exp ((q.1.2 : ℂ) + (q.2.2 : ℂ)*Complex.I) →
      r^j * ‖iteratedFDeriv ℝ j (nativeScaledLogTerm p) q‖ ≤
        C * (1+|Real.log κ|+|Real.log r|)*r^2 := by
  obtain ⟨A,hA,ha⟩ := exists_nativeScaledLogTerm_jet_bound j hK
  let D := (κ⁻¹)^j * Λ^2
  have hD : 0 ≤ D := by dsimp [D]; positivity
  refine ⟨A * (1+D), by positivity, ?_⟩
  intro p hp q hq r hr hlo hhi hupper hne
  let ρ := ‖articlePoleRelativePlaneCLM q‖
  have hρ : 0 < ρ := (mul_pos hκ hr).trans_le hlo
  have hlog : |Real.log ρ| ≤ |Real.log κ| + |Real.log r| := by
    rw [abs_of_nonpos (Real.log_nonpos hρ.le hhi)]
    have hh := Real.log_le_log (mul_pos hκ hr) hlo
    rw [Real.log_mul hκ.ne' hr.ne'] at hh
    linarith [neg_le_abs (Real.log κ), neg_le_abs (Real.log r)]
  have hratio : r^j / ρ^j ≤ (κ⁻¹)^j := by
    rw [← div_pow]
    apply pow_le_pow_left₀ (by positivity)
    rw [← one_div]
    apply (div_le_div_iff₀ hρ hκ).mpr
    nlinarith
  have hsq : ρ^2 ≤ Λ^2*r^2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ hρ.le hupper _
  have hh := ha p hp q hq hρ hhi hne
  change ‖iteratedFDeriv ℝ j (nativeScaledLogTerm p) q‖ ≤
    A*(1+|Real.log ρ|)*ρ^2/ρ^j at hh
  calc
    _ ≤ r^j * (A*(1+|Real.log ρ|)*ρ^2/ρ^j) :=
      mul_le_mul_of_nonneg_left hh (by positivity)
    _ = A * (r^j / ρ^j * ρ^2 * (1+|Real.log ρ|)) := by ring
    _ ≤ A * ((κ⁻¹)^j * (Λ^2*r^2) * (1+|Real.log κ|+|Real.log r|)) := by
      apply mul_le_mul_of_nonneg_left _ hA.le
      exact mul_le_mul (mul_le_mul hratio hsq (by positivity) (by positivity))
        (by linarith) (by positivity) (by positivity)
    _ ≤ _ := by
      dsimp [D]
      have hpos : 0 ≤ (1+|Real.log κ|+|Real.log r|)*r^2 := by positivity
      have hh : 0 ≤ A * ((1+|Real.log κ|+|Real.log r|)*r^2) :=
        mul_nonneg hA.le hpos
      nlinarith

/-- The singular part is smooth off the native diagonal. -/
theorem nativeScaledLogTerm_contDiffAt (p : ℝ × ℝ) (q : ArticlePoleCoordinates)
    (hp : 0 ≤ p.1)
    (hne : Complex.exp ((q.1.1 : ℂ) + (q.2.1 : ℂ)*Complex.I) ≠
        Complex.exp ((q.1.2 : ℂ) + (q.2.2 : ℂ)*Complex.I)) :
    ContDiffAt ℝ ∞ (nativeScaledLogTerm p) q := by
  have hc : ContDiffAt ℝ ∞ (nativeScaledLogCoefficient p) q :=
    (nativeScaledLogCoefficient_contDiffAt p q hp).comp q
      (show ContDiffAt ℝ ∞ (fun y : ArticlePoleCoordinates => (p,y)) q by fun_prop)
  exact hc.mul (nativePole_product_contDiffAt q hne)

/-- The scaled Hölder norm of the true singular summand on a physical
annulus patch has the quadratic logarithmic gain at every fixed order. -/
theorem exists_nativeScaledLogTerm_radius_holder_bound (k : ℕ)
    {K : Set ArticlePoleCoordinates} (hK : IsCompact K)
    {κ Λ α : ℝ} (hκ : 0 < κ) (hα : 0 < α) (hα1 : α < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
      ∀ r : ℝ, 0 < r → ∀ s : Set ArticlePoleCoordinates,
      IsOpen s → Convex ℝ s → s ⊆ K →
      (∀ x ∈ s, ∀ y ∈ s, dist x y ≤ 2*r) →
      (∀ q ∈ s, κ*r ≤ ‖articlePoleRelativePlaneCLM q‖ ∧
        ‖articlePoleRelativePlaneCLM q‖ ≤ 1 ∧
        ‖articlePoleRelativePlaneCLM q‖ ≤ Λ*r ∧
        Complex.exp ((q.1.1 : ℂ) + (q.2.1 : ℂ)*Complex.I) ≠
          Complex.exp ((q.1.2 : ℂ) + (q.2.2 : ℂ)*Complex.I)) →
      ScaledHolder.MemScaledHolder s k α r (nativeScaledLogTerm p) ∧
      ScaledHolder.scaledHolderNorm s k α r (nativeScaledLogTerm p) ≤
        C * (1+|Real.log κ|+|Real.log r|)*r^2 := by
  let A : ℕ → ℝ := fun j => Classical.choose
    (exists_nativeScaledLogTerm_radius_jet_bound j hK (Λ := Λ) hκ)
  have hA (j : ℕ) : 0 < A j ∧ ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
      ∀ q ∈ K, ∀ r : ℝ, 0 < r →
      κ*r ≤ ‖articlePoleRelativePlaneCLM q‖ →
      ‖articlePoleRelativePlaneCLM q‖ ≤ 1 →
      ‖articlePoleRelativePlaneCLM q‖ ≤ Λ*r →
      Complex.exp ((q.1.1 : ℂ) + (q.2.1 : ℂ)*Complex.I) ≠
        Complex.exp ((q.1.2 : ℂ) + (q.2.2 : ℂ)*Complex.I) →
      r^j * ‖iteratedFDeriv ℝ j (nativeScaledLogTerm p) q‖ ≤
        A j * (1+|Real.log κ|+|Real.log r|)*r^2 :=
    Classical.choose_spec (exists_nativeScaledLogTerm_radius_jet_bound j hK (Λ := Λ) hκ)
  let D := 1 + ∑ j ∈ Finset.range (k+2), A j
  have hD : 0 < D := by
    have hh : 0 ≤ ∑ j ∈ Finset.range (k+2), A j :=
      Finset.sum_nonneg (fun j _ => (hA j).1.le)
    dsimp [D]
    linarith
  have hAD (j : ℕ) (hj : j ≤ k+1) : A j ≤ D := by
    have hh : A j ≤ ∑ i ∈ Finset.range (k+2), A i :=
      Finset.single_le_sum (fun i _ => (hA i).1.le) (Finset.mem_range.mpr (by omega))
    dsimp [D]
    linarith
  let H := (k:ℝ)+1+(2:ℝ)^(1-α)
  have hH : 0 < H := by dsimp [H]; positivity
  refine ⟨H*D, by positivity, ?_⟩
  intro p hp r hr s hs hc hsub hdiam hsep
  let B := D*(1+|Real.log κ|+|Real.log r|)*r^2
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hd : ContDiffOn ℝ (k+1) (nativeScaledLogTerm p) s := by
    intro q hq
    exact ((nativeScaledLogTerm_contDiffAt p q hp.1.1 (hsep q hq).2.2.2).of_le
      (by simp)).contDiffWithinAt
  have hj (j : ℕ) (hj : j ≤ k+1) (q : ArticlePoleCoordinates) (hq : q ∈ s) :
      r^j * ‖iteratedFDerivWithin ℝ j (nativeScaledLogTerm p) s q‖ ≤ B := by
    rw [iteratedFDerivWithin_of_isOpen j hs hq]
    calc
      _ ≤ A j * (1+|Real.log κ|+|Real.log r|)*r^2 :=
        (hA j).2 p hp q (hsub hq) r hr (hsep q hq).1 (hsep q hq).2.1
          (hsep q hq).2.2.1 (hsep q hq).2.2.2
      _ ≤ B := by
        dsimp [B]
        gcongr
        exact hAD j hj
  obtain ⟨hm,hn⟩ := ScaledHolder.scaled_holder_from_jets_uniform hc hs hα hα1 hr hB hdiam hd hj
  refine ⟨hm, hn.trans_eq ?_⟩
  dsimp [H, B]
  ring

end SteklovLean.Realization.Finite


