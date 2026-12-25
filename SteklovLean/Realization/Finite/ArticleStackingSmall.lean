module

public import SteklovLean.Realization.Finite.ArticleStackingRelative
public import SteklovLean.Realization.Finite.StackingNormalizedEnds

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace SteklovLean.FinitePunctureCompactness
end SteklovLean.FinitePunctureCompactness
namespace SteklovLean.FinitePunctureHausdorff
end SteklovLean.FinitePunctureHausdorff
namespace SteklovLean.FinitePunctureOpenCharts
end SteklovLean.FinitePunctureOpenCharts
namespace SteklovLean.FinitePunctureTopology
end SteklovLean.FinitePunctureTopology
namespace SteklovLean.FinitePunctureValueGluing
end SteklovLean.FinitePunctureValueGluing

@[expose] public section

/-! Smallness on all physical stacking sheets including the common height gauge. -/
noncomputable section
open Set Filter Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace SteklovLean.Realization.Finite.BridgeScale
open FraserSargentProperEmbedding (HalfCylinder isCompact_time_truncation)
open FinitePunctureCompactness FinitePunctureHausdorff
open FinitePunctureValueGluing FinitePunctureTopology FinitePunctureOpenCharts


theorem stack_growth_bound {ell : ℕ} (hell : 0 < ell) (h : ℕ → ℝ) {R : ℝ}
    (hR : 0 ≤ R) (bh : ∀ i, 0 < i → i < ell → |h i| ≤ R) (k : ℕ)
    (hk : k ∈ Finset.Icc 1 ell) :
    |stackingGrowthFromHeights ell h k| ≤ 4 * ell * R := by
  have b (j) (hj : j ∈ Finset.Icc 1 ell) : |stackingGrowthPrimitive h j| ≤ 2 * ell * R := by
    have hle := (Finset.mem_Icc.mp hj).2
    have c : (↑(j - 1) : ℝ) ≤ ell := by exact_mod_cast (show j - 1 ≤ ell by omega)
    rw [stackingGrowthPrimitive,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply le_trans (Finset.sum_le_sum (s := Finset.Ico 1 j) (g := fun _ => R)
      (fun i hi => bh i (Finset.mem_Ico.mp hi).1 ((Finset.mem_Ico.mp hi).2.trans_le hle)))
    rw [Finset.sum_const,nsmul_eq_mul,Nat.card_Ico]
    exact mul_le_mul_of_nonneg_right c hR
  have e : (0:ℝ) < ell := by exact_mod_cast hell
  unfold stackingGrowthFromHeights
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_of_pos (inv_pos.mpr e)]
  have hs := (Finset.abs_sum_le_sum_abs (stackingGrowthPrimitive h) (Finset.Icc 1 ell)).trans
    (Finset.sum_le_sum b)
  rw [Finset.sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel] at hs
  have hv := mul_le_mul_of_nonneg_left hs (inv_pos.mpr e).le
  rw [inv_mul_cancel_left₀ e.ne'] at hv
  linarith [b k hk]

variable {n : ℕ → ℕ} {m : ℕ} {v : (i : ℕ) → Fin (n i+1) → Real.Angle}
  {q τ s : ℝ} {p : StackingNormalizedHeightInput n m}

def stackSize (n : ℕ → ℕ) (m : ℕ) := ∑ i : Fin (m+1), ((n i.val : ℝ)+1)

theorem stackSize_pos (n : ℕ → ℕ) (m : ℕ) : 0 < stackSize n m :=
  Finset.sum_pos (fun _ _ => by positivity) Finset.univ_nonempty

theorem stack_physical_bounds (hq : 0 < q) (hq1 : q ≤ 1) (ht : 0 < τ)
    (hs : ‖p.2.2‖ < s) (et : Real.exp (-s) = τ)
    (data : stackingPhysicalNormalizedEndData n m v q τ s p) :
    let α := stackingPhysicalRadialGrowth (m+2) (fun r => q^(r-1))
      (stackingPhysicalHeightOffset n m v p) s
    stackMass (m+2) (stackingHeightSourceCount n) (stackingPhysicalWaist n m v q τ p)
      (stackSize n m * (τ * Real.exp 1)) ∧
    ∀ k ∈ Finset.Icc 1 (m+2), |α k| ≤ 4 * ((m+2 : ℕ) : ℝ) * (τ * (2*s)) := by
  intro α
  have hs0 := (norm_nonneg _).trans_lt hs
  constructor
  · rintro (_|i) hi
    · omega
    let l : Fin (m+1) := ⟨i,by omega⟩
    have h (j : Fin (n i+1)) : |stackingPhysicalWaist n m v q τ p (i+1) j| ≤ τ * Real.exp 1 := by
      rw [data.2.1 l j,abs_of_pos (by positivity),mul_assoc]
      apply mul_le_mul_of_nonneg_left _ ht.le
      apply le_trans (mul_le_of_le_one_left (Real.exp_pos _).le (pow_le_one₀ hq.le hq1))
      exact Real.exp_le_exp.mpr ((div_le_one hs0).mpr
        ((le_abs_self _).trans ((stackingHeightVariables_waist_bound n m p.2.2 l j).trans hs.le)))
    apply le_trans (Finset.sum_le_sum (s := Finset.univ) (fun j _ => h j))
    rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_fin,Nat.cast_add,Nat.cast_one]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact Finset.single_le_sum (f := fun r : Fin (m+1) => (n r.val : ℝ)+1)
      (fun _ _ => by positivity) (Finset.mem_univ l)
  intro k hk
  apply stack_growth_bound (by omega) _ (by positivity) _ k hk
  rintro (_|i) hi hi'
  · omega
  let l : Fin (m+1) := ⟨i,by omega⟩
  rw [stackingPhysicalHalfHeights,et,stackingPhysicalHeightOffset_active n m v p l,
    abs_mul,abs_of_pos (by positivity : 0 < τ * q ^ (i+1-1)),mul_assoc]
  apply mul_le_mul_of_nonneg_left _ ht.le
  apply le_trans (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hq.le hq1))
  linarith [abs_add_le s (p.2.2 l).1,abs_of_pos hs0,stackingHeightVariables_radial_bound n m p.2.2 l]

theorem stack_physical_small (n : ℕ → ℕ) (m : ℕ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ τ : ℝ in 𝓝[>] 0, 11 * (4 * ((m+2 : ℕ) : ℝ) * (τ * (2*|Real.log τ|))) +
      2 * (stackSize n m * (τ * Real.exp 1)) * stackPoleBound τ ≤ η := by
  have ht : Tendsto (fun τ : ℝ => Real.log τ * τ) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_log_mul_rpow_nhdsGT_zero (by norm_num : (0:ℝ) < 1))
  have h : Tendsto (fun τ : ℝ => τ) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  let C := 2 * stackSize n m * Real.exp 1
  have lim := (ht.abs.mul_const (88 * ((m+2 : ℕ) : ℝ) + C)).add
    (h.mul_const (C * (1 / |2 * criticality (4/5)| + modeConstant)))
  rw [abs_zero,zero_mul,zero_mul,add_zero] at lim
  filter_upwards [lim.eventually_lt_const hη,self_mem_nhdsWithin] with τ hτ hp
  change 0 < τ at hp
  apply le_of_eq_of_le _ hτ.le
  dsimp [stackPoleBound,C]
  rw [abs_mul (Real.log τ) τ,abs_of_pos hp]
  ring

theorem stack_physical_embeddings (n : ℕ → ℕ) (m : ℕ) :
    ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ (v : (i : ℕ) → Fin (n i+1) → Real.Angle) (q : ℝ)
      (p : StackingNormalizedHeightInput n m), 0 < q → q ≤ 1 →
      ‖p.2.2‖ < |Real.log τ| →
      stackingPhysicalNormalizedEndData n m v q τ |Real.log τ| p →
      let α := stackingPhysicalRadialGrowth (m+2) (fun r => q^(r-1))
        (stackingPhysicalHeightOffset n m v p) |Real.log τ|
      let angle := stackingPhysicalAngle n m v p
      let u := stackingSheetField (m+2) (stackingHeightSourceCount n) angle
        (stackingPhysicalWaist n m v q τ p) α
      let f := fun k => outerSheet (4/5) (u k)
      let S := stackRetained (m+2) (stackingHeightSourceCount n) angle τ
      (∀ k ∈ Finset.Icc 1 (m+2), ∀ D ⊆ S k, IsClosed D →
        IsClosedEmbedding (D.domRestrict (f k)) ∧ IsProperMap (D.domRestrict (f k)) ∧
        ∀ x ∈ D, ∀ y, AnnulusGraph.ExpEndpoint (annulusCylinderPosition (4/5) x)
          (articleAnnulusCylinderNormal (4/5) x) (u k x) y ↔ f k x = y) ∧
      ∀ k ∈ Finset.Icc 1 (m+2), ∀ l ∈ Finset.Icc 1 (m+2), ∀ x ∈ S k, ∀ y ∈ S l,
        f k x = f l y ↔ x = y ∧ u k x = u l y := by
  obtain ⟨η,hη,ctrl⟩ := stack_tube_control
  have h : Tendsto (fun τ : ℝ => τ) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  filter_upwards [stack_physical_small n m hη,self_mem_nhdsWithin,
    h.eventually_lt_const zero_lt_one] with τ b ht ht1
  change 0 < τ at ht
  intro v q p hq hq1 hs data α angle u f S
  obtain ⟨bm,ba⟩ := stack_physical_bounds hq hq1 ht hs (stacking_exp_neg_abs_log τ ht ht1) data
  have := stackSize_pos n m
  exact ctrl (angle := angle) ht ht1.le (by positivity) bm ba b

end SteklovLean.Realization.Finite.BridgeScale
