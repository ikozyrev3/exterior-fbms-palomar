module

public import SteklovLean.Realization.Finite.StackingLocalSources
public import SteklovLean.Realization.Finite.StackingPositiveHeight

@[expose] public section

noncomputable section
namespace SteklovLean.Realization.Finite
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

/-- For fixed interface counts and ratio the local mass and height
are controlled by the marked waist times the article logarithmic scale. -/
theorem stackingPhysical_gap_mass (n : ℕ → ℕ) (m : ℕ) {q : ℝ} (hq : 0 < q) (hq1 : q < 1) :
    ∃ M : ℝ, 0 < M ∧
    ∀ (v : (i : ℕ) → Fin (n i+1) → Real.Angle) (τ s C : ℝ)
      (p : StackingNormalizedHeightInput n m), 0 < τ → Real.exp (-s) = τ →
      1 ≤ s → 4*C ≤ s → 0 < C → ‖p.2.2‖ ≤ C →
      let w := stackingPhysicalWaist n m v q τ p
      (∀ (i : Fin (m+1)) (j : Fin (n i.val+1)), |w (i.val+1) j/(τ*q^i.val)-1| ≤ 2*C/s) →
      let alpha := stackingPhysicalRadialGrowth (m+2) (fun r => q^(r-1))
        (stackingPhysicalHeightOffset n m v p) s
      ∀ (i : Fin (m+1)) (j : Fin (n i.val+1)),
        let a := w (i.val+1) j
        let mass := ∑ k, |stackingOtherWeight (m+2) (stackingHeightSourceCount n) w (i.val+1) j k|
        0 < a ∧ τ*q^m/2 ≤ a ∧ a ≤ 2*τ ∧ |stackingHalfGapHeight alpha (i.val+1)|+mass ≤ M*a*s := by
  let N := stackingHeightSourceCount n
  let card := fun (i : Fin (m+1)) (j : Fin (n i.val+1)) =>
    (Fintype.card (StackingOtherSources (m+2) N (i.val+1) j) : ℝ)
  let D := ∑ i, ∑ j, card i j
  have hcard (i) (j) : 0 ≤ card i j := Nat.cast_nonneg _
  have hD : 0 ≤ D := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hcard i j
  refine ⟨4*(1+D)/q^m,by positivity,?_⟩
  intro v τ s C p ht he hs hCs hC hY w herr alpha i j a mass
  have hs0 : 0 < s := by linarith
  have hb (u : Fin (m+1)) (k : Fin (n u.val+1)) :
      τ*q^m/2 ≤ w (u.val+1) k ∧ w (u.val+1) k ≤ 2*τ := by
    have h := abs_le.mp ((herr u k).trans (show 2*C/s ≤ 1/2 by
      rw [div_le_iff₀ hs0]; linarith))
    have htq : 0 < τ*q^u.val := by positivity
    have h1 := (le_div_iff₀ htq).mp (show 1/2 ≤ w (u.val+1) k/(τ*q^u.val) by linarith)
    have h2 := (div_le_iff₀ htq).mp (show w (u.val+1) k/(τ*q^u.val) ≤ 2 by linarith)
    have hqle := pow_le_pow_of_le_one hq.le hq1.le (show u.val ≤ m by omega)
    constructor
    · linarith [mul_le_mul_of_nonneg_left hqle ht.le]
    · linarith [mul_le_mul_of_nonneg_left (pow_le_one₀ hq.le hq1.le (n := u.val)) ht.le]
  have hactive (r : ℕ) (hr : 0 < r ∧ r < m+2) (k : Fin (N r)) : |w r k| ≤ 2*τ := by
    obtain ⟨u,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.1.ne'
    obtain ⟨hl,hu⟩ := hb ⟨u,by omega⟩ k
    exact (abs_of_nonneg ((by positivity : 0 ≤ τ*q^m/2).trans hl)).le.trans hu
  have hother (k : StackingOtherSources (m+2) N (i.val+1) j) :
      |stackingOtherWeight (m+2) N w (i.val+1) j k| ≤ 2*τ := by
    rcases k with k | k | k
    · exact hactive (i.val+1) (by omega) k.1
    · simp only [stackingOtherWeight,abs_div,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<2)]
      linarith [hactive _ k.2 k.1]
    · simp only [stackingOtherWeight,abs_div,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<2)]
      linarith [hactive _ k.2 k.1]
  have hcardD : card i j ≤ D :=
    (Finset.single_le_sum (f := card i) (fun k _ => hcard i k) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun u => ∑ k, card u k)
        (fun u _ => Finset.sum_nonneg fun k _ => hcard u k) (Finset.mem_univ i))
  have hmass : mass ≤ D*(2*τ) := by
    apply le_trans _ (mul_le_mul_of_nonneg_right hcardD (by positivity : 0 ≤ 2*τ))
    simpa [mass,card,N,Finset.sum_const,nsmul_eq_mul] using
      Finset.sum_le_sum (s := Finset.univ) (fun k _ => hother k)
  have hh : |stackingHalfGapHeight alpha (i.val+1)| ≤ τ*(2*s) := by
    unfold alpha
    rw [stackingPhysicalRadialGrowth_halfGap _ _ _ _ _ (by omega),
      stackingPhysicalHeightOffset_active,he,Nat.add_sub_cancel,abs_mul,abs_of_pos (by positivity : 0 < τ*q^i.val)]
    have hv := (stackingHeightVariables_radial_bound n m p.2.2 i).trans hY
    exact mul_le_mul (mul_le_of_le_one_right ht.le (pow_le_one₀ hq.le hq1.le))
      (by rw [abs_le]; constructor <;> linarith [(abs_le.mp hv).1,(abs_le.mp hv).2])
      (abs_nonneg _) ht.le
  have ha : τ*q^m/2 ≤ a := (hb i j).1
  refine ⟨lt_of_lt_of_le (by positivity) ha,ha,(hb i j).2,?_⟩
  calc
    _ ≤ τ*(2*s) + D*(2*τ)*s := add_le_add hh (hmass.trans (le_mul_of_one_le_right (by positivity) hs))
    _ = 4*(1+D)/q^m*(τ*q^m/2)*s := by field_simp; ring
    _ ≤ _ := by gcongr

end SteklovLean.Realization.Finite
