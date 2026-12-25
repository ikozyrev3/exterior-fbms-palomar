module

public import SteklovLean.Realization.Analytic.RadialMatrixInverse
public import SteklovLean.Realization.Analytic.StackingCutLength

@[expose] public section

/-! **thm:reference for the stacking**: the hypotheses of `reference_theorem` hold for the sheets `c = 4/5` with half holes whose centres are
separated by a fixed gap, `R = (5/2) e^{-s/2}` and waists `w_e e^{-s}` with `w_e` between fixed positive numbers. -/
noncomputable section
open scoped NNReal Topology
namespace Steklov.Realization.Analytic
open Holder Neck Set Filter Interface

theorem SheetLemmaRadial.mono {α : ℝ≥0} {γ β : ℕ} {hα : 0 < (α : ℝ)} {hα1 : (α : ℝ) < 1} {δ d R : ℝ} {hd0 : FilledPole d} {hd : d ≤ 1 / 2}
    {tF : Fin γ → Ici (filledDoublingA d)} {θF : Fin γ → ℝ} {θH : Fin β → ℝ} {𝒢 : Matrix (Fin γ ⊕ Fin β) (Fin γ ⊕ Fin β) ℝ}
    {C K1 Λ0 c0 : ℝ} {N0 : ℕ} {B B' : ℝ} {n n' : ℕ} (hR : 0 ≤ R) (hB0 : 0 ≤ B) (hB : B ≤ B') (hn : n ≤ n')
    (h : SheetLemmaRadial hα hα1 δ hd0 hd R tF θF θH 𝒢 C K1 Λ0 c0 N0 B n) :
    SheetLemmaRadial hα hα1 δ hd0 hd R tF θF θH 𝒢 C K1 Λ0 c0 N0 B' n' := by
  obtain ⟨G, κ, h1, h2, h3, h4, h5, h6⟩ := h
  have hY : 1 ≤ 1 + |Real.log R| := le_add_of_nonneg_right (abs_nonneg _)
  have hp : (1 + |Real.log R|) ^ n ≤ (1 + |Real.log R|) ^ n' := pow_le_pow_right₀ hY hn
  have hBY : B * (1 + |Real.log R|) ^ n ≤ B' * (1 + |Real.log R|) ^ n' := mul_le_mul hB hp (by positivity) (hB0.trans hB)
  exact ⟨G, κ, h1, fun m => (h2 m).trans (mul_le_mul_of_nonneg_right hB (norm_nonneg m)),
    fun b => (h3 b).trans (mul_le_mul_of_nonneg_right hBY (norm_nonneg b)),
    ⟨h4.above, h4.le_one, h4.disjoint, fun j => (h4.inv_le j).trans hBY⟩,
    h5.mono (mul_le_mul hB (mul_le_mul_of_nonneg_left hp hR) (by positivity) (hB0.trans hB)) hBY,
    SheetRadialParticularPart.mono (hd0 := hd0) h6 hBY⟩

variable {α : ℝ≥0}

/-- A sheet of the stacking with `β` half holes of radius `R` at the angles `θ`. -/
def stackingSheetData (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) (R : ℝ) (β : ℕ) (θ : Fin β → ℝ) :
    ReferenceSheetData where
  γ := 0
  β := β
  d := -(7 / 25)
  pole := filledPole_stacking
  le_half := by norm_num
  tF := fun j => j.elim0
  θF := fun j => j.elim0
  θH := θ
  matrix := (Matrix.of (halfSheetGreenEntry filledPole_stacking (by norm_num) hα hα1 hδ hδ1 θ R)).submatrix
    (Equiv.emptySum (Fin 0) (Fin β)) (Equiv.emptySum (Fin 0) (Fin β))

/-- The cut radius of the stacking. -/
def stackingRadius (s : ℝ) : ℝ := 5 / 2 * Real.exp (-s / 2)

theorem log_stackingRadius (s : ℝ) : Real.log (stackingRadius s) = Real.log (5 / 2) - s / 2 := by
  rw [stackingRadius, Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]
  ring

/-- `𝒢 = -(s/2) Id + O(1)` on every sheet, uniformly in the angles. -/
theorem stacking_matrix_near_scalar (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) {δ gap : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) (hgap : 0 < gap) :
    ∃ κ : ℝ, 0 ≤ κ ∧ ∀ (β : ℕ) (θ : Fin β → ℝ),
      (∀ i j, i ≠ j → gap ≤ dist (θ i : AddCircle (2 * Real.pi)) (θ j : AddCircle (2 * Real.pi))) → ∀ (s : ℝ) (b) (j),
      |(stackingSheetData hα hα1 hδ hδ1 (stackingRadius s) β θ).matrix.mulVec b j + s / 2 * b j| ≤ (β * κ + Real.log (5 / 2)) * ‖b‖ := by
  obtain ⟨κ, hκ, h⟩ := exists_halfSheetGreenEntry_bound filledPole_stacking (by norm_num) hα hα1 hδ hδ1 hgap
  refine ⟨κ, hκ, fun β θ hθ s b j => ?_⟩
  match j with
  | .inl j => exact j.elim0
  | .inr j =>
    revert j
    intro (j : Fin β)
    set g := halfSheetGreenEntry filledPole_stacking (by norm_num) hα hα1 hδ hδ1 θ (stackingRadius s) with hg
    have hl : 0 ≤ Real.log (5 / 2) := Real.log_nonneg (by norm_num)
    have e1 : (stackingSheetData hα hα1 hδ hδ1 (stackingRadius s) β θ).matrix.mulVec b (.inr j) = ∑ i : Fin β, g j i * b (.inr i) := by
      change ∑ i : Fin 0 ⊕ Fin β, _ * b i = _
      rw [Fintype.sum_sum_type, Fintype.sum_empty (ι := Fin 0), zero_add]
      rfl
    have e2 : ∑ i : Fin β, g j i * b (.inr i) + s / 2 * b (.inr j) =
        ∑ i : Fin β, (g j i - if j = i then Real.log (stackingRadius s) else 0) * b (.inr i) + Real.log (5 / 2) * b (.inr j) := by
      simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      rw [log_stackingRadius]
      ring
    have hb (i : Fin 0 ⊕ Fin β) : |b i| ≤ ‖b‖ := norm_le_pi_norm b i
    have e3 : |∑ i : Fin β, (g j i - if j = i then Real.log (stackingRadius s) else 0) * b (.inr i)| ≤ β * κ * ‖b‖ := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => ?_).trans_eq
        (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc] : ∑ _i : Fin β, κ * ‖b‖ = _))
      rw [abs_mul]
      exact mul_le_mul (h θ hθ _ j i) (hb _) (abs_nonneg _) hκ
    rw [e1, e2, add_mul]
    refine (abs_add_le _ _).trans (add_le_add e3 ?_)
    rw [abs_mul, abs_of_nonneg hl]
    exact mul_le_mul_of_nonneg_left (hb _) hl


set_option maxHeartbeats 1600000 in
/-- **thm:reference for the stacking.** The numbers `A`, `N`, `s₀`, `B`, `n` depend only on the numbers of half holes on the sheets, the gap, the
bounds of the normalized waists and the fixed constants of the norms and sources. -/
theorem stacking_reference_theorem (χ : ForceProfileCutoff) (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) {δ gap : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1)
    (hgap : 0 < gap) {w0 w1 : ℝ} (hw0 : 0 < w0) (N0 : ℕ) {C K1 Λ0 c0 : ℝ} (hC : 1 ≤ C) (hK1 : 1 ≤ K1) (hΛ0 : 0 ≤ Λ0) (hc0 : 0 < c0)
    {I : Type} [Fintype I] (β : I → ℕ) :
    ∃ (A : ℝ) (N : ℕ) (s0 B : ℝ) (n : ℕ), 0 ≤ A ∧ 0 ≤ B ∧ ∀ {EF EH : Type} [Fintype EF] [Fintype EH] [IsEmpty EF] {s : ℝ}, s0 ≤ s →
      ∀ (w : EH → ℝ) (θ : ∀ i, Fin (β i) → ℝ), (∀ e, w0 ≤ w e ∧ w e ≤ w1) →
      (∀ i j k, j ≠ k → gap ≤ dist (θ i j : AddCircle (2 * Real.pi)) (θ i k : AddCircle (2 * Real.pi))) →
      ∀ (SF : EF → ℝ) (hF : ∀ e, neckDNThreshold ≤ SF e) (eF : EF × Bool ≃ Σ _ : I, Fin 0) (eH : EH × Bool ≃ Σ i, Fin (β i)),
      ∃ hH : ∀ e, neckDNThreshold ≤ stackingCutLength s (w e),
        HasReferenceInverse χ α δ B C K1 Λ0 c0 n N0 (fun i => stackingSheetData hα hα1 hδ hδ1 (stackingRadius s) (β i) (θ i))
          (stackingRadius s) hF hH eF eH (A * s ^ N) := by
  have hs (i) := stacking_sheet_lemma_radial hα hα1 hδ hδ1 hgap (β i) N0 hC hK1 hΛ0 hc0
  choose Bi ni Ri hBi hRi hRi1 hsheet using hs
  obtain ⟨κ, hκ, hnear⟩ := stacking_matrix_near_scalar hα hα1 hδ hδ1 hgap
  have hl : 0 ≤ Real.log (5 / 2) := Real.log_nonneg (by norm_num)
  have hl2 : Real.log (5 / 2) ≤ 3 / 2 := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
  set D := max |Real.log (5 / (2 * w0))| |Real.log (5 / (2 * w1))| + Real.log 2 with hDdef
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hD1 : 0 ≤ max |Real.log (5 / (2 * w0))| |Real.log (5 / (2 * w1))| := (abs_nonneg _).trans (le_max_left _ _)
  have hD : 0 ≤ D := by positivity
  set E0 := (∑ i, (β i : ℝ)) * κ + Real.log (5 / 2) with hE0def
  have hE0 : 0 ≤ E0 := by positivity
  obtain ⟨s1, hs1, hmat⟩ := exists_radial_inverse (D := D) hE0
  have hB : 0 ≤ ∑ i, Bi i := Finset.sum_nonneg fun i _ => hBi i
  obtain ⟨A, N, s2, hA, href⟩ := reference_theorem χ hα hα1 δ (m := 3) (L := 2 + D) (B := ∑ i, Bi i) (C1 := 2) (C := C) (K1 := K1) (Λ0 := Λ0)
    (c0 := c0) (∑ i, ni i) 0 N0 (by norm_num) (by linarith) hB zero_le_two (by linarith)
  obtain ⟨s3, hs3⟩ := eventually_atTop.mp (eventually_all.mpr fun i => eventually_coupling_small (5 / 2 / Ri i) 0)
  refine ⟨A, N, max (max s1 s2) (max s3 (4 * D + 2 * |neckDNThreshold|)), ∑ i, Bi i, ∑ i, ni i, hA, hB, ?_⟩
  intro EF EH _ _ _ s hs w θ hw hθ SF hF eF eH
  have t1 : s1 ≤ s := ((le_max_left _ _).trans (le_max_left _ _)).trans hs
  have t2 : s2 ≤ s := ((le_max_right _ _).trans (le_max_left _ _)).trans hs
  have t3 : s3 ≤ s := ((le_max_left _ _).trans (le_max_right _ _)).trans hs
  have t4 : 4 * D + 2 * |neckDNThreshold| ≤ s := ((le_max_right _ _).trans (le_max_right _ _)).trans hs
  have hs11 : 1 ≤ s := hs1.trans t1
  have hT := le_abs_self neckDNThreshold
  have hT0 := abs_nonneg neckDNThreshold
  have hSe (e) : |stackingCutLength s (w e) - s / 2| ≤ D := stackingCutLength_offset_bound hw0 (hw e) (by linarith)
  have hS : ∀ j, |incHeight SF (fun e => stackingCutLength s (w e)) j - s / 2| ≤ D
    | .inl p => isEmptyElim p.1
    | .inr p => hSe p.1
  have hR0 : 0 < stackingRadius s := mul_pos (by norm_num) (Real.exp_pos _)
  have hRR (i) : stackingRadius s ≤ Ri i := by
    have := hs3 s t3 i
    rw [pow_zero, one_mul, div_mul_eq_mul_div, div_le_iff₀ (hRi i), one_mul] at this
    exact this
  refine ⟨fun e => by linarith [(abs_le.mp (hSe e)).1], ?_⟩
  have hscale : IsReferenceScale SF (fun e => stackingCutLength s (w e)) (stackingRadius s) s 3 (2 + D) := by
    refine ⟨hR0, mul_le_mul_of_nonneg_right (by norm_num) (Real.exp_pos _).le, ?_, fun j => by linarith [(abs_le.mp (hS j)).1], fun j => ?_⟩
    · rw [log_stackingRadius]
      have : |Real.log (5 / 2) - s / 2| ≤ 3 / 2 + s / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
      linarith
    · have h1 := (abs_le.mp (hS j)).2
      have h2 : D ≤ D * s := le_mul_of_one_le_right hD hs11
      linarith
  have hGi (i b j) : |(stackingSheetData hα hα1 hδ hδ1 (stackingRadius s) (β i) (θ i)).matrix.mulVecLin b j + s / 2 * b j| ≤ E0 * ‖b‖ := by
    refine (hnear (β i) (θ i) (hθ i) s b j).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg b))
    have : (β i : ℝ) ≤ ∑ i, (β i : ℝ) := Finset.single_le_sum (f := fun i => (β i : ℝ)) (fun i _ => Nat.cast_nonneg _) (Finset.mem_univ i)
    linarith [mul_le_mul_of_nonneg_right this hκ]
  obtain ⟨M, hM, hMi⟩ := hmat (SF := SF) (SH := fun e => stackingCutLength s (w e)) t1 hS
    (sheetSum eF eH fun i => (stackingSheetData hα hα1 hδ hδ1 (stackingRadius s) (β i) (θ i)).matrix.mulVecLin)
    (sheetSum_near_scalar (γ := fun _ => 0) (β := β) eF eH _ hE0 hGi)
  exact href (P := fun i => stackingSheetData hα hα1 hδ hδ1 (stackingRadius s) (β i) (θ i)) t2 hscale hF _ eF eH (fun i j => j.elim0)
    (fun i => (hsheet i (θ i) (hθ i) hR0 (hRR i) _ _).mono hR0.le (hBi i)
      (Finset.single_le_sum (f := Bi) (fun i _ => hBi i) (Finset.mem_univ i))
      (Finset.single_le_sum (f := ni) (fun i _ => Nat.zero_le _) (Finset.mem_univ i)))
    M hM (fun v => (hMi v).trans_eq (by rw [pow_zero, mul_one]))


end Steklov.Realization.Analytic
