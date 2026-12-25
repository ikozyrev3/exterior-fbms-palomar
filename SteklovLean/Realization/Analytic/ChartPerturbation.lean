module

public import SteklovLean.Realization.Analytic.BridgeJets

@[expose] public section

/-! **prop:operator, the sheets and the ends.** A chart `Y'` close to a reference chart `Y` at the local scale `r`: if `(Y' - Y)/r` and the conjugating factors
differ by at most `ε`, the operators `r² ω J ω⁻¹` and the normalized conormals differ by `C K^N ε`. On the sheets `ε` is of order `τ/r`, on the ends
of order `τ (1+t) e^{-t}`. -/
noncomputable section
open Set Metric
open scoped ContDiff
namespace Steklov.Realization.Analytic.Jets

/-- The jets of two close charts, divided by the local scale, satisfy the hypotheses of lem:coefficient. -/
theorem chart_comparable :
    ∃ (C : ℝ) (N : ℕ), 1 ≤ C ∧ ∀ (α r K ε : ℝ) (D : Set (ℝ × ℝ)) (Y Y' : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) (w w' : Fin 6 → ℝ × ℝ → ℝ),
      IsOpen D → Convex ℝ D → 0 ≤ α → α ≤ 1 → 0 < r → 1 ≤ K → 0 ≤ ε → C * (4 * K) ^ (N + 1) * ε ≤ 1 →
      C3Bound D K (fun x => r⁻¹ • Y x) → C3Bound D ε (fun x => r⁻¹ • (Y' x - Y x)) → (∀ p ∈ D, r ^ 4 ≤ K * gdet (entries (jetOf Y) w p)) →
      (∀ j, HB D (hd α) K (w j)) → (∀ p ∈ D, 1 ≤ K * w 0 p) → (∀ j, HB D (hd α) ε fun p => w j p - w' j p) →
      ContDiffOn ℝ 2 Y D ∧ ContDiffOn ℝ 2 Y' D ∧ Comparable α D (4 * K) (2 * ε) (fun k j p => r⁻¹ * jetOf Y k j p) (fun k j p => r⁻¹ * jetOf Y' k j p) w w' := by
  have tdot (i j : Fin 5) : Tame (fun _ _ => True) fun a => dot a i j :=
    (((Tame.entry _).mul (.entry _)).add ((Tame.entry _).mul (.entry _))).add ((Tame.entry _).mul (.entry _))
  obtain ⟨C₃, N₃, hC₃, h₃⟩ : Tame (fun _ _ => True) gdet := ((tdot 0 0).mul (tdot 1 1)).sub ((tdot 0 1).mul (tdot 0 1))
  refine ⟨C₃, N₃, hC₃, ?_⟩
  intro α r K ε D Y Y' w w' hD hDc hα hα1 hr hK hε small hY hd' hdet hw hw0 hww
  have hh := hd_nonneg (Y := ℝ × ℝ) α
  have hr0 := hr.ne'
  have K0 : 0 < K := by linarith
  have K4 : 4 * K ≤ C₃ * (4 * K) ^ (N₃ + 1) :=
    (le_self_pow₀ (by linarith) (Nat.succ_ne_zero N₃)).trans (le_mul_of_one_le_left (by positivity) hC₃)
  have εK : 4 * K * ε ≤ 1 := (mul_le_mul_of_nonneg_right K4 hε).trans small
  have ε1 : ε ≤ 1 := by nlinarith
  -- the charts divided by the scale
  have cY : ContDiffOn ℝ 3 Y D := (hY.smooth.const_smul r).congr fun x _ => by simp only [smul_inv_smul₀ hr0]
  have cd : ContDiffOn ℝ 3 (fun x => Y' x - Y x) D := (hd'.smooth.const_smul r).congr fun x _ => by simp only [smul_inv_smul₀ hr0]
  have cY' : ContDiffOn ℝ 3 Y' D := (cd.add cY).congr fun x _ => by simp only [Pi.add_apply, sub_add_cancel]
  have cY2 := cY.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)
  have cY2' := cY'.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)
  let X := fun k j p => r⁻¹ * jetOf Y k j p
  let X' := fun k j p => r⁻¹ * jetOf Y' k j p
  have j1 (k j) : HB D (hd α) (2 * K) (X k j) :=
    (HB_jetOf hα hα1 K0.le hDc hD hY.smooth hY.bound k j).congr fun p hp => (jetOf_smul hD cY2 r⁻¹ k j hp).symm
  have j2 (k) (j : Fin 5) : HB D (hd α) (2 * ε) fun p => X' k j.succ p - X k j.succ p :=
    (HB_jetOf hα hα1 hε hDc hD hd'.smooth hd'.bound k j.succ).congr fun p hp => by
      rw [jetOf_smul hD (cY2'.sub cY2) r⁻¹ k j.succ hp, jetOf_sub hD cY2' cY2 k j.succ hp, mul_sub]
  have H0 : Close (fun _ _ => True) D (hd α) (4 * K) (2 * ε) (entries X w) (entries X' w') := {
    h_nonneg := hh
    one_le := by linarith
    eps := by positivity
    left := Sum.rec (fun kj => (j1 kj.1 kj.2.succ).mono hh (by linarith)) fun j => (hw j).mono hh (by linarith)
    right := Sum.rec (fun kj => (((j1 kj.1 kj.2.succ).add (j2 kj.1 kj.2)).congr fun p _ => by simp only [entries, Sum.elim_inl]; ring).mono hh (by linarith))
      fun j => (((hw j).sub (hww j)).congr fun p _ => by simp only [entries, Sum.elim_inr]; ring).mono hh (by linarith)
    diff := Sum.rec (fun kj => ((j2 kj.1 kj.2).neg.congr fun p _ => by simp only [entries, Sum.elim_inl]; ring).mono hh le_rfl)
      fun j => (hww j).mono hh (by linarith)
    dom := fun _ _ => trivial
    dom' := fun _ _ => trivial }
  have scale (Z : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) (v : Fin 6 → ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
      gdet (entries (fun k j p => r⁻¹ * jetOf Z k j p) v p) = (r⁻¹ ^ 2) ^ 2 * gdet (entries (jetOf Z) v p) := by
    simp only [gdet, dot, entries, Sum.elim_inl]
    ring
  have det1 (p) (hp : p ∈ D) : 1 ≤ K * gdet (entries X w p) := by
    have e := scale Y w p
    have := mul_le_mul_of_nonneg_left (hdet p hp) (by positivity : 0 ≤ (r⁻¹ ^ 2) ^ 2)
    have r4 : (r⁻¹ ^ 2) ^ 2 * r ^ 4 = 1 := by field_simp
    change 1 ≤ K * gdet (entries (fun k j p => r⁻¹ * jetOf Y k j p) w p)
    rw [e]
    rw [r4] at this
    linarith
  have det2 (p) (hp : p ∈ D) : 1 ≤ 4 * K * gdet (entries X' w' p) := by
    have b := (h₃ _ D _ (4 * K) (2 * ε) _ _ H0).diff.bound p hp
    have b2 : C₃ * (4 * K) ^ N₃ * (2 * ε) * (4 * K) ≤ 2 := by
      calc C₃ * (4 * K) ^ N₃ * (2 * ε) * (4 * K) = 2 * (C₃ * (4 * K) ^ (N₃ + 1) * ε) := by ring
        _ ≤ 2 := by linarith
    have b3 := mul_le_mul_of_nonneg_right ((le_abs_self _).trans b) (by positivity : 0 ≤ 4 * K)
    have := det1 p hp
    linarith
  have w2 (p) (hp : p ∈ D) : 1 ≤ 4 * K * w' 0 p := by
    have b := mul_le_mul_of_nonneg_right ((le_abs_self _).trans ((hww 0).bound p hp)) (by positivity : 0 ≤ 4 * K)
    have := hw0 p hp
    linarith
  refine ⟨cY2, cY2', ?_⟩
  exact {
    one_le := H0.one_le
    eps := H0.eps
    chart := fun k j => H0.left (.inl (k, j))
    chart' := fun k j => H0.right (.inl (k, j))
    chart_diff := fun k j => H0.diff (.inl (k, j))
    factor := fun j => H0.left (.inr j)
    factor' := fun j => H0.right (.inr j)
    factor_diff := fun j => H0.diff (.inr j)
    det := fun p hp => by have := det1 p hp; linarith
    det' := det2
    pos := fun p hp => by have := hw0 p hp; linarith
    pos' := w2 }

/-- **A chart close to a reference chart.** The constants `C`, `N` are universal; `K ≥ 1` bounds the reference chart divided by its scale, the inverse of its metric
determinant, the reference factor and its inverse. -/
theorem chart_perturbation :
    ∃ (C : ℝ) (N : ℕ), 1 ≤ C ∧ ∀ (α r K ε M : ℝ) (D : Set (ℝ × ℝ)) (Y Y' : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) (w w' u : Fin 6 → ℝ × ℝ → ℝ),
      IsOpen D → Convex ℝ D → 0 ≤ α → α ≤ 1 → 0 < r → 1 ≤ K → 0 ≤ ε → C * K ^ N * ε ≤ 1 → 0 ≤ M →
      C3Bound D K (fun x => r⁻¹ • Y x) → C3Bound D ε (fun x => r⁻¹ • (Y' x - Y x)) → (∀ p ∈ D, r ^ 4 ≤ K * gdet (entries (jetOf Y) w p)) →
      (∀ j, HB D (hd α) K (w j)) → (∀ p ∈ D, 1 ≤ K * w 0 p) → (∀ j, HB D (hd α) ε fun p => w j p - w' j p) → (∀ m, HB D (hd α) M (u m)) →
      (∀ k, IsJet D (jetOf Y' k)) ∧ (∀ p ∈ D, 0 < gdet (entries (jetOf Y') w' p)) ∧ (∀ p ∈ D, 0 < w' 0 p) ∧
      (HB D (hd α) (C * K ^ N * ε * M) fun p =>
        r ^ 2 * conjJacobi (entries (jetOf Y) w p) (fun m => u m p) - r ^ 2 * conjJacobi (entries (jetOf Y') w' p) fun m => u m p) ∧
      (IsJet D u → ∀ v₀ : ℝ, HB1 {t | (v₀, t) ∈ D} α (C * K ^ N * ε * M) fun t =>
        r * conormal (entries (jetOf Y) w (v₀, t)) (fun m => u m (v₀, t)) - r * conormal (entries (jetOf Y') w' (v₀, t)) fun m => u m (v₀, t)) := by
  obtain ⟨C₁, N₁, hC₁, h₁⟩ := coefficient_comparison_operator
  obtain ⟨C₂, N₂, hC₂, h₂⟩ := coefficient_comparison_conormal
  obtain ⟨C₃, N₃, hC₃, h₃⟩ := chart_comparable
  let N := N₁ + N₂ + N₃ + 1
  have big (c : ℝ) (hc : 0 ≤ c) (n : ℕ) (hn : n ≤ N) (K : ℝ) (hK : 1 ≤ K) : c * (4 * K) ^ n ≤ c * 4 ^ N * K ^ N := by
    rw [mul_assoc, ← mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) hn) hc
  refine ⟨(4 * (C₁ + C₂ + C₃)) * 4 ^ N, N, ?_, ?_⟩
  · exact one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ (by norm_num))
  intro α r K ε M D Y Y' w w' u hD hDc hα hα1 hr hK hε small hM hY hd' hdet hw hw0 hww hu
  have hh := hd_nonneg (Y := ℝ × ℝ) α
  have K0 : 0 < K := by linarith
  have small₃ : C₃ * (4 * K) ^ (N₃ + 1) * ε ≤ 1 := by
    refine (mul_le_mul_of_nonneg_right (big C₃ (by linarith) (N₃ + 1) (by omega) K hK) hε).trans (le_trans ?_ small)
    have : 0 ≤ 4 ^ N * K ^ N * ε := by positivity
    have := mul_le_mul_of_nonneg_right (by linarith : C₃ ≤ 4 * (C₁ + C₂ + C₃)) this
    linarith
  obtain ⟨cY2, cY2', H⟩ := h₃ α r K ε D Y Y' w w' hD hDc hα hα1 hr hK hε small₃ hY hd' hdet hw hw0 hww
  have det2 := H.det'
  have w2 := H.pos'
  let X := fun k j p => r⁻¹ * jetOf Y k j p
  let X' := fun k j p => r⁻¹ * jetOf Y' k j p
  have scale (Z : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) (v : Fin 6 → ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
      gdet (entries (fun k j p => r⁻¹ * jetOf Z k j p) v p) = (r⁻¹ ^ 2) ^ 2 * gdet (entries (jetOf Z) v p) := by
    simp only [gdet, dot, entries, Sum.elim_inl]
    ring
  have r4 : 0 < (r⁻¹ ^ 2) ^ 2 := by positivity
  have pos1 (p) (hp : p ∈ D) : 0 < gdet (entries (jetOf Y) w p) := pos_of_mul_pos_right ((by positivity : 0 < r ^ 4).trans_le (hdet p hp)) K0.le
  have pos2 (p) (hp : p ∈ D) : 0 < gdet (entries (jetOf Y') w' p) := by
    have := pos_of_mul_pos_right (one_pos.trans_le (det2 p hp)) (by positivity)
    change 0 < gdet (entries (fun k j p => r⁻¹ * jetOf Y' k j p) w' p) at this
    rw [scale] at this
    exact pos_of_mul_pos_right this r4.le
  have fin (c : ℝ) (n : ℕ) (hc : 0 ≤ c) (hcc : 2 * c ≤ 4 * (C₁ + C₂ + C₃)) (hn : n ≤ N) :
      c * (4 * K) ^ n * (2 * ε) * M ≤ 4 * (C₁ + C₂ + C₃) * 4 ^ N * K ^ N * ε * M := by
    calc c * (4 * K) ^ n * (2 * ε) * M = 2 * (c * (4 * K) ^ n) * ε * M := by ring
      _ ≤ 2 * (c * 4 ^ N * K ^ N) * ε * M := by
        have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (big c hc n hn K hK) hε) hM
        linarith
      _ = 2 * c * (4 ^ N * K ^ N * ε * M) := by ring
      _ ≤ 4 * (C₁ + C₂ + C₃) * (4 ^ N * K ^ N * ε * M) := mul_le_mul_of_nonneg_right hcc (by positivity)
      _ = _ := by ring
  refine ⟨isJet_jetOf hD cY2', pos2, fun p hp => pos_of_mul_pos_right (one_pos.trans_le (w2 p hp)) (by positivity), ?_, fun ju v₀ => ?_⟩
  · refine ((h₁ D α (4 * K) (2 * ε) M X X' w w' u H hM hu).2.congr fun p hp => ?_).mono hh (fin C₁ N₁ (by linarith) (by linarith) (by omega))
    rw [conjJacobi_scale hr (a := entries (jetOf Y) w p) (b := entries X w p) (fun _ => rfl) (fun _ => rfl) (pos1 p hp),
      conjJacobi_scale hr (a := entries (jetOf Y') w' p) (b := entries X' w' p) (fun _ => rfl) (fun _ => rfl) (pos2 p hp)]
  · have jX {Z : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} (cZ : ContDiffOn ℝ 2 Z D) (k) : IsJet D fun j p => r⁻¹ * jetOf Z k j p := by
      have h := isJet_jetOf hD cZ k
      constructor <;> intro p hp
      exacts [(h.d1 p hp).const_mul _, (h.d2 p hp).const_mul _, (h.d11 p hp).const_mul _, (h.d12 p hp).const_mul _, (h.d21 p hp).const_mul _,
        (h.d22 p hp).const_mul _]
    have key := (h₂ D α (4 * K) (2 * ε) M v₀ X X' w w' u H (jX cY2) (jX cY2') ju hM hu).2
    have e : (fun t => r * conormal (entries (jetOf Y) w (v₀, t)) (fun m => u m (v₀, t)) - r * conormal (entries (jetOf Y') w' (v₀, t)) fun m => u m (v₀, t)) =
        fun t => conormal (entries X w (v₀, t)) (fun m => u m (v₀, t)) - conormal (entries X' w' (v₀, t)) fun m => u m (v₀, t) := by
      funext t
      rw [conormal_scale hr (a := entries (jetOf Y) w (v₀, t)) (b := entries X w (v₀, t)) (fun _ => rfl),
        conormal_scale hr (a := entries (jetOf Y') w' (v₀, t)) (b := entries X' w' (v₀, t)) (fun _ => rfl)]
    rw [e]
    have le := fin C₂ N₂ (by linarith) (by linarith) (by omega)
    obtain ⟨k1, f', k2, k3⟩ := key
    exact ⟨k1.mono (hd_nonneg α) le, f', k2, k3.mono (hd_nonneg α) le⟩


end Steklov.Realization.Analytic.Jets
