module

public import SteklovLean.Realization.Analytic.NeckConormal

@[expose] public section

/-! **prop:operator, the auxiliary conormal.** The derivative traces of the paper are taken along the auxiliary conormal `Ω⁻¹ η`, not along the Euclidean one (lem:conormal). Its coefficients on
the cut `{v = const}` are `Ω⁻¹ con₁` and `Ω⁻¹ con₂`. `aux_comparison`: under the hypotheses of lem:coefficient they are close in `C^{1,α}` of the cut; `chart_aux_perturbation`: the same for
two close charts. -/
noncomputable section
open Set Metric
open scoped ContDiff
namespace Steklov.Realization.Analytic.Jets
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-- The coefficients of the auxiliary conormal; the entry `inr 0` is the value of `Ω`. -/
def aux1 (a : Entry → ℝ) : ℝ := con1 a * (a (.inr 0))⁻¹
def aux2 (a : Entry → ℝ) : ℝ := con2 a * (a (.inr 0))⁻¹
/-- Their derivatives along the cut. -/
def daux1 (a : Entry → ℝ) : ℝ := dcon1 a * (a (.inr 0))⁻¹ - con1 a * (a (.inr 2) * ((a (.inr 0))⁻¹ * (a (.inr 0))⁻¹))
def daux2 (a : Entry → ℝ) : ℝ := dcon2 a * (a (.inr 0))⁻¹ - con2 a * (a (.inr 2) * ((a (.inr 0))⁻¹ * (a (.inr 0))⁻¹))

theorem hasDerivWithinAt_aux {D : Set (ℝ × ℝ)} {X : Fin 3 → Fin 6 → ℝ × ℝ → ℝ} {w : Fin 6 → ℝ × ℝ → ℝ} (hX : ∀ k, IsJet D (X k)) (hw : IsJet D w) {p : ℝ × ℝ} (hp : p ∈ D)
    (hdet : 0 < gdet (entries X w p)) (hi : 0 < i11 (entries X w p)) (h0 : 0 < w 0 p) :
    HasDerivWithinAt (fun t => aux1 (entries X w (p.1, t))) (daux1 (entries X w p)) {t | (p.1, t) ∈ D} p.2 ∧
    HasDerivWithinAt (fun t => aux2 (entries X w (p.1, t))) (daux2 (entries X w p)) {t | (p.1, t) ∈ D} p.2 := by
  have j1 : IsJet D (fun m p => (![p.1, 1, 0, 0, 0, 0] : Fin 6 → ℝ) m) :=
    ⟨fun p _ => hasDerivWithinAt_id _ _, fun p _ => hasDerivWithinAt_const _ _ _, fun p _ => hasDerivWithinAt_const _ _ _, fun p _ => hasDerivWithinAt_const _ _ _,
      fun p _ => hasDerivWithinAt_const _ _ _, fun p _ => hasDerivWithinAt_const _ _ _⟩
  have j2 : IsJet D (fun m p => (![p.2, 0, 1, 0, 0, 0] : Fin 6 → ℝ) m) :=
    ⟨fun p _ => hasDerivWithinAt_const _ _ _, fun p _ => hasDerivWithinAt_id _ _, fun p _ => hasDerivWithinAt_const _ _ _, fun p _ => hasDerivWithinAt_const _ _ _,
      fun p _ => hasDerivWithinAt_const _ _ _, fun p _ => hasDerivWithinAt_const _ _ _⟩
  have c1 := hasDerivWithinAt_conormal (w := w) hX j1 hp hdet hi
  have c2 := hasDerivWithinAt_conormal (w := w) hX j2 hp hdet hi
  simp only [conormal, dconormal, Matrix.cons_val, mul_one, mul_zero, add_zero, zero_add] at c1 c2
  have cw := (hw.d2 p hp).inv h0.ne'
  constructor
  · refine (c1.mul cw).congr_deriv ?_
    change dcon1 (entries X w p) * (w 0 p)⁻¹ + con1 (entries X w p) * (-w 2 p / w 0 p ^ 2) = dcon1 (entries X w p) * (w 0 p)⁻¹ - con1 (entries X w p) * (w 2 p * ((w 0 p)⁻¹ * (w 0 p)⁻¹))
    field_simp
    ring
  · refine (c2.mul cw).congr_deriv ?_
    change dcon2 (entries X w p) * (w 0 p)⁻¹ + con2 (entries X w p) * (-w 2 p / w 0 p ^ 2) = dcon2 (entries X w p) * (w 0 p)⁻¹ - con2 (entries X w p) * (w 2 p * ((w 0 p)⁻¹ * (w 0 p)⁻¹))
    field_simp
    ring

/-- **lem:coefficient for the auxiliary conormal.** -/
theorem aux_comparison : ∃ (C : ℝ) (N : ℕ), 1 ≤ C ∧ ∀ (D : Set (ℝ × ℝ)) (α K ε v₀ : ℝ) (X X' : Fin 3 → Fin 6 → ℝ × ℝ → ℝ) (w w' : Fin 6 → ℝ × ℝ → ℝ),
    Comparable α D K ε X X' w w' → (∀ k, IsJet D (X k)) → (∀ k, IsJet D (X' k)) → IsJet D w → IsJet D w' →
    HB1 {t | (v₀, t) ∈ D} α (C * K ^ N * ε) (fun t => aux1 (entries X w (v₀, t)) - aux1 (entries X' w' (v₀, t))) ∧
    HB1 {t | (v₀, t) ∈ D} α (C * K ^ N * ε) (fun t => aux2 (entries X w (v₀, t)) - aux2 (entries X' w' (v₀, t))) := by
  have o : Tame Dom fun a : Entry → ℝ => (a (.inr 0))⁻¹ := (Tame.entry _).inv below_factor
  have o2 : Tame Dom fun a : Entry → ℝ => a (.inr 2) * ((a (.inr 0))⁻¹ * (a (.inr 0))⁻¹) := (Tame.entry _).mul (o.mul o)
  obtain ⟨C₁, N₁, h₁, t₁⟩ : Tame Dom aux1 := tame_con1.mul o
  obtain ⟨C₂, N₂, h₂, t₂⟩ : Tame Dom aux2 := tame_con2.mul o
  obtain ⟨C₃, N₃, h₃, t₃⟩ : Tame Dom daux1 := (tame_dcon1.mul o).sub (tame_con1.mul o2)
  obtain ⟨C₄, N₄, h₄, t₄⟩ : Tame Dom daux2 := (tame_dcon2.mul o).sub (tame_con2.mul o2)
  refine ⟨C₁ + C₂ + C₃ + C₄, N₁ + N₂ + N₃ + N₄, by linarith, fun D α K ε v₀ X X' w w' H hX hX' hw hw' => ?_⟩
  have hK := H.one_le
  have K0 : 0 ≤ K := zero_le_one.trans hK
  have hh := hd_nonneg (Y := ℝ) α
  have up {c : ℝ} {n : ℕ} (hc : c ≤ C₁ + C₂ + C₃ + C₄) (hn : n ≤ N₁ + N₂ + N₃ + N₄) : c * K ^ n * ε ≤ (C₁ + C₂ + C₃ + C₄) * K ^ (N₁ + N₂ + N₃ + N₄) * ε :=
    mul_le_mul_of_nonneg_right (mul_le_mul hc (pow_le_pow_right₀ hK hn) (pow_nonneg K0 _) (by linarith)) H.eps
  have pos (Y : Fin 3 → Fin 6 → ℝ × ℝ → ℝ) (y : Fin 6 → ℝ × ℝ → ℝ) (hY : ∀ i p, p ∈ D → |entries Y y p i| ≤ K) (hd : ∀ p ∈ D, Dom K (entries Y y p))
      (p) (hp : p ∈ D) : 0 < gdet (entries Y y p) ∧ 0 < i11 (entries Y y p) ∧ 0 < y 0 p := by
    obtain ⟨L, k, hL, hl⟩ := below_i11
    exact ⟨pos_of_mul_pos_right (one_pos.trans_le (hd p hp).1) K0,
      pos_of_mul_pos_right (one_pos.trans_le (hl K hK _ (fun i => hY i p hp) (hd p hp))) (mul_nonneg (zero_le_one.trans hL) (pow_nonneg K0 _)),
      pos_of_mul_pos_right (one_pos.trans_le (hd p hp).2) K0⟩
  have d (t) (ht : (v₀, t) ∈ D) := by
    obtain ⟨q1, q2, q3⟩ := pos X w (fun i p hp => (H.close.left i).bound p hp) H.close.dom _ ht
    exact hasDerivWithinAt_aux hX hw ht q1 q2 q3
  have d' (t) (ht : (v₀, t) ∈ D) := by
    obtain ⟨q1, q2, q3⟩ := pos X' w' (fun i p hp => (H.close.right i).bound p hp) H.close.dom' _ ht
    exact hasDerivWithinAt_aux hX' hw' ht q1 q2 q3
  exact ⟨⟨((t₁ _ D _ K ε _ _ H.close).diff.cut v₀).mono hh (up (by linarith) (by omega)), _, fun t ht => (d t ht).1.sub (d' t ht).1,
      ((t₃ _ D _ K ε _ _ H.close).diff.cut v₀).mono hh (up (by linarith) (by omega))⟩,
    ⟨((t₂ _ D _ K ε _ _ H.close).diff.cut v₀).mono hh (up (by linarith) (by omega)), _, fun t ht => (d t ht).2.sub (d' t ht).2,
      ((t₄ _ D _ K ε _ _ H.close).diff.cut v₀).mono hh (up (by linarith) (by omega))⟩⟩

/-- The coefficients of the auxiliary conormal of two charts on the lines `{v₀ = const}` of `D`, at the scale `R`, differ by `e` in `C^{1,α}`. -/
def AuxClose (α R e : ℝ) (D : Set (ℝ × ℝ)) (Y Y' : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) (w w' : Fin 6 → ℝ × ℝ → ℝ) : Prop :=
  ∀ v₀ : ℝ, HB1 {t | (v₀, t) ∈ D} α e (fun t => R * aux1 (entries (jetOf Y) w (v₀, t)) - R * aux1 (entries (jetOf Y') w' (v₀, t))) ∧
    HB1 {t | (v₀, t) ∈ D} α e (fun t => R * aux2 (entries (jetOf Y) w (v₀, t)) - R * aux2 (entries (jetOf Y') w' (v₀, t)))

/-- **Two close charts**: the hypotheses are those of `chart_perturbation`. -/
theorem chart_aux_perturbation :
    ∃ (C : ℝ) (N : ℕ), 1 ≤ C ∧ ∀ (α r K ε : ℝ) (D : Set (ℝ × ℝ)) (Y Y' : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) (w w' : Fin 6 → ℝ × ℝ → ℝ),
      IsOpen D → Convex ℝ D → 0 ≤ α → α ≤ 1 → 0 < r → 1 ≤ K → 0 ≤ ε → C * K ^ N * ε ≤ 1 →
      C3Bound D K (fun x => r⁻¹ • Y x) → C3Bound D ε (fun x => r⁻¹ • (Y' x - Y x)) → (∀ p ∈ D, r ^ 4 ≤ K * gdet (entries (jetOf Y) w p)) →
      (∀ j, HB D (hd α) K (w j)) → (∀ p ∈ D, 1 ≤ K * w 0 p) → (∀ j, HB D (hd α) ε fun p => w j p - w' j p) → IsJet D w → IsJet D w' →
      AuxClose α r (C * K ^ N * ε) D Y Y' w w' := by
  obtain ⟨C₁, N₁, hC₁, h₁⟩ := chart_comparable
  obtain ⟨C₂, N₂, hC₂, h₂⟩ := aux_comparison
  refine ⟨C₁ * 4 ^ (N₁ + 1) + 2 * C₂ * 4 ^ N₂, N₁ + 1 + N₂, ?_, ?_⟩
  · have : (1 : ℝ) ≤ C₁ * 4 ^ (N₁ + 1) := one_le_mul_of_one_le_of_one_le hC₁ (one_le_pow₀ (by norm_num))
    have : 0 ≤ 2 * C₂ * 4 ^ N₂ := by positivity
    linarith
  intro α r K ε D Y Y' w w' hD hDc hα hα1 hr hK hε small hY hd' hdet hw hw0 hww jw jw' v₀
  have K0 : 0 < K := by linarith
  have up {c : ℝ} (hc : 0 ≤ c) (hcc : c ≤ C₁ * 4 ^ (N₁ + 1) + 2 * C₂ * 4 ^ N₂) {n : ℕ} (hn : n ≤ N₁ + 1 + N₂) :
      c * K ^ n * ε ≤ (C₁ * 4 ^ (N₁ + 1) + 2 * C₂ * 4 ^ N₂) * K ^ (N₁ + 1 + N₂) * ε :=
    mul_le_mul_of_nonneg_right (mul_le_mul hcc (pow_le_pow_right₀ hK hn) (by positivity) (hc.trans hcc)) hε
  have p1 : 0 ≤ C₁ * 4 ^ (N₁ + 1) := by positivity
  have p2 : 0 ≤ 2 * C₂ * 4 ^ N₂ := by positivity
  obtain ⟨cY, cY', H⟩ := h₁ α r K ε D Y Y' w w' hD hDc hα hα1 hr hK hε
    (by rw [mul_pow, ← mul_assoc]; exact (up p1 (by linarith) (by omega)).trans small) hY hd' hdet hw hw0 hww
  have jX {Z : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} (cZ : ContDiffOn ℝ 2 Z D) (k) : IsJet D fun j p => r⁻¹ * jetOf Z k j p := by
    have h := isJet_jetOf hD cZ k
    constructor <;> intro p hp
    exacts [(h.d1 p hp).const_mul _, (h.d2 p hp).const_mul _, (h.d11 p hp).const_mul _, (h.d12 p hp).const_mul _, (h.d21 p hp).const_mul _, (h.d22 p hp).const_mul _]
  have sc (Z : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) (z : Fin 6 → ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
      aux1 (entries (fun k j p => r⁻¹ * jetOf Z k j p) z p) = r * aux1 (entries (jetOf Z) z p) ∧ aux2 (entries (fun k j p => r⁻¹ * jetOf Z k j p) z p) = r * aux2 (entries (jetOf Z) z p) := by
    have k (u : Fin 6 → ℝ) := conormal_scale hr (a := entries (jetOf Z) z p) (b := entries (fun k j p => r⁻¹ * jetOf Z k j p) z p) (fun _ => rfl) u
    have k1 := k ![0, 1, 0, 0, 0, 0]
    have k2 := k ![0, 0, 1, 0, 0, 0]
    simp only [conormal, Matrix.cons_val, mul_one, mul_zero, add_zero, zero_add] at k1 k2
    simp only [aux1, aux2, k1, k2, mul_assoc]
    exact ⟨rfl, rfl⟩
  obtain ⟨a1, a2⟩ := h₂ D α (4 * K) (2 * ε) v₀ _ _ w w' H (jX cY) (jX cY') jw jw'
  have le : C₂ * (4 * K) ^ N₂ * (2 * ε) ≤ (C₁ * 4 ^ (N₁ + 1) + 2 * C₂ * 4 ^ N₂) * K ^ (N₁ + 1 + N₂) * ε := by
    refine le_trans (le_of_eq ?_) (up p2 (by linarith) (by omega : N₂ ≤ N₁ + 1 + N₂))
    rw [mul_pow]; ring
  simp only [sc] at a1 a2
  exact ⟨a1.mono' le, a2.mono' le⟩


end Steklov.Realization.Analytic.Jets
