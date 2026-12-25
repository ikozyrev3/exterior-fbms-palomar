module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import SteklovLean.Realization.Analytic.ChartJacobi

@[expose] public section

/-! **lem:coefficient (coefficient comparison).** Two immersion charts, divided by their local scales, with metric determinants at least `1/K`, jets
bounded by `K` and at distance at most `ε`; two conjugating factors `ω ≥ 1/K` with jets bounded by `K` and at distance at most `ε` through order two.
Then the conjugated Jacobi operators differ by `C K^N ε` from `C^{2,α}` to `C^{0,α}`, and the conormal derivatives on a cut `{v = v₀}` by `C K^N ε`
to `C^{1,α}`, with universal `C`, `N`. Only the derivatives of order one and two of the charts enter. -/
noncomputable section
namespace Steklov.Realization.Analytic.Jets
variable {D : Set (ℝ × ℝ)}

/-- The jet of `1/ω` is `recip`. -/
theorem IsJet.recip {w : Fin 6 → ℝ × ℝ → ℝ} (hw : IsJet D w) (h0 : ∀ p ∈ D, w 0 p ≠ 0) {a : ℝ × ℝ → Entry → ℝ} (ha : ∀ p j, a p (.inr j) = w j p) :
    IsJet D fun m p => Jets.recip (a p) m := by
  have first {f g : ℝ → ℝ} {f' : ℝ} {s : Set ℝ} {t : ℝ} (hf : HasDerivWithinAt f f' s t) (hn : f t ≠ 0) (e : ∀ r, g r = (f r)⁻¹) :
      HasDerivWithinAt g (-(f' * ((f t)⁻¹ * (f t)⁻¹))) s t := by
    obtain rfl : g = fun r => (f r)⁻¹ := funext e
    refine (hf.inv hn).congr_deriv ?_
    field_simp
  have second {f g u : ℝ → ℝ} {f' u' : ℝ} {s : Set ℝ} {t : ℝ} (hf : HasDerivWithinAt f f' s t) (hu : HasDerivWithinAt u u' s t) (hn : f t ≠ 0)
      (e : ∀ r, g r = -(u r * ((f r)⁻¹ * (f r)⁻¹))) :
      HasDerivWithinAt g (2 * (u t * f' * ((f t)⁻¹ * ((f t)⁻¹ * (f t)⁻¹))) - u' * ((f t)⁻¹ * (f t)⁻¹)) s t := by
    obtain rfl : g = fun r => -(u r * ((f r)⁻¹ * (f r)⁻¹)) := funext e
    refine (hu.mul ((hf.inv hn).mul (hf.inv hn))).neg.congr_deriv ?_
    simp only [Pi.inv_apply, Pi.mul_apply]
    field_simp
    ring
  constructor <;> intro p hp
  · exact (first (hw.d1 p hp) (h0 p hp) fun r => by simp [Jets.recip, ha]).congr_deriv (by simp [Jets.recip, ha])
  · exact (first (hw.d2 p hp) (h0 p hp) fun r => by simp [Jets.recip, ha]).congr_deriv (by simp [Jets.recip, ha])
  · exact (second (hw.d1 p hp) (hw.d11 p hp) (h0 p hp) fun r => by simp [Jets.recip, ha]).congr_deriv (by simp [Jets.recip, ha])
  · exact (second (hw.d2 p hp) (hw.d12 p hp) (h0 p hp) fun r => by simp [Jets.recip, ha]).congr_deriv (by simp [Jets.recip, ha])
  · exact (second (hw.d1 p hp) (hw.d21 p hp) (h0 p hp) fun r => by simp [Jets.recip, ha]).congr_deriv (by
      simp only [Jets.recip, ha, Matrix.cons_val]; ring)
  · exact (second (hw.d2 p hp) (hw.d22 p hp) (h0 p hp) fun r => by simp [Jets.recip, ha]).congr_deriv (by simp [Jets.recip, ha])

/-- The jet of a product is `prodJet`. -/
theorem IsJet.mul {q u : Fin 6 → ℝ × ℝ → ℝ} (hq : IsJet D q) (hu : IsJet D u) :
    IsJet D fun m p => prodJet (fun j => q j p) (fun j => u j p) m := by
  constructor <;> intro p hp
  · exact (hq.d1 p hp).mul (hu.d1 p hp)
  · exact (hq.d2 p hp).mul (hu.d2 p hp)
  · exact (((hq.d11 p hp).mul (hu.d1 p hp)).add ((hq.d1 p hp).mul (hu.d11 p hp))).congr_deriv (by simp only [prodJet, Matrix.cons_val]; ring)
  · exact (((hq.d12 p hp).mul (hu.d2 p hp)).add ((hq.d2 p hp).mul (hu.d12 p hp))).congr_deriv (by simp only [prodJet, Matrix.cons_val]; ring)
  · exact (((hq.d21 p hp).mul (hu.d1 p hp)).add ((hq.d1 p hp).mul (hu.d21 p hp))).congr_deriv (by simp only [prodJet, Matrix.cons_val]; ring)
  · exact (((hq.d22 p hp).mul (hu.d2 p hp)).add ((hq.d2 p hp).mul (hu.d22 p hp))).congr_deriv (by simp only [prodJet, Matrix.cons_val]; ring)

/-- The entries of a chart with jets `X k` of its three components and of a conjugating factor with jet `w`. -/
def entries (X : Fin 3 → Fin 6 → ℝ × ℝ → ℝ) (w : Fin 6 → ℝ × ℝ → ℝ) (p : ℝ × ℝ) : Entry → ℝ :=
  Sum.elim (fun kj => X kj.1 kj.2.succ p) fun j => w j p

/-- **The conjugated Jacobi operator is `ω (Δ_g + |A|²)` applied to the function `ω⁻¹ u`**: `prodJet (recip …) u` is the jet of `u/ω`. -/
theorem isJet_div {X : Fin 3 → Fin 6 → ℝ × ℝ → ℝ} {w u : Fin 6 → ℝ × ℝ → ℝ} (hw : IsJet D w) (h0 : ∀ p ∈ D, w 0 p ≠ 0) (hu : IsJet D u) :
    IsJet D (fun m p => prodJet (Jets.recip (entries X w p)) (fun j => u j p) m) ∧
      ∀ p, prodJet (Jets.recip (entries X w p)) (fun j => u j p) 0 = (w 0 p)⁻¹ * u 0 p :=
  ⟨(hw.recip h0 (a := entries X w) fun _ _ => rfl).mul hu, fun _ => rfl⟩

/-- `dist^α`: `HB D (hd α) B f` is a bound `B` of the `C^{0,α}` norm of `f` on `D`. -/
def hd {Y : Type} [PseudoMetricSpace Y] (α : ℝ) (x y : Y) : ℝ := dist x y ^ α

theorem hd_nonneg {Y : Type} [PseudoMetricSpace Y] (α : ℝ) (x y : Y) : 0 ≤ hd α x y := Real.rpow_nonneg dist_nonneg _

/-- The hypotheses of lem:coefficient on the patch `D`. `X`, `X'` are the jets of the charts divided by their local scales. -/
structure Comparable (α : ℝ) (D : Set (ℝ × ℝ)) (K ε : ℝ) (X X' : Fin 3 → Fin 6 → ℝ × ℝ → ℝ) (w w' : Fin 6 → ℝ × ℝ → ℝ) : Prop where
  one_le : 1 ≤ K
  eps : 0 ≤ ε
  chart : ∀ k (j : Fin 5), HB D (hd α) K (X k j.succ)
  chart' : ∀ k (j : Fin 5), HB D (hd α) K (X' k j.succ)
  chart_diff : ∀ k (j : Fin 5), HB D (hd α) ε fun p => X k j.succ p - X' k j.succ p
  factor : ∀ j, HB D (hd α) K (w j)
  factor' : ∀ j, HB D (hd α) K (w' j)
  factor_diff : ∀ j, HB D (hd α) ε fun p => w j p - w' j p
  det : ∀ p ∈ D, 1 ≤ K * gdet (entries X w p)
  det' : ∀ p ∈ D, 1 ≤ K * gdet (entries X' w' p)
  pos : ∀ p ∈ D, 1 ≤ K * w 0 p
  pos' : ∀ p ∈ D, 1 ≤ K * w' 0 p

theorem Comparable.close {α K ε : ℝ} {X X' : Fin 3 → Fin 6 → ℝ × ℝ → ℝ} {w w' : Fin 6 → ℝ × ℝ → ℝ} (H : Comparable α D K ε X X' w w') :
    Close Dom D (hd α) K ε (entries X w) (entries X' w') where
  h_nonneg := hd_nonneg α
  one_le := H.one_le
  eps := H.eps
  left := Sum.rec (fun kj => H.chart kj.1 kj.2) H.factor
  right := Sum.rec (fun kj => H.chart' kj.1 kj.2) H.factor'
  diff := Sum.rec (fun kj => H.chart_diff kj.1 kj.2) H.factor_diff
  dom := fun p hp => ⟨H.det p hp, H.pos p hp⟩
  dom' := fun p hp => ⟨H.det' p hp, H.pos' p hp⟩

/-- A sum `Σ F_m u_m` with tame `F_m`. -/
theorem tame_sum {n : ℕ} {F : Fin n → (Entry → ℝ) → ℝ} (hF : ∀ m, Tame Dom (F m)) :
    ∃ (C : ℝ) (N : ℕ), 1 ≤ C ∧ ∀ (D : Set (ℝ × ℝ)) (α K ε M : ℝ) (a a' : ℝ × ℝ → Entry → ℝ) (u : Fin n → ℝ × ℝ → ℝ), Close Dom D (hd α) K ε a a' →
      0 ≤ M → (∀ m, HB D (hd α) M (u m)) →
      HB D (hd α) (C * K ^ N * M) (fun p => ∑ m, F m (a p) * u m p) ∧
      HB D (hd α) (C * K ^ N * ε * M) fun p => ∑ m, F m (a p) * u m p - ∑ m, F m (a' p) * u m p := by
  induction n with
  | zero =>
    refine ⟨1, 0, le_rfl, fun D α K ε M a a' u H hM hu => ?_⟩
    have h0 := HB.const (D := D) H.h_nonneg 0
    rw [abs_zero] at h0
    simp only [Finset.univ_eq_empty, Finset.sum_empty, sub_self, pow_zero, one_mul]
    exact ⟨h0.mono H.h_nonneg hM, h0.mono H.h_nonneg (mul_nonneg H.eps hM)⟩
  | succ n ih =>
    obtain ⟨C, N, hC, h⟩ := ih fun m => hF m.castSucc
    obtain ⟨C', N', hC', h'⟩ := hF (Fin.last n)
    refine ⟨C + 2 * C', max N N', by linarith, fun D α K ε M a a' u H hM hu => ?_⟩
    obtain ⟨h1, h2⟩ := h D α K ε M a a' (fun m => u m.castSucc) H hM fun m => hu _
    have h3 := h' _ D _ K ε a a' H
    have hK : 0 ≤ K := zero_le_one.trans H.one_le
    have hB : 0 ≤ C' * K ^ N' := mul_nonneg (zero_le_one.trans hC') (pow_nonneg hK _)
    have h4 := h3.left.mul H.h_nonneg hB hM (hu (Fin.last n))
    have h5 := h3.diff.mul H.h_nonneg (mul_nonneg hB H.eps) hM (hu (Fin.last n))
    have hle : C * K ^ N + 2 * (C' * K ^ N') ≤ (C + 2 * C') * K ^ max N N' := by
      have b1 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ H.one_le (le_max_left N N')) (zero_le_one.trans hC)
      have b2 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ H.one_le (le_max_right N N')) (zero_le_one.trans hC')
      linarith
    refine ⟨((h1.add h4).congr fun p _ => Fin.sum_univ_castSucc _).mono H.h_nonneg ?_,
      ((h2.add h5).congr fun p _ => ?_).mono H.h_nonneg ?_⟩
    · have := mul_le_mul_of_nonneg_right hle hM
      linarith
    · rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
      ring
    · have := mul_le_mul_of_nonneg_right hle (mul_nonneg H.eps hM)
      linarith

/-- **lem:coefficient, the operators.** The normalized conjugated Jacobi operators of the two charts are bounded by `C K^N` and differ by `C K^N ε`
as maps from `C^{2,α}` to `C^{0,α}`; `C` and `N` are universal. -/
theorem coefficient_comparison_operator :
    ∃ (C : ℝ) (N : ℕ), 1 ≤ C ∧ ∀ (D : Set (ℝ × ℝ)) (α K ε M : ℝ) (X X' : Fin 3 → Fin 6 → ℝ × ℝ → ℝ) (w w' u : Fin 6 → ℝ × ℝ → ℝ),
      Comparable α D K ε X X' w w' → 0 ≤ M → (∀ m, HB D (hd α) M (u m)) →
      HB D (hd α) (C * K ^ N * M) (fun p => conjJacobi (entries X w p) fun m => u m p) ∧
      HB D (hd α) (C * K ^ N * ε * M) fun p => conjJacobi (entries X w p) (fun m => u m p) - conjJacobi (entries X' w' p) fun m => u m p := by
  obtain ⟨C, N, hC, h⟩ := tame_sum tame_coef
  refine ⟨C, N, hC, fun D α K ε M X X' w w' u H hM hu => ?_⟩
  simp only [conjJacobi_eq]
  exact h D α K ε M _ _ u H.close hM hu

/-- The conormal derivative `√g^{vv} u_v + g^{vφ}(g^{vv})^{-1/2} u_φ` of the function with jet `u`; the outgoing one is this or its negative. -/
def conormal (a : Entry → ℝ) (u : Fin 6 → ℝ) : ℝ := con1 a * u 1 + con2 a * u 2
/-- Its derivative along the cut `{v = const}`. -/
def dconormal (a : Entry → ℝ) (u : Fin 6 → ℝ) : ℝ := dcon1 a * u 1 + con1 a * u 4 + (dcon2 a * u 2 + con2 a * u 5)

theorem hasDerivWithinAt_dot {X : Fin 3 → Fin 6 → ℝ × ℝ → ℝ} {w : Fin 6 → ℝ × ℝ → ℝ} {i j i' j' : Fin 5} {p : ℝ × ℝ} {s : Set ℝ}
    (hi : ∀ k, HasDerivWithinAt (fun t => X k i.succ (p.1, t)) (X k i'.succ p) s p.2)
    (hj : ∀ k, HasDerivWithinAt (fun t => X k j.succ (p.1, t)) (X k j'.succ p) s p.2) :
    HasDerivWithinAt (fun t => dot (entries X w (p.1, t)) i j) (dot (entries X w p) i' j + dot (entries X w p) i j') s p.2 := by
  refine ((((hi 0).mul (hj 0)).add ((hi 1).mul (hj 1))).add ((hi 2).mul (hj 2))).congr_deriv ?_
  simp only [dot, entries, Sum.elim_inl]
  ring

/-- `dconormal` is the derivative of the conormal trace along the cut. -/
theorem hasDerivWithinAt_conormal {X : Fin 3 → Fin 6 → ℝ × ℝ → ℝ} {w u : Fin 6 → ℝ × ℝ → ℝ} (hX : ∀ k, IsJet D (X k)) (hu : IsJet D u)
    {p : ℝ × ℝ} (hp : p ∈ D) (hdet : 0 < gdet (entries X w p)) (hi : 0 < i11 (entries X w p)) :
    HasDerivWithinAt (fun t => conormal (entries X w (p.1, t)) fun m => u m (p.1, t)) (dconormal (entries X w p) fun m => u m p)
      {t | (p.1, t) ∈ D} p.2 := by
  have x1 := fun k => (hX k).d12 p hp
  have x2 := fun k => (hX k).d22 p hp
  have hE := hasDerivWithinAt_dot (w := w) (i := 0) (j := 0) (i' := 3) (j' := 3) x1 x1
  have hF := hasDerivWithinAt_dot (w := w) (i := 0) (j := 1) (i' := 3) (j' := 4) x1 x2
  have hG := hasDerivWithinAt_dot (w := w) (i := 1) (j := 1) (i' := 4) (j' := 4) x2 x2
  have hd := (hE.mul hG).sub (hF.mul hF)
  have hd' : HasDerivWithinAt (fun t => gdet (entries X w (p.1, t))) (ddet (entries X w p)) {t | (p.1, t) ∈ D} p.2 := hd.congr_deriv (by
    simp only [ddet, dE, dF, dG, dot]; ring)
  have hq := hd'.inv hdet.ne'
  have h11 : HasDerivWithinAt (fun t => i11 (entries X w (p.1, t))) (di11 (entries X w p)) {t | (p.1, t) ∈ D} p.2 :=
    (hG.mul hq).congr_deriv (by
      have := hdet.ne'
      simp only [di11, dG, Pi.inv_apply, dot]; field_simp; ring)
  have h12 : HasDerivWithinAt (fun t => i12 (entries X w (p.1, t))) (di12 (entries X w p)) {t | (p.1, t) ∈ D} p.2 :=
    (hF.mul hq).neg.congr_deriv (by
      have := hdet.ne'
      simp only [di12, dF, Pi.inv_apply, dot]; field_simp; ring)
  have hs0 := (Real.sqrt_pos.mpr hi).ne'
  have hs : HasDerivWithinAt (fun t => con1 (entries X w (p.1, t))) (dcon1 (entries X w p)) {t | (p.1, t) ∈ D} p.2 :=
    (h11.sqrt hi.ne').congr_deriv (by simp only [dcon1]; field_simp)
  have hc2 : HasDerivWithinAt (fun t => con2 (entries X w (p.1, t))) (dcon2 (entries X w p)) {t | (p.1, t) ∈ D} p.2 :=
    (h12.mul (hs.inv hs0)).congr_deriv (by simp only [dcon2, Pi.inv_apply, con1]; field_simp; ring)
  exact (hs.mul (hu.d12 p hp)).add (hc2.mul (hu.d22 p hp))

/-- A bound of the `C^{1,α}` norm of `f` on the set `J` of the cut. -/
def HB1 (J : Set ℝ) (α B : ℝ) (f : ℝ → ℝ) : Prop :=
  HB J (hd α) B f ∧ ∃ f' : ℝ → ℝ, (∀ t ∈ J, HasDerivWithinAt f (f' t) J t) ∧ HB J (hd α) B f'

theorem HB.cut {α B : ℝ} {f : ℝ × ℝ → ℝ} (hf : HB D (hd α) B f) (v : ℝ) : HB {t | (v, t) ∈ D} (hd α) B fun t => f (v, t) :=
  ⟨fun t ht => hf.bound _ ht, fun t ht r hr => (hf.incr _ ht _ hr).trans_eq (by simp [hd, Prod.dist_eq])⟩

/-- **lem:coefficient, the conormals.** The normalized conormal derivatives on the cut `{v = v₀}` are bounded by `C K^N` and differ by `C K^N ε` as
maps from `C^{2,α}` to `C^{1,α}` of the cut; `C` and `N` are universal. -/
theorem coefficient_comparison_conormal :
    ∃ (C : ℝ) (N : ℕ), 1 ≤ C ∧ ∀ (D : Set (ℝ × ℝ)) (α K ε M v₀ : ℝ) (X X' : Fin 3 → Fin 6 → ℝ × ℝ → ℝ) (w w' u : Fin 6 → ℝ × ℝ → ℝ),
      Comparable α D K ε X X' w w' → (∀ k, IsJet D (X k)) → (∀ k, IsJet D (X' k)) → IsJet D u → 0 ≤ M → (∀ m, HB D (hd α) M (u m)) →
      HB1 {t | (v₀, t) ∈ D} α (C * K ^ N * M) (fun t => conormal (entries X w (v₀, t)) fun m => u m (v₀, t)) ∧
      HB1 {t | (v₀, t) ∈ D} α (C * K ^ N * ε * M)
        fun t => conormal (entries X w (v₀, t)) (fun m => u m (v₀, t)) - conormal (entries X' w' (v₀, t)) fun m => u m (v₀, t) := by
  have z : Tame Dom fun _ : Entry → ℝ => (0 : ℝ) := .const 0
  have h1 : ∀ m : Fin 6, Tame Dom fun a => (![0, con1 a, con2 a, 0, 0, 0] : Fin 6 → ℝ) m := by
    intro m; fin_cases m
    exacts [z, tame_con1, tame_con2, z, z, z]
  have h2 : ∀ m : Fin 6, Tame Dom fun a => (![0, dcon1 a, dcon2 a, 0, con1 a, con2 a] : Fin 6 → ℝ) m := by
    intro m; fin_cases m
    exacts [z, tame_dcon1, tame_dcon2, z, tame_con1, tame_con2]
  obtain ⟨C, N, hC, h⟩ := tame_sum h1
  obtain ⟨C', N', hC', h'⟩ := tame_sum h2
  have e1 (a : Entry → ℝ) (u : Fin 6 → ℝ) : ∑ m, (![0, con1 a, con2 a, 0, 0, 0] : Fin 6 → ℝ) m * u m = conormal a u := by
    simp only [Fin.sum_univ_six, Matrix.cons_val, conormal]; ring
  have e2 (a : Entry → ℝ) (u : Fin 6 → ℝ) : ∑ m, (![0, dcon1 a, dcon2 a, 0, con1 a, con2 a] : Fin 6 → ℝ) m * u m = dconormal a u := by
    simp only [Fin.sum_univ_six, Matrix.cons_val, dconormal]; ring
  simp only [e1] at h
  simp only [e2] at h'
  refine ⟨C + C', max N N', by linarith, fun D α K ε M v₀ X X' w w' u H hX hX' hu hM hb => ?_⟩
  have hK := H.one_le
  have c1 : C * K ^ N ≤ (C + C') * K ^ max N N' :=
    mul_le_mul (by linarith) (pow_le_pow_right₀ hK (le_max_left _ _)) (pow_nonneg (zero_le_one.trans hK) _) (by linarith)
  have c2 : C' * K ^ N' ≤ (C + C') * K ^ max N N' :=
    mul_le_mul (by linarith) (pow_le_pow_right₀ hK (le_max_right _ _)) (pow_nonneg (zero_le_one.trans hK) _) (by linarith)
  have hh := hd_nonneg (Y := ℝ) α
  have m1 := fun {A B : ℝ} (hAB : A ≤ B) => mul_le_mul_of_nonneg_right hAB hM
  have m2 := fun {A B : ℝ} (hAB : A ≤ B) => mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hAB H.eps) hM
  obtain ⟨a1, a2⟩ := h D α K ε M _ _ u H.close hM hb
  obtain ⟨b1, b2⟩ := h' D α K ε M _ _ u H.close hM hb
  have pos (Y : Fin 3 → Fin 6 → ℝ × ℝ → ℝ) (y : Fin 6 → ℝ × ℝ → ℝ) (hY : ∀ i p, p ∈ D → |entries Y y p i| ≤ K) (hd : ∀ p ∈ D, Dom K (entries Y y p))
      (p) (hp : p ∈ D) : 0 < gdet (entries Y y p) ∧ 0 < i11 (entries Y y p) := by
    obtain ⟨L, k, hL, hl⟩ := below_i11
    exact ⟨pos_of_mul_pos_right (one_pos.trans_le (hd p hp).1) (zero_le_one.trans hK),
      pos_of_mul_pos_right (one_pos.trans_le (hl K hK _ (fun i => hY i p hp) (hd p hp))) (mul_nonneg (zero_le_one.trans hL) (pow_nonneg (zero_le_one.trans hK) _))⟩
  have d1 := fun t (ht : (v₀, t) ∈ D) => by
    obtain ⟨q1, q2⟩ := pos X w (fun i p hp => (H.close.left i).bound p hp) H.close.dom _ ht
    exact hasDerivWithinAt_conormal hX hu ht q1 q2
  have d2 := fun t (ht : (v₀, t) ∈ D) => by
    obtain ⟨q1, q2⟩ := pos X' w' (fun i p hp => (H.close.right i).bound p hp) H.close.dom' _ ht
    exact hasDerivWithinAt_conormal hX' hu ht q1 q2
  exact ⟨⟨(a1.cut v₀).mono hh (m1 c1), _, d1, (b1.cut v₀).mono hh (m1 c2)⟩,
    ⟨(a2.cut v₀).mono hh (m2 c1), _, fun t ht => (d1 t ht).sub (d2 t ht), (b2.cut v₀).mono hh (m2 c2)⟩⟩

/-- **Division by the local scale.** For the chart `X/r` the operator is `r²` times the operator of `X`. -/
theorem conjJacobi_scale {a b : Entry → ℝ} {r : ℝ} (hr : 0 < r) (hb : ∀ i, b (.inl i) = r⁻¹ * a (.inl i)) (hw : ∀ j, b (.inr j) = a (.inr j))
    (h0 : 0 < gdet a) (u : Fin 6 → ℝ) : conjJacobi b u = r ^ 2 * conjJacobi a u := by
  have hr0 := hr.ne'
  have d (i j) : dot b i j = r⁻¹ ^ 2 * dot a i j := by simp only [dot, hb]; ring
  have g : gdet b = (r⁻¹ ^ 2) ^ 2 * gdet a := by simp only [gdet, d]; ring
  have gi : (gdet b)⁻¹ = (r ^ 2) ^ 2 * (gdet a)⁻¹ := by rw [g, mul_inv, ← inv_pow, ← inv_pow, inv_inv]
  have e : r⁻¹ ^ 2 * r ^ 2 = 1 := by field_simp
  have j1 : i11 b = r ^ 2 * i11 a := by simp only [i11, d, gi]; linear_combination (dot a 1 1 * (gdet a)⁻¹ * r ^ 2) * e
  have j2 : i12 b = r ^ 2 * i12 a := by simp only [i12, d, gi]; linear_combination (-(dot a 0 1 * (gdet a)⁻¹ * r ^ 2)) * e
  have j3 : i22 b = r ^ 2 * i22 a := by simp only [i22, d, gi]; linear_combination (dot a 0 0 * (gdet a)⁻¹ * r ^ 2) * e
  have sq : Real.sqrt (gdet b) = r⁻¹ ^ 2 * Real.sqrt (gdet a) := by rw [g, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  have s (i) : sff b i = r⁻¹ * sff a i := by
    have t : trip b i = r⁻¹ ^ 3 * trip a i := by simp only [trip, hb]; ring
    have := (Real.sqrt_pos.mpr h0).ne'
    simp only [sff, t, sq]
    field_simp
  have k1 (i) : chr1 b i = chr1 a i := by simp only [chr1, d, j1, j2]; linear_combination (i11 a * dot a i 0 + i12 a * dot a i 1) * e
  have k2 (i) : chr2 b i = chr2 a i := by simp only [chr2, d, j3, j2]; linear_combination (i12 a * dot a i 0 + i22 a * dot a i 1) * e
  have n : normA b = r ^ 2 * normA a := by
    simp only [normA, j1, j2, j3, s]
    field_simp
  have rc : Jets.recip b = Jets.recip a := by simp only [Jets.recip, hw]
  simp only [conjJacobi, jacobi, hw, rc, j1, j2, j3, k1, k2, n]
  ring

/-- **Division by the local scale**: the conormal derivative of `X/r` is `r` times that of `X`. -/
theorem conormal_scale {a b : Entry → ℝ} {r : ℝ} (hr : 0 < r) (hb : ∀ i, b (.inl i) = r⁻¹ * a (.inl i)) (u : Fin 6 → ℝ) :
    conormal b u = r * conormal a u := by
  have d (i j) : dot b i j = r⁻¹ ^ 2 * dot a i j := by simp only [dot, hb]; ring
  have g : gdet b = (r⁻¹ ^ 2) ^ 2 * gdet a := by simp only [gdet, d]; ring
  have gi : (gdet b)⁻¹ = (r ^ 2) ^ 2 * (gdet a)⁻¹ := by rw [g, mul_inv, ← inv_pow, ← inv_pow, inv_inv]
  have e : r⁻¹ ^ 2 * r ^ 2 = 1 := by field_simp
  have j1 : i11 b = r ^ 2 * i11 a := by simp only [i11, d, gi]; linear_combination (dot a 1 1 * (gdet a)⁻¹ * r ^ 2) * e
  have j2 : i12 b = r ^ 2 * i12 a := by simp only [i12, d, gi]; linear_combination (-(dot a 0 1 * (gdet a)⁻¹ * r ^ 2)) * e
  have sq : Real.sqrt (i11 b) = r * Real.sqrt (i11 a) := by rw [j1, Real.sqrt_mul (by positivity), Real.sqrt_sq hr.le]
  simp only [conormal, con1, con2, sq, j2, mul_inv]
  field_simp


end Steklov.Realization.Analytic.Jets
