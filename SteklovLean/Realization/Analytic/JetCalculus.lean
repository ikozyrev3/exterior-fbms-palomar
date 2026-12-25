module

public import Mathlib

@[expose] public section

/-! **Calculus of functions of jets** for lem:coefficient. `HB D h B f`: the function `f` is bounded by `B` on `D`, with increments at most
`B h(x, y)`; for `h = dist^α` this is a bound of the `C^{0,α}` norm. A function `F` of finitely many jet entries is *tame* if for two families of
entries with bounds `K` and difference `ε` the compositions have bounds `C K^N` and difference `C K^N ε`. Tame functions are closed under sums,
products, inverses and square roots with polynomial lower bounds. -/
noncomputable section
namespace Steklov.Realization.Analytic.Jets

variable {X : Type} {D : Set X} {h : X → X → ℝ} {f g : X → ℝ} {A B : ℝ}

structure HB (D : Set X) (h : X → X → ℝ) (B : ℝ) (f : X → ℝ) : Prop where
  bound : ∀ x ∈ D, |f x| ≤ B
  incr : ∀ x ∈ D, ∀ y ∈ D, |f x - f y| ≤ B * h x y

theorem HB.mono (hh : ∀ x y, 0 ≤ h x y) (hf : HB D h A f) (hAB : A ≤ B) : HB D h B f :=
  ⟨fun x hx => (hf.bound x hx).trans hAB, fun x hx y hy => (hf.incr x hx y hy).trans (mul_le_mul_of_nonneg_right hAB (hh x y))⟩

theorem HB.congr (hf : HB D h A f) (hfg : ∀ x ∈ D, g x = f x) : HB D h A g :=
  ⟨fun x hx => (hfg x hx).symm ▸ hf.bound x hx, fun x hx y hy => by rw [hfg x hx, hfg y hy]; exact hf.incr x hx y hy⟩

theorem HB.add (hf : HB D h A f) (hg : HB D h B g) : HB D h (A + B) fun x => f x + g x := by
  refine ⟨fun x hx => (abs_add_le _ _).trans (add_le_add (hf.bound x hx) (hg.bound x hx)), fun x hx y hy => ?_⟩
  rw [add_sub_add_comm, add_mul]
  exact (abs_add_le _ _).trans (add_le_add (hf.incr x hx y hy) (hg.incr x hx y hy))

theorem HB.neg (hf : HB D h A f) : HB D h A fun x => -f x :=
  ⟨fun x hx => (abs_neg _).trans_le (hf.bound x hx), fun x hx y hy => by
    rw [← neg_sub', abs_neg]; exact hf.incr x hx y hy⟩

theorem HB.sub (hf : HB D h A f) (hg : HB D h B g) : HB D h (A + B) fun x => f x - g x :=
  (hf.add hg.neg).congr fun _ _ => sub_eq_add_neg _ _

theorem HB.mul (hh : ∀ x y, 0 ≤ h x y) (hA : 0 ≤ A) (hB : 0 ≤ B) (hf : HB D h A f) (hg : HB D h B g) :
    HB D h (2 * (A * B)) fun x => f x * g x := by
  refine ⟨fun x hx => ?_, fun x hx y hy => ?_⟩
  · rw [abs_mul]
    have := mul_le_mul (hf.bound x hx) (hg.bound x hx) (abs_nonneg _) hA
    nlinarith [mul_nonneg hA hB]
  · have e : f x * g x - f y * g y = (f x - f y) * g x + f y * (g x - g y) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have h1 := mul_le_mul (hf.incr x hx y hy) (hg.bound x hx) (abs_nonneg _) (mul_nonneg hA (hh x y))
    have h2 := mul_le_mul (hf.bound y hy) (hg.incr x hx y hy) (abs_nonneg _) hA
    linarith

theorem HB.const (hh : ∀ x y, 0 ≤ h x y) (c : ℝ) : HB D h |c| fun _ : X => c :=
  ⟨fun _ _ => le_rfl, fun x _ y _ => by rw [sub_self, abs_zero]; exact mul_nonneg (abs_nonneg _) (hh x y)⟩

/-- The inverse of a function with `1 ≤ L f`. -/
theorem HB.inv (hh : ∀ x y, 0 ≤ h x y) (hA : 0 ≤ A) {L : ℝ} (hL : 1 ≤ L) (hf : HB D h A f) (hl : ∀ x ∈ D, 1 ≤ L * f x) :
    HB D h (L + L ^ 2 * A) fun x => (f x)⁻¹ := by
  have hL0 : 0 < L := one_pos.trans_le hL
  have hp : ∀ x ∈ D, 0 < f x := fun x hx => pos_of_mul_pos_right (one_pos.trans_le (hl x hx)) hL0.le
  have hi : ∀ x ∈ D, (f x)⁻¹ ≤ L := fun x hx => by
    rw [inv_le_iff_one_le_mul₀ (hp x hx)]
    exact hl x hx
  have hLA : 0 ≤ L ^ 2 * A := by positivity
  refine ⟨fun x hx => ?_, fun x hx y hy => ?_⟩
  · rw [abs_of_pos (inv_pos.mpr (hp x hx))]
    linarith [hi x hx]
  · have e : (f x)⁻¹ - (f y)⁻¹ = (f y - f x) * ((f x)⁻¹ * (f y)⁻¹) := by
      have := (hp x hx).ne'
      have := (hp y hy).ne'
      field_simp
    have hxy : (f x)⁻¹ * (f y)⁻¹ ≤ L ^ 2 := by
      rw [sq]
      exact mul_le_mul (hi x hx) (hi y hy) (inv_pos.mpr (hp y hy)).le hL0.le
    have h0 : 0 ≤ (f x)⁻¹ * (f y)⁻¹ := (mul_pos (inv_pos.mpr (hp x hx)) (inv_pos.mpr (hp y hy))).le
    rw [e, abs_mul, abs_sub_comm, abs_of_nonneg h0]
    have h1 := mul_le_mul (hf.incr x hx y hy) hxy h0 (mul_nonneg hA (hh x y))
    nlinarith [mul_nonneg hL0.le (hh x y)]

/-- The square root of a function with `1 ≤ L f`. -/
theorem HB.sqrt (hh : ∀ x y, 0 ≤ h x y) (hA : 0 ≤ A) {L : ℝ} (hL : 1 ≤ L) (hf : HB D h A f) (hl : ∀ x ∈ D, 1 ≤ L * f x) :
    HB D h (1 + L * A) fun x => Real.sqrt (f x) := by
  have hL0 : 0 < L := one_pos.trans_le hL
  have hp : ∀ x ∈ D, 0 < f x := fun x hx => pos_of_mul_pos_right (one_pos.trans_le (hl x hx)) hL0.le
  have hs : ∀ x ∈ D, 1 ≤ L * Real.sqrt (f x) := fun x hx => by
    have h1 : 1 ≤ L ^ 2 * f x := (hl x hx).trans (by nlinarith [(hp x hx).le, mul_nonneg hL0.le (hp x hx).le])
    have h2 := Real.one_le_sqrt.mpr h1
    rwa [Real.sqrt_mul (by positivity), Real.sqrt_sq hL0.le] at h2
  refine ⟨fun x hx => ?_, fun x hx y hy => ?_⟩
  · rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    have h1 := (le_abs_self _).trans (hf.bound x hx)
    have h2 : Real.sqrt (f x) ≤ 1 + f x := by
      nlinarith [Real.sq_sqrt (hp x hx).le, Real.sqrt_nonneg (f x), sq_nonneg (Real.sqrt (f x) - 1)]
    nlinarith
  · have hpos : 0 < Real.sqrt (f x) + Real.sqrt (f y) := add_pos (Real.sqrt_pos.mpr (hp x hx)) (Real.sqrt_pos.mpr (hp y hy))
    have e : (Real.sqrt (f x) - Real.sqrt (f y)) * (Real.sqrt (f x) + Real.sqrt (f y)) = f x - f y := by
      nlinarith [Real.sq_sqrt (hp x hx).le, Real.sq_sqrt (hp y hy).le]
    have h1 := hf.incr x hx y hy
    rw [← e, abs_mul, abs_of_pos hpos] at h1
    have h2 : 1 ≤ L * (Real.sqrt (f x) + Real.sqrt (f y)) := by nlinarith [hs x hx, Real.sqrt_nonneg (f y)]
    have h3 := mul_le_mul_of_nonneg_left h2 (abs_nonneg (Real.sqrt (f x) - Real.sqrt (f y)))
    have h4 := mul_le_mul_of_nonneg_left h1 hL0.le
    nlinarith [hh x y]

variable {σ : Type*} {P : ℝ → (σ → ℝ) → Prop} {F G : (σ → ℝ) → ℝ}

/-- Two families of jet entries with bounds `K`, difference `ε`, and values in the domain `P K`. -/
structure Close (P : ℝ → (σ → ℝ) → Prop) (D : Set X) (h : X → X → ℝ) (K ε : ℝ) (a a' : X → σ → ℝ) : Prop where
  h_nonneg : ∀ x y, 0 ≤ h x y
  one_le : 1 ≤ K
  eps : 0 ≤ ε
  left : ∀ i, HB D h K fun x => a x i
  right : ∀ i, HB D h K fun x => a' x i
  diff : ∀ i, HB D h ε fun x => a x i - a' x i
  dom : ∀ x ∈ D, P K (a x)
  dom' : ∀ x ∈ D, P K (a' x)

/-- The conclusion for a function `F` of the entries, with the constant `B`. -/
structure Compares (F : (σ → ℝ) → ℝ) (D : Set X) (h : X → X → ℝ) (B ε : ℝ) (a a' : X → σ → ℝ) : Prop where
  left : HB D h B fun x => F (a x)
  right : HB D h B fun x => F (a' x)
  diff : HB D h (B * ε) fun x => F (a x) - F (a' x)

theorem Compares.mono {ε : ℝ} {a a' : X → σ → ℝ} (hh : ∀ x y, 0 ≤ h x y) (hε : 0 ≤ ε) (hF : Compares F D h A ε a a') (hAB : A ≤ B) :
    Compares F D h B ε a a' :=
  ⟨hF.left.mono hh hAB, hF.right.mono hh hAB, hF.diff.mono hh (mul_le_mul_of_nonneg_right hAB hε)⟩

/-- **Tame functions of the jet entries**: the constants are polynomial in the bound `K`, and universal. -/
def Tame (P : ℝ → (σ → ℝ) → Prop) (F : (σ → ℝ) → ℝ) : Prop :=
  ∃ (C : ℝ) (N : ℕ), 1 ≤ C ∧ ∀ (X : Type) (D : Set X) (h : X → X → ℝ) (K ε : ℝ) (a a' : X → σ → ℝ), Close P D h K ε a a' →
    Compares F D h (C * K ^ N) ε a a'

theorem Tame.entry (i : σ) : Tame P fun a => a i :=
  ⟨1, 1, le_rfl, fun X D h K ε a a' H => by
    rw [one_mul, pow_one]
    exact ⟨H.left i, H.right i, (H.diff i).mono H.h_nonneg (le_mul_of_one_le_left H.eps H.one_le)⟩⟩

theorem Tame.const (c : ℝ) : Tame P fun _ => c :=
  ⟨|c| + 1, 0, by linarith [abs_nonneg c], fun X D h K ε a a' H => by
    rw [pow_zero, mul_one]
    refine ⟨(HB.const H.h_nonneg c).mono H.h_nonneg (by linarith), (HB.const H.h_nonneg c).mono H.h_nonneg (by linarith), ?_⟩
    simp only [sub_self]
    have := HB.const (D := D) H.h_nonneg 0
    exact this.mono H.h_nonneg (by rw [abs_zero]; exact mul_nonneg (by positivity) H.eps)⟩

theorem Tame.neg (hF : Tame P F) : Tame P fun a => -F a := by
  obtain ⟨C, N, hC, h⟩ := hF
  refine ⟨C, N, hC, fun X D k K ε a a' H => ?_⟩
  have h1 := h X D k K ε a a' H
  exact ⟨h1.left.neg, h1.right.neg, h1.diff.neg.congr fun x _ => by ring⟩

theorem Tame.add (hF : Tame P F) (hG : Tame P G) : Tame P fun a => F a + G a := by
  obtain ⟨C, N, hC, h⟩ := hF
  obtain ⟨C', N', hC', h'⟩ := hG
  refine ⟨C + C', max N N', by linarith, fun X D k K ε a a' H => ?_⟩
  have h1 := (h X D k K ε a a' H).mono H.h_nonneg H.eps
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ H.one_le (le_max_left N N')) (zero_le_one.trans hC))
  have h2 := (h' X D k K ε a a' H).mono H.h_nonneg H.eps
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ H.one_le (le_max_right N N')) (zero_le_one.trans hC'))
  rw [add_mul]
  refine ⟨h1.left.add h2.left, h1.right.add h2.right, ?_⟩
  rw [add_mul]
  exact (h1.diff.add h2.diff).congr fun x _ => by ring

theorem Tame.sub (hF : Tame P F) (hG : Tame P G) : Tame P fun a => F a - G a := by
  simpa only [sub_eq_add_neg] using hF.add hG.neg

theorem Tame.mul (hF : Tame P F) (hG : Tame P G) : Tame P fun a => F a * G a := by
  obtain ⟨C, N, hC, h⟩ := hF
  obtain ⟨C', N', hC', h'⟩ := hG
  refine ⟨4 * (C * C'), N + N', by nlinarith, fun X D k K ε a a' H => ?_⟩
  have h1 := h X D k K ε a a' H
  have h2 := h' X D k K ε a a' H
  have hK : 0 ≤ K := zero_le_one.trans H.one_le
  have hA : 0 ≤ C * K ^ N := mul_nonneg (zero_le_one.trans hC) (pow_nonneg hK _)
  have hB : 0 ≤ C' * K ^ N' := mul_nonneg (zero_le_one.trans hC') (pow_nonneg hK _)
  have e : 4 * (C * C') * K ^ (N + N') = 4 * (C * K ^ N * (C' * K ^ N')) := by rw [pow_add]; ring
  have hAB := mul_nonneg hA hB
  rw [e]
  refine ⟨(h1.left.mul H.h_nonneg hA hB h2.left).mono H.h_nonneg (by linarith),
    (h1.right.mul H.h_nonneg hA hB h2.right).mono H.h_nonneg (by linarith), ?_⟩
  refine (((h1.diff.mul H.h_nonneg (mul_nonneg hA H.eps) hB h2.left).add
    (h1.right.mul H.h_nonneg hA (mul_nonneg hB H.eps) h2.diff)).congr fun x _ => ?_).mono H.h_nonneg (le_of_eq (by ring))
  ring

/-- `F ≥ 1/(C K^N)` on the domain. -/
def Below (P : ℝ → (σ → ℝ) → Prop) (F : (σ → ℝ) → ℝ) : Prop :=
  ∃ (C : ℝ) (N : ℕ), 1 ≤ C ∧ ∀ K : ℝ, 1 ≤ K → ∀ a : σ → ℝ, (∀ i, |a i| ≤ K) → P K a → 1 ≤ C * K ^ N * F a

theorem Tame.inv (hF : Tame P F) (hl : Below P F) : Tame P fun a => (F a)⁻¹ := by
  obtain ⟨C, N, hC, h⟩ := hF
  obtain ⟨L, M, hL, hl⟩ := hl
  set c := L + L ^ 2 * C with hc
  have hc1 : 1 ≤ c := by nlinarith [sq_nonneg L]
  set n := 2 * M + N with hn
  refine ⟨4 * (C * c * c), N + n + n, by nlinarith [mul_le_mul hC hc1 zero_le_one (by linarith), mul_nonneg (by linarith : 0 ≤ C) (by linarith : 0 ≤ c)],
    fun X D k K ε a a' H => ?_⟩
  have hK := H.one_le
  have hK0 : 0 ≤ K := zero_le_one.trans hK
  have h1 := h X D k K ε a a' H
  have hA : 0 ≤ C * K ^ N := mul_nonneg (zero_le_one.trans hC) (pow_nonneg hK0 _)
  have hLK : 1 ≤ L * K ^ M := one_le_mul_of_one_le_of_one_le hL (one_le_pow₀ hK)
  have hle : L * K ^ M + (L * K ^ M) ^ 2 * (C * K ^ N) ≤ c * K ^ n := by
    have h3 : K ^ M ≤ K ^ n := pow_le_pow_right₀ hK (by omega)
    have h4 : (L * K ^ M) ^ 2 * (C * K ^ N) = L ^ 2 * C * K ^ n := by rw [hn, pow_add, pow_mul']; ring
    rw [h4, hc, add_mul]
    exact add_le_add_left (mul_le_mul_of_nonneg_left h3 (by linarith)) _
  have hcn : 0 ≤ c * K ^ n := mul_nonneg (by linarith) (pow_nonneg hK0 _)
  have b1 := fun x hx => hl K hK (a x) (fun i => (H.left i).bound x hx) (H.dom x hx)
  have b2 := fun x hx => hl K hK (a' x) (fun i => (H.right i).bound x hx) (H.dom' x hx)
  have i1 := (h1.left.inv H.h_nonneg hA hLK b1).mono H.h_nonneg hle
  have i2 := (h1.right.inv H.h_nonneg hA hLK b2).mono H.h_nonneg hle
  have h5 : c * K ^ n ≤ 4 * (C * c * c) * K ^ (N + n + n) := by
    have h6 : 1 ≤ C * K ^ N * (c * K ^ n) := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ hK))
      (one_le_mul_of_one_le_of_one_le hc1 (one_le_pow₀ hK))
    have h7 := mul_le_mul_of_nonneg_right h6 hcn
    have h8 : 4 * (C * c * c) * K ^ (N + n + n) = 4 * (C * K ^ N * (c * K ^ n) * (c * K ^ n)) := by rw [pow_add, pow_add]; ring
    rw [h8]
    nlinarith
  refine ⟨i1.mono H.h_nonneg h5, i2.mono H.h_nonneg h5, ?_⟩
  refine ((((h1.diff.neg).mul H.h_nonneg (mul_nonneg hA H.eps) hcn i1).mul H.h_nonneg
    (mul_nonneg two_pos.le (mul_nonneg (mul_nonneg hA H.eps) hcn)) hcn i2).congr fun x hx => ?_).mono H.h_nonneg (le_of_eq (by
      rw [pow_add, pow_add]; ring))
  have p1 : F (a x) ≠ 0 := fun h0 => by have := b1 x hx; rw [h0, mul_zero] at this; linarith
  have p2 : F (a' x) ≠ 0 := fun h0 => by have := b2 x hx; rw [h0, mul_zero] at this; linarith
  field_simp
  ring

theorem Below.sqrt (hl : Below P F) : Below P fun a => Real.sqrt (F a) := by
  obtain ⟨L, M, hL, hl⟩ := hl
  refine ⟨L, M, hL, fun K hK a ha hP => ?_⟩
  have h1 := hl K hK a ha hP
  have hLK : 1 ≤ L * K ^ M := one_le_mul_of_one_le_of_one_le hL (one_le_pow₀ hK)
  have h0 : 0 < F a := pos_of_mul_pos_right (one_pos.trans_le h1) (zero_le_one.trans hLK)
  have h2 : 1 ≤ (L * K ^ M) ^ 2 * F a := h1.trans (by nlinarith [mul_nonneg (zero_le_one.trans hLK) h0.le])
  have h3 := Real.one_le_sqrt.mpr h2
  rwa [Real.sqrt_mul (by positivity), Real.sqrt_sq (zero_le_one.trans hLK)] at h3

theorem Tame.sqrt (hF : Tame P F) (hl : Below P F) : Tame P fun a => Real.sqrt (F a) := by
  have hF' := hF
  have hl' := hl.sqrt
  obtain ⟨C, N, hC, h⟩ := hF
  obtain ⟨L, M, hL, hl⟩ := hl
  obtain ⟨L', M', hL', hl'⟩ := hl'
  set c := 1 + L * C with hc
  have hc1 : 1 ≤ c := by nlinarith
  set n := M + N with hn
  set e := L' + L' ^ 2 * (2 * c) with he
  have he1 : 1 ≤ e := by nlinarith [sq_nonneg L']
  set m := 2 * M' + n with hm
  refine ⟨2 * (C * e) + c, N + m + n, by nlinarith [mul_nonneg (by linarith : 0 ≤ C) (by linarith : 0 ≤ e)], fun X D k K ε a a' H => ?_⟩
  have hK := H.one_le
  have hK0 : 0 ≤ K := zero_le_one.trans hK
  have h1 := h X D k K ε a a' H
  have hA : 0 ≤ C * K ^ N := mul_nonneg (zero_le_one.trans hC) (pow_nonneg hK0 _)
  have hLK : 1 ≤ L * K ^ M := one_le_mul_of_one_le_of_one_le hL (one_le_pow₀ hK)
  have hLK' : 1 ≤ L' * K ^ M' := one_le_mul_of_one_le_of_one_le hL' (one_le_pow₀ hK)
  have hle : 1 + L * K ^ M * (C * K ^ N) ≤ c * K ^ n := by
    have h3 : 1 ≤ K ^ n := one_le_pow₀ hK
    have h4 : L * K ^ M * (C * K ^ N) = L * C * K ^ n := by rw [hn, pow_add]; ring
    rw [h4, hc, add_mul, one_mul]
    linarith
  have hcn : 0 ≤ c * K ^ n := mul_nonneg (by linarith) (pow_nonneg hK0 _)
  have b1 := fun x hx => hl K hK (a x) (fun i => (H.left i).bound x hx) (H.dom x hx)
  have b2 := fun x hx => hl K hK (a' x) (fun i => (H.right i).bound x hx) (H.dom' x hx)
  have b1' := fun x hx => hl' K hK (a x) (fun i => (H.left i).bound x hx) (H.dom x hx)
  have i1 := (h1.left.sqrt H.h_nonneg hA hLK b1).mono H.h_nonneg hle
  have i2 := (h1.right.sqrt H.h_nonneg hA hLK b2).mono H.h_nonneg hle
  have i3 := (i1.add i2).inv H.h_nonneg (add_nonneg hcn hcn) hLK' (fun x hx => by
    have := b1' x hx
    nlinarith [mul_nonneg (zero_le_one.trans hLK') (Real.sqrt_nonneg (F (a' x)))])
  have hle' : L' * K ^ M' + (L' * K ^ M') ^ 2 * (c * K ^ n + c * K ^ n) ≤ e * K ^ m := by
    have h3 : K ^ M' ≤ K ^ m := pow_le_pow_right₀ hK (by omega)
    have h4 : (L' * K ^ M') ^ 2 * (c * K ^ n + c * K ^ n) = L' ^ 2 * (2 * c) * K ^ m := by
      have h5 : K ^ (2 * M' + n) = (K ^ M') ^ 2 * K ^ n := by rw [pow_add, pow_mul']
      rw [hm, h5]; ring
    rw [h4, he, add_mul]
    exact add_le_add_left (mul_le_mul_of_nonneg_left h3 (by linarith)) _
  have i4 := i3.mono H.h_nonneg hle'
  have hem : 0 ≤ e * K ^ m := mul_nonneg (by linarith) (pow_nonneg hK0 _)
  have hCe : 0 ≤ C * e := mul_nonneg (by linarith) (by linarith)
  have h5 : c * K ^ n ≤ (2 * (C * e) + c) * K ^ (N + m + n) := by
    have h3 : K ^ n ≤ K ^ (N + m + n) := pow_le_pow_right₀ hK (by omega)
    have := mul_le_mul_of_nonneg_left h3 (by linarith : 0 ≤ c)
    nlinarith [pow_nonneg hK0 (N + m + n)]
  refine ⟨i1.mono H.h_nonneg h5, i2.mono H.h_nonneg h5, ?_⟩
  refine ((h1.diff.mul H.h_nonneg (mul_nonneg hA H.eps) hem i4).congr fun x hx => ?_).mono H.h_nonneg ?_
  · have p1 : 0 < F (a x) := pos_of_mul_pos_right (one_pos.trans_le (b1 x hx)) (zero_le_one.trans hLK)
    have p2 : 0 < F (a' x) := pos_of_mul_pos_right (one_pos.trans_le (b2 x hx)) (zero_le_one.trans hLK)
    have p3 : 0 < Real.sqrt (F (a x)) + Real.sqrt (F (a' x)) := add_pos (Real.sqrt_pos.mpr p1) (Real.sqrt_pos.mpr p2)
    rw [← div_eq_mul_inv, eq_div_iff p3.ne']
    nlinarith [Real.sq_sqrt p1.le, Real.sq_sqrt p2.le]
  · have h3 : K ^ (N + m) ≤ K ^ (N + m + n) := pow_le_pow_right₀ hK (by omega)
    have h4 : 2 * (C * K ^ N * ε * (e * K ^ m)) = 2 * (C * e) * K ^ (N + m) * ε := by rw [pow_add]; ring
    rw [h4]
    refine mul_le_mul_of_nonneg_right ?_ H.eps
    have := mul_le_mul_of_nonneg_left h3 (by linarith : 0 ≤ 2 * (C * e))
    nlinarith [mul_nonneg (by linarith : 0 ≤ c) (pow_nonneg hK0 (N + m + n))]


end Steklov.Realization.Analytic.Jets
