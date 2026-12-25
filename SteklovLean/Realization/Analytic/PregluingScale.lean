module

public import SteklovLean.Realization.Analytic.MixedNormalizedSource

@[expose] public section

/-! For lem:sheet: the scale function `𝔯` of def:pregluing on a sheet with holes. Its properties there (comparable to the distance
near the centres, equal to `λ(t)` on the ends, bounded above and below by powers of `s` elsewhere) imply that `ρ = 𝔯/λ` is a scale
function in the sense of `IsMixScale`, with polynomial constants. The article only says that `𝔯` is smooth; the scaled norms need in
addition a bound of its gradient, which is the field `lipschitz`. -/

noncomputable section
open scoped NNReal Topology
namespace Steklov.Realization.Analytic
open Holder Neck Set Filter Interface
local instance localInstance_442cfe50_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

section scale
variable {d : ℝ} (hd0 : FilledRange d) (hd : d ≤ 1 / 2)
include hd0 hd

theorem scale_add_le (s : ℝ) {u : ℝ} (hu : 0 ≤ u) : filledDoublingScale d (s + u) ≤ Real.exp u * filledDoublingScale d s := by
  have hw := (filledDoublingWaist_pos hd0 hd).le
  change filledDoublingWaist d * Real.cosh (s + u) ≤ Real.exp u * (filledDoublingWaist d * Real.cosh s)
  have h : Real.cosh (s + u) ≤ Real.exp u * Real.cosh s := by
    rw [Real.cosh_eq, Real.cosh_eq, mul_div_assoc', mul_add, ← Real.exp_add, ← Real.exp_add]
    have h1 : Real.exp (-(s + u)) ≤ Real.exp (u + -s) := Real.exp_le_exp.mpr (by linarith)
    rw [add_comm u s]
    linarith
  calc _ ≤ filledDoublingWaist d * (Real.exp u * Real.cosh s) := mul_le_mul_of_nonneg_left h hw
    _ = _ := by ring

theorem scale_mono {s t : ℝ} (hs : filledDoublingA d ≤ s) (hst : s ≤ t) : filledDoublingScale d s ≤ filledDoublingScale d t := by
  have ha := (filledDoublingA_nonneg hd).trans hs
  refine mul_le_mul_of_nonneg_left (Real.cosh_le_cosh.mpr ?_) (filledDoublingWaist_pos hd0 hd).le
  rwa [abs_of_nonneg ha, abs_of_nonneg (ha.trans hst)]

theorem scale_sub_le {s t : ℝ} (hs : filledDoublingA d ≤ s) (ht : filledDoublingA d ≤ t) :
    |filledDoublingScale d s - filledDoublingScale d t| ≤ max (filledDoublingScale d s) (filledDoublingScale d t) * |s - t| := by
  have key {s t : ℝ} (hs : filledDoublingA d ≤ s) (hst : s ≤ t) :
      |filledDoublingScale d s - filledDoublingScale d t| ≤ max (filledDoublingScale d s) (filledDoublingScale d t) * |s - t| := by
    have h1 := scale_mono hd0 hd hs hst
    have h2 := scale_add_le hd0 hd s (sub_nonneg.mpr hst)
    rw [add_sub_cancel] at h2
    have hk := filledDoublingScale_pos_all hd0 hd t
    have h3 : Real.exp (-(t - s)) * filledDoublingScale d t ≤ filledDoublingScale d s := by
      rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)]
      exact h2
    have h4 := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-(t - s))) hk.le
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h1), max_eq_right h1, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hst)]
    linarith
  rcases le_total s t with h | h
  · exact key hs h
  · rw [abs_sub_comm, max_comm, abs_sub_comm s t]
    exact key ht h
end scale

/-- **The scale function of def:pregluing on a sheet with holes** of radii `Sh j` (in the coordinates `(t, θ)`) around the centres
`(τ j, c j)`: near a centre comparable to the distance `λ(τ j) · dist`; equal to `λ(t)` on the end `t ≥ S`; elsewhere `𝔯` and `𝔯⁻¹`
are at most `K`; and the gradient of `𝔯` in the metric `λ² (dt² + dθ²)` is at most `Λ₀`. -/
structure IsPregluingSheetScale {ι : Type*} (d : ℝ) (τ c Sh : ι → ℝ) (S C K r1 Λ0 : ℝ) (𝔯 : FilledCylinder (filledDoublingA d) → ℝ) :
    Prop where
  near : ∀ j p, (∀ i, Sh i ≤ centreDist (τ i) (c i) p) → centreDist (τ j) (c j) p ≤ r1 → p.1.val ≤ S ∧
    C⁻¹ * (filledDoublingScale d (τ j) * centreDist (τ j) (c j) p) ≤ 𝔯 p ∧
    𝔯 p ≤ C * (filledDoublingScale d (τ j) * centreDist (τ j) (c j) p)
  ends : ∀ p, S ≤ p.1.val → 𝔯 p = filledDoublingScale d p.1.val
  between : ∀ p, p.1.val ≤ S → (∀ j, r1 ≤ centreDist (τ j) (c j) p) → K⁻¹ ≤ 𝔯 p ∧ 𝔯 p ≤ K
  lipschitz : ∀ p q, (∀ j, Sh j ≤ centreDist (τ j) (c j) p) → (∀ j, Sh j ≤ centreDist (τ j) (c j) q) →
    |𝔯 p - 𝔯 q| ≤ Λ0 * max (filledDoublingScale d p.1.val) (filledDoublingScale d q.1.val) * dist p q

/-- **`𝔯/λ` is a scale function in the coordinates `(t, θ)`**, with constants polynomial in those of `𝔯` and in a bound `Lm` of
`λ` on `t ≤ S`. -/
theorem IsPregluingSheetScale.isMixScale {ι : Type*} {d S C K r1 Λ0 Lm : ℝ} {τ c Sh : ι → ℝ}
    {𝔯 : FilledCylinder (filledDoublingA d) → ℝ} (h : IsPregluingSheetScale d τ c Sh S C K r1 Λ0 𝔯) (hd0 : FilledRange d)
    (hd : d ≤ 1 / 2) (hτ : ∀ j, filledDoublingA d ≤ τ j) (hτS : ∀ j, τ j ≤ S) (hC : 1 ≤ C) (hK : 1 ≤ K) (hr1 : r1 ≤ 1)
    (hΛ0 : 0 ≤ Λ0) (hLm : 1 ≤ Lm) (hL : ∀ t, filledDoublingA d ≤ t → t ≤ S → filledDoublingScale d t ≤ Lm) :
    IsMixScale τ c Sh ((2 * C + K) * Lm) (2 * Lm * Λ0 + 2 * (K + C * Lm)) (fun p => 𝔯 p / filledDoublingScale d p.1.val) := by
  have hhalf (p : FilledCylinder (filledDoublingA d)) := filledDoublingScale_ge_half hd0 hd p.1.property
  have hC0 : 0 < C := by linarith
  have hK0 : 0 < K := by linarith
  have hL0 : 0 < Lm := by linarith
  have hκ : 1 ≤ (2 * C + K) * Lm := one_le_mul_of_one_le_of_one_le (by linarith) hLm
  refine ⟨fun s p hs hs1 hp hout => ?_, fun p q hp hq => ?_⟩
  · have hk : 0 < filledDoublingScale d p.1.val := by linarith [hhalf p]
    rcases le_total S p.1.val with hS | hS
    · rw [h.ends p hS, div_self hk.ne', mul_one]
      exact hs1.trans hκ
    · have hkL := hL _ p.1.property hS
      rw [mul_div_assoc', le_div_iff₀ hk]
      by_cases hn : ∃ j, centreDist (τ j) (c j) p ≤ r1
      · obtain ⟨j, hj⟩ := hn
        obtain ⟨-, h1, -⟩ := h.near j p hout hj
        have h2 := filledDoublingScale_ge_half hd0 hd (hτ j)
        have h3 : s ≤ 2 * C * 𝔯 p := by
          have h4 : 1 / 2 * s ≤ filledDoublingScale d (τ j) * centreDist (τ j) (c j) p :=
            mul_le_mul h2 (hp j) hs.le (by linarith)
          rw [inv_mul_le_iff₀ hC0] at h1
          linarith
        have h5 : 0 ≤ 𝔯 p := by nlinarith
        calc s * filledDoublingScale d p.1.val ≤ (2 * C * 𝔯 p) * Lm := mul_le_mul h3 hkL hk.le (by positivity)
          _ ≤ (2 * C * 𝔯 p) * Lm + K * Lm * 𝔯 p := le_add_of_nonneg_right (by positivity)
          _ = _ := by ring
      · push Not at hn
        have h1 := (h.between p hS fun j => (hn j).le).1
        have h5 : 0 ≤ 𝔯 p := (inv_pos.mpr hK0).le.trans h1
        rw [inv_le_iff_one_le_mul₀ hK0] at h1
        calc s * filledDoublingScale d p.1.val ≤ (𝔯 p * K) * Lm := mul_le_mul (hs1.trans h1) hkL hk.le (by positivity)
          _ ≤ (𝔯 p * K) * Lm + 2 * C * Lm * 𝔯 p := le_add_of_nonneg_right (by positivity)
          _ = _ := by ring
  · -- it is enough to treat the case where `q` is not on the end
    have key (p q : FilledCylinder (filledDoublingA d)) (hp : ∀ j, Sh j ≤ centreDist (τ j) (c j) p)
        (hq : ∀ j, Sh j ≤ centreDist (τ j) (c j) q) (hqS : q.1.val ≤ S) :
        |𝔯 p / filledDoublingScale d p.1.val - 𝔯 q / filledDoublingScale d q.1.val| ≤
          (2 * Lm * Λ0 + 2 * (K + C * Lm)) * dist p q := by
      have hD : 0 ≤ dist p q := dist_nonneg
      have hD1 : |p.1.val - q.1.val| ≤ dist p q := le_max_left (dist p.1 q.1) _
      have hqL := hL _ q.1.property hqS
      have h1 := h.lipschitz p q hp hq
      have h2 := scale_sub_le hd0 hd p.1.property q.1.property
      have hx := hhalf p
      have hy := hhalf q
      have hr : |𝔯 q| ≤ K + C * Lm := by
        by_cases hn : ∃ j, centreDist (τ j) (c j) q ≤ r1
        · obtain ⟨j, hj⟩ := hn
          obtain ⟨-, h3, h4⟩ := h.near j q hq hj
          have h5 := filledDoublingScale_ge_half hd0 hd (hτ j)
          have h6 := centreDist_nonneg (τ j) (c j) q
          have h7 : filledDoublingScale d (τ j) * centreDist (τ j) (c j) q ≤ Lm * 1 :=
            mul_le_mul (hL _ (hτ j) (hτS j)) (hj.trans hr1) h6 hL0.le
          have h8 : 0 ≤ 𝔯 q := le_trans (mul_nonneg (inv_pos.mpr hC0).le (mul_nonneg (by linarith) h6)) h3
          rw [abs_of_nonneg h8]
          have := mul_le_mul_of_nonneg_left h7 hC0.le
          linarith
        · push Not at hn
          obtain ⟨h3, h4⟩ := h.between q hqS fun j => (hn j).le
          rw [abs_of_nonneg ((inv_pos.mpr hK0).le.trans h3)]
          have := mul_pos hC0 hL0
          linarith
      generalize filledDoublingScale d p.1.val = x at h1 h2 hx ⊢
      generalize filledDoublingScale d q.1.val = y at h1 h2 hy hqL ⊢
      have hx0 : 0 < x := by linarith
      have hy0 : 0 < y := by linarith
      have hm1 : max x y ≤ 2 * Lm * x := max_le (by nlinarith) (by nlinarith)
      have hm2 : max x y ≤ 2 * (x * y) := max_le (by nlinarith) (by nlinarith)
      have e : 𝔯 p / x - 𝔯 q / y = (𝔯 p - 𝔯 q) / x - 𝔯 q * ((x - y) / (x * y)) := by
        field_simp
        ring
      rw [e]
      refine (abs_sub _ _).trans ?_
      have t1 : |(𝔯 p - 𝔯 q) / x| ≤ 2 * Lm * Λ0 * dist p q := by
        rw [abs_div, abs_of_pos hx0, div_le_iff₀ hx0]
        calc _ ≤ Λ0 * max x y * dist p q := h1
          _ ≤ Λ0 * (2 * Lm * x) * dist p q := by gcongr
          _ = _ := by ring
      have t2 : |𝔯 q * ((x - y) / (x * y))| ≤ 2 * (K + C * Lm) * dist p q := by
        have h3 : |(x - y) / (x * y)| ≤ 2 * dist p q := by
          rw [abs_div, abs_of_pos (mul_pos hx0 hy0), div_le_iff₀ (mul_pos hx0 hy0)]
          calc _ ≤ max x y * |p.1.val - q.1.val| := h2
            _ ≤ 2 * (x * y) * dist p q := mul_le_mul hm2 hD1 (abs_nonneg _) (by positivity)
            _ = _ := by ring
        rw [abs_mul]
        exact (mul_le_mul hr h3 (abs_nonneg _) (by positivity)).trans_eq (by ring)
      linarith
    rcases le_total q.1.val S with hqS | hqS
    · exact key p q hp hq hqS
    · rcases le_total p.1.val S with hpS | hpS
      · beta_reduce
        rw [abs_sub_comm, dist_comm]
        exact key q p hq hp hpS
      · beta_reduce
        rw [h.ends p hpS, h.ends q hqS, div_self (by linarith [hhalf p]), div_self (by linarith [hhalf q]), sub_self, abs_zero]
        positivity

/-- The distance to the nearest centre, truncated at one. -/
theorem exists_truncated_dist {ι : Type*} [Fintype ι] {a : ℝ} (τ c : ι → ℝ) :
    ∃ ρ : FilledCylinder a → ℝ, (∀ p, ρ p ≤ 1) ∧ (∀ p j, ρ p ≤ centreDist (τ j) (c j) p) ∧
      (∀ p s, s ≤ 1 → (∀ j, s ≤ centreDist (τ j) (c j) p) → s ≤ ρ p) ∧ ∀ p q, |ρ p - ρ q| ≤ 2 * dist p q := by
  let f : FilledCylinder a → Option ι → ℝ := fun p i => i.elim 1 fun j => centreDist (τ j) (c j) p
  let ρ : FilledCylinder a → ℝ := fun p => Finset.univ.inf' Finset.univ_nonempty (f p)
  have hle (p) (s : ℝ) (hs : s ≤ 1) (h : ∀ j, s ≤ centreDist (τ j) (c j) p) : s ≤ ρ p :=
    Finset.le_inf' _ _ fun i _ => match i with
      | none => hs
      | some j => h j
  have h1 (p) : ρ p ≤ 1 := Finset.inf'_le (f p) (Finset.mem_univ none)
  have h2 (p) (j) : ρ p ≤ centreDist (τ j) (c j) p := Finset.inf'_le (f p) (Finset.mem_univ (some j))
  have h3 (p q) : ρ p - 2 * dist p q ≤ ρ q := by
    refine hle q _ (by linarith [h1 p, dist_nonneg (x := p) (y := q)]) fun j => ?_
    have := (abs_le.mp (centreDist_lipschitz (τ j) (c j) p q)).2
    linarith [h2 p j]
  refine ⟨ρ, h1, h2, hle, fun p q => abs_le.mpr ⟨?_, ?_⟩⟩
  · have := h3 q p
    rw [dist_comm] at this
    linarith
  · linarith [h3 p q]

/-- `𝔯` is invariant under the maps that preserve the height and the least distance to the centres. -/
def ScaleInvariant {ι : Type*} {a : ℝ} (τ c : ι → ℝ) (𝔯 : FilledCylinder a → ℝ) : Prop :=
  ∀ g : FilledCylinder a → FilledCylinder a, (∀ p, (g p).1 = p.1) →
    (∀ p s, (∀ j, s ≤ centreDist (τ j) (c j) (g p)) ↔ ∀ j, s ≤ centreDist (τ j) (c j) p) → ∀ p, 𝔯 (g p) = 𝔯 p

/-- **Such scale functions exist** (consistency check of the definition): `𝔯 = λ(t) min(1, dist)`, with `C = Λ₀ = 3`. -/
theorem exists_pregluingSheetScale {ι : Type*} [Fintype ι] {d S g r1 K : ℝ} {τ c Sh : ι → ℝ} (hd0 : FilledRange d) (hd : d ≤ 1 / 2)
    (hτ : ∀ j, filledDoublingA d ≤ τ j) (hτS : ∀ j, τ j + 1 ≤ S) (hr0 : 0 < r1) (hr1 : r1 ≤ 1) (hrg : 2 * r1 ≤ g)
    (hgap : ∀ i j, i ≠ j → ∀ p : FilledCylinder (filledDoublingA d), g ≤ centreDist (τ i) (c i) p + centreDist (τ j) (c j) p)
    (hK : 2 / r1 ≤ K) (hKL : ∀ t, filledDoublingA d ≤ t → t ≤ S → filledDoublingScale d t ≤ K) :
    ∃ 𝔯 : FilledCylinder (filledDoublingA d) → ℝ, IsPregluingSheetScale d τ c Sh S 3 K r1 3 𝔯 ∧ ScaleInvariant τ c 𝔯 := by
  obtain ⟨ρ, h1, h2, h3, h4⟩ := exists_truncated_dist (a := filledDoublingA d) τ c
  have hρ0 (p) : 0 ≤ ρ p := h3 p 0 zero_le_one fun j => centreDist_nonneg _ _ _
  have hk (t : ℝ) := filledDoublingScale_pos_all hd0 hd t
  have habs (j) (p : FilledCylinder (filledDoublingA d)) : |p.1.val - τ j| ≤ centreDist (τ j) (c j) p :=
    Real.abs_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
  have hcmp {s t : ℝ} (hs : filledDoublingA d ≤ s) (ht : filledDoublingA d ≤ t) (h : |s - t| ≤ 1) :
      filledDoublingScale d t ≤ 3 * filledDoublingScale d s := by
    have he : Real.exp 1 ≤ 3 := Real.exp_one_lt_three.le
    rcases le_total s t with hst | hst
    · have h5 := scale_add_le hd0 hd s (sub_nonneg.mpr hst)
      rw [add_sub_cancel] at h5
      have h6 : Real.exp (t - s) ≤ 3 := (Real.exp_le_exp.mpr (by linarith [(abs_le.mp h).1])).trans he
      exact h5.trans (mul_le_mul_of_nonneg_right h6 (hk s).le)
    · exact (scale_mono hd0 hd ht hst).trans (by linarith [hk s])
  refine ⟨fun p => filledDoublingScale d p.1.val * ρ p, ⟨fun j p _ hj => ?_, fun p hp => ?_, fun p hp hj => ?_, fun p q _ _ => ?_⟩, fun g h5 h6 p => ?_⟩
  · have h5 := centreDist_nonneg (τ j) (c j) p
    have h6 := (habs j p).trans (hj.trans hr1)
    have h7 : ρ p = centreDist (τ j) (c j) p := le_antisymm (h2 p j) (h3 p _ (hj.trans hr1) fun i => by
      by_cases hij : i = j
      · rw [hij]
      · have := hgap i j hij p
        linarith)
    have h8 := hcmp p.1.property (hτ j) h6
    have h9 := hcmp (hτ j) p.1.property (by rwa [abs_sub_comm] at h6)
    beta_reduce
    rw [h7]
    refine ⟨by linarith [(abs_le.mp h6).2, hτS j], ?_, ?_⟩
    · have := mul_le_mul_of_nonneg_right h8 h5
      linarith
    · have := mul_le_mul_of_nonneg_right h9 h5
      linarith
  · have h5 : ρ p = 1 := le_antisymm (h1 p) (h3 p 1 le_rfl fun j => by
      have := (abs_le.mp (habs j p)).2
      linarith [hτS j])
    beta_reduce
    rw [h5, mul_one]
  · have h5 := h3 p r1 hr1 hj
    have h6 := filledDoublingScale_ge_half hd0 hd p.1.property
    have h7 := hKL _ p.1.property hp
    constructor
    · refine (inv_anti₀ (by positivity) hK).trans ?_
      rw [inv_div]
      have := mul_le_mul h6 h5 hr0.le (hk _).le
      linarith
    · exact (mul_le_of_le_one_right (hk _).le (h1 p)).trans h7
  · have h5 := scale_sub_le hd0 hd p.1.property q.1.property
    have h6 : |p.1.val - q.1.val| ≤ dist p q := le_max_left (dist p.1 q.1) _
    have hm : 0 ≤ max (filledDoublingScale d p.1.val) (filledDoublingScale d q.1.val) := (hk _).le.trans (le_max_left _ _)
    have e : filledDoublingScale d p.1.val * ρ p - filledDoublingScale d q.1.val * ρ q =
        filledDoublingScale d p.1.val * (ρ p - ρ q) + ρ q * (filledDoublingScale d p.1.val - filledDoublingScale d q.1.val) := by ring
    beta_reduce
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos (hk p.1.val), abs_of_nonneg (hρ0 q)]
    have t1 := mul_le_mul (le_max_left (filledDoublingScale d p.1.val) (filledDoublingScale d q.1.val)) (h4 p q) (abs_nonneg _) hm
    have t2 := mul_le_mul (h1 q) (h5.trans (mul_le_mul_of_nonneg_left h6 hm)) (abs_nonneg _) zero_le_one
    linarith
  · have h7 : ρ (g p) = ρ p := le_antisymm (h3 p _ (h1 _) ((h6 p _).mp (h2 (g p)))) (h3 (g p) _ (h1 _) ((h6 p _).mpr (h2 p)))
    beta_reduce
    rw [h7, h5]

theorem normalizedSourceConstant_le {κ Λ c0 A : ℝ} (hκ : 1 ≤ κ) (hκA : κ ≤ A) (hΛ : 0 ≤ Λ) (hΛA : Λ ≤ A) (hc0 : 0 < c0) :
    normalizedSourceConstant κ Λ c0 ≤ (11 + 12 / c0) * A ^ 4 := by
  have hA : 1 ≤ A := hκ.trans hκA
  have hκ0 : 0 ≤ κ := by linarith
  have h2 : κ ^ 2 ≤ A ^ 4 := (pow_le_pow_left₀ hκ0 hκA 2).trans (pow_le_pow_right₀ hA (by norm_num))
  have h3 : κ ^ 3 ≤ A ^ 4 := (pow_le_pow_left₀ hκ0 hκA 3).trans (pow_le_pow_right₀ hA (by norm_num))
  have h4 : Λ * κ ^ 3 ≤ A ^ 4 :=
    (mul_le_mul hΛA (pow_le_pow_left₀ hκ0 hκA 3) (by positivity) (by linarith)).trans_eq (by ring)
  have e : normalizedSourceConstant κ Λ c0 = κ ^ 2 + 6 * (Λ * κ ^ 3) + (4 + 12 / c0) * κ ^ 3 := by
    unfold normalizedSourceConstant
    field_simp
    ring
  have h5 : (4 + 12 / c0) * κ ^ 3 ≤ (4 + 12 / c0) * A ^ 4 := mul_le_mul_of_nonneg_left h3 (by positivity)
  rw [e]
  linarith

set_option maxHeartbeats 1600000 in
/-- **lem:sheet, particular solutions with the scale function of def:pregluing.** `𝔯` is any function on the sheet with the
properties `IsPregluingSheetScale`, whose bound `K` is at most a power of `Y = 1 + |log R|`; `q` is a normalized source of norm at
most `M` on patches of size `c₀ 𝔯`. The field `u` solves `𝔯² 𝓛 u = q` outside the holes, and its value and conormal traces on all
cuts and its height norm are at most `B Y^n M`, with `B`, `n` independent of `d`. The theorem assumes the doubling data of the modules `Interface.ExactDoubling*`; they are constructed for the balanced data in `Analytic.DoublingInstance` and, for genus zero, in `Analytic.GenusZeroInstance`. -/
theorem doubling_sheet_particular_pregluing {γ β : ℕ} (offsets : ExactDoublingCentreOffsets (Fin γ))
    (fullAngle : ℝ → Fin γ → AddCircle (2 * Real.pi)) (halfAngles : ExactDoublingHalfCentreAngles β)
    (hA : 0 < γ → ∃ A : ExactDoublingFullCentreAngles γ, A.angle = fullAngle) {α : ℝ≥0} (hα : 0 < (α : ℝ))
    (hα1 : (α : ℝ) < 1) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) :
    ∃ (B1 : ℝ) (n1 : ℕ), 1 ≤ B1 ∧ ∀ {E : ℝ}, 1 ≤ E → ∀ (e N0 : ℕ) {C K1 Λ0 c0 : ℝ}, 1 ≤ C → 1 ≤ K1 → 0 ≤ Λ0 → 0 < c0 →
    ∃ (B : ℝ) (n : ℕ), 0 ≤ B ∧ ∀ᶠ d : ℝ in 𝓝[>] (0 : ℝ), ∃ (hd0 : 0 < d) (hd : d ≤ 1 / 2),
      0 < articleDoublingCutRadius offsets d ∧ articleDoublingCutRadius offsets d < 1 ∧
      ∀ (tF : Fin γ → Ici (filledDoublingA d)) (θF : Fin γ → ℝ) (θH : Fin β → ℝ),
        (∀ j, (tF j).val = filledDoublingT d + offsets.shift d j) →
        (∀ j, (θF j : AddCircle (2 * Real.pi)) = fullAngle d j) →
        (∀ j, (θH j : AddCircle (2 * Real.pi)) = halfAngles.angle d j) →
        ∀ {r1 K M : ℝ}, r1 ≤ 1 → 1 ≤ K → K ≤ K1 * cutLog offsets d ^ N0 → 0 ≤ M → ∀ 𝔯 q : FilledCylinder (filledDoublingA d) → ℝ,
        IsPregluingSheetScale d (mixHeight d fun j => (tF j).val) (mixAngle θF θH)
          (fun j => articleDoublingCutRadius offsets d / filledDoublingScale d (mixHeight d (fun j => (tF j).val) j))
          (filledDoublingT d + 12) C K r1 Λ0 𝔯 →
        IsMixNormalizedSource α δ (mixHeight d fun j => (tF j).val) (mixAngle θF θH)
          (fun j => articleDoublingCutRadius offsets d / filledDoublingScale d (mixHeight d (fun j => (tF j).val) j)) c0 M
          (fun p => 𝔯 p / filledDoublingScale d p.1.val) q →
        ∀ k : ℕ, B1 * cutLog offsets d ^ n1 ≤ Real.exp (5 * k) → Real.exp (5 * k) ≤ E * cutLog offsets d ^ e →
        ∃ u : ℝ × ℝ → ℝ,
          IsPuncturedField (FilledPole.of_pos hd0).le hd (mixHeight d fun j => (tF j).val) (mixAngle θF θH)
            (fun j => articleDoublingCutRadius offsets d / filledDoublingScale d (mixHeight d (fun j => (tF j).val) j)) u
            (fun y => q (sheetJetPoint (filledDoublingA d) y) / (𝔯 (sheetJetPoint (filledDoublingA d) y) /
              filledDoublingScale d (sheetJetPoint (filledDoublingA d) y).1.val) ^ 2) ∧
          (∀ p : ℝ × ℝ, filledDoublingA d < p.1 →
            (∀ j, articleDoublingCutRadius offsets d / filledDoublingScale d (mixHeight d (fun j => (tF j).val) j) <
              holeDist (mixHeight d (fun j => (tF j).val) j) (mixAngle θF θH j) p) →
            𝔯 (sheetJetPoint (filledDoublingA d) p) ^ 2 *
              filledDoublingNativeGlobalConjugatedJacobi (FilledPole.of_pos hd0).le hd u p =
                q (sheetJetPoint (filledDoublingA d) p)) ∧
          (∀ j, ∀ σ ∈ mixSides j, SideTraceable (filledDoublingA d) (mixHeight d (fun j => (tF j).val) j) (mixAngle θF θH j) σ
            (articleDoublingCutRadius offsets d / filledDoublingScale d (mixHeight d (fun j => (tF j).val) j)) u) ∧
          (∀ j x, RayDifferentiable d (mixHeight d (fun j => (tF j).val) j) (mixAngle θF θH j) (articleDoublingCutRadius offsets d)
            (mixArg j x) u) ∧
          (∀ j, MixTraces α d (articleDoublingCutRadius offsets d) (fun j => (tF j).val) θF θH j u (fun _ => 0) (fun _ => 0)
            (B * cutLog offsets d ^ n * M)) ∧
          SheetHeightRadii (mixHeight d fun j => (tF j).val) (mixAngle θF θH)
              (fun j => articleDoublingCutRadius offsets d / filledDoublingScale d (mixHeight d (fun j => (tF j).val) j))
              (fun j => stripRadius d (mixHeight d (fun j => (tF j).val) j) k)
              (B * cutLog offsets d ^ n) ∧
          SheetHeightBound α δ (filledDoublingA d) (mixHeight d fun j => (tF j).val) (mixAngle θF θH)
              (fun j => articleDoublingCutRadius offsets d / filledDoublingScale d (mixHeight d (fun j => (tF j).val) j))
              (fun j => stripRadius d (mixHeight d (fun j => (tF j).val) j) k)
              (filledDoublingT d + 12) u (B * cutLog offsets d ^ n * M) := by
  refine (doubling_sheet_particular offsets fullAngle halfAngles hA hα hα1 hδ hδ1).imp fun B1 => Exists.imp fun n1 h =>
    ⟨h.1, fun {E} hE e N0 {C K1 Λ0 c0} hC hK1 hΛ0 hc0 => ?_⟩
  obtain ⟨B, n, hB, h⟩ := h.2 hE e
  have hC0 : 0 ≤ 2 / offsets.coupling := (div_pos two_pos offsets.coupling_pos).le
  obtain ⟨D, hD⟩ : ∃ D, D = max 1 (2 * (2 / offsets.coupling) * (1 + |Real.log (5 / 2)|)) := ⟨_, rfl⟩
  have hD1 : 1 ≤ D := hD ▸ le_max_left _ _
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = 3 * Real.exp 12 * D ^ 10 := ⟨_, rfl⟩
  have hQ1 : 1 ≤ Q := by
    have h1 : 1 ≤ Real.exp 12 := Real.one_le_exp (by norm_num)
    have h2 := one_le_mul_of_one_le_of_one_le h1 (one_le_pow₀ hD1 (n := 10))
    rw [hQ, mul_assoc]
    linarith
  obtain ⟨A0, hA0⟩ : ∃ A0, A0 = (2 * C + K1) * Q + (2 * Q * Λ0 + 2 * (K1 + C * Q)) := ⟨_, rfl⟩
  have hA00 : 0 ≤ A0 := by rw [hA0]; positivity
  have hX0 : 0 ≤ (11 + 12 / c0) * A0 ^ 4 := by positivity
  refine ⟨B * (1 + (11 + 12 / c0) * A0 ^ 4), n + 74 + 4 * (N0 + 10), by positivity, ?_⟩
  filter_upwards [h, offsets.waistScale_pos, exact_doubling_inverse_parameter_le_log_waist offsets,
    exact_doubling_centres_eventually_unit_bounded offsets] with d h hτ hpole hx
  obtain ⟨hd0, hd, hR, hR1, h⟩ := h
  refine ⟨hd0, hd, hR, hR1, fun tF θF θH htF hθF hθH r1 K M hr1 hK hKK hM 𝔯 q h𝔯 hq k hk1 hk2 => ?_⟩
  have hY : 1 ≤ cutLog offsets d := one_le_cutLog offsets d
  have hY0 : 0 ≤ cutLog offsets d := by linarith
  have hdY : 1 / |d| ≤ D * cutLog offsets d := by
    rw [abs_of_pos hd0]
    rw [one_div] at hpole ⊢
    exact (article_pole_le_cut_log hτ hC0 hpole).trans (mul_le_mul_of_nonneg_right (hD ▸ le_max_right _ _) hY0)
  have hp := FilledPole.of_pos hd0
  have hAT := doublingA_le_T hp hd
  have hτa (j) : filledDoublingA d ≤ mixHeight d (fun j => (tF j).val) (κH := Fin β) j := by
    match j with
    | .inl j => exact (tF j).property
    | .inr j => exact le_rfl
  have hτS (j) : mixHeight d (fun j => (tF j).val) (κH := Fin β) j ≤ filledDoublingT d + 12 := by
    match j with
    | .inl j =>
      change (tF j).val ≤ _
      rw [htF]
      linarith [(abs_le.mp (hx j)).2]
    | .inr j =>
      change filledDoublingA d ≤ _
      linarith
  have hY10 : 1 ≤ cutLog offsets d ^ 10 := one_le_pow₀ hY
  have hYN : 1 ≤ cutLog offsets d ^ N0 := one_le_pow₀ hY
  have hLm : 1 ≤ Q * cutLog offsets d ^ 10 := one_le_mul_of_one_le_of_one_le hQ1 hY10
  have hL (t : ℝ) (h1 : filledDoublingA d ≤ t) (h2 : t ≤ filledDoublingT d + 12) :
      filledDoublingScale d t ≤ Q * cutLog offsets d ^ 10 := by
    refine (filledDoublingScale_truncated_bound hp hd h1 h2).2.trans ?_
    calc _ ≤ 3 * Real.exp 12 * (D * cutLog offsets d) ^ 10 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hdY 10) (by positivity)
      _ = _ := by rw [hQ]; ring
  have hscale := h𝔯.isMixScale hp.le hd hτa hτS hC hK hr1 hΛ0 hLm hL
  have hκ : 1 ≤ (2 * C + K) * (Q * cutLog offsets d ^ 10) := one_le_mul_of_one_le_of_one_le (by linarith) hLm
  have hΛ : 0 ≤ 2 * (Q * cutLog offsets d ^ 10) * Λ0 + 2 * (K + C * (Q * cutLog offsets d ^ 10)) := by positivity
  -- both constants are at most `A₀ Y^(N₀+10)`
  have hP : cutLog offsets d ^ 10 ≤ cutLog offsets d ^ (N0 + 10) := pow_le_pow_right₀ hY (by omega)
  have hP' : cutLog offsets d ^ N0 ≤ cutLog offsets d ^ (N0 + 10) := pow_le_pow_right₀ hY (by omega)
  have hPe : cutLog offsets d ^ N0 * cutLog offsets d ^ 10 = cutLog offsets d ^ (N0 + 10) := (pow_add _ _ _).symm
  have hP0 : 0 ≤ cutLog offsets d ^ (N0 + 10) := pow_nonneg hY0 _
  have b1 : (2 * C + K) * (Q * cutLog offsets d ^ 10) ≤ (2 * C + K1) * Q * cutLog offsets d ^ (N0 + 10) := by
    have h1 : 2 * C + K ≤ (2 * C + K1) * cutLog offsets d ^ N0 := by
      have := le_mul_of_one_le_right (by linarith : 0 ≤ 2 * C) hYN
      linarith
    calc _ ≤ (2 * C + K1) * cutLog offsets d ^ N0 * (Q * cutLog offsets d ^ 10) := mul_le_mul_of_nonneg_right h1 (by linarith)
      _ = (2 * C + K1) * Q * (cutLog offsets d ^ N0 * cutLog offsets d ^ 10) := by ring
      _ = _ := by rw [hPe]
  have b2 : 2 * (Q * cutLog offsets d ^ 10) * Λ0 + 2 * (K + C * (Q * cutLog offsets d ^ 10)) ≤
      (2 * Q * Λ0 + 2 * (K1 + C * Q)) * cutLog offsets d ^ (N0 + 10) := by
    have h1 := mul_le_mul_of_nonneg_left hP (by positivity : 0 ≤ 2 * Q * Λ0 + 2 * C * Q)
    have h2 := hKK.trans (mul_le_mul_of_nonneg_left hP' (by linarith : 0 ≤ K1))
    linarith
  have hA1 : 0 ≤ (2 * C + K1) * Q * cutLog offsets d ^ (N0 + 10) := by positivity
  have hA2 : 0 ≤ (2 * Q * Λ0 + 2 * (K1 + C * Q)) * cutLog offsets d ^ (N0 + 10) := by positivity
  have hAe : A0 * cutLog offsets d ^ (N0 + 10) = (2 * C + K1) * Q * cutLog offsets d ^ (N0 + 10) +
      (2 * Q * Λ0 + 2 * (K1 + C * Q)) * cutLog offsets d ^ (N0 + 10) := by rw [hA0, add_mul]
  have hconst := normalizedSourceConstant_le (A := A0 * cutLog offsets d ^ (N0 + 10)) hκ (by linarith) hΛ (by linarith) hc0
  have hrate {m : ℕ} (hm : m ≤ n + 74) :
      B * normalizedSourceConstant ((2 * C + K) * (Q * cutLog offsets d ^ 10))
        (2 * (Q * cutLog offsets d ^ 10) * Λ0 + 2 * (K + C * (Q * cutLog offsets d ^ 10))) c0 * cutLog offsets d ^ m * M ≤
      B * (1 + (11 + 12 / c0) * A0 ^ 4) * cutLog offsets d ^ (n + 74 + 4 * (N0 + 10)) * M := by
    refine mul_le_mul_of_nonneg_right ?_ hM
    have hm' : cutLog offsets d ^ m ≤ cutLog offsets d ^ (n + 74) := pow_le_pow_right₀ hY hm
    have hZ : 0 ≤ (11 + 12 / c0) * (A0 * cutLog offsets d ^ (N0 + 10)) ^ 4 := by positivity
    have e : (cutLog offsets d ^ (N0 + 10)) ^ 4 = cutLog offsets d ^ (4 * (N0 + 10)) := by rw [← pow_mul, mul_comm]
    calc _ ≤ B * ((11 + 12 / c0) * (A0 * cutLog offsets d ^ (N0 + 10)) ^ 4) * cutLog offsets d ^ (n + 74) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hconst hB) hm' (pow_nonneg hY0 _) (mul_nonneg hB hZ)
      _ = B * ((11 + 12 / c0) * A0 ^ 4) * cutLog offsets d ^ (n + 74 + 4 * (N0 + 10)) := by
          rw [mul_pow, e, pow_add _ (n + 74)]
          ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hB) (pow_nonneg hY0 _)
  refine (h tF θF θH htF hθF hθH hκ hΛ hc0 hM _ q hscale hq k hk1 hk2).imp fun u hu =>
    ⟨hu.1, fun p hp' hout => ?_, hu.2.2.1, hu.2.2.2.1, fun j => (hu.2.2.2.2.1 j).mono (hrate (by omega)),
      ⟨hu.2.2.2.2.2.1.above, hu.2.2.2.2.2.1.le_one, hu.2.2.2.2.2.1.disjoint, fun j => (hu.2.2.2.2.2.1.inv_le j).trans ?_⟩,
      hu.2.2.2.2.2.2.mono (hrate (by omega))⟩
  · have h1 := hu.2.1 p hp' hout
    have ht : (sheetJetPoint (filledDoublingA d) p).1.val = p.1 := halfLineRetraction_eq hp'.le
    beta_reduce at h1
    rwa [ht, mul_div_cancel₀ _ (filledDoublingScale_pos_all hp.le hd p.1).ne'] at h1
  · exact mul_le_mul (le_mul_of_one_le_right hB (by linarith)) (pow_le_pow_right₀ hY (by omega)) (pow_nonneg hY0 _)
      (mul_nonneg hB (by linarith))


end Steklov.Realization.Analytic
