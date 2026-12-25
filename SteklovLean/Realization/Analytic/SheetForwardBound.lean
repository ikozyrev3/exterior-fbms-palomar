module

public import SteklovLean.Realization.Analytic.SheetJetDifference

@[expose] public section

/-! **The source of a height on the open sheet with holes.** For `q = ρ² (Δu + b ∂_t u + V u)` with a scale function `ρ`, bounded Lipschitz
coefficients `b, V`, `b = 0` and `V = O(e^{-δt})` on the end, the weighted scaled Hölder norm of `q` is at most a constant times the height
norm of `u`. The constant is an explicit polynomial in the constants of `ρ, b, V`, times exponentials of `δ S`. -/
noncomputable section
open scoped NNReal Topology ContDiff
namespace Steklov.Realization.Analytic
open Holder Neck Set Filter
local instance localInstance_66797ba7_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

variable {ι : Type*}

/-- The coefficients of the equation. -/
structure FlatCoefficients (δ a S B : ℝ) (b V : ℝ → ℝ) : Prop where
  nonneg : 0 ≤ B
  drift : ∀ t, a ≤ t → |b t| ≤ B
  potential : ∀ t, a ≤ t → |V t| ≤ B
  drift_lip : ∀ t s, a ≤ t → a ≤ s → |b t - b s| ≤ B * |t - s|
  potential_lip : ∀ t s, a ≤ t → a ≤ s → |V t - V s| ≤ B * |t - s|
  drift_end : ∀ t, S ≤ t → b t = 0
  potential_end : ∀ t, S ≤ t → |V t| ≤ B * Real.exp (-δ * t)
  potential_lip_end : ∀ t s, S ≤ t → S ≤ s → |t - s| ≤ 1 → |V t - V s| ≤ B * Real.exp (-δ * t) * |t - s|

/-- An upper bound of the scale function on the open sheet. -/
structure IsUpperScale (a S : ℝ) (τ c Sh : ι → ℝ) (Cu Λ : ℝ) (ρ : ℝ × ℝ → ℝ) : Prop where
  one_le : 1 ≤ Cu
  lip_nonneg : 0 ≤ Λ
  pos : ∀ p ∈ openSheet a τ c Sh, 0 < ρ p
  le : ∀ p ∈ openSheet a τ c Sh, ρ p ≤ Cu
  le_dist : ∀ p ∈ openSheet a τ c Sh, ∀ j, ρ p ≤ Cu * holeDist (τ j) (c j) p
  ends : ∀ p : ℝ × ℝ, S ≤ p.1 → ρ p = 1
  lipschitz : ∀ p ∈ openSheet a τ c Sh, ∀ q ∈ openSheet a τ c Sh, |ρ p - ρ q| ≤ Λ * dist p q

/-- `Δu + b ∂_t u + V u`. -/
def flatOp (b V : ℝ → ℝ) (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := laplacian2 u p + b p.1 * smoothJet u 1 p + V p.1 * u p

theorem abs_mul_le_mul {x y k l : ℝ} (hx : |x| ≤ k) (hy : |y| ≤ l) : |x * y| ≤ k * l := by
  rw [abs_mul]
  exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)

theorem abs_add_five (x1 x2 x3 x4 x5 : ℝ) : |x1 + x2 + x3 + x4 + x5| ≤ |x1| + |x2| + |x3| + |x4| + |x5| :=
  (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add (abs_add_three _ _ _) le_rfl)) le_rfl)

/-- The size of the operator at a scale. -/
theorem flatOp_size {b V : ℝ → ℝ} {u : ℝ × ℝ → ℝ} {p : ℝ × ℝ} {r B M : ℝ} (hr : 0 ≤ r) (hr1 : r ≤ 1) (hb : |b p.1| ≤ B) (hV : |V p.1| ≤ B)
    (h0 : |u p| ≤ 2 * M) (h1 : r * |smoothJet u 1 p| ≤ 4 * M) (h3 : r ^ 2 * |smoothJet u 3 p| ≤ 4 * M) (h5 : r ^ 2 * |smoothJet u 5 p| ≤ 4 * M) :
    r ^ 2 * |flatOp b V u p| ≤ (8 + 6 * B) * M := by
  have e : r ^ 2 * |flatOp b V u p| = |r ^ 2 * smoothJet u 3 p + r ^ 2 * smoothJet u 5 p + r * b p.1 * (r * smoothJet u 1 p) + r ^ 2 * V p.1 * u p| := by
    rw [← abs_of_nonneg (sq_nonneg r), ← abs_mul, abs_of_nonneg (sq_nonneg r)]
    unfold flatOp laplacian2
    congr 1
    ring
  have k {x y : ℝ} (hx : 0 ≤ x) (h : x * |y| ≤ 4 * M) : |x * y| ≤ 4 * M := by rwa [abs_mul, abs_of_nonneg hx]
  have k1 : |r * b p.1| ≤ B := by
    rw [abs_mul, abs_of_nonneg hr]
    exact (mul_le_of_le_one_left (abs_nonneg _) hr1).trans hb
  have k2 : |r ^ 2 * V p.1| ≤ B := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg r)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hr hr1)).trans hV
  rw [e]
  refine (abs_add_le _ _).trans ((add_le_add (abs_add_three _ _ _) le_rfl).trans ?_)
  linarith [k (sq_nonneg r) h3, k (sq_nonneg r) h5, abs_mul_le_mul k1 (k hr h1), abs_mul_le_mul k2 h0]

/-- The difference of the operator at two points, at a scale. -/
theorem flatOp_diff {b V : ℝ → ℝ} {u : ℝ × ℝ → ℝ} {p p' : ℝ × ℝ} {r B M J d : ℝ} (hr : 0 ≤ r) (hr1 : r ≤ 1) (hJ : JetClose u r J p p')
    (hb : |b p.1| ≤ B) (hV : |V p.1| ≤ B) (hb' : |b p.1 - b p'.1| ≤ B * d) (hV' : |V p.1 - V p'.1| ≤ B * d)
    (h0 : |u p'| ≤ 2 * M) (h1 : r * |smoothJet u 1 p'| ≤ 8 * M) : r ^ 2 * |flatOp b V u p - flatOp b V u p'| ≤ (1 + 2 * B) * J + 10 * B * M * d := by
  have hr2 : r ^ 2 ≤ 1 := pow_le_one₀ hr hr1
  have e : r ^ 2 * |flatOp b V u p - flatOp b V u p'| = |r ^ 2 * (laplacian2 u p - laplacian2 u p') + r * b p.1 * (r * (smoothJet u 1 p - smoothJet u 1 p')) +
      r * (b p.1 - b p'.1) * (r * smoothJet u 1 p') + r ^ 2 * V p.1 * (u p - u p') + r ^ 2 * (V p.1 - V p'.1) * u p'| := by
    rw [← abs_of_nonneg (sq_nonneg r), ← abs_mul, abs_of_nonneg (sq_nonneg r)]
    unfold flatOp
    congr 1
    ring
  have k {x y z : ℝ} (hx : 0 ≤ x) (h : x * |y| ≤ z) : |x * y| ≤ z := by rwa [abs_mul, abs_of_nonneg hx]
  have k1 {x y z : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) (h : |y| ≤ z) : |x * y| ≤ z := k hx ((mul_le_of_le_one_left (abs_nonneg _) hx1).trans h)
  rw [e]
  refine (abs_add_five _ _ _ _ _).trans ?_
  linarith [k (sq_nonneg r) hJ.laplacian, abs_mul_le_mul (k1 hr hr1 hb) (k hr hJ.first), abs_mul_le_mul (k1 hr hr1 hb') (k hr h1),
    abs_mul_le_mul (k1 (sq_nonneg r) hr2 hV) hJ.value, abs_mul_le_mul (k1 (sq_nonneg r) hr2 hV') h0]

section
variable {α : ℝ≥0} {δ a S : ℝ} {τ c Sh κ : ι → ℝ} {u : ℝ × ℝ → ℝ} {M : ℝ}


/-- **Sizes on the whole sheet.** -/
theorem IsSheetHeight.size_all [Finite ι] (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) ≤ 1) (hM : 0 ≤ M) (hS : 0 ≤ S) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hP : SheetPieces a S τ c Sh κ) (hu : IsSheetHeight α δ a S τ c Sh κ u M) {p : ℝ × ℝ} (hp : p ∈ openSheet a τ c Sh) {r : ℝ}
    (hr : IsScaleAt τ c r p) : |u p| ≤ 2 * M ∧ r * |smoothJet u 1 p| ≤ 4 * M ∧ r ^ 2 * |smoothJet u 3 p| ≤ 4 * M ∧ r ^ 2 * |smoothJet u 5 p| ≤ 4 * M := by
  rcases le_total p.1 S with h | h
  · obtain ⟨h0, h1, h2⟩ := hu.size hα hP hp h hr
    exact ⟨h0.trans (by linarith), h1 1 (by decide) (by decide), h2 3 (by decide), h2 5 (by decide)⟩
  · obtain ⟨l, w, hl, hw, hbw⟩ := hu.bound.2.2
    obtain ⟨h0, h1, -⟩ := end_bounds hα1 hδ hδ1 hM hw hbw h (hu.regular p hp)
    have hE : Real.exp (-δ * p.1) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have k (i : Fin 6) (hi : 1 ≤ i.val) {x : ℝ} (hx : x ≤ 1) : x * |smoothJet u i p| ≤ 4 * M :=
      (mul_le_of_le_one_left (abs_nonneg _) hx).trans ((h1 i hi).trans (mul_le_of_le_one_left (by linarith) hE))
    refine ⟨?_, k 1 (by decide) hr.le_one, k 3 (by decide) (pow_le_one₀ hr.pos.le hr.le_one), k 5 (by decide) (pow_le_one₀ hr.pos.le hr.le_one)⟩
    have h2 : |u p - l| ≤ M := h0.trans (mul_le_of_le_one_left hM hE)
    calc |u p| = |(u p - l) + l| := by rw [sub_add_cancel]
      _ ≤ _ := (abs_add_le _ _).trans (by linarith)

theorem IsUpperScale.isScaleAt {Cu Λ : ℝ} {ρ : ℝ × ℝ → ℝ} (hρ : IsUpperScale a S τ c Sh Cu Λ ρ) {p : ℝ × ℝ} (hp : p ∈ openSheet a τ c Sh) :
    IsScaleAt τ c (ρ p / Cu) p := by
  have hC : 0 < Cu := by linarith [hρ.one_le]
  exact ⟨div_pos (hρ.pos p hp) hC, (div_le_one hC).mpr (hρ.le p hp), fun j => (div_le_iff₀' hC).mpr (hρ.le_dist p hp j)⟩

/-- The constants of the forward estimate. -/
def forwardSize (Cu B : ℝ) : ℝ := Cu ^ 2 * (8 + 6 * B)
def forwardNear (Cu Λ B : ℝ) : ℝ := Cu ^ 3 * (1360 + 2730 * B) + Cu ^ 2 * (Λ * (2 + Λ) * (32 + 24 * B))

variable [Finite ι] {B Cu Λ : ℝ} {b V : ℝ → ℝ} {ρ : ℝ × ℝ → ℝ}
  (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) ≤ 1) (hM : 0 ≤ M) (hS : 0 ≤ S) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1)
  (hP : SheetPieces a S τ c Sh κ) (hu : IsSheetHeight α δ a S τ c Sh κ u M) (hc : FlatCoefficients δ a S B b V)
  (hρ : IsUpperScale a S τ c Sh Cu Λ ρ)
include hα hα1 hM hS hδ hδ1 hP hu hc hρ

/-- **The size of the source.** -/
theorem forward_size {p : ℝ × ℝ} (hp : p ∈ openSheet a τ c Sh) :
    |ρ p ^ 2 * flatOp b V u p| ≤ Real.exp (δ * S) * forwardSize Cu B * M * Real.exp (-δ * p.1) := by
  have hB := hc.nonneg
  have hC := hρ.one_le
  have hC2 : 1 ≤ Cu ^ 2 := one_le_pow₀ hC
  have hES : 1 ≤ Real.exp (δ * S) := Real.one_le_exp (mul_nonneg hδ hS)
  have hK : 0 ≤ (8 + 6 * B) * M := by positivity
  rcases le_total p.1 S with h | h
  · have hr := hρ.isScaleAt hp
    obtain ⟨h0, h1, h3, h5⟩ := hu.size_all hα hα1 hM hS hδ hδ1 hP hp hr
    have h6 := flatOp_size hr.pos.le hr.le_one (hc.drift _ hp.1.le) (hc.potential _ hp.1.le) h0 h1 h3 h5
    have e : |ρ p ^ 2 * flatOp b V u p| = Cu ^ 2 * ((ρ p / Cu) ^ 2 * |flatOp b V u p|) := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg _), div_pow, ← mul_assoc, mul_div_cancel₀ _ (by positivity)]
    have h7 : 1 ≤ Real.exp (δ * S) * Real.exp (-δ * p.1) := by
      rw [← Real.exp_add]
      exact Real.one_le_exp (by nlinarith)
    rw [e]
    calc _ ≤ Cu ^ 2 * ((8 + 6 * B) * M) := mul_le_mul_of_nonneg_left h6 (by positivity)
      _ ≤ Cu ^ 2 * ((8 + 6 * B) * M) * (Real.exp (δ * S) * Real.exp (-δ * p.1)) := le_mul_of_one_le_right (by positivity) h7
      _ = _ := by unfold forwardSize; ring
  · obtain ⟨l, w, hl, hw, hbw⟩ := hu.bound.2.2
    obtain ⟨-, h1, -⟩ := end_bounds hα1 hδ hδ1 hM hw hbw h (hu.regular p hp)
    have h0 := (hu.size_all hα hα1 hM hS hδ hδ1 hP hp (hρ.isScaleAt hp)).1
    have h2 : |flatOp b V u p| ≤ Real.exp (-δ * p.1) * ((8 + 6 * B) * M) := by
      unfold flatOp laplacian2
      rw [hc.drift_end _ h, zero_mul, add_zero]
      refine (abs_add_three _ _ _).trans ?_
      have h3 := abs_mul_le_mul (hc.potential_end _ h) h0
      have h4 : 0 ≤ B * Real.exp (-δ * p.1) * M := by positivity
      linarith [h1 3 (by decide), h1 5 (by decide)]
    rw [hρ.ends p h, one_pow, one_mul]
    refine h2.trans ?_
    have h5 : 1 ≤ Real.exp (δ * S) * Cu ^ 2 := one_le_mul_of_one_le_of_one_le hES hC2
    calc _ ≤ Real.exp (δ * S) * Cu ^ 2 * (Real.exp (-δ * p.1) * ((8 + 6 * B) * M)) := le_mul_of_one_le_left (by positivity) h5
      _ = _ := by unfold forwardSize; ring

/-- **Near pairs of points.** -/
theorem forward_near {p p' : ℝ × ℝ} (hp : p ∈ openSheet a τ c Sh) (hp' : p' ∈ openSheet a τ c Sh) (hd : 16 * Cu * dist p p' ≤ ρ p) :
    |ρ p ^ 2 * flatOp b V u p - ρ p' ^ 2 * flatOp b V u p'| ≤
      Real.exp (δ * (S + 1)) * forwardNear Cu Λ B * M * Real.exp (-δ * p.1) * (dist p p' / ρ p) ^ (α : ℝ) := by
  have hB := hc.nonneg
  have hC := hρ.one_le
  have hC0 : 0 < Cu := by linarith
  have hΛ := hρ.lip_nonneg
  have hρ0 := hρ.pos p hp
  have hd0 : 0 ≤ dist p p' := dist_nonneg
  have hdρ : dist p p' ≤ ρ p := by nlinarith
  have hx0 : 0 ≤ dist p p' / ρ p := div_nonneg hd0 hρ0.le
  have hxX : dist p p' / ρ p ≤ (dist p p' / ρ p) ^ (α : ℝ) := le_rpow_of_le_one hx0 ((div_le_one hρ0).mpr hdρ) hα1
  have hr := hρ.isScaleAt hp
  have hdr : 16 * dist p p' ≤ ρ p / Cu := by rw [le_div_iff₀ hC0]; linarith
  have hd1 : 16 * dist p p' ≤ 1 := hdr.trans hr.le_one
  have hpp : |p.1 - p'.1| ≤ dist p p' := by rw [← Real.dist_eq]; exact le_max_left _ _
  have hdx : dist p p' = dist p p' / ρ p * ρ p := (div_mul_cancel₀ _ hρ0.ne').symm
  have hEp := Real.exp_pos (-δ * p.1)
  set X := (dist p p' / ρ p) ^ (α : ℝ) with hX
  have hX0 : 0 ≤ X := hx0.trans hxX
  have hKn : 0 ≤ forwardNear Cu Λ B := by unfold forwardNear; positivity
  by_cases hend : p.1 < S ∨ p'.1 < S
  · -- the scale at `p'`
    have hr' : IsScaleAt τ c (ρ p / Cu / 2) p' := ⟨by linarith [hr.pos], by linarith [hr.pos, hr.le_one], fun j => by
      linarith [holeDist_sub_le (τ j) (c j) p p', hr.le_dist j, hr.pos]⟩
    obtain ⟨h0, h1, h3, h5⟩ := hu.size_all hα hα1 hM hS hδ hδ1 hP hp' hr'
    have hsz := flatOp_size hr'.pos.le hr'.le_one (hc.drift _ hp'.1.le) (hc.potential _ hp'.1.le) h0 h1 h3 h5
    have hJ := hu.close hα hα1 hM hP hS hδ hδ1 hp hp' hend hr hdr
    have hpow : (dist p p' / (ρ p / Cu)) ^ (α : ℝ) ≤ Cu * X := by
      rw [show dist p p' / (ρ p / Cu) = Cu * (dist p p' / ρ p) by field_simp, Real.mul_rpow hC0.le hx0]
      refine mul_le_mul_of_nonneg_right ?_ hX0
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hC hα1
    have hlip {f : ℝ → ℝ} (hf : |f p.1 - f p'.1| ≤ B * |p.1 - p'.1|) : |f p.1 - f p'.1| ≤ B * dist p p' :=
      hf.trans (mul_le_mul_of_nonneg_left hpp hB)
    have hdiff := flatOp_diff hr.pos.le hr.le_one (hJ.mono (mul_le_mul_of_nonneg_left hpow (by positivity : 0 ≤ 1360 * M)))
      (hc.drift _ hp.1.le) (hc.potential _ hp.1.le) (hlip (hc.drift_lip _ _ hp.1.le hp'.1.le)) (hlip (hc.potential_lip _ _ hp.1.le hp'.1.le))
      h0 (by linarith)
    have hdX : dist p p' ≤ Cu * X := by
      rw [hdx, mul_comm]
      exact mul_le_mul (hρ.le p hp) hxX hx0 hC0.le
    have hBM : 0 ≤ 10 * B * M := by positivity
    have hA : ρ p ^ 2 * |flatOp b V u p - flatOp b V u p'| ≤ Cu ^ 3 * (1360 + 2730 * B) * M * X := by
      have e : ρ p ^ 2 * |flatOp b V u p - flatOp b V u p'| = Cu ^ 2 * ((ρ p / Cu) ^ 2 * |flatOp b V u p - flatOp b V u p'|) := by
        rw [div_pow, ← mul_assoc, mul_div_cancel₀ _ (by positivity)]
      rw [e]
      calc _ ≤ Cu ^ 2 * ((1 + 2 * B) * (1360 * M * (Cu * X)) + 10 * B * M * (Cu * X)) :=
            mul_le_mul_of_nonneg_left (hdiff.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hdX hBM))) (by positivity)
        _ = _ := by ring
    have hsz' : ρ p ^ 2 * |flatOp b V u p'| ≤ Cu ^ 2 * ((32 + 24 * B) * M) := by
      have e : ρ p ^ 2 * |flatOp b V u p'| = Cu ^ 2 * (4 * ((ρ p / Cu / 2) ^ 2 * |flatOp b V u p'|)) := by
        field_simp
        ring
      rw [e]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have hB' : |ρ p ^ 2 - ρ p' ^ 2| * |flatOp b V u p'| ≤ Cu ^ 2 * (Λ * (2 + Λ) * (32 + 24 * B)) * M * X := by
      have h6 := hρ.lipschitz p hp p' hp'
      have h7 : |ρ p + ρ p'| ≤ (2 + Λ) * ρ p := by
        rw [show ρ p + ρ p' = 2 * ρ p - (ρ p - ρ p') by ring]
        refine (abs_sub _ _).trans ?_
        rw [abs_of_pos (by linarith : 0 < 2 * ρ p)]
        nlinarith [mul_le_mul_of_nonneg_left hdρ hΛ]
      have h8 : |ρ p ^ 2 - ρ p' ^ 2| ≤ Λ * (2 + Λ) * (dist p p' / ρ p) * ρ p ^ 2 := by
        rw [show ρ p ^ 2 - ρ p' ^ 2 = (ρ p - ρ p') * (ρ p + ρ p') by ring]
        refine (abs_mul_le_mul h6 h7).trans (le_of_eq ?_)
        field_simp
      calc _ ≤ Λ * (2 + Λ) * (dist p p' / ρ p) * ρ p ^ 2 * |flatOp b V u p'| := mul_le_mul_of_nonneg_right h8 (abs_nonneg _)
        _ = Λ * (2 + Λ) * (dist p p' / ρ p) * (ρ p ^ 2 * |flatOp b V u p'|) := by ring
        _ ≤ Λ * (2 + Λ) * X * (Cu ^ 2 * ((32 + 24 * B) * M)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hxX (by positivity)) hsz' (by positivity) (by positivity)
        _ = _ := by ring
    have hw : 1 ≤ Real.exp (δ * (S + 1)) * Real.exp (-δ * p.1) := by
      rw [← Real.exp_add]
      refine Real.one_le_exp ?_
      have : p.1 ≤ S + 1 := by rcases hend with h | h <;> linarith [(abs_le.mp hpp).2]
      nlinarith
    rw [show ρ p ^ 2 * flatOp b V u p - ρ p' ^ 2 * flatOp b V u p' =
      ρ p ^ 2 * (flatOp b V u p - flatOp b V u p') + (ρ p ^ 2 - ρ p' ^ 2) * flatOp b V u p' by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (ρ p))]
    calc _ ≤ Cu ^ 3 * (1360 + 2730 * B) * M * X + Cu ^ 2 * (Λ * (2 + Λ) * (32 + 24 * B)) * M * X := add_le_add hA hB'
      _ = forwardNear Cu Λ B * M * X := by unfold forwardNear; ring
      _ ≤ forwardNear Cu Λ B * M * X * (Real.exp (δ * (S + 1)) * Real.exp (-δ * p.1)) := le_mul_of_one_le_right (by positivity) hw
      _ = _ := by ring
  · -- both points on the end
    push Not at hend
    obtain ⟨hpS, hpS'⟩ := hend
    have e1 := hρ.ends p hpS
    have hXd : X = (dist p p' / 1) ^ (α : ℝ) := by rw [hX, e1]
    have hdX : dist p p' ≤ X := by rw [e1, div_one] at hxX; exact hxX
    have hJ := hu.close_end hα1 hM hP hδ hδ1 hpS hpS' one_pos le_rfl (by linarith)
    rw [← hXd] at hJ
    have h0' := (hu.size_all hα hα1 hM hS hδ hδ1 hP hp' (hρ.isScaleAt hp')).1
    have hL := hJ.laplacian
    rw [one_pow, one_mul] at hL
    have hE1 : Real.exp (-δ * p.1) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have v1 := abs_mul_le_mul (hc.potential _ hp.1.le) hJ.value
    have v2 := abs_mul_le_mul ((hc.potential_lip_end _ _ hpS hpS' (by linarith)).trans
      (mul_le_mul_of_nonneg_left (hpp.trans hdX) (by positivity : 0 ≤ B * Real.exp (-δ * p.1)))) h0'
    rw [e1, hρ.ends p' hpS', one_pow, one_mul, one_mul]
    have e : flatOp b V u p - flatOp b V u p' = (laplacian2 u p - laplacian2 u p') + V p.1 * (u p - u p') + (V p.1 - V p'.1) * u p' := by
      unfold flatOp
      rw [hc.drift_end _ hpS, hc.drift_end _ hpS']
      ring
    rw [e]
    have hnear : 24 + 26 * B ≤ Real.exp (δ * (S + 1)) * forwardNear Cu Λ B := by
      have h3 : 24 + 26 * B ≤ forwardNear Cu Λ B := by
        have h4 : (1360 + 2730 * B) ≤ Cu ^ 3 * (1360 + 2730 * B) := le_mul_of_one_le_left (by positivity) (one_le_pow₀ hC)
        have h5 : 0 ≤ Cu ^ 2 * (Λ * (2 + Λ) * (32 + 24 * B)) := by positivity
        unfold forwardNear
        linarith
      exact h3.trans (le_mul_of_one_le_left hKn (Real.one_le_exp (by positivity)))
    calc _ ≤ (24 + 26 * B) * (M * Real.exp (-δ * p.1) * X) := (abs_add_three _ _ _).trans (by linarith)
      _ ≤ Real.exp (δ * (S + 1)) * forwardNear Cu Λ B * (M * Real.exp (-δ * p.1) * X) := mul_le_mul_of_nonneg_right hnear (by positivity)
      _ = _ := by ring

/-- The constant for all pairs with `dist ≤ c0 ρ`: polynomial in `Cu, Λ, B` and `e^{δ S}`. -/
def forwardConstant (δ S Cu Λ B c0 : ℝ) : ℝ :=
  Real.exp (δ * (S + 1)) * forwardNear Cu Λ B + Real.exp (δ * S) * forwardSize Cu B * (1 + 16 * Cu * (1 + Real.exp (δ * (S + c0))))

/-- **All pairs of points at distance at most `c0 ρ`.** -/
theorem forward_holder (ha : 0 ≤ a) {c0 : ℝ} {p p' : ℝ × ℝ} (hp : p ∈ openSheet a τ c Sh) (hp' : p' ∈ openSheet a τ c Sh) (hd : dist p p' ≤ c0 * ρ p) :
    |ρ p ^ 2 * flatOp b V u p - ρ p' ^ 2 * flatOp b V u p'| ≤
      forwardConstant δ S Cu Λ B c0 * M * Real.exp (-δ * p.1) * (dist p p' / ρ p) ^ (α : ℝ) := by
  have hB := hc.nonneg
  have hC := hρ.one_le
  have hC0 : 0 < Cu := by linarith
  have hΛ := hρ.lip_nonneg
  have hρ0 := hρ.pos p hp
  have hd0 : 0 ≤ dist p p' := dist_nonneg
  have hx0 : 0 ≤ dist p p' / ρ p := div_nonneg hd0 hρ0.le
  have hKn : 0 ≤ forwardNear Cu Λ B := by unfold forwardNear; positivity
  have hKs : 0 ≤ forwardSize Cu B := by unfold forwardSize; positivity
  have hX0 : 0 ≤ (dist p p' / ρ p) ^ (α : ℝ) := Real.rpow_nonneg hx0 _
  set X := (dist p p' / ρ p) ^ (α : ℝ) with hX
  rcases le_or_gt (16 * Cu * dist p p') (ρ p) with h | h
  · refine (forward_near hα hα1 hM hS hδ hδ1 hP hu hc hρ hp hp' h).trans ?_
    have h1 : Real.exp (δ * (S + 1)) * forwardNear Cu Λ B ≤ forwardConstant δ S Cu Λ B c0 := le_add_of_nonneg_right (by positivity)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hM) (Real.exp_pos _).le) hX0
  · have h1 : 1 ≤ 16 * Cu * X := by
      have h2 : 1 ≤ 16 * Cu * (dist p p' / ρ p) := by rw [mul_div_assoc', le_div_iff₀ hρ0]; linarith
      have h3 := Real.one_le_rpow h2 α.coe_nonneg
      rw [Real.mul_rpow (by positivity) hx0] at h3
      refine h3.trans (mul_le_mul_of_nonneg_right ?_ hX0)
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ 16 * Cu) hα1
    have hc0 : 0 ≤ c0 := by
      by_contra hneg
      push Not at hneg
      nlinarith
    have s1 := forward_size hα hα1 hM hS hδ hδ1 hP hu hc hρ hp
    have s2 := forward_size hα hα1 hM hS hδ hδ1 hP hu hc hρ hp'
    have hE : Real.exp (-δ * p'.1) ≤ Real.exp (δ * (S + c0)) * Real.exp (-δ * p.1) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have h4 : |p.1 - p'.1| ≤ dist p p' := by rw [← Real.dist_eq]; exact le_max_left _ _
      -- for `t ≤ S` the point `p'` is above `a ≥ 0`; on the end the scale is one
      have h5 : p.1 - p'.1 ≤ S + c0 := by
        rcases le_total p.1 S with h6 | h6
        · linarith [hp'.1]
        · rw [hρ.ends p h6, mul_one] at hd
          linarith [(abs_le.mp h4).2]
      nlinarith
    have hEp := Real.exp_pos (-δ * p.1)
    set K := Real.exp (δ * S) * forwardSize Cu B
    have hK : 0 ≤ K := by positivity
    set E := Real.exp (δ * (S + c0))
    have hE0 : 0 < E := Real.exp_pos _
    calc _ ≤ K * M * Real.exp (-δ * p.1) + K * M * Real.exp (-δ * p'.1) := (abs_sub _ _).trans (add_le_add s1 s2)
      _ ≤ K * M * Real.exp (-δ * p.1) + K * M * (E * Real.exp (-δ * p.1)) := add_le_add le_rfl (mul_le_mul_of_nonneg_left hE (by positivity))
      _ = K * (1 + E) * M * Real.exp (-δ * p.1) * 1 := by ring
      _ ≤ K * (1 + E) * M * Real.exp (-δ * p.1) * (16 * Cu * X) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = K * (16 * Cu * (1 + E)) * (M * Real.exp (-δ * p.1) * X) := by ring
      _ ≤ forwardConstant δ S Cu Λ B c0 * (M * Real.exp (-δ * p.1) * X) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have h6 : 0 ≤ Real.exp (δ * (S + 1)) * forwardNear Cu Λ B := by positivity
        change _ ≤ Real.exp (δ * (S + 1)) * forwardNear Cu Λ B + K * (1 + 16 * Cu * (1 + E))
        linarith
      _ = _ := by ring
end


end Steklov.Realization.Analytic
