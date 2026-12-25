module

public import SteklovLean.Realization.Analytic.PatchClosure
public import SteklovLean.Realization.Analytic.SheetJetDifference

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace Steklov.Realization.Analytic.Jets
end Steklov.Realization.Analytic.Jets

@[expose] public section

/-! **def:broken, prop:operator: the height norms for different radii of the annuli are equivalent.** The height norm on a sheet uses annuli `Sh j ≤ ρ ≤ κ j` around the centres in log-polar coordinates.
If all radii `κ j`, `κ' j` are at least `1/K`, then the norm with the radii `κ'` is at most `C K⁴` times the norm with the radii `κ`. The constant does not depend on the sheet. -/
noncomputable section
open scoped NNReal Topology ContDiff
namespace Steklov.Realization.Analytic
open Holder Neck Set Jets Filter Metric
set_option autoImplicit false
set_option maxHeartbeats 1000000
local instance localInstance_d022ae71_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

section
variable {ι : Type*} [Finite ι] {α : ℝ≥0} {δ a S : ℝ} {τ c Sh κ κ' : ι → ℝ} {u : ℝ × ℝ → ℝ} {M K : ℝ}

/-- Points of the open sheet before the end, at distance at least `1/(2K)` from all centres. -/
def farPart (a S : ℝ) (τ c Sh : ι → ℝ) (K : ℝ) : Set (ℝ × ℝ) := {p | p ∈ openSheet a τ c Sh ∧ p.1 < S ∧ ∀ j, 1 / (2 * K) ≤ holeDist (τ j) (c j) p}

/-- **The derivatives in the coordinates `(t, θ)` at distance at least `1/(2K)` from the centres.** -/
theorem IsSheetHeight.interiorBound (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) ≤ 1) (hM : 0 ≤ M) (hK : 1 ≤ K) (hP : SheetPieces a S τ c Sh κ) (hu : IsSheetHeight α δ a S τ c Sh κ u M)
    (hS : 0 ≤ S) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) : InteriorBound α (1 / (32 * K)) (farPart a S τ c Sh K) u (217600 * K ^ 3 * M) := by
  have hK0 : 0 < K := by linarith
  set r := 1 / (2 * K) with hr
  have hr0 : 0 < r := by positivity
  have hrK : r * (2 * K) = 1 := by rw [hr]; field_simp
  have hr1 : r ≤ 1 := by nlinarith
  have sc {p : ℝ × ℝ} (hp : p ∈ farPart a S τ c Sh K) : IsScaleAt τ c r p := ⟨hr0, hr1, hp.2.2⟩
  have K1 : K ≤ K ^ 3 := by nlinarith [mul_nonneg (mul_nonneg hK0.le (sub_nonneg.mpr hK)) (by linarith : 0 ≤ K + 1)]
  have K2 : K ^ 2 ≤ K ^ 3 := pow_le_pow_right₀ hK (by norm_num)
  have K3 : 1 ≤ K ^ 3 := one_le_pow₀ hK
  -- division by a power of the scale
  have dv1 {x B : ℝ} (h : r * x ≤ B) : x ≤ 2 * K * B := by
    calc x = 2 * K * (r * x) := by linear_combination (-x) * hrK
      _ ≤ _ := mul_le_mul_of_nonneg_left h (by positivity)
  have dv2 {x B : ℝ} (h : r ^ 2 * x ≤ B) : x ≤ 4 * K ^ 2 * B := by
    calc x = 4 * K ^ 2 * (r ^ 2 * x) := by linear_combination (-x) * (r * (2 * K) + 1) * hrK
      _ ≤ _ := mul_le_mul_of_nonneg_left h (by positivity)
  have m1 := mul_le_mul_of_nonneg_right K1 hM
  have m2 := mul_le_mul_of_nonneg_right K2 hM
  have m3 := mul_le_mul_of_nonneg_right K3 hM
  refine ⟨fun p hp => hu.regular p hp.1, fun p hp i => ?_, fun p hp q hq hd i => ?_⟩
  · obtain ⟨h0, h1, h2⟩ := hu.size hα hP hp.1 hp.2.1.le (sc hp)
    have hKM : 0 ≤ K ^ 3 * M := by positivity
    by_cases i0 : i = 0
    · subst i0
      change |u p| ≤ _
      linarith
    · have ip : 1 ≤ i.val := Nat.one_le_iff_ne_zero.mpr fun h => i0 (Fin.ext h)
      rcases le_or_gt i.val 2 with i2 | i2
      · have := dv1 (h1 i ip i2)
        nlinarith
      · have := dv2 (h2 i i2)
        nlinarith
  · have hd' : 16 * dist p q ≤ r := by
      have h1 : (1 : ℝ) / (32 * K) = r / 16 := by rw [hr]; field_simp; norm_num
      rw [h1] at hd
      linarith
    obtain ⟨h1, h2, -, h4, h5⟩ := hu.close hα hα1 hM hP hS hδ hδ1 hp.1 hq.1 (.inl hp.2.1) (sc hp) hd'
    set X := dist p q ^ (α : ℝ)
    have hX : 0 ≤ X := Real.rpow_nonneg dist_nonneg _
    have hpow : (dist p q / r) ^ (α : ℝ) ≤ 2 * K * X := by
      rw [show dist p q / r = 2 * K * dist p q by rw [hr]; field_simp, Real.mul_rpow (by positivity) dist_nonneg]
      refine mul_le_mul_of_nonneg_right ?_ hX
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ 2 * K) hα1
    have hB : 1360 * M * (dist p q / r) ^ (α : ℝ) ≤ 2720 * (K * M * X) :=
      (mul_le_mul_of_nonneg_left hpow (by positivity)).trans_eq (by ring)
    have n1 := mul_le_mul_of_nonneg_right m1 hX
    have n0 : 0 ≤ K * M * X := by positivity
    have n2 : K * (K * M * X) ≤ K ^ 3 * M * X := by calc _ = K ^ 2 * M * X := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right m2 hX
    have n3 : 0 ≤ K ^ 3 * M * X := by positivity
    have goal2 {x : ℝ} (h : r * x ≤ 20 * (1360 * M * (dist p q / r) ^ (α : ℝ))) : x ≤ 217600 * K ^ 3 * M * X := by
      have := dv1 (h.trans (mul_le_mul_of_nonneg_left hB (by norm_num)))
      nlinarith
    have goal3 {x : ℝ} (h : r ^ 2 * x ≤ 20 * (1360 * M * (dist p q / r) ^ (α : ℝ))) : x ≤ 217600 * K ^ 3 * M * X := by
      have := dv2 (h.trans (mul_le_mul_of_nonneg_left hB (by norm_num)))
      refine this.trans_eq ?_
      ring
    have hB0 : 0 ≤ 1360 * M * (dist p q / r) ^ (α : ℝ) := by positivity
    have hc : i = 0 ∨ i = 1 ∨ i = 2 ∨ 3 ≤ i.val := by omega
    rcases hc with rfl | rfl | rfl | hi
    · change |u p - u q| ≤ _
      linarith
    · exact goal2 (h2.trans (by linarith))
    · exact goal2 h4
    · exact goal3 (h5 i hi)

/-- On an open set the interior estimates are the norm. -/
theorem InteriorBound.patch {ε B : ℝ} {O E : Set (ℝ × ℝ)} (h : InteriorBound α ε O u B) (hE : E ⊆ O) (hd : ∀ z ∈ E, ∀ w ∈ E, dist z w < ε) : PatchC2Bound α E u B :=
  ⟨smoothJet u, ⟨fun _ _ => rfl, fun z hz => (smoothJet_hasFDerivAt (h.smooth z (hE hz))).1.hasFDerivWithinAt, fun z hz => (smoothJet_hasFDerivAt (h.smooth z (hE hz))).2.1.hasFDerivWithinAt,
    fun z hz => (smoothJet_hasFDerivAt (h.smooth z (hE hz))).2.2.hasFDerivWithinAt⟩, fun z hz => h.size z (hE hz), fun i _ z hz w hw => h.close z (hE hz) w (hE hw) (hd z hz w hw) i⟩

/-- `u` is continuous at the points of the sheet outside the closed holes, including the edge `t = a`. -/
def ContinuousToEdge (a : ℝ) (τ c Sh : ι → ℝ) (u : ℝ × ℝ → ℝ) : Prop :=
  ∀ p : ℝ × ℝ, a ≤ p.1 → (∀ j, Sh j < holeDist (τ j) (c j) p) → ContinuousWithinAt u {q | a ≤ q.1} p

/-- **The middle part with other radii.** -/
theorem IsSheetHeight.middle_change (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) ≤ 1) (hM : 0 ≤ M) (hK : 1 ≤ K) (hP : SheetPieces a S τ c Sh κ) (hP' : SheetPieces a S τ c Sh κ') (hκ' : ∀ j, 1 / K ≤ κ' j)
    (hu : IsSheetHeight α δ a S τ c Sh κ u M) (hc : ContinuousToEdge a τ c Sh u) (hS : 0 ≤ S) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    PatchC2Bound α {p | a ≤ p.1 ∧ p.1 ≤ S ∧ ∀ j, κ' j ≤ holeDist (τ j) (c j) p} u (64 * K * (217600 * K ^ 3 * M)) := by
  have hK0 : 0 < K := by linarith
  have hk0 (j) : 0 < κ' j := lt_of_lt_of_le (by positivity) (hκ' j)
  let V : Set (ℝ × ℝ) := {p | ∀ j, κ' j / 2 < holeDist (τ j) (c j) p}
  have hV : IsOpen V := by
    have : V = ⋂ j, {p | κ' j / 2 < holeDist (τ j) (c j) p} := by ext; simp [V]
    rw [this]
    exact isOpen_iInter_of_finite fun j => isOpen_lt continuous_const (continuous_holeDist _ _)
  let W : Set (ℝ × ℝ) := Ioo a S ×ˢ univ
  have hW : IsOpen W := isOpen_Ioo.prod isOpen_univ
  have cW : Convex ℝ W := (convex_Ioo a S).prod convex_univ
  have sub : W ∩ V ⊆ farPart a S τ c Sh K := fun p hp => ⟨⟨hp.1.1.1, fun j => lt_of_le_of_lt (by linarith [hP'.gap j]) (hp.2 j)⟩, hp.1.1.2, fun j => by
    have h1 := hp.2 j
    have h2 := hκ' j
    have h3 : 1 / (2 * K) = 1 / K / 2 := by field_simp
    rw [h3]; linarith⟩
  have ib := hu.interiorBound hα hα1 hM hK hP hS hδ hδ1
  have ib' : InteriorBound α (1 / (32 * K)) (W ∩ V) u (217600 * K ^ 3 * M) :=
    ⟨fun z hz => ib.smooth z (sub hz), fun z hz => ib.size z (sub hz), fun z hz w hw => ib.close z (sub hz) w (sub hw)⟩
  have DV {p : ℝ × ℝ} (hp : ∀ j, κ' j ≤ holeDist (τ j) (c j) p) : p ∈ V := fun j => by linarith [hp j, hk0 j]
  refine (ib'.closed (D := {p | a ≤ p.1 ∧ p.1 ≤ S ∧ ∀ j, κ' j ≤ holeDist (τ j) (c j) p}) hα (by positivity) (by rw [div_le_one (by positivity)]; linarith) (by positivity) hα1
    ⟨hW.inter hV, fun p hp => ?_, fun p hp => ?_⟩ fun p hp => ?_).mono (le_of_eq ?_)
  · rw [inter_comm]
    refine hV.inter_closure ⟨DV hp.2.2, ?_⟩
    rw [closure_prod_eq, closure_Ioo hP.left.ne, closure_univ]
    exact ⟨⟨hp.1, hp.2.1⟩, mem_univ _⟩
  · obtain ⟨r, hr, hrV⟩ := Metric.isOpen_iff.mp hV p (DV hp.2.2)
    refine ⟨r, hr, ?_⟩
    rw [inter_assoc, inter_eq_self_of_subset_right hrV]
    exact cW.inter (convex_ball p r)
  · exact (hc p hp.1 fun j => by linarith [hP'.gap j, hP'.hole_pos j, hp.2.2 j]).mono fun q hq => hq.1.1.1.le
  · rw [div_div_eq_mul_div]; ring

omit [Finite ι] in
theorem holeDist_centrePolar {τ₀ c₀ : ℝ} {z : ℝ × ℝ} (h : Real.exp (-z.1) ≤ 1) : holeDist τ₀ c₀ (centrePolar τ₀ c₀ z) = Real.exp (-z.1) := by
  have hE := Real.exp_pos (-z.1)
  have e1 : (centrePolar τ₀ c₀ z).1 - τ₀ = Real.exp (-z.1) * Real.cos z.2 := by simp [centrePolar]
  have e2 : (centrePolar τ₀ c₀ z).2 - c₀ = Real.exp (-z.1) * Real.sin z.2 := by simp [centrePolar]
  rw [holeDist_of_abs_lt, e1, e2, polar_radius hE.le]
  rw [e2, abs_mul, abs_of_pos hE]
  exact ((mul_le_of_le_one_right hE.le (Real.abs_sin_le_one _)).trans h).trans_lt (by linarith [Real.pi_gt_three])

/-- The sign of the cosine near one of its zeros. -/
theorem cos_near_zero {θ₀ : ℝ} (h : Real.cos θ₀ = 0) : ∃ s : ℝ, s ≠ 0 ∧ ∀ θ, |θ - θ₀| < 1 → (0 < Real.cos θ ↔ 0 < s * (θ - θ₀)) := by
  have hs : Real.sin θ₀ ≠ 0 := fun h' => by have := Real.sin_sq_add_cos_sq θ₀; rw [h, h'] at this; norm_num at this
  refine ⟨-Real.sin θ₀, neg_ne_zero.mpr hs, fun θ hθ => ?_⟩
  have e : Real.cos θ = -Real.sin θ₀ * Real.sin (θ - θ₀) := by
    have := Real.cos_add θ₀ (θ - θ₀)
    rw [add_sub_cancel, h] at this
    rw [this]; ring
  have hπ := Real.pi_gt_three
  have h2 := abs_lt.mp hθ
  rw [e]
  rcases lt_trichotomy (θ - θ₀) 0 with h3 | h3 | h3
  · have h4 : Real.sin (θ - θ₀) < 0 := Real.sin_neg_of_neg_of_neg_pi_lt h3 (by linarith)
    rw [mul_pos_iff, mul_pos_iff]
    constructor <;> rintro (⟨h5, h6⟩ | ⟨h5, h6⟩)
    · linarith
    · exact .inr ⟨h5, h3⟩
    · linarith
    · exact .inr ⟨h5, h4⟩
  · rw [h3, Real.sin_zero]
  · have h4 : 0 < Real.sin (θ - θ₀) := Real.sin_pos_of_pos_of_lt_pi h3 (by linarith)
    rw [mul_pos_iff_of_pos_right h4, mul_pos_iff_of_pos_right h3]

/-- The zeros of the cosine are limits of angles with positive cosine. -/
theorem cos_nonneg_closure {θ₀ : ℝ} (h : 0 ≤ Real.cos θ₀) : θ₀ ∈ closure {θ | 0 < Real.cos θ} := by
  rcases h.lt_or_eq with h | h
  · exact subset_closure h
  · obtain ⟨s, hs, hc⟩ := cos_near_zero h.symm
    have t : Tendsto (fun e : ℝ => θ₀ + e * s) (𝓝[>] 0) (𝓝 θ₀) := by
      have : Continuous fun e : ℝ => θ₀ + e * s := by fun_prop
      simpa using (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    refine mem_closure_of_tendsto t ?_
    filter_upwards [t.eventually (ball_mem_nhds θ₀ one_pos), self_mem_nhdsWithin] with e he h0
    rw [Real.dist_eq] at he
    refine (hc _ he).mpr ?_
    rw [add_sub_cancel_left, show s * (e * s) = e * (s * s) by ring]
    exact mul_pos h0 (mul_self_pos.mpr hs)

/-- The angles with positive cosine form a convex set in every ball of radius at most `1/2`. -/
theorem cos_pos_convex (x : ℝ) {r : ℝ} (hr : r ≤ 1 / 2) : Convex ℝ ({θ | 0 < Real.cos θ} ∩ ball x r) := by
  refine convex_iff_ordConnected.mpr ⟨fun θ hθ θ' hθ' y hy => ⟨?_, ((convex_ball x r).ordConnected).out hθ.2 hθ'.2 hy⟩⟩
  have h1 : θ' - θ < 1 := by
    have h2 := abs_lt.mp ((Real.dist_eq _ _).symm.trans_lt (mem_ball.mp hθ.2))
    have h3 := abs_lt.mp ((Real.dist_eq _ _).symm.trans_lt (mem_ball.mp hθ'.2))
    linarith
  have hπ := Real.pi_gt_three
  have c1 : 0 < Real.cos θ := hθ.1
  have c2 : 0 < Real.cos θ' := hθ'.1
  change 0 < Real.cos y
  rcases hy.1.eq_or_lt with h | h
  · rwa [← h]
  · have e : Real.sin (θ' - θ) * Real.cos y = Real.sin (θ' - y) * Real.cos θ + Real.sin (y - θ) * Real.cos θ' := by
      rw [Real.sin_sub, Real.sin_sub, Real.sin_sub]
      ring
    have s1 : 0 < Real.sin (y - θ) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [hy.2])
    have s2 : 0 ≤ Real.sin (θ' - y) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hy.2]) (by linarith)
    have s3 : 0 < Real.sin (θ' - θ) := Real.sin_pos_of_pos_of_lt_pi (by linarith [hy.2]) (by linarith)
    have : 0 < Real.sin (θ' - θ) * Real.cos y := by rw [e]; positivity
    exact (mul_pos_iff_of_pos_left s3).mp this

/-- **An annulus with a larger radius.** -/
theorem IsSheetHeight.annulus_change (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) ≤ 1) (hM : 0 ≤ M) (hK : 1 ≤ K) (hP : SheetPieces a S τ c Sh κ) (hP' : SheetPieces a S τ c Sh κ') (hκ : ∀ j, 1 / K ≤ κ j) (hκ' : ∀ j, 1 / K ≤ κ' j)
    (hu : IsSheetHeight α δ a S τ c Sh κ u M) (hc : ContinuousToEdge a τ c Sh u) (hS : 0 ≤ S) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) (i : ι) :
    PatchC2Bound α {z | a ≤ (centrePolar (τ i) (c i) z).1 ∧ Sh i ≤ Real.exp (-z.1) ∧ Real.exp (-z.1) ≤ κ' i} (fun z => u (centrePolar (τ i) (c i) z)) (512 * K * (2 * (120 * (217600 * K ^ 3 * M)))) := by
  have hK0 : 0 < K := by linarith
  have hK3 : 1 ≤ K ^ 3 := one_le_pow₀ hK
  have hSh := hP.hole_pos i
  have hk0 : 0 < κ' i := lt_of_lt_of_le (by positivity) (hκ' i)
  have hSk : Sh i < κ' i := by linarith [hP'.gap i]
  have hSk' : Sh i < κ i := by linarith [hP.gap i]
  set N := 120 * (217600 * K ^ 3 * M) with hN
  have hN0 : 0 ≤ N := by positivity
  have hMN : M ≤ N := by nlinarith [mul_le_mul_of_nonneg_right hK3 hM]
  let P := centrePolar (τ i) (c i)
  have cP : Continuous P := (contDiff_centrePolar _ _).continuous
  let g : ℝ × ℝ → ℝ := fun z => u (P z)
  -- the open strip and the angles
  obtain ⟨Θ, Θo, Θd, Θcl, Θc⟩ : ∃ Θ : Set ℝ, IsOpen Θ ∧ (∀ z : ℝ × ℝ, Real.exp (-z.1) < κ' i → (a < (P z).1 ↔ z.2 ∈ Θ)) ∧
      (∀ z : ℝ × ℝ, a ≤ (P z).1 → z.2 ∈ closure Θ) ∧ ∀ x r : ℝ, r ≤ 1 / 2 → Convex ℝ (Θ ∩ ball x r) := by
    rcases hP.side i with hs | hs
    · refine ⟨{θ | 0 < Real.cos θ}, isOpen_lt continuous_const Real.continuous_cos, fun z _ => ?_, fun z hz => cos_nonneg_closure ?_, fun x r hr => cos_pos_convex x hr⟩
      · change a < τ i + Real.exp (-z.1) * Real.cos z.2 ↔ _
        rw [hs, lt_add_iff_pos_right, mul_pos_iff_of_pos_left (Real.exp_pos _)]
        rfl
      · change a ≤ τ i + Real.exp (-z.1) * Real.cos z.2 at hz
        rw [hs, le_add_iff_nonneg_right] at hz
        exact (mul_nonneg_iff_of_pos_left (Real.exp_pos _)).mp hz
    · refine ⟨univ, isOpen_univ, fun z hz => ⟨fun _ => mem_univ _, fun _ => ?_⟩, fun z _ => by simp, fun x r _ => by rw [univ_inter]; exact convex_ball _ _⟩
      change a < τ i + Real.exp (-z.1) * Real.cos z.2
      nlinarith [Real.exp_pos (-z.1), Real.neg_one_le_cos z.2, hP'.le_one i]
  have str (x : ℝ) : (Sh i < Real.exp (-x) ∧ Real.exp (-x) < κ' i) ↔ x ∈ Ioo (-Real.log (κ' i)) (-Real.log (Sh i)) := by
    rw [← Real.log_lt_iff_lt_exp hSh, ← Real.lt_log_iff_exp_lt hk0, mem_Ioo]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  let O : Set (ℝ × ℝ) := Ioo (-Real.log (κ' i)) (-Real.log (Sh i)) ×ˢ Θ
  have Oo : IsOpen O := isOpen_Ioo.prod Θo
  have memO (z : ℝ × ℝ) (hz : z ∈ O) : Sh i < Real.exp (-z.1) ∧ Real.exp (-z.1) < κ' i ∧ a < (P z).1 := by
    have h := (str z.1).mpr hz.1
    exact ⟨h.1, h.2, (Θd z h.2).mpr hz.2⟩
  have hd (z : ℝ × ℝ) (hz : Real.exp (-z.1) ≤ κ' i) : holeDist (τ i) (c i) (P z) = Real.exp (-z.1) := holeDist_centrePolar (hz.trans (hP'.le_one i))
  have hoth (z : ℝ × ℝ) (hz : Real.exp (-z.1) ≤ κ' i) (j) (hj : i ≠ j) : κ' j < holeDist (τ j) (c j) (P z) := hP'.disjoint i j hj _ (by rw [hd z hz]; exact hz)
  have Pop (z) (hz : z ∈ O) : P z ∈ openSheet a τ c Sh := by
    obtain ⟨h1, h2, h3⟩ := memO z hz
    refine ⟨h3, fun j => ?_⟩
    by_cases hj : i = j
    · subst hj; rw [hd z h2.le]; exact h1
    · linarith [hoth z h2.le j hj, hP'.gap j, hP'.hole_pos j]
  have PS (z) (hz : z ∈ O) : (P z).1 < S := by
    obtain ⟨h1, h2, h3⟩ := memO z hz
    change τ i + Real.exp (-z.1) * Real.cos z.2 < S
    nlinarith [Real.exp_pos (-z.1), Real.cos_le_one z.2, hP'.le_one i, hP.top i]
  have Pc (z) (hz : z ∈ O) : ContDiffAt ℝ 2 g z := contDiffAt_comp_centrePolar (hu.regular _ (Pop z hz))
  have ib := hu.interiorBound hα hα1 hM hK hP hS hδ hδ1
  set ε := 1 / (256 * K) with hε
  have hε0 : 0 < ε := by positivity
  have hεK : ε * (256 * K) = 1 := by rw [hε]; field_simp
  have hε1 : ε ≤ 1 / 256 := by nlinarith
  have hKi : 1 / K = 256 * ε := by rw [hε]; field_simp
  -- a point at distance `7/8 κ` or more
  have outer (z) (hz : z ∈ O) (h : 7 / 8 * κ i ≤ Real.exp (-z.1)) : PatchC2Bound α (O ∩ ball z ε) g N := by
    let E : Set (ℝ × ℝ) := ball (P z) (3 * ε) ∩ (Ioo a S ×ˢ univ)
    have hE : E ⊆ farPart a S τ c Sh K := by
      rintro q ⟨hq, hqa, -⟩
      have hq' : dist (P z) q < 3 * ε := by rw [dist_comm]; exact hq
      have hj (j) : 1 / (2 * K) ≤ holeDist (τ j) (c j) q ∧ Sh j < holeDist (τ j) (c j) q := by
        have h1 := holeDist_sub_le (τ j) (c j) (P z) q
        have h2 : 1 / (2 * K) = 128 * ε := by rw [hε]; field_simp; norm_num
        rw [h2]
        have h3 := hκ j
        have h3' := hκ' j
        rw [hKi] at h3 h3'
        by_cases hij : i = j
        · subst hij
          rw [hd z (memO z hz).2.1.le] at h1
          constructor <;> linarith [hP.gap i]
        · have h4 := hoth z (memO z hz).2.1.le j hij
          constructor <;> linarith [hP'.gap j]
      exact ⟨⟨hqa.1, fun j => (hj j).2⟩, hqa.2, fun j => (hj j).1⟩
    have hEc : Convex ℝ E := (convex_ball _ _).inter ((convex_Ioo a S).prod convex_univ)
    have p1 : PatchC2Bound α E u (217600 * K ^ 3 * M) := ib.patch hE fun x hx y hy => by
      have h1 := dist_triangle_right x y (P z)
      have h2 := mem_ball.mp hx.1
      have h3 := mem_ball.mp hy.1
      have h4 : 1 / (32 * K) = 8 * ε := by rw [hε]; field_simp; norm_num
      rw [h4]; linarith
    have pos (w) (hw : w ∈ O) : 0 ≤ w.1 := by
      have h1 := ((memO w hw).2.1.le).trans (hP'.le_one i)
      have := Real.exp_le_one_iff.mp h1
      linarith
    refine p1.comp_centrePolar hα1 (by positivity) hEc (fun w hw => pos w hw.1) fun w hw => ⟨?_, ⟨(memO w hw.1).2.2, PS w hw.1⟩, mem_univ _⟩
    obtain ⟨h1, h2⟩ := abs_polar_sub_le (pos w hw.1) (pos z hz)
    have h3 := mem_ball.mp hw.2
    have h4 : dist (P w) (P z) ≤ 2 * dist w z := by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      change max |τ i + polarX w - (τ i + polarX z)| |c i + polarY w - (c i + polarY z)| ≤ _
      rw [add_sub_add_left_eq_sub, add_sub_add_left_eq_sub]
      exact max_le h1 h2
    exact mem_ball.mpr (by linarith)
  -- a point at distance less than `κ`
  let O₁ : Set (ℝ × ℝ) := O ∩ {z | Real.exp (-z.1) < κ i}
  have O₁o : IsOpen O₁ := Oo.inter (isOpen_lt (by fun_prop) continuous_const)
  have inner : PatchC2Bound α O₁ g M := (hu.bound.1 i).restrict fun z hz => ⟨(memO z hz.1).2.2.le, (memO z hz.1).1.le, le_of_lt hz.2⟩
  have jet {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hUO : U ⊆ O) (hUc : Convex ℝ U) {B : ℝ} (hB0 : 0 ≤ B) (hB : PatchC2Bound α U g B) : (∀ z ∈ U, ∀ m, |smoothJet g m z| ≤ 2 * B) ∧
      ∀ m : Fin 6, ∀ z ∈ U, ∀ w ∈ U, |smoothJet g m z - smoothJet g m w| ≤ 2 * B * dist z w ^ (α : ℝ) := by
    obtain ⟨G, hG, h1, h2⟩ := hB.full hα1 hUc hB0
    have e (z) (hz : z ∈ U) (m) : G m z = smoothJet g m z := hG.eq_smoothJet hU.uniqueDiffOn hz (Pc z (hUO hz)) m
    exact ⟨fun z hz m => by rw [← e z hz]; exact h1 z hz m, fun m z hz w hw => by rw [← e z hz, ← e w hw]; exact h2 m z hz w hw⟩
  have dich (z) (hz : z ∈ O) (w) (hw : w ∈ O) (hzw : dist z w < ε) : (z ∈ O₁ ∧ w ∈ O₁) ∨ 7 / 8 * κ i ≤ Real.exp (-z.1) := by
    by_cases h : Real.exp (-z.1) < κ i ∧ Real.exp (-w.1) < κ i
    · exact .inl ⟨⟨hz, h.1⟩, hw, h.2⟩
    · right
      rw [not_and_or, not_lt, not_lt] at h
      have hκ0 : 0 < κ i := by linarith
      rcases h with h | h
      · linarith
      · have h1 : |z.1 - w.1| ≤ dist z w := by rw [← Real.dist_eq]; exact le_max_left _ _
        have h2 := (abs_le.mp h1).2
        have h3 : Real.exp (-z.1) = Real.exp (-w.1) * Real.exp (w.1 - z.1) := by rw [← Real.exp_add]; ring_nf
        have h4 := Real.add_one_le_exp (w.1 - z.1)
        have h5 : 7 / 8 ≤ Real.exp (w.1 - z.1) := by linarith
        rw [h3, mul_comm]
        exact mul_le_mul h h5 (by norm_num) (Real.exp_pos _).le
  -- convexity of the small pieces
  have cvx (I : Set ℝ) (hI : Convex ℝ I) (z : ℝ × ℝ) {r : ℝ} (hr : r ≤ 1 / 2) : Convex ℝ (I ×ˢ Θ ∩ ball z r) := by
    rw [show ball z r = ball z.1 r ×ˢ ball z.2 r from (ball_prod_same z.1 z.2 r).symm, prod_inter_prod]
    exact (hI.inter (convex_ball _ _)).prod (Θc _ _ hr)
  have O₁e : O₁ = (Ioo (-Real.log (κ' i)) (-Real.log (Sh i)) ∩ Ioi (-Real.log (κ i))) ×ˢ Θ := by
    ext z
    have : Real.exp (-z.1) < κ i ↔ -Real.log (κ i) < z.1 := by
      rw [← Real.lt_log_iff_exp_lt (by linarith)]
      constructor <;> intro h <;> linarith
    simp only [O₁, O, mem_inter_iff, mem_prod, mem_ofPred_eq, mem_Ioi, this]
    tauto
  have near (z) (hz : z ∈ O) (w) (hw : w ∈ O) (hzw : dist z w < ε) (m) : |smoothJet g m z| ≤ 2 * N ∧ |smoothJet g m z - smoothJet g m w| ≤ 2 * N * dist z w ^ (α : ℝ) := by
    have hzb : z ∈ ball z ε := mem_ball_self hε0
    have hwb : w ∈ ball z ε := by rw [mem_ball, dist_comm]; exact hzw
    rcases dich z hz w hw hzw with ⟨h1, h2⟩ | h
    · have c1 : Convex ℝ (O₁ ∩ ball z ε) := by rw [O₁e]; exact cvx _ ((convex_Ioo _ _).inter (convex_Ioi _)) z (by linarith)
      obtain ⟨j1, j2⟩ := jet (O₁o.inter isOpen_ball) (fun x hx => hx.1.1) c1 hN0 ((inner.restrict inter_subset_left).mono hMN)
      exact ⟨j1 z ⟨h1, hzb⟩ m, j2 m z ⟨h1, hzb⟩ w ⟨h2, hwb⟩⟩
    · obtain ⟨j1, j2⟩ := jet (Oo.inter isOpen_ball) (fun x hx => hx.1) (cvx _ (convex_Ioo _ _) z (by linarith)) hN0 (outer z hz h)
      exact ⟨j1 z ⟨hz, hzb⟩ m, j2 m z ⟨hz, hzb⟩ w ⟨hw, hwb⟩⟩
  have ib' : InteriorBound α ε O g (2 * N) := ⟨Pc, fun z hz m => (near z hz z hz (by rw [dist_self]; exact hε0) m).1, fun z hz w hw hzw m => (near z hz w hw hzw m).2⟩
  have hlt : -Real.log (κ' i) < -Real.log (Sh i) := neg_lt_neg (Real.log_lt_log hSh hSk)
  refine (ib'.closed hα hε0 (by linarith) (by positivity) hα1 ⟨Oo, fun z hz => ?_, fun z hz => ⟨1 / 2, by norm_num, cvx _ (convex_Ioo _ _) z le_rfl⟩⟩ fun z hz => ?_).mono (le_of_eq ?_)
  · rw [closure_prod_eq, closure_Ioo hlt.ne]
    have h1 := (Real.log_le_iff_le_exp hSh).mpr hz.2.1
    have h2 := (Real.le_log_iff_exp_le hk0).mpr hz.2.2
    exact ⟨⟨by linarith, by linarith⟩, Θcl z hz.1⟩
  · rcases lt_or_ge (Real.exp (-z.1)) (κ i) with h | h
    · obtain ⟨G, ⟨g0, g1, -⟩, -⟩ := hu.bound.1 i
      have hz' : z ∈ {z | a ≤ (centrePolar (τ i) (c i) z).1 ∧ Sh i ≤ Real.exp (-z.1) ∧ Real.exp (-z.1) ≤ κ i} := ⟨hz.1, hz.2.1, h.le⟩
      have h1 : ContinuousWithinAt g _ z := (g1 z hz').continuousWithinAt.congr (fun y hy => (g0 y hy).symm) (g0 z hz').symm
      refine h1.mono_of_mem_nhdsWithin ?_
      have h2 : ∀ᶠ y : ℝ × ℝ in 𝓝 z, Real.exp (-y.1) < κ i := (show Continuous fun y : ℝ × ℝ => Real.exp (-y.1) by fun_prop).continuousAt.eventually (gt_mem_nhds h)
      filter_upwards [nhdsWithin_le_nhds h2, self_mem_nhdsWithin] with y hy hyO
      exact ⟨(memO y hyO).2.2.le, (memO y hyO).1.le, le_of_lt hy⟩
    · refine (hc (P z) hz.1 fun j => ?_).comp cP.continuousWithinAt fun y hy => (memO y hy).2.2.le
      by_cases hj : i = j
      · subst hj; rw [hd z hz.2.2]; linarith
      · linarith [hoth z hz.2.2 j hj, hP'.gap j, hP'.hole_pos j]
  · rw [hε, div_div_eq_mul_div]; ring

/-- **Equivalence of the height norms for different radii.** -/
theorem IsSheetHeight.change_radii (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) ≤ 1) (hM : 0 ≤ M) (hK : 1 ≤ K) (hP : SheetPieces a S τ c Sh κ) (hP' : SheetPieces a S τ c Sh κ') (hκ : ∀ j, 1 / K ≤ κ j) (hκ' : ∀ j, 1 / K ≤ κ' j)
    (hu : IsSheetHeight α δ a S τ c Sh κ u M) (hc : ContinuousToEdge a τ c Sh u) (hS : 0 ≤ S) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    SheetHeightBound α δ a τ c Sh κ' S u (26738688000 * K ^ 4 * M) := by
  have h4 : 1 ≤ K ^ 4 := one_le_pow₀ hK
  have h5 := mul_le_mul_of_nonneg_right h4 hM
  have h6 : M ≤ 26738688000 * K ^ 4 * M := by nlinarith
  obtain ⟨-, -, l, w, h1, h2, h3⟩ := hu.bound
  refine ⟨fun i => (hu.annulus_change hα hα1 hM hK hP hP' hκ hκ' hc hS hδ hδ1 i).mono (le_of_eq (by ring)), (hu.middle_change hα hα1 hM hK hP hP' hκ' hc hS hδ hδ1).mono ?_, l, w, h1.trans h6, h2, h3.mono h6⟩
  nlinarith


end

end Steklov.Realization.Analytic
