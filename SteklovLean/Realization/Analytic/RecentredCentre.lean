module

public import SteklovLean.Realization.Analytic.OuterGraph
public import SteklovLean.Realization.Analytic.TubeInverse

/-! This module is a part of a module of the full development: only the declarations needed for the main theorem are kept.
A name mentioned in a comment below and not declared in this repository belongs to the full development. -/
@[expose] public section

/-! **prop:operator, the pregluing near a half centre in a recentred frame.** `recentred_centre_height` is the analogue of `centre_height` for the stacking: the frame of the bridge is
recentred by `q`, `|q| ≤ ν`, the plateau differs from the graph of the base by `a`, `|a| ≤ κ`, and the outer sheet has height `F` over the base, `|F| ≤ κ`. The interpolated surface is the
normal graph over the base of a function bounded by `C (κ + ν)` with three derivatives, up to the edge. -/
noncomputable section
open Set Metric Filter Topology Function
open scoped ContDiff
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.BridgeScale
namespace Steklov.Realization.Analytic.Collar
open Jets
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option autoImplicit false

local notation "V" => ℂ × ℝ

/-- The points of the graph of the base over a ring have height zero. -/
theorem base_over_ring (half : Bool) {q r₂ K : ℝ} {M : ℕ → ℝ} (hq : 0 < q) (hr₂ : 0 < r₂) (hM : ∀ n, 0 ≤ M n) (hK : 0 ≤ K) :
    ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ (T G : V → V) (B : ℝ × ℝ → ℝ) (r₁ R : ℝ), TubeBounds half T q M → TubeInverse half T G r₁ r₂ → MapsTo (fun y => (T y).1) (tube half q) (side half) →
      (∀ y ∈ tube half q, ‖T y‖ ≤ 2 * ‖y‖) → ContDiffOn ℝ ∞ (pull B) (side half ∩ ball 0 q) →
      (∀ j ≤ 5, ∀ x ∈ side half ∩ ball 0 q, ‖iteratedFDerivWithin ℝ j (pull B) (side half ∩ ball 0 q) x‖ ≤ K) →
      (∀ x : ℂ, (x, (0 : ℝ)) ∈ tube half (q / 4) → (T (x, 0)).2 = pull B (T (x, 0)).1) → 0 < R → R ≤ ρ₀ → ∀ w ∈ unitRing half, (G (R • w, pull B (R • w))).2 = 0 := by
  obtain ⟨ρ₁, C₁, hρ₁, hC₁, outer⟩ := outer_graph_height half hq hM hK
  let m := min ρ₁ 1
  have hm : 0 < m := lt_min hρ₁ one_pos
  let ρ₀ := min (min (ρ₁ / 2) (1 / 2)) (min (q / 32) (r₂ / 8))
  refine ⟨ρ₀, by positivity, ?_⟩
  intro T G B r₁ R hT' hG mT' nT sB bB zB hR hRρ w hw
  have l1 : ρ₀ ≤ ρ₁ / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have l6 : ρ₀ ≤ 1 / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have l3 : ρ₀ ≤ q / 32 := (min_le_right _ _).trans (min_le_left _ _)
  have l4 : ρ₀ ≤ r₂ / 8 := (min_le_right _ _).trans (min_le_right _ _)
  have zero_norm (x : ℂ) : ‖((x, 0) : V)‖ = ‖x‖ := by rw [Prod.norm_def, norm_zero]; exact max_eq_left (norm_nonneg _)
  have w1 := hw.2.1
  have w2 := hw.2.2
  have hR₂ : 0 < ‖w‖ * R := by have : 0 < ‖w‖ := by linarith
                               positivity
  have R₂1 : ‖w‖ * R ≤ 2 * R := mul_le_mul_of_nonneg_right w2.le hR.le
  have m1 : m ≤ 1 := min_le_right _ _
  have m2 : m ≤ ρ₁ := min_le_left _ _
  let κ₂ := ‖w‖ * R * m
  have hκ₂ : 0 < κ₂ := by positivity
  have k1 : κ₂ ≤ m := mul_le_of_le_one_left hm.le (by linarith)
  have k2 : κ₂ ^ 2 ≤ ρ₁ * (‖w‖ * R) := by
    calc κ₂ ^ 2 = κ₂ * m * (‖w‖ * R) := by simp only [κ₂]; ring
      _ ≤ ρ₁ * (‖w‖ * R) := mul_le_mul_of_nonneg_right ((mul_le_of_le_one_left hm.le (k1.trans m1)).trans m2) hR₂.le
  obtain ⟨ξ, H, -, h2, -⟩ := outer T (pull B) (fun _ => 0) (‖w‖ * R) κ₂ hT' mT' nT sB bB zB hR₂ (by linarith) hκ₂ (k1.trans m2) k2 contDiffOn_const fun j _ y _ => by
    rw [iteratedFDerivWithin_fun_zero]; simp only [Pi.zero_apply, norm_zero]; exact hκ₂.le
  let p : ℂ := ‖w‖⁻¹ • w
  have np : ‖p‖ = 1 := by simp only [p]; rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (by linarith)]
  have hp : p ∈ midRing half := ⟨by simp only [p]; rw [Complex.real_smul]; exact side_smul (by positivity) hw.1, by rw [np]; norm_num, by rw [np]; norm_num⟩
  have ep : (‖w‖ * R) • p = R • w := by simp only [p]; rw [smul_smul]; congr 1; field_simp
  obtain ⟨u1, -, u3, -⟩ := h2 p hp
  rw [ep] at u3
  have nx : ‖(‖w‖ * R) • (p + ξ p)‖ < 4 * R := by
    rw [norm_smul, Real.norm_of_nonneg hR₂.le]
    calc _ < ‖w‖ * R * 2 := mul_lt_mul_of_pos_left u1.2.2 hR₂
      _ ≤ _ := by linarith
  have sx : (‖w‖ * R) • (p + ξ p) ∈ side half := by rw [Complex.real_smul]; exact side_smul hR₂.le u1.1
  have t1 : (((‖w‖ * R) • (p + ξ p), 0) : V) ∈ tube half (q / 4) := ⟨⟨sx, mem_univ _⟩, mem_ball_zero_iff.mpr (by rw [zero_norm]; linarith)⟩
  have t2 : (((‖w‖ * R) • (p + ξ p), 0) : V) ∈ tube half r₂ := ⟨⟨sx, mem_univ _⟩, mem_ball_zero_iff.mpr (by rw [zero_norm]; linarith)⟩
  have e1 := zB _ t1
  have e2 : T ((‖w‖ * R) • (p + ξ p), 0) = (R • w, pull B (R • w)) := by
    have f1 : (T ((‖w‖ * R) • (p + ξ p), 0)).1 = R • w := congrArg Prod.fst u3
    rw [f1] at e1
    exact Prod.ext f1 e1
  rw [← e2, (hG.left _ t2).2.1]


end Steklov.Realization.Analytic.Collar
