module

public import SteklovLean.Realization.Analytic.ScaleFamilyTransport
public import SteklovLean.Realization.Analytic.StackingLinks

@[expose] public section

/-! # The scale functions of the stackings for all forces

The scale functions of one stacking, transported to the sheets of the other stackings of the family by `moveInv`, have constants that do not
depend on `τ`. This is `doubling_scale_transport` for the stackings. -/
noncomputable section
open Set Metric Filter Topology Function
open scoped ContDiff NNReal
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.InitialError
namespace SteklovLean.Realization.Assembly
open Steklov.Realization.Analytic Steklov.Realization.Analytic.Neck Steklov.Realization.Analytic.Interface
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
local instance localInstance_d20306ba_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
variable {n : ℕ → ℕ} {m : ℕ}

/-- **The scale functions of one stacking on the sheets of another one.** `e₀` and `K1'` do not depend on `τ` and on the phases. -/
theorem stacking_scale_transport {ρ C Λ0 K1 : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1 / 4) (hC : 1 ≤ C) (hΛ : 0 ≤ Λ0) (hK1 : 1 ≤ K1) (N0 : ℕ) (n : ℕ → ℕ) (m : ℕ) :
    ∃ e₀ K1' : ℝ, 0 < e₀ ∧ 1 ≤ K1' ∧ ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ (v : (i : ℕ) → Fin (n i + 1) → Real.Angle) (x₀ x : StackingFinitePhases n m) (i : Fin (m + 2)),
      let t : Fin 0 ⊕ Fin (stackHoles n m i) → ℝ := sheetTau (d := -(7 / 25)) (β := stackHoles n m i) (fun j : Fin 0 => j.elim0)
      let c : Fin 0 ⊕ Fin (stackHoles n m i) → ℝ := mixAngle (fun j : Fin 0 => j.elim0) (stackAngles v x₀ i)
      MovesApart ρ t c → SmallMove ρ t c (stackSheetShift x₀ x i) 0 → (∀ j, ‖stackShift x₀ x i j‖ ≤ e₀) → ∀ (α : ℝ≥0) (δ : ℝ) κ₀ κ G₀ G,
        let B := stackingSheetBase τ α δ
        let m₀ := stackingSheetMarks v x₀ i κ₀ G₀
        let m₁ := stackingSheetMarks v x i κ G
        ∀ (K r1 : Unit → ℝ) (𝔯₀ : FilledCylinder (filledDoublingA (-(7 / 25))) → ℝ), IsReferenceScaleFamily (fun _ : Unit => (B.sheet m₀).T) B.R C Λ0 K1 (25 / 7) N0 K r1 (fun _ => 𝔯₀) →
          let 𝔯 : FilledCylinder (filledDoublingA (-(7 / 25))) → ℝ := fun p => 𝔯₀ (cylinderMap (filledDoublingA (-(7 / 25))) (moveInv ρ t c (stackSheetShift x₀ x i) 0) p)
          (∀ p ∈ sheetClosedDomain (sheetTau m₁.tF) (mixAngle m₁.θF m₁.θH) (sheetHole B.R m₁.tF), 0 ≤ 𝔯 p) ∧
            ∃ K' r1' : Unit → ℝ, IsReferenceScaleFamily (fun _ : Unit => (B.sheet m₁).T) B.R (4 * C) (4 * Λ0) K1' (25 / 7) (N0 + 10) K' r1' (fun _ => 𝔯) := by
  obtain ⟨C₀, s₀, -, hs₀, inv⟩ := exists_inverse_sheetMap (α := 0) (by simp) hρ (by linarith) (by linarith [Real.pi_gt_three])
  let X : ℝ := 25 / 7
  have hX : (1 : ℝ) ≤ X := by norm_num [X]
  let E := 3 * Real.exp 12
  have hE : 0 < E := by positivity
  let M := K1 + 4 * C * (2 * K1 + 2 / ρ) + C * E
  have hM : 1 ≤ M := by
    have : 0 ≤ 4 * C * (2 * K1 + 2 / ρ) + C * E := by positivity
    change 1 ≤ K1 + 4 * C * (2 * K1 + 2 / ρ) + C * E
    linarith
  let l := N0 + 10
  have hXl : 1 ≤ X ^ l := one_le_pow₀ hX
  let N : ℝ := ∑ i, (stackHoles n m i : ℝ)
  have hN : 0 ≤ N := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  let e₀ := min s₀ (1 / 4) / (N + 1)
  have he₀ : 0 < e₀ := div_pos (lt_min hs₀ (by norm_num)) (by positivity)
  have he₁ : e₀ ≤ 1 / 4 := (div_le_self (le_min hs₀.le (by norm_num)) (by linarith)).trans (min_le_right _ _)
  have hMX : 1 ≤ M * X ^ l := one_le_mul_of_one_le_of_one_le hM hXl
  refine ⟨e₀, M * X ^ l, he₀, hMX, ?_⟩
  filter_upwards [root_log_small (show 0 < 1 / (10 * (M * X ^ l)) by positivity), self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds one_pos)] with τ sml (ht : 0 < τ) (ht1 : τ < 1)
  intro v x₀ x i t c ap sm bd α δ κ₀ κ G₀ G B m₀ m₁ K r1 𝔯₀ fam 𝔯
  have eR : B.R = 5 / 2 * Real.sqrt τ := stackingRadius_abs_log ht ht1
  have pole : FilledPole (-(7 / 25)) := filledPole_stacking
  have hd1 : (-(7 / 25) : ℝ) ≤ 1 / 2 := by norm_num
  have edgeTop : filledDoublingA (-(7 / 25)) + 12 ≤ filledDoublingT (-(7 / 25)) + 12 := by have := pole.log_nonneg hd1; unfold filledDoublingT; linarith
  let Δ := stackSheetShift x₀ x i
  have hr := fam.r1_pos ()
  let s := min (r1 () / 2) (ρ / 2)
  have hs : 0 < s := lt_min (by positivity) (by positivity)
  have eΔ (j) : ‖Δ (.inr j)‖ ≤ e₀ := bd j
  have eN : (stackHoles n m i : ℝ) ≤ N := Finset.single_le_sum (f := fun i => (stackHoles n m i : ℝ)) (fun _ _ => Nat.cast_nonneg _) (Finset.mem_univ i)
  have sum : ∑ j, (‖Δ j‖ + |(0 : Fin 0 ⊕ Fin (stackHoles n m i) → ℝ) j|) ≤ min s₀ (1 / 4) := by
    simp only [Pi.zero_apply, abs_zero, add_zero]
    rw [Fintype.sum_sum_type, Finset.univ_eq_empty, Finset.sum_empty, zero_add]
    refine (Finset.sum_le_card_nsmul _ _ e₀ fun j _ => eΔ j).trans ?_
    rw [nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
    calc (stackHoles n m i : ℝ) * e₀ ≤ (N + 1) * e₀ := mul_le_mul_of_nonneg_right (by linarith) he₀.le
      _ = _ := mul_div_cancel₀ _ (by positivity)
  have each : ∀ (j : Fin 0 ⊕ Fin (stackHoles n m i)), ‖Δ j‖ ≤ 1 / 4 := fun j => match j with
    | .inr j => (eΔ j).trans he₁
    | .inl j => j.elim0
  have t0 : ∀ (j : Fin 0 ⊕ Fin (stackHoles n m i)), t j = filledDoublingA (-(7 / 25)) := fun j => match j with
    | .inr _ => rfl
    | .inl j => j.elim0
  have ed : EdgeMoves (filledDoublingA (-(7 / 25))) ρ t Δ := fun j => match j with
    | .inr _ => .inl ⟨rfl, rfl⟩
    | .inl j => j.elim0
  have mov : MovedSheet (filledDoublingA (-(7 / 25))) (filledDoublingT (-(7 / 25)) + 12) ρ t c Δ 0 := ⟨sm, ap, ed, (sum.trans (min_le_right _ _)).trans (by norm_num), fun j => by rw [t0]; linarith⟩
  have H := inv mov (sum.trans (min_le_left _ _))
  have eτ : ∀ (j : Fin 0 ⊕ Fin (stackHoles n m i)), sheetTau m₁.tF j = t j + (Δ j).1 := fun j => match j with
    | .inr _ => (add_zero _).symm
    | .inl j => j.elim0
  have ec : ∀ (j : Fin 0 ⊕ Fin (stackHoles n m i)), ((mixAngle m₁.θF m₁.θH j : ℝ) : Real.Angle) = ((c j + (Δ j).2 : ℝ) : Real.Angle) := fun j => match j with
    | .inr j => (stackShift_angle v x₀ x i j).symm
    | .inl j => j.elim0
  have hole : ∀ (j : Fin 0 ⊕ Fin (stackHoles n m i)), sheetHole B.R m₀.tF j = sheetHole B.R m₁.tF j := fun j => match j with
    | .inr _ => rfl
    | .inl j => j.elim0
  have tc := transported_constants (E := E) hK1 (fam.K_le ()) hr (fam.r1_inv_le ()) hρ hC hE.le hX
  have sR : 4 * B.R ≤ s := by
    have h4 : 4 * B.R * s⁻¹ ≤ 1 := by
      have h5 := sml.1
      rw [le_div_iff₀ (by positivity)] at h5
      calc 4 * B.R * s⁻¹ ≤ 4 * B.R * (M * X ^ l) := mul_le_mul_of_nonneg_left tc.1 (by linarith [B.pos])
        _ = Real.sqrt τ * (10 * (M * X ^ l)) := by rw [eR]; ring
        _ ≤ 1 := h5
    rwa [← div_eq_mul_inv, div_le_one hs] at h4
  have R0 := B.pos
  have hs1 : s ≤ r1 () / 2 := min_le_left _ _
  have hs2 : s ≤ ρ / 2 := min_le_right _ _
  have ce (j) : (fun p => centreDist (a := filledDoublingA (-(7 / 25))) (sheetTau m₁.tF j) (mixAngle m₁.θF m₁.θH j) p) = fun p => centreDist (t j + (Δ j).1) (c j + (Δ j).2) p := by
    funext p
    unfold centreDist
    rw [eτ j]
    exact congrArg (fun x : AddCircle (2 * Real.pi) => √((p.1.val - (t j + (Δ j).1)) ^ 2 + ‖p.2 - x‖ ^ 2)) (ec j)
  have res := H.pull_scale_moveInv (Sh := sheetHole B.R m₀.tF) (Sh' := sheetHole B.R m₁.tF) (𝔯 := 𝔯₀) (s := s) (Lm := E * X ^ 10) (fun j => by rw [hole j]; simp)
    (fun j => (m₁.hole_le B j).trans (by linarith)) (fam.scale ()) pole.le hd1 sm ap hρ hρ1 each (fun j => by simp)
    (fun j => rfl) (fun j => rfl) (fun j => by rw [← eτ j]; exact match j with | .inr _ => le_rfl | .inl j => j.elim0) (fun j => (t0 j).ge) (fun j => by rw [t0]; linarith) hC (fam.one_le_K ()) hΛ hs hs2 (by linarith) (by linarith) (fam.r1_le ())
    (fun j => by linarith [m₀.hole_le B j]) fun t h1 h2 => (filledDoublingScale_truncated_bound pole hd1 h1 h2).2.trans_eq (by rw [abs_neg, abs_of_pos (by norm_num)]; norm_num [X, E])
  have one : IsPregluingSheetScale (-(7 / 25)) (sheetTau m₁.tF) (mixAngle m₁.θF m₁.θH) (sheetHole B.R m₁.tF) (filledDoublingT (-(7 / 25)) + 12) (4 * C) (max (K ()) (max (4 * C / s) (C * (E * X ^ 10)))) s (4 * Λ0) 𝔯 := by
    refine ⟨fun j p hp hj => ?_, res.ends, fun p hp hj => res.between p hp fun j => (hj j).trans_eq (congrFun (ce j) p), fun p q hp hq => res.lipschitz p q (fun j => (hp j).trans_eq (congrFun (ce j) p)) fun j => (hq j).trans_eq (congrFun (ce j) q)⟩
    have h1 := res.near j p (fun i => (hp i).trans_eq (congrFun (ce i) p)) ((congrFun (ce j) p).symm.trans_le hj)
    rw [← congrFun (ce j) p] at h1
    rw [← eτ j] at h1
    exact h1
  have K0 : 1 ≤ max (K ()) (max (4 * C / s) (C * (E * X ^ 10))) := (fam.one_le_K ()).trans (le_max_left _ _)
  have y1 : 1 ≤ (1 + |Real.log B.R|) ^ l := one_le_pow₀ (by linarith [abs_nonneg (Real.log B.R)])
  refine ⟨fun p hp => (one.pos pole.le hd1 (by linarith) (by linarith) (B.sheet m₁).hole_pos hp).le, fun _ => max (K ()) (max (4 * C / s) (C * (E * X ^ 10))), fun _ => s,
    ⟨fun _ => K0, fun _ => hs, fun _ => by linarith, fun _ => tc.2.trans (le_mul_of_one_le_right (by linarith) y1), fun _ => fam.d_le (), fun _ => tc.2.trans (le_mul_of_one_le_right (by linarith) hXl), fun _ => tc.1.trans (le_mul_of_one_le_right (by linarith) hXl), fun _ => one⟩⟩


end SteklovLean.Realization.Assembly
