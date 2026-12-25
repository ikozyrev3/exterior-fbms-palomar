module

public import SteklovLean.Realization.Analytic.MovedCharts
public import SteklovLean.Realization.Analytic.SourceTransport

@[expose] public section

/-! **lem:continuity: the scale function on the sheets for different forces.** The scale function of def:pregluing is a choice. If `Φ` identifies a sheet with the sheet of the force `0`, and `𝔯` is a scale function there, then `𝔯 ∘ Φ`
is a scale function on the first sheet, with constants that are changed by fixed factors (`SheetMap.pull_scale`). With this choice the weight `𝔯²` of the sources is the same for all forces after the identification. -/
noncomputable section
open scoped NNReal Topology ContDiff
namespace Steklov.Realization.Analytic
open Holder Neck Set Filter Jets Metric Interface SteklovLean.Realization.Finite
set_option autoImplicit false
set_option maxHeartbeats 1000000
local instance localInstance_4b15f7dc_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

theorem scale_le_two_mul {d s t : ℝ} (hd0 : FilledRange d) (hd : d ≤ 1 / 2) (hs : filledDoublingA d ≤ s) (ht : filledDoublingA d ≤ t) (h : |s - t| ≤ 1 / 2) : filledDoublingScale d s ≤ 2 * filledDoublingScale d t := by
  have e : Real.exp (1 / 2) ≤ 2 := by
    have h1 := Real.exp_one_lt_d9
    have h2 : Real.exp (1 / 2) * Real.exp (1 / 2) = Real.exp 1 := by rw [← Real.exp_add]; norm_num
    nlinarith [Real.exp_pos (1 / 2)]
  have h1 := scale_mono hd0 hd hs (by linarith [(abs_le.mp h).2] : s ≤ t + 1 / 2)
  have h2 := scale_add_le hd0 hd t (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have h3 := mul_le_mul_of_nonneg_right e (filledDoublingScale_pos_all hd0 hd t).le
  linarith

section
variable {ι : Type*} {α : ℝ≥0} {a C S r : ℝ} {τ c τ' c' m : ι → ℝ} {Φ : ℝ × ℝ → ℝ × ℝ}

/-- The distance to a centre is at least that of the image, up to the factor. -/
theorem SheetMap.away_le (H : SheetMap α C a S r τ c τ' c' m Φ) {j : ι} {s : ℝ} {x : ℝ × ℝ} (hs : s ≤ r) (hx : s ≤ holeDist (τ j) (c j) x) : m j * s ≤ holeDist (τ' j) (c' j) (Φ x) := by
  by_contra hcon
  have hf : 0 < m j := by linarith [(H.factor j).1]
  have h1 := (div_lt_iff₀' hf).mpr (not_le.mp hcon)
  have h2 := H.away j _ x (h1.le.trans hs) (h1.trans_le hx)
  rw [mul_div_cancel₀ _ hf.ne'] at h2
  exact lt_irrefl _ h2
end

/-- **The pulled back scale function.** `s` is the new radius of the disks around the centres. -/
theorem SheetMap.pull_scale {ι : Type*} {α : ℝ≥0} {d S C₀ r s C K r1 Λ0 Lm : ℝ} {τ c τ' c' m Sh Sh' : ι → ℝ} {Φ : ℝ × ℝ → ℝ × ℝ} {𝔯 : FilledCylinder (filledDoublingA d) → ℝ}
    (H : SheetMap α C₀ (filledDoublingA d) S r τ c τ' c' m Φ) (hSh : ∀ j, Sh' j = m j * Sh j) (hr : ∀ j, Sh j ≤ r) (h : IsPregluingSheetScale d τ' c' Sh' S C K r1 Λ0 𝔯) (hd0 : FilledRange d) (hd : d ≤ 1 / 2)
    (shift : ∀ x : ℝ × ℝ, |(Φ x).1 - x.1| ≤ 1 / 2) (cen : ∀ j, |τ' j - τ j| ≤ 1 / 2) (near : ∀ j x, holeDist (τ j) (c j) x ≤ s → holeDist (τ' j) (c' j) (Φ x) ≤ 2 * holeDist (τ j) (c j) x)
    (hτ : ∀ j, filledDoublingA d ≤ τ j) (hτ' : ∀ j, filledDoublingA d ≤ τ' j) (hτS : ∀ j, τ' j ≤ S) (hC : 1 ≤ C) (hK : 1 ≤ K) (hΛ : 0 ≤ Λ0) (hs : 0 < s) (hsr : s ≤ r) (hs1 : 2 * s ≤ r1) (hr1 : r1 ≤ 1) (hole : ∀ j, 2 * Sh' j ≤ s)
    (hL : ∀ t, filledDoublingA d ≤ t → t ≤ S → filledDoublingScale d t ≤ Lm) :
    IsPregluingSheetScale d τ c Sh S (4 * C) (max K (max (4 * C / s) (C * Lm))) s (4 * Λ0) fun p => 𝔯 (cylinderMap (filledDoublingA d) Φ p) := by
  have hC0 : 0 < C := by linarith
  have pos (t : ℝ) := filledDoublingScale_pos_all hd0 hd t
  have cl (x : ℝ × ℝ) (hx : ∀ j, Sh j ≤ holeDist (τ j) (c j) x) := H.closed hSh hr hx
  refine ⟨fun j p hp hj => ?_, fun p hp => ?_, fun p hp hj => ?_, fun p q hp hq => ?_⟩
  · obtain ⟨x, -, hx, -, rfl, -, -⟩ := exists_lifts p p
    have hx' := H.half x hx
    simp only [centreDist_sheetJetPoint _ _ hx] at hp hj ⊢
    have n1 := near j x hj
    have n2 := H.away_le (hj.trans hsr) (le_refl (holeDist (τ j) (c j) x))
    obtain ⟨g1, g2, g3⟩ := h.near j (sheetJetPoint (filledDoublingA d) (Φ x)) (fun i => by rw [centreDist_sheetJetPoint _ _ hx']; exact cl x hp i) (by rw [centreDist_sheetJetPoint _ _ hx']; linarith)
    rw [centreDist_sheetJetPoint _ _ hx'] at g2 g3
    rw [sheetJetPoint_fst hx'] at g1
    rw [H.cylinderMap_apply hx, sheetJetPoint_fst hx]
    have D0 : 0 ≤ holeDist (τ j) (c j) x := Real.sqrt_nonneg _
    have n3 : 1 / 2 * holeDist (τ j) (c j) x ≤ holeDist (τ' j) (c' j) (Φ x) := (mul_le_mul_of_nonneg_right (H.factor j).1 D0).trans n2
    have l1 := scale_le_two_mul hd0 hd (hτ j) (hτ' j) (by rw [abs_sub_comm]; exact cen j)
    have l2 := scale_le_two_mul hd0 hd (hτ' j) (hτ j) (cen j)
    refine ⟨?_, le_trans ?_ g2, g3.trans ?_⟩
    · by_contra hcon
      rw [H.ends x (not_le.mp hcon).le] at g1
      exact hcon g1
    · rw [mul_inv, mul_comm (4 : ℝ)⁻¹, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have := mul_le_mul l1 (show holeDist (τ j) (c j) x ≤ 2 * holeDist (τ' j) (c' j) (Φ x) by linarith) D0 (by linarith [pos (τ' j)])
      linarith
    · have := mul_le_mul l2 n1 (Real.sqrt_nonneg _) (by linarith [pos (τ j)])
      have := mul_le_mul_of_nonneg_left this hC0.le
      linarith
  · obtain ⟨x, -, hx, -, rfl, -, -⟩ := exists_lifts p p
    rw [sheetJetPoint_fst hx] at hp
    rw [H.cylinderMap_apply hx, H.ends x hp]
    exact h.ends _ (by rwa [sheetJetPoint_fst hx])
  · obtain ⟨x, -, hx, -, rfl, -, -⟩ := exists_lifts p p
    have hx' := H.half x hx
    rw [sheetJetPoint_fst hx] at hp
    simp only [centreDist_sheetJetPoint _ _ hx] at hj
    rw [H.cylinderMap_apply hx]
    have q1 : (Φ x).1 ≤ S := by
      rcases hp.lt_or_eq with h1 | h1
      · exact (H.right x h1).le
      · rw [H.ends x h1.ge]; exact hp
    have q2 (i) : s / 2 ≤ holeDist (τ' i) (c' i) (Φ x) := by
      have := H.away_le hsr (hj i)
      nlinarith [(H.factor i).1]
    have m1 : K ≤ max K (max (4 * C / s) (C * Lm)) := le_max_left _ _
    have m2 : 4 * C / s ≤ max K (max (4 * C / s) (C * Lm)) := (le_max_left _ _).trans (le_max_right _ _)
    have m3 : C * Lm ≤ max K (max (4 * C / s) (C * Lm)) := (le_max_right _ _).trans (le_max_right _ _)
    by_cases hall : ∀ i, r1 ≤ holeDist (τ' i) (c' i) (Φ x)
    · obtain ⟨g1, g2⟩ := h.between (sheetJetPoint (filledDoublingA d) (Φ x)) (by rwa [sheetJetPoint_fst hx']) fun i => by rw [centreDist_sheetJetPoint _ _ hx']; exact hall i
      exact ⟨(inv_anti₀ (by linarith) m1).trans g1, g2.trans m1⟩
    · push Not at hall
      obtain ⟨i, hi⟩ := hall
      obtain ⟨-, g2, g3⟩ := h.near i (sheetJetPoint (filledDoublingA d) (Φ x)) (fun k => by rw [centreDist_sheetJetPoint _ _ hx']; linarith [q2 k, hole k]) (by rw [centreDist_sheetJetPoint _ _ hx']; exact hi.le)
      rw [centreDist_sheetJetPoint _ _ hx'] at g2 g3
      have l0 := filledDoublingScale_ge_half hd0 hd (hτ' i)
      have l1 := hL _ (hτ' i) (hτS i)
      constructor
      · refine (inv_anti₀ (by positivity) m2).trans (le_trans ?_ g2)
        have : 1 / 2 * (s / 2) ≤ filledDoublingScale d (τ' i) * holeDist (τ' i) (c' i) (Φ x) := mul_le_mul l0 (q2 i) (by positivity) (pos _).le
        calc (4 * C / s)⁻¹ = C⁻¹ * (1 / 2 * (s / 2)) := by field_simp; norm_num
          _ ≤ _ := mul_le_mul_of_nonneg_left this (by positivity)
      · refine (g3.trans (mul_le_mul_of_nonneg_left ?_ hC0.le)).trans m3
        exact (mul_le_of_le_one_right (pos _).le (hi.le.trans hr1)).trans l1
  · obtain ⟨x, y, hx, hy, rfl, rfl, hxy⟩ := exists_lifts p q
    have hx' := H.half x hx
    have hy' := H.half y hy
    simp only [centreDist_sheetJetPoint _ _ hx] at hp
    simp only [centreDist_sheetJetPoint _ _ hy] at hq
    rw [H.cylinderMap_apply hx, H.cylinderMap_apply hy]
    refine (h.lipschitz _ _ (fun i => by rw [centreDist_sheetJetPoint _ _ hx']; exact cl x hp i) fun i => by rw [centreDist_sheetJetPoint _ _ hy']; exact cl y hq i).trans ?_
    rw [sheetJetPoint_fst hx', sheetJetPoint_fst hy', sheetJetPoint_fst hx, sheetJetPoint_fst hy, ← hxy]
    have d1 := (sheetJetPoint_dist hx' hy').trans (H.upper x y)
    have l1 := scale_le_two_mul hd0 hd hx' hx (shift x)
    have l2 := scale_le_two_mul hd0 hd hy' hy (shift y)
    have l3 : max (filledDoublingScale d (Φ x).1) (filledDoublingScale d (Φ y).1) ≤ 2 * max (filledDoublingScale d x.1) (filledDoublingScale d y.1) :=
      max_le (l1.trans (by linarith [le_max_left (filledDoublingScale d x.1) (filledDoublingScale d y.1)])) (l2.trans (by linarith [le_max_right (filledDoublingScale d x.1) (filledDoublingScale d y.1)]))
    have M0 : 0 ≤ max (filledDoublingScale d x.1) (filledDoublingScale d y.1) := (pos _).le.trans (le_max_left _ _)
    calc _ ≤ Λ0 * (2 * max (filledDoublingScale d x.1) (filledDoublingScale d y.1)) * (2 * dist x y) := mul_le_mul (mul_le_mul_of_nonneg_left l3 hΛ) d1 dist_nonneg (by positivity)
      _ = _ := by ring

section
variable {ι : Type*} [Fintype ι] {ρ : ℝ} {τ c : ι → ℝ} {Δ : ι → ℝ × ℝ} {μ : ι → ℝ}

/-- The points are displaced by at most `ρ + max |Δ_j|`. -/
theorem SmallMove.displacement_le (h : SmallMove ρ τ c Δ μ) (hρ : 0 < ρ) (ha : MovesApart ρ τ c) {e : ℝ} (he : 0 ≤ e) (hΔ : ∀ j, ‖Δ j‖ ≤ e) (p : ℝ × ℝ) : ‖moveMap ρ τ c Δ μ p - p‖ ≤ ρ + e := by
  by_cases hp : ∀ j, 2 * ρ ≤ holeDist (τ j) (c j) p
  · rw [moveMap_far hρ Δ μ hp, sub_self, norm_zero]
    positivity
  · push Not at hp
    obtain ⟨j, hj⟩ := hp
    let q : ℝ × ℝ := (τ j, p.2 - wrap (p.2 - c j))
    have hc : centred (τ j) (c j) q = 0 := by
      have hn : p.2 - c j - wrap (p.2 - c j) = 2 * Real.pi * round ((p.2 - c j) / (2 * Real.pi)) := by unfold wrap; ring
      refine Prod.ext (sub_self _) ?_
      change wrap (p.2 - wrap (p.2 - c j) - c j) = 0
      rw [show p.2 - wrap (p.2 - c j) - c j = 0 + 2 * Real.pi * round ((p.2 - c j) / (2 * Real.pi)) by linarith, wrap_add_int]
      exact wrap_of_abs_lt (by simpa using Real.pi_pos)
    have hq : holeDist (τ j) (c j) q = 0 := by
      change √((centred (τ j) (c j) q).1 ^ 2 + (centred (τ j) (c j) q).2 ^ 2) = 0
      rw [hc]; simp
    have e1 : moveSum ρ τ c Δ μ q = Δ j := by
      have := moveMap_near hρ Δ μ ha j (hq.trans_le hρ.le)
      rw [hc, smul_zero, add_zero] at this
      exact add_left_cancel this
    have h1 := h p q
    rw [e1] at h1
    have h2 : ‖p - q‖ ≤ 2 * ρ := by
      have a1 : |p.1 - τ j| ≤ holeDist (τ j) (c j) p := Real.abs_le_sqrt (by nlinarith [sq_nonneg (wrap (p.2 - c j))])
      have a2 : |wrap (p.2 - c j)| ≤ holeDist (τ j) (c j) p := Real.abs_le_sqrt (by nlinarith [sq_nonneg (p.1 - τ j)])
      refine max_le (a1.trans hj.le) ?_
      change |p.2 - (p.2 - wrap (p.2 - c j))| ≤ _
      rw [sub_sub_cancel]
      exact a2.trans hj.le
    have e2 : moveMap ρ τ c Δ μ p - p = moveSum ρ τ c Δ μ p := add_sub_cancel_left _ _
    rw [e2]
    linarith [norm_sub_norm_le (moveSum ρ τ c Δ μ p) (Δ j), hΔ j]
end

/-- **The scale function of a moved sheet**: `𝔯 ∘ moveInv` is a scale function on the moved sheet. -/
theorem SheetMap.pull_scale_moveInv {ι : Type*} [Fintype ι] {α : ℝ≥0} {d S C₀ ρ r s C K r1 Λ0 Lm : ℝ} {τ c τ' c' m Sh Sh' : ι → ℝ} {Δ : ι → ℝ × ℝ} {μ : ι → ℝ} {𝔯 : FilledCylinder (filledDoublingA d) → ℝ}
    (H : SheetMap α C₀ (filledDoublingA d) S r τ' c' τ c m (moveInv ρ τ c Δ μ)) (hSh : ∀ j, Sh j = m j * Sh' j) (hr : ∀ j, Sh' j ≤ r) (h : IsPregluingSheetScale d τ c Sh S C K r1 Λ0 𝔯) (hd0 : FilledRange d) (hd : d ≤ 1 / 2)
    (sm : SmallMove ρ τ c Δ μ) (ha : MovesApart ρ τ c) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1 / 4) (hΔ : ∀ j, ‖Δ j‖ ≤ 1 / 4) (hμ : ∀ j, |μ j| ≤ 1 / 2) (eτ : ∀ j, τ' j = τ j + (Δ j).1) (ec : ∀ j, ((c' j : ℝ) : Real.Angle) = ((c j + (Δ j).2 : ℝ) : Real.Angle))
    (hτ : ∀ j, filledDoublingA d ≤ τ' j) (hτ' : ∀ j, filledDoublingA d ≤ τ j) (hτS : ∀ j, τ j ≤ S) (hC : 1 ≤ C) (hK : 1 ≤ K) (hΛ : 0 ≤ Λ0) (hs : 0 < s) (hsr : s ≤ r) (hsρ : 2 * s ≤ ρ) (hs1 : 2 * s ≤ r1) (hr1 : r1 ≤ 1) (hole : ∀ j, 2 * Sh j ≤ s)
    (hL : ∀ t, filledDoublingA d ≤ t → t ≤ S → filledDoublingScale d t ≤ Lm) :
    IsPregluingSheetScale d τ' c' Sh' S (4 * C) (max K (max (4 * C / s) (C * Lm))) s (4 * Λ0) fun p => 𝔯 (cylinderMap (filledDoublingA d) (moveInv ρ τ c Δ μ) p) := by
  have hπ := Real.pi_gt_three
  have pos (j) : 1 / 2 ≤ 1 + μ j ∧ 1 + μ j ≤ 3 / 2 := by have := abs_le.mp (hμ j); constructor <;> linarith
  refine H.pull_scale hSh hr h hd0 hd (fun x => ?_) (fun j => ?_) (fun j x hx => ?_) hτ hτ' hτS hC hK hΛ hs hsr hs1 hr1 hole hL
  · have h1 := (norm_fst_le _).trans (sm.displacement_le hρ ha (by norm_num) hΔ (moveInv ρ τ c Δ μ x))
    rw [sm.map_inv] at h1
    rw [abs_sub_comm]
    exact h1.trans (by linarith)
  · rw [eτ, abs_sub_comm, add_sub_cancel_left]
    exact ((norm_fst_le _).trans (hΔ j)).trans (by norm_num)
  · have p0 : 0 < 1 + μ j := by linarith [(pos j).1]
    set u := holeDist (τ' j) (c' j) x with hu
    have u0 : 0 ≤ u := Real.sqrt_nonneg _
    have e1 : holeDist (τ j + (Δ j).1) (c j + (Δ j).2) (moveMap ρ τ c Δ μ (moveInv ρ τ c Δ μ x)) = u := by rw [sm.map_inv, ← eτ, hu]; exact holeDist_congr_angle (ec j).symm x
    have e2 : (1 + μ j)⁻¹ * u ≤ 2 * u := mul_le_mul_of_nonneg_right (by rw [inv_le_comm₀ p0 (by norm_num)]; linarith [(pos j).1]) u0
    exact ((sm.outside hρ (by linarith) ha (fun j => by linarith [(pos j).1]) (fun j => by nlinarith [(pos j).2]) j (r := (1 + μ j)⁻¹ * u) (by linarith) (moveInv ρ τ c Δ μ x)).mp (by rw [e1, mul_inv_cancel_left₀ p0.ne'])).trans e2


end Steklov.Realization.Analytic
