module

public import SteklovLean.Realization.Analytic.StackingEdge

@[expose] public section

/-! **prop:operator, the edge conditions of the stacking near a mark.** `stacking_plateau_neumann`: the plateau `B ± gap` satisfies the Neumann condition on the edge, for every middle graph
`B` over a fixed ball. `stacking_sheet_robin`: the sheets satisfy the Robin condition on the edge away from their marks. -/
noncomputable section
open Set Metric Filter Topology Function
open scoped ContDiff
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.AnnulusGraph
open SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.StackOuter SteklovLean.Realization.Finite.InitialError
namespace Steklov.Realization.Analytic.Collar
open Jets
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option autoImplicit false

local notation "Pl" => ℝ × ℝ
local notation "T₀" => Real.artanh (4 / 5 : ℝ)

/-- **The Neumann condition of the plateaus of the stacking.** -/
theorem stacking_plateau_neumann {W : Pl → Pl} {δ : ℝ} (hW : marksInverse W δ) (N : ℕ → ℕ) (M : ℕ) {d : ℝ} (hd : 0 < d) :
    ∃ t₁ : ℝ, 0 < t₁ ∧ ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ (w : (i : ℕ) → Fin (N i + 1) → Real.Angle) (q : ℝ) (z : StackingNormalizedHeightInput N M), 0 < q → q ≤ 1 →
      ‖z.2.2‖ < |Real.log τ| → stackingPhaseMetricSeparated N M w z.2.1 d → stackingPhysicalNormalizedEndData N M w q τ |Real.log τ| z →
      let α := stackingPhysicalRadialGrowth (M + 2) (fun r => q ^ (r - 1)) (stackingPhysicalHeightOffset N M w z) |Real.log τ|
      let a := stackingPhysicalAngle N M w z
      let s := stackingPhysicalWaist N M w q τ z
      let u := stackingSheetField (M + 2) (stackingHeightSourceCount N) a s α
      ∀ i, 0 < i ∧ i < M + 2 → ∀ (j) (ψ : middlePoles (stackingHeightSourceCount N) i → ℝ) (X : Pl → Pl) (B : Pl → ℝ) (t : ℝ), (∀ l, ψ l ∈ Icc (min d 3) (2 * Real.pi - min d 3)) →
        (∀ y ∈ ball (0 : Pl) t, ‖X y‖ < t₁ ∧
          middleSurface W (((stackMiddle a u i j, stackMiddleSlope a u i j), ((α i + α (i + 1)) / 2, (middleWeight s i (M + 2), ψ))), X y) = (y, B y)) →
        (∀ y ∈ ball (0 : Pl) t, ContDiffAt ℝ ∞ B y) → ∀ (sign y : ℝ), y ≠ 0 → |y| < t → |y| < t₁ → edgeNeumann (fun x => B x + sign * gapPlane (stackGap W (M + 2) a s α i j) x) y := by
  have d3 : 0 < min d 3 := lt_min hd (by norm_num)
  have mids (i : Fin (M + 2)) := middle_graph_neumann (J := middlePoles (stackingHeightSourceCount N) i.val) hW d3 (show 2 * Real.pi - min d 3 < 2 * Real.pi by linarith)
  choose ε hε mids using mids
  let κ := Finset.univ.inf' Finset.univ_nonempty ε
  have hκ : 0 < κ := (Finset.lt_inf'_iff _).mpr fun i _ => hε i
  have κε (i : Fin (M + 2)) : κ ≤ ε i := Finset.inf'_le _ (Finset.mem_univ i)
  obtain ⟨rg, hrg, gapN⟩ := stackGap_neumann hW hd
  obtain ⟨Km, rm, hKm, -, small⟩ := stack_middle_graph_small hW N M hd hκ
  have h : Tendsto (fun τ : ℝ => τ) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have lim : Tendsto (fun τ : ℝ => τ * |Real.log τ|) (𝓝[>] 0) (𝓝 0) := by
    have h1 := (tendsto_log_mul_rpow_nhdsGT_zero one_pos).abs
    simp only [Real.rpow_one, abs_zero] at h1
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with τ ht
    rw [abs_mul, abs_of_pos (show 0 < τ from ht), mul_comm]
  refine ⟨min κ rg, lt_min hκ hrg, ?_⟩
  filter_upwards [small, self_mem_nhdsWithin, lim.eventually_lt_const (show 0 < κ / Km by positivity)] with τ small ht lt
  have ht : 0 < τ := ht
  intro w q z hq hq1 hz sep data α a s u i hi j ψ X B t hψ gr sB sign y y0 y1 y2
  obtain ⟨-, -, -, -, -, -, -, -, -, -, ⟨⟨b1, b2, b3, b4⟩, -⟩, -⟩ := small w q z hq hq1 hz sep data i hi j
  have kl : Km * (τ * |Real.log τ|) < κ := by rw [lt_div_iff₀ hKm] at lt; linarith
  have wn : ‖middleWeight s i (M + 2)‖ < κ := ((pi_norm_le_iff_of_nonneg (by positivity)).mpr b4).trans_lt kl
  let I : Fin (M + 2) := ⟨i, hi.2⟩
  have nB : ∀ x : ℝ, |x| < t → fderiv ℝ B (0, x) (1, 0) = 0 :=
    mids I _ _ ((α i + α (i + 1)) / 2) (middleWeight s i (M + 2)) ψ (b1.trans_le (κε I)) (b2.trans_le (κε I)) ((b3.trans_lt kl).trans_le (κε I)) (wn.trans_le (κε I)) hψ
      B X t (fun y hy => ⟨(gr y hy).1.trans_le ((min_le_left _ _).trans (κε I)), (gr y hy).2⟩) sB
  have e1 : edgeNeumann B y := ⟨_, (sB (0, y) (by rw [mem_ball_zero_iff]; simpa [Prod.norm_def] using y1)).of_le (by simp), EventuallyEq.rfl, nB y y1⟩
  exact e1.add ((edgeNeumann.const sign).mul (gapN N M w z s α sep i hi j y y0 (y2.trans_le (min_le_right _ _))))

/-- **The Robin condition of the sheets of the stacking.** -/
theorem stacking_sheet_robin {ell : ℕ} {n : ℕ → ℕ} {k : ℕ} (a : (i : ℕ) → Fin (n i) → Real.Angle) (s : (i : ℕ) → Fin (n i) → ℝ) (β : ℕ → ℝ) {φ : ℝ}
    (sep : ∀ j : stackMarks ell n k, (φ : Real.Angle) ≠ a j.1.val.val j.2) :
    let f := fun t : ℝ => stackingSheetField ell n a s β k (cylinderPoint T₀ (t, φ))
    HasDerivWithinAt f (4 / 5 * f T₀) (Ici T₀) T₀ := by
  intro f
  have e : stackingSheetField ell n a s β k = fun x : stackCylinder => β k * upsilon (4 / 5) x.1 +
      ∑ j : stackMarks ell n k, markWeight s j * boundaryCylinderPoleFieldExtension (4 / 5) (a j.1.val.val j.2) x := by
    funext q
    let g : (i : ℕ) → Fin (n i) → ℝ := fun i j => s i j * boundaryCylinderPoleFieldExtension (4 / 5) (a i j) q
    have h := mark_sum (ell := ell) (k := k) g
    have h' : ∑ j : stackMarks ell n k, markWeight s j * boundaryCylinderPoleFieldExtension (4 / 5) (a j.1.val.val j.2) q =
        ∑ j : stackMarks ell n k, (if j.1.val.val = k then -1 else 1) * g j.1.val.val j.2 := Finset.sum_congr rfl fun j _ => by unfold markWeight; ring
    unfold stackingSheetField stackingInterfaceField
    rw [h', h]
    change β k * upsilon (4 / 5) q.1 + _ - _ = _
    ring
  obtain ⟨F, -, h2, h3⟩ := stack_native_robin (fun j : stackMarks ell n k => a j.1.val.val j.2) (markWeight s) (β k) φ sep
  rw [← e] at h2
  have line : Tendsto (fun t : ℝ => (t, φ)) (𝓝 T₀) (𝓝 (stackTime, φ)) := (continuous_id.prodMk continuous_const).tendsto _
  have ev := line.eventually h2
  have val (t : ℝ) (ht : T₀ ≤ t) (h : ∀ h : stackTime ≤ t, F (t, φ) = stackingSheetField ell n a s β k (stackNativePoint (t, φ) h)) : f t = F (t, φ) := by
    rw [h ht]
    change stackingSheetField ell n a s β k (cylinderPoint T₀ (t, φ)) = _
    rw [cylinderPoint_eq (y := (t, φ)) ht]
    rfl
  have f0 := val T₀ le_rfl ev.self_of_nhds
  rw [f0]
  refine h3.hasDerivWithinAt.congr_of_eventuallyEq ?_ f0
  filter_upwards [mem_nhdsWithin_of_mem_nhds ev, self_mem_nhdsWithin] with t h ht using val t ht h


end Steklov.Realization.Analytic.Collar
