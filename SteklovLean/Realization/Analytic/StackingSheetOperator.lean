module

public import SteklovLean.Realization.Analytic.DoublingEndOperator

@[expose] public section

/-! **prop:operator on the sheets and the ends of the stacking.** The base is the critical catenoid with `c = 4/5`, the height of the sheet `k` is a field with logarithmic poles
at the marks of the sheet, with radial growth `O(τ |log τ|)` and weights `O(τ)`. -/
noncomputable section
open Set Metric Filter Topology
open scoped ContDiff
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.AnnulusGraph SteklovLean.Realization.Finite.StackOuter
open SteklovLean.Realization.Finite.BridgeScale
namespace Steklov.Realization.Analytic.Jets
set_option backward.isDefEq.respectTransparency false
local notation "T₀" => Real.artanh (4 / 5 : ℝ)

/-- `annulus_sheet_operator` in terms of `ChartComparison`. -/
theorem annulus_sheet_comparison : ∃ ε₀ C : ℝ, 0 < ε₀ ∧ 0 ≤ C ∧ ∀ (α c t θ r κ : ℝ) (h : ℝ × ℝ → ℝ) (D : Set (ℝ × ℝ)), IsOpen D → Convex ℝ D →
    D ⊆ ball 0 1 → 1 / 2 ≤ c → c < 1 → Real.artanh c ≤ t → (∀ v ∈ D, Real.artanh c ≤ t + r * v.1) → 0 ≤ α → α ≤ 1 → 0 < r → r ≤ 1 → 0 < κ → κ ≤ ε₀ * r →
    C3Bound D κ h → ChartComparison α (annulusRadius c t * r) (C * (κ / r)) D (fun v => (patchPhase c t θ r v).1) fun v => endpoint (patchPhase c t θ r v, h v) := by
  obtain ⟨ε₀, C, h1, h2, main⟩ := annulus_sheet_operator
  refine ⟨ε₀, C, h1, h2, fun α c t θ r κ h D hD hDc hDb hc hc1 ht hreg hα hα1 hr hr1 hκ hκr hh => ?_⟩
  have res (M : ℝ) (u : Fin 6 → ℝ × ℝ → ℝ) (hM : 0 ≤ M) (hu : ∀ m, HB D (hd α) M (u m)) :=
    main α c t θ r κ M h D u hD hDc hDb hc hc1 ht hreg hα hα1 hr hr1 hκ hκr hM hh hu
  have z0 (m : Fin 6) : HB D (hd α) 0 ((fun _ _ => 0 : Fin 6 → ℝ × ℝ → ℝ) m) := ⟨fun _ _ => by simp, fun _ _ _ _ => by simp⟩
  obtain ⟨a1, a2, a3, a4, -, -⟩ := res 0 _ le_rfl z0
  exact ⟨a1, a2, a3, a4, fun M u hM hu => (res M u hM hu).2.2.2.2⟩

/-- The comparison of a sheet of the stacking with the critical catenoid. `v` are the marks of the sheet and `u` is its height. First part: patches of size `r ≤ ρ` at
distance `ρ` from the marks, below the height `t = 5`. Second part: unit patches on the end `t ≥ T₀ + 1`, with the weight `e^{δ t}`. -/
def StackSheetComparison {J : Type} (τ α δ ε₀ C : ℝ) (v : J → ℝ) (u : stackCylinder → ℝ) : Prop :=
  (∀ (ρ r t θ : ℝ) (D : Set (ℝ × ℝ)), IsOpen D → Convex ℝ D → D ⊆ ball 0 1 → 0 < ρ → ρ ≤ 1 → 0 < r → r ≤ ρ → τ * |Real.log τ| * (1 + |Real.log ρ|) ≤ ε₀ * r → T₀ ≤ t → t ≤ 5 →
    (∀ x ∈ D, (t + r * x.1, θ + r * x.2) ∈ wallRegion v ρ) →
    ChartComparison α (annulusRadius (4 / 5) t * r) (C * (τ * |Real.log τ| * (1 + |Real.log ρ|) / r)) D (fun x => annulusPosition (4 / 5) (t + r * x.1) (θ + r * x.2))
      fun x => outerSheet (4 / 5) u (cylinderPoint T₀ (t + r * x.1, θ + r * x.2))) ∧
  ∀ (t θ : ℝ) (D : Set (ℝ × ℝ)), IsOpen D → Convex ℝ D → D ⊆ ball 0 1 → T₀ ≤ t → (∀ x ∈ D, T₀ + 1 ≤ t + x.1) →
    ChartComparison α (annulusRadius (4 / 5) t) (C * (τ * |Real.log τ|) * Real.exp (-(δ * t))) D (fun x => annulusPosition (4 / 5) (t + x.1) (θ + x.2))
      fun x => outerSheet (4 / 5) u (cylinderPoint T₀ (t + x.1, θ + x.2))

/-- The derivatives of a height on a patch of size `r ≤ ρ`. -/
theorem wall_height_bound : ∃ K : ℝ, 0 < K ∧ ∀ {J : Type} [Fintype J] (b : ℝ) (v w : J → ℝ) (ρ r t θ S : ℝ) (D : Set (ℝ × ℝ)), 0 < ρ → ρ ≤ 1 → 0 < r → r ≤ ρ →
    (∀ x ∈ D, (t + r * x.1, θ + r * x.2) ∈ wallRegion v ρ ∧ t + r * x.1 ≤ S) →
    C3Bound D (K * (|b| * (1 + S) + ∑ j, |w j|) * (1 + |Real.log ρ|)) fun x => wallField b v w (t + r * x.1, θ + r * x.2) := by
  choose M hM jets using wallField_jets
  let K := ∑ n ∈ Finset.range 4, M n
  have K0 : 0 < K := Finset.sum_pos (fun n _ => hM n) ⟨0, by simp⟩
  have CK (n : ℕ) (hn : n ≤ 3) : M n ≤ K := Finset.single_le_sum (f := M) (fun n _ => (hM n).le) (Finset.mem_range.mpr (by omega))
  refine ⟨3 * K, by positivity, ?_⟩
  intro J _ b v w ρ r t θ S D hρ hρ1 hr hrρ hreg
  let f := wallField b v w
  let g : ℝ × ℝ → ℝ := fun y => f ((t, θ) + y)
  have cg (x) (hx : x ∈ D) : ContDiffAt ℝ 3 g (r • x) :=
    ContDiffAt.comp (r • x) (g := f) (f := fun y => (t, θ) + y) ((jets 0 b v w hρ hρ1 _ (hreg x hx).1).1.of_le (by simp)) (contDiffAt_const.add contDiffAt_id)
  refine ⟨fun x hx => (ContDiffAt.comp x (g := g) (f := fun v => r • v) (cg x hx) (contDiffAt_id.const_smul r)).contDiffWithinAt, fun n hn x hx => ?_⟩
  obtain ⟨hw, hS⟩ := hreg x hx
  have j := (jets n b v w hρ hρ1 _ hw).2
  have e2 : iteratedFDeriv ℝ n g (r • x) = iteratedFDeriv ℝ n f ((t, θ) + r • x) := iteratedFDeriv_comp_add_left n (t, θ) (r • x)
  have s0 : 0 ≤ ∑ j, |w j| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have t0 : 0 ≤ t + r * x.1 := wall_pos.trans hw.1
  have m : |b| * (1 + (t + r * x.1)) + ∑ j, |w j| ≤ |b| * (1 + S) + ∑ j, |w j| := by gcongr
  have m0 : 0 ≤ |b| * (1 + (t + r * x.1)) + ∑ j, |w j| := by positivity
  have hs : ρ ^ n * sharp ρ n = 3 + |Real.log ρ| := by unfold sharp; field_simp
  have s1 : 0 ≤ sharp ρ n := by unfold sharp; positivity
  change ‖iteratedFDeriv ℝ n (fun x => g (r • x)) x‖ ≤ _
  calc _ ≤ r ^ n * ‖iteratedFDeriv ℝ n g (r • x)‖ := dilate_jet_apply g x hr n
    _ ≤ ρ ^ n * (M n * (|b| * (1 + (t + r * x.1)) + ∑ j, |w j|) * sharp ρ n) := by
      rw [e2]; exact mul_le_mul (pow_le_pow_left₀ hr.le hrρ n) j (norm_nonneg _) (by positivity)
    _ = M n * (|b| * (1 + (t + r * x.1)) + ∑ j, |w j|) * (3 + |Real.log ρ|) := by rw [← hs]; ring
    _ ≤ K * (|b| * (1 + S) + ∑ j, |w j|) * (3 * (1 + |Real.log ρ|)) := by
      refine mul_le_mul (mul_le_mul (CK n hn) m m0 K0.le) (by linarith [abs_nonneg (Real.log ρ)]) (by positivity) (mul_nonneg K0.le (m0.trans m))
    _ = _ := by ring

theorem stack_scale : neckScale (4 / 5) = 12 / 25 := by unfold neckScale; rw [sqrt_wall]; norm_num

/-- **prop:operator on the sheets of the stacking**, for every height with growth `|b| ≤ L τ |log τ|` and weights `∑ |w| ≤ L τ`. -/
theorem wall_sheet_comparison {L α δ : ℝ} (hL : 0 < L) (hα : 0 ≤ α) (hα1 : α ≤ 1) (hδ0 : 0 ≤ δ) (hδ : δ < 1) :
    ∃ ε₀ C : ℝ, 0 < ε₀ ∧ 0 < C ∧ ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ {J : Type} [Fintype J] (b : ℝ) (v w : J → ℝ) (u : stackCylinder → ℝ), |b| ≤ L * (τ * |Real.log τ|) → ∑ j, |w j| ≤ L * τ →
      (∀ r : ℝ, 0 < r → ∀ (x : ℝ × ℝ) (hx : x ∈ wallRegion v r), u (⟨x.1, hx.1⟩, (x.2 : AddCircle (2 * Real.pi))) = wallField b v w x) →
      StackSheetComparison τ α δ ε₀ C v u := by
  obtain ⟨ε₁, C₁, h1, hC₁, sheet⟩ := annulus_sheet_comparison
  obtain ⟨ε₂, C₂, h2, hC₂, fin⟩ := annulus_end_operator
  obtain ⟨K, hK, height⟩ := wall_height_bound
  obtain ⟨B, hB, weight⟩ := weight_bound 1 hδ
  let E := K * (8 * L)
  have hE : 0 < E := by positivity
  let G := K * (3 * L) * (8 * B)
  have hG : 0 < G := by positivity
  refine ⟨ε₁ / E, C₁ * E * Real.exp 4 + C₂ * G, by positivity, by positivity, ?_⟩
  have lim : Tendsto (fun τ : ℝ => τ * |Real.log τ|) (𝓝[>] 0) (𝓝 0) := by
    have h := (tendsto_log_mul_rpow_nhdsGT_zero one_pos).abs
    simp only [Real.rpow_one, abs_zero] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with τ ht
    rw [abs_mul, abs_of_pos (show 0 < τ from ht), mul_comm]
  filter_upwards [lim.eventually_le_const (show 0 < ε₁ / E by positivity), lim.eventually_le_const (show 0 < ε₂ / G by positivity), self_mem_nhdsWithin,
    Real.tendsto_log_nhdsGT_zero.eventually_le_atBot (-1)] with τ s1 s2 ht hl
  change 0 < τ at ht
  have l1 : 1 ≤ |Real.log τ| := by rw [abs_of_nonpos (by linarith)]; linarith
  let σ := τ * |Real.log τ|
  have σ0 : 0 < σ := by positivity
  have τσ : τ ≤ σ := le_mul_of_one_le_right ht.le l1
  intro J _ b v w u hb hw hu
  have hw' : ∑ j, |w j| ≤ L * σ := hw.trans (mul_le_mul_of_nonneg_left τσ hL.le)
  have value (ρ : ℝ) (hρ : 0 < ρ) (x : ℝ × ℝ) (hx : x ∈ wallRegion v ρ) : outerSheet (4 / 5) u (cylinderPoint T₀ x) = endpoint (normalPhase (4 / 5) x, wallField b v w x) := by
    rw [cylinderPoint_eq hx.1]
    exact outerSheet_planar u (wallField b v w) x hx.1 (hu ρ hρ x hx)
  -- the sheets
  have part1 : ∀ (ρ r t θ : ℝ) (D : Set (ℝ × ℝ)), IsOpen D → Convex ℝ D → D ⊆ ball 0 1 → 0 < ρ → ρ ≤ 1 → 0 < r → r ≤ ρ → σ * (1 + |Real.log ρ|) ≤ ε₁ / E * r → T₀ ≤ t → t ≤ 5 →
      (∀ x ∈ D, (t + r * x.1, θ + r * x.2) ∈ wallRegion v ρ) →
      ChartComparison α (annulusRadius (4 / 5) t * r) (C₁ * E * (σ * (1 + |Real.log ρ|) / r)) D (fun x => annulusPosition (4 / 5) (t + r * x.1) (θ + r * x.2))
        fun x => outerSheet (4 / 5) u (cylinderPoint T₀ (t + r * x.1, θ + r * x.2)) := by
    intro ρ r t θ D hD hDc hDb hρ hρ1 hr hrρ hκ ht0 ht5 hreg
    have top (x) (hx : x ∈ D) : t + r * x.1 ≤ 6 := by
      have h3 : |r * x.1| ≤ 1 := by
        rw [abs_mul, abs_of_pos hr]
        exact (mul_le_mul (hrρ.trans hρ1) ((norm_fst_le x).trans (mem_ball_zero_iff.mp (hDb hx)).le) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
      linarith [(abs_le.mp h3).2]
    have hh := height b v w ρ r t θ 6 D hρ hρ1 hr hrρ fun x hx => ⟨hreg x hx, top x hx⟩
    have le : K * (|b| * (1 + 6) + ∑ j, |w j|) * (1 + |Real.log ρ|) ≤ E * (σ * (1 + |Real.log ρ|)) := by
      have : |b| * (1 + 6) + ∑ j, |w j| ≤ 8 * L * σ := by linarith
      calc _ ≤ K * (8 * L * σ) * (1 + |Real.log ρ|) := by gcongr
        _ = _ := by simp only [E]; ring
    have hκ' : E * (σ * (1 + |Real.log ρ|)) ≤ ε₁ * r := by
      have := mul_le_mul_of_nonneg_left hκ hE.le
      rwa [show E * (ε₁ / E * r) = ε₁ * r by field_simp] at this
    have cmp := sheet α (4 / 5) t θ r (E * (σ * (1 + |Real.log ρ|))) _ D hD hDc hDb (by norm_num) (by norm_num) ht0 (fun x hx => (hreg x hx).1) hα hα1 hr (hrρ.trans hρ1)
      (by positivity) hκ' (hh.mono le)
    refine (cmp.mono (le_of_eq (by ring))).congr hD fun x hx => ?_
    exact value ρ hρ _ (hreg x hx)
  refine ⟨fun ρ r t θ D hD hDc hDb hρ hρ1 hr hrρ hκ ht0 ht5 hreg => (part1 ρ r t θ D hD hDc hDb hρ hρ1 hr hrρ hκ ht0 ht5 hreg).mono ?_, fun t θ D hD hDc hDb ht0 hreg => ?_⟩
  · refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have h3 : C₁ * E ≤ C₁ * E * Real.exp 4 := le_mul_of_one_le_right (by positivity) (Real.one_le_exp (by norm_num))
    have : 0 ≤ C₂ * G := by positivity
    linarith
  have t0 : 0 ≤ t := wall_pos.trans ht0
  have wall (x) (hx : x ∈ D) : (t + 1 * x.1, θ + 1 * x.2) ∈ wallRegion v 1 := by
    refine ⟨by linarith [hreg x hx], fun j => ?_⟩
    have : 0 ≤ angleChord ((-v j + (θ + 1 * x.2) : ℝ) : Real.Angle) := norm_nonneg _
    have := hreg x hx
    change 1 ≤ t + 1 * x.1 - T₀ + _
    linarith
  rcases le_total t 4 with h4 | h4
  · -- the compact part of the end
    have s1' : σ * (1 + |Real.log 1|) ≤ ε₁ / E * 1 := by rw [Real.log_one, abs_zero, add_zero, mul_one, mul_one]; exact s1
    have cmp := part1 1 1 t θ D hD hDc hDb one_pos le_rfl one_pos le_rfl s1' ht0 (by linarith) wall
    simp only [one_mul, mul_one, Real.log_one, abs_zero, add_zero, div_one] at cmp
    refine cmp.mono ?_
    have e1 : 1 ≤ Real.exp 4 * Real.exp (-(δ * t)) := by
      rw [← Real.exp_add]
      refine Real.one_le_exp ?_
      have : δ * t ≤ 1 * t := mul_le_mul_of_nonneg_right hδ.le t0
      linarith
    have e2 := mul_le_mul_of_nonneg_left e1 (by positivity : 0 ≤ C₁ * E * σ)
    have e3 : 0 ≤ C₂ * G * σ * Real.exp (-(δ * t)) := by positivity
    change _ ≤ (C₁ * E * Real.exp 4 + C₂ * G) * σ * Real.exp (-(δ * t))
    linarith
  · -- the far part of the end
    let κ := K * (3 * L) * σ * (1 + t)
    have κ0 : 0 < κ := by positivity
    have s1x (x) (hx : x ∈ D) : |x.1| ≤ 1 := (norm_fst_le x).trans (mem_ball_zero_iff.mp (hDb hx)).le
    have hh := height b v w 1 1 t θ (t + 1) D one_pos le_rfl one_pos le_rfl fun x hx => ⟨wall x hx, by linarith [(abs_le.mp (s1x x hx)).2]⟩
    have le : K * (|b| * (1 + (t + 1)) + ∑ j, |w j|) * (1 + |Real.log 1|) ≤ κ := by
      rw [Real.log_one, abs_zero, add_zero, mul_one]
      have h5 : |b| * (1 + (t + 1)) ≤ L * σ * (1 + (t + 1)) := mul_le_mul_of_nonneg_right hb (by linarith)
      have h6 : 0 ≤ L * σ * t := by positivity
      have : |b| * (1 + (t + 1)) + ∑ j, |w j| ≤ 3 * L * σ * (1 + t) := by linarith
      calc _ ≤ K * (3 * L * σ * (1 + t)) := mul_le_mul_of_nonneg_left this hK.le
        _ = _ := by simp only [κ]; ring
    have exp_cosh (s : ℝ) : Real.exp s * (6 / 25) ≤ annulusRadius (4 / 5) s := by
      unfold annulusRadius
      rw [stack_scale, Real.cosh_eq]; linarith [Real.exp_pos (-s)]
    have lt : Real.exp t / 8 ≤ annulusRadius (4 / 5) t := by linarith [exp_cosh t, Real.exp_pos t]
    have far (x) (hx : x ∈ D) : 4 ≤ annulusRadius (4 / 5) (t + x.1) := by
      have h5 : Real.exp 3 ≤ Real.exp (t + x.1) := Real.exp_le_exp.mpr (by linarith [(abs_le.mp (s1x x hx)).1])
      have h6 : (17 : ℝ) ≤ Real.exp 3 := by
        have e : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
        rw [e]
        have := pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 3
        norm_num at this ⊢
        linarith
      linarith [exp_cosh (t + x.1)]
    have l0 : 0 < annulusRadius (4 / 5) t := by linarith [Real.exp_pos t]
    have key : κ / annulusRadius (4 / 5) t ≤ G * σ * Real.exp (-(δ * t)) := by
      have w1 := weight t t0
      rw [pow_one] at w1
      have w' : (1 + t) * Real.exp (-t) ≤ B * Real.exp (-(δ * t)) := by
        have := mul_le_mul_of_nonneg_right w1 (Real.exp_pos (-(δ * t))).le
        rwa [mul_assoc _ (Real.exp (δ * t)), ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] at this
      calc κ / annulusRadius (4 / 5) t ≤ κ / (Real.exp t / 8) := div_le_div_of_nonneg_left κ0.le (by positivity) lt
        _ = K * (3 * L) * σ * 8 * ((1 + t) * Real.exp (-t)) := by simp only [κ, Real.exp_neg]; field_simp
        _ ≤ K * (3 * L) * σ * 8 * (B * Real.exp (-(δ * t))) := mul_le_mul_of_nonneg_left w' (by positivity)
        _ = _ := by simp only [G]; ring
    have small : κ ≤ ε₂ * annulusRadius (4 / 5) t := by
      rw [← div_le_iff₀ l0]
      have e1 : Real.exp (-(δ * t)) ≤ 1 := Real.exp_le_one_iff.mpr (by have := mul_nonneg hδ0 t0; linarith)
      calc _ ≤ _ := key
        _ ≤ G * σ := mul_le_of_le_one_right (by positivity) e1
        _ ≤ G * (ε₂ / G) := mul_le_mul_of_nonneg_left s2 hG.le
        _ = ε₂ := by field_simp
    have cmp := fin α (4 / 5) t θ κ _ D hD hDc hDb (by norm_num) (by norm_num) (fun x hx => ⟨by linarith [hreg x hx], far x hx⟩) hα hα1 κ0 small (hh.mono le)
    have hC : C₂ * (κ / annulusRadius (4 / 5) t) ≤ (C₁ * E * Real.exp 4 + C₂ * G) * (τ * |Real.log τ|) * Real.exp (-(δ * t)) := by
      have h3 := mul_le_mul_of_nonneg_left key hC₂.le
      have h4 : 0 ≤ C₁ * E * Real.exp 4 * σ * Real.exp (-(δ * t)) := by positivity
      change _ ≤ (C₁ * E * Real.exp 4 + C₂ * G) * σ * Real.exp (-(δ * t))
      linarith
    have res := (cmp.mono hC).congr (Y' := fun x => outerSheet (4 / 5) u (cylinderPoint T₀ (t + 1 * x.1, θ + 1 * x.2))) hD fun x hx => value 1 one_pos _ (wall x hx)
    simpa only [patchPhase, normalPhase, one_mul] using res

/-- **prop:operator on the sheets and the ends of the actual stacking**, with the waists, angles and radial growths of the construction (as in `stacking_sheets`). -/
theorem stacking_sheet_comparison (n : ℕ → ℕ) (m : ℕ) {α δ : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) (hδ0 : 0 ≤ δ) (hδ : δ < 1) :
    ∃ ε₀ C : ℝ, 0 < ε₀ ∧ 0 < C ∧ ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ (v : (i : ℕ) → Fin (n i + 1) → Real.Angle) (q : ℝ) (z : StackingNormalizedHeightInput n m), 0 < q → q ≤ 1 →
      ‖z.2.2‖ < |Real.log τ| → stackingPhysicalNormalizedEndData n m v q τ |Real.log τ| z →
      let β := stackingPhysicalRadialGrowth (m + 2) (fun r => q ^ (r - 1)) (stackingPhysicalHeightOffset n m v z) |Real.log τ|
      let a := stackingPhysicalAngle n m v z
      let s := stackingPhysicalWaist n m v q τ z
      ∀ k ∈ Finset.Icc 1 (m + 2),
        StackSheetComparison τ α δ ε₀ C (markAngle (ell := m + 2) (k := k) a) (stackingSheetField (m + 2) (stackingHeightSourceCount n) a s β k) := by
  let K := ∑ k ∈ Finset.Icc 1 (m + 2), (Fintype.card (stackMarks (m + 2) (stackingHeightSourceCount n) k) : ℝ)
  have hK : 0 ≤ K := Finset.sum_nonneg fun _ _ => by positivity
  let L := 8 * ((m + 2 : ℕ) : ℝ) + K * (stackSize n m * Real.exp 1)
  have hN := stackSize_pos n m
  have hL : 0 < L := by unfold L; positivity
  obtain ⟨ε₀, C, h1, h2, main⟩ := wall_sheet_comparison hL hα hα1 hδ0 hδ
  refine ⟨ε₀, C, h1, h2, ?_⟩
  filter_upwards [main, self_mem_nhdsWithin, Real.tendsto_log_nhdsGT_zero.eventually_le_atBot (-1)] with τ main ht hl
  change 0 < τ at ht
  intro v q z hq hq1 hz data β a s k hk
  have et : Real.exp (-|Real.log τ|) = τ := by rw [abs_of_nonpos (by linarith), neg_neg, Real.exp_log ht]
  obtain ⟨mass, growth⟩ := stack_physical_bounds hq hq1 ht hz et data
  have hb : |β k| ≤ L * (τ * |Real.log τ|) := by
    refine (growth k hk).trans ?_
    have : 0 ≤ K * (stackSize n m * Real.exp 1) * (τ * |Real.log τ|) := by positivity
    simp only [L]; linarith
  have hw : ∑ j, |markWeight (ell := m + 2) (k := k) s j| ≤ L * τ := by
    refine (mark_mass s (A := stackSize n m * (τ * Real.exp 1)) fun j => ?_).trans ?_
    · refine le_trans ?_ (mass j.1.val.val ⟨j.1.2.1, j.1.val.2⟩)
      exact Finset.single_le_sum (f := fun l => |s j.1.val.val l|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j.2)
    · have h : (Fintype.card (stackMarks (m + 2) (stackingHeightSourceCount n) k) : ℝ) ≤ K :=
        Finset.single_le_sum (f := fun k => (Fintype.card (stackMarks (m + 2) (stackingHeightSourceCount n) k) : ℝ)) (fun _ _ => by positivity) hk
      have h' := mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ stackSize n m * (τ * Real.exp 1))
      have : 0 ≤ 8 * ((m + 2 : ℕ) : ℝ) * τ := by positivity
      simp only [L]; linarith
  exact main (β k) (markAngle a) (markWeight s) _ hb hw fun r hr x hx => sheet_wallField a s β hr hx


end Steklov.Realization.Analytic.Jets
