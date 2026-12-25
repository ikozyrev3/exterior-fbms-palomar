module

public import SteklovLean.Realization.Analytic.HeightRadii
public import SteklovLean.Realization.Analytic.MoveMapNorm

@[expose] public section

/-! **prop:operator, lem:continuity: the height norm under the identification of the sheets.** If `u` is a height on the sheet with the moved centres `(τ_j, c_j) + Δ_j` and holes `(1 + μ_j) Sh_j`, then
`u ∘ moveMap` is a height on the original sheet, with norm at most `C K⁸` times the norm of `u`. Near the centres the map is a translation in log-polar coordinates, on the end it is the identity. -/
noncomputable section
open scoped NNReal Topology ContDiff
namespace Steklov.Realization.Analytic
open Holder Neck Set Jets Filter Metric
set_option autoImplicit false
set_option maxHeartbeats 1000000
local instance localInstance_de983db9_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- The `C^{2,α}` norms are invariant under translations. -/
theorem PatchC2Bound.comp_sub {α : ℝ≥0} {D E : Set (ℝ × ℝ)} {g : ℝ × ℝ → ℝ} {M : ℝ} (h : PatchC2Bound α E g M) (v : ℝ × ℝ) (hD : MapsTo (fun z => z - v) D E) :
    PatchC2Bound α D (fun z => g (z - v)) M := by
  obtain ⟨G, ⟨g0, g1, g2, g3⟩, h1, h2⟩ := h
  have d {k : ℝ × ℝ → ℝ} {L : (ℝ × ℝ) →L[ℝ] ℝ} {z : ℝ × ℝ} (hk : HasFDerivWithinAt k L E (z - v)) : HasFDerivWithinAt (fun z => k (z - v)) L D z := by
    have := hk.comp z ((hasFDerivWithinAt_id z D).sub_const v) hD
    rwa [ContinuousLinearMap.comp_id] at this
  refine ⟨fun i z => G i (z - v), ⟨fun z hz => g0 _ (hD hz), fun z hz => d (g1 _ (hD hz)), fun z hz => d (g2 _ (hD hz)), fun z hz => d (g3 _ (hD hz))⟩, fun z hz => h1 _ (hD hz), fun i hi z hz w hw => ?_⟩
  have := h2 i hi _ (hD hz) _ (hD hw)
  rwa [dist_sub_right] at this

section middle
variable {ι : Type*} [Finite ι] {α : ℝ≥0} {a S : ℝ} {τ c Sh κ s : ι → ℝ} {v : ℝ × ℝ → ℝ} {ε B : ℝ}

/-- The open middle part `a < t < S`, at distance `> s j` from the centres. -/
def openMiddle (a S : ℝ) (τ c s : ι → ℝ) : Set (ℝ × ℝ) := (Ioo a S ×ˢ univ) ∩ {p | ∀ j, s j < holeDist (τ j) (c j) p}

/-- **The middle part from interior estimates.** -/
theorem InteriorBound.middle (h : InteriorBound α ε (openMiddle a S τ c s) v B) (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) ≤ 1) (hε : 0 < ε) (hε1 : ε ≤ 1) (hB : 0 ≤ B) (haS : a < S)
    (h1 : ∀ j, Sh j ≤ s j) (h2 : ∀ j, s j < κ j) (hc : ContinuousToEdge a τ c Sh v) : PatchC2Bound α {p | a ≤ p.1 ∧ p.1 ≤ S ∧ ∀ j, κ j ≤ holeDist (τ j) (c j) p} v (2 / ε * B) := by
  have hV : IsOpen {p : ℝ × ℝ | ∀ j, s j < holeDist (τ j) (c j) p} := by
    have : {p : ℝ × ℝ | ∀ j, s j < holeDist (τ j) (c j) p} = ⋂ j, {p | s j < holeDist (τ j) (c j) p} := by ext; simp
    rw [this]
    exact isOpen_iInter_of_finite fun j => isOpen_lt continuous_const (continuous_holeDist _ _)
  have hW : IsOpen (Ioo a S ×ˢ (univ : Set ℝ)) := isOpen_Ioo.prod isOpen_univ
  have DV {p : ℝ × ℝ} (hp : ∀ j, κ j ≤ holeDist (τ j) (c j) p) : ∀ j, s j < holeDist (τ j) (c j) p := fun j => (h2 j).trans_le (hp j)
  refine h.closed hα hε hε1 hB hα1 ⟨hW.inter hV, fun p hp => ?_, fun p hp => ?_⟩ fun p hp => ?_
  · rw [inter_comm]
    refine hV.inter_closure ⟨DV hp.2.2, ?_⟩
    rw [closure_prod_eq, closure_Ioo haS.ne, closure_univ]
    exact ⟨⟨hp.1, hp.2.1⟩, mem_univ _⟩
  · obtain ⟨r, hr, hrV⟩ := Metric.isOpen_iff.mp hV p (DV hp.2.2)
    refine ⟨r, hr, ?_⟩
    rw [inter_assoc, inter_eq_self_of_subset_right hrV]
    exact ((convex_Ioo a S).prod convex_univ).inter (convex_ball p r)
  · exact (hc p hp.1 fun j => (h1 j).trans_lt (DV hp.2.2 j)).mono fun q hq => hq.1.1.1.le
end middle

theorem height_periodic_int {u : ℝ × ℝ → ℝ} (h : ∀ t θ, u (t, θ + 2 * Real.pi) = u (t, θ)) (p : ℝ × ℝ) (n : ℤ) : u (p + (0, 2 * Real.pi * n)) = u p := by
  have h1 : Function.Periodic (fun θ => u (p.1, θ)) (2 * Real.pi) := fun θ => h p.1 θ
  have h2 := h1.int_mul n p.2
  rw [show p + (0, 2 * Real.pi * n) = (p.1, p.2 + n * (2 * Real.pi)) from Prod.ext (add_zero _) (by change p.2 + 2 * Real.pi * n = _; ring)]
  exact h2

/-- **Maps between two sheets that keep the height norms.** `Φ` takes the sheet with centres `(τ, c)` to the sheet with centres `(τ', c')`. Near the centre `j` (radius `r`) it is the
translation by `log m_j` in log-polar coordinates, up to a multiple of `2π` in the angle, on the end `t ≥ S` it is the identity, it keeps the edge `t = a`, and `g ↦ g ∘ Φ` has norm at most `C` in `C^{2,α}` on convex sets. -/
structure SheetMap {ι : Type*} (α : ℝ≥0) (C a S r : ℝ) (τ c τ' c' m : ι → ℝ) (Φ : ℝ × ℝ → ℝ × ℝ) : Prop where
  smooth : ContDiff ℝ 2 Φ
  upper : ∀ p q, dist (Φ p) (Φ q) ≤ 2 * dist p q
  periodic : ∀ p : ℝ × ℝ, Φ (p.1, p.2 + 2 * Real.pi) = Φ p + (0, 2 * Real.pi)
  half : ∀ p : ℝ × ℝ, a ≤ p.1 → a ≤ (Φ p).1
  left : ∀ p : ℝ × ℝ, a < p.1 → a < (Φ p).1
  right : ∀ p : ℝ × ℝ, p.1 < S → (Φ p).1 < S
  ends : ∀ p : ℝ × ℝ, S ≤ p.1 → Φ p = p
  factor : ∀ j, 1 / 2 ≤ m j ∧ m j ≤ 2
  away : ∀ j s p, s ≤ r → s < holeDist (τ j) (c j) p → m j * s < holeDist (τ' j) (c' j) (Φ p)
  polar : ∀ j, ∃ n : ℤ, ∀ z, Real.exp (-z.1) ≤ r → Φ (centrePolar (τ j) (c j) z) = centrePolar (τ' j) (c' j) (z - (Real.log (m j), 0)) + (0, 2 * Real.pi * n)
  comp : ∀ (D E : Set (ℝ × ℝ)) (g : ℝ × ℝ → ℝ) (M : ℝ), 0 ≤ M → Convex ℝ E → MapsTo Φ D E → PatchC2Bound α E g M → PatchC2Bound α D (fun p => g (Φ p)) (C * M)

/-- **The interior estimates of `u ∘ Φ`.** -/
theorem SheetMap.interior {ι : Type*} [Finite ι] {α : ℝ≥0} (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) ≤ 1) {C a S r δ K M : ℝ} {τ c τ' c' m Sh Sh' κ' η : ι → ℝ} {D : ℝ × ℝ → ℝ × ℝ} {u : ℝ × ℝ → ℝ}
    (hC : 0 ≤ C) (h : SheetMap α C a S r τ c τ' c' m D) (hSh : ∀ j, Sh' j = m j * Sh j) (hM : 0 ≤ M) (hK : 1 ≤ K) (hS : 0 ≤ S) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hP' : SheetPieces a S τ' c' Sh' κ') (hu : IsSheetHeight α δ a S τ' c' Sh' κ' u M) (hη1 : ∀ j, 2 * Sh j ≤ η j) (hη2 : ∀ j, η j ≤ r) (hη3 : ∀ j, 1 / K ≤ η j) :
    InteriorBound α (1 / (512 * K)) (openMiddle a S τ c fun j => 3 / 4 * η j) (fun p => u (D p)) (2 * (C * (217600 * 8)) * K ^ 3 * M) := by
  have hK0 : 0 < K := by linarith
  set ε := 1 / (512 * K) with hε
  have hε0 : 0 < ε := by positivity
  have hKi : 1 / K = 512 * ε := by rw [hε]; field_simp
  have ib := hu.interiorBound hα hα1 hM (show 1 ≤ 2 * K by linarith) hP' hS hδ hδ1
  let W : Set (ℝ × ℝ) := Ioo a S ×ˢ univ
  have hW : IsOpen W := isOpen_Ioo.prod isOpen_univ
  have cW : Convex ℝ W := (convex_Ioo a S).prod convex_univ
  have WW {p : ℝ × ℝ} (hp : p ∈ W) : D p ∈ W := ⟨⟨h.left p hp.1.1, h.right p hp.1.2⟩, mem_univ _⟩
  set N := C * (217600 * (2 * K) ^ 3 * M) with hN
  have hN0 : 0 ≤ N := by positivity
  have hNe : 2 * (C * (217600 * 8)) * K ^ 3 * M = 2 * N := by rw [hN]; ring
  -- the estimate near a point
  have loc (p) (hp : p ∈ openMiddle a S τ c fun j => 3 / 4 * η j) : (∀ q ∈ ball p ε ∩ W, ContDiffAt ℝ 2 (fun p => u (D p)) q) ∧ PatchC2Bound α (ball p ε ∩ W) (fun p => u (D p)) N := by
    let E : Set (ℝ × ℝ) := ball (D p) (2 * ε) ∩ W
    have hE : E ⊆ farPart a S τ' c' Sh' (2 * K) := by
      rintro q ⟨hq, hqW⟩
      have hq' : dist (D p) q < 2 * ε := by rw [dist_comm]; exact hq
      have hj (j) : Sh' j < holeDist (τ' j) (c' j) q ∧ 1 / (2 * (2 * K)) ≤ holeDist (τ' j) (c' j) q := by
        have h1 := holeDist_sub_le (τ' j) (c' j) (D p) q
        have h2 : 1 / (2 * (2 * K)) = 128 * ε := by rw [hε]; field_simp; norm_num
        have h3 := h.away j (3 / 4 * η j) p (by have := (show 0 < 1 / K by positivity).trans_le (hη3 j); linarith [hη2 j]) (hp.2 j)
        have h4 := hη3 j
        rw [hKi] at h4
        have h5 := mul_le_mul (h.factor j).1 h4 (by positivity) (by linarith [(h.factor j).1])
        have h6 := mul_le_mul_of_nonneg_left (hη1 j) (show 0 ≤ m j by linarith [(h.factor j).1])
        rw [h2, hSh]
        constructor <;> linarith
      exact ⟨⟨hqW.1.1, fun j => (hj j).1⟩, hqW.1.2, fun j => (hj j).2⟩
    have maps : MapsTo D (ball p ε ∩ W) E := fun q hq => ⟨by
      have h1 := h.upper q p
      have h2 := mem_ball.mp hq.1
      exact mem_ball.mpr (by linarith), WW hq.2⟩
    refine ⟨fun q hq => ?_, ?_⟩
    · exact (hu.regular _ (hE (maps hq)).1).comp q h.smooth.contDiffAt
    · have p1 : PatchC2Bound α E u (217600 * (2 * K) ^ 3 * M) := ib.patch hE fun x hx y hy => by
        have h1 := dist_triangle_right x y (D p)
        have h2 := mem_ball.mp hx.1
        have h3 := mem_ball.mp hy.1
        have h4 : 1 / (32 * (2 * K)) = 8 * ε := by rw [hε]; field_simp; norm_num
        rw [h4]; linarith
      exact h.comp _ E u _ (by positivity) ((convex_ball _ _).inter cW) maps p1
  have jet (p) (hp : p ∈ openMiddle a S τ c fun j => 3 / 4 * η j) (m) : (∀ z ∈ ball p ε ∩ W, |smoothJet (fun p => u (D p)) m z| ≤ 2 * N) ∧
      ∀ z ∈ ball p ε ∩ W, ∀ w ∈ ball p ε ∩ W, |smoothJet (fun p => u (D p)) m z - smoothJet (fun p => u (D p)) m w| ≤ 2 * N * dist z w ^ (α : ℝ) := by
    obtain ⟨r1, r2⟩ := loc p hp
    obtain ⟨G, hG, h1, h2⟩ := r2.full hα1 ((convex_ball _ _).inter cW) hN0
    have e (z) (hz : z ∈ ball p ε ∩ W) : G m z = smoothJet (fun p => u (D p)) m z := hG.eq_smoothJet (isOpen_ball.inter hW).uniqueDiffOn hz (r1 z hz) m
    exact ⟨fun z hz => by rw [← e z hz]; exact h1 z hz m, fun z hz w hw => by rw [← e z hz, ← e w hw]; exact h2 m z hz w hw⟩
  rw [hNe]
  refine ⟨fun p hp => (loc p hp).1 p ⟨mem_ball_self hε0, hp.1⟩, fun p hp m => (jet p hp m).1 p ⟨mem_ball_self hε0, hp.1⟩, fun p hp q hq hd m => ?_⟩
  exact (jet p hp m).2 p ⟨mem_ball_self hε0, hp.1⟩ q ⟨by rw [mem_ball, dist_comm]; exact hd, hq.1⟩

/-- **The height norm of `u ∘ Φ`** on the first sheet is at most `C' K⁸` times the height norm of `u` on the second sheet, with `C'` depending only on the constant `C` of the map. -/
theorem SheetMap.height {ι : Type*} [Finite ι] {α : ℝ≥0} (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) ≤ 1) {C a S r δ K M : ℝ} {τ c τ' c' m Sh Sh' κ κ' : ι → ℝ} {D : ℝ × ℝ → ℝ × ℝ} {u : ℝ × ℝ → ℝ}
    (hC : 0 ≤ C) (h : SheetMap α C a S r τ c τ' c' m D) (hSh : ∀ j, Sh' j = m j * Sh j) (hM : 0 ≤ M) (hK : 1 ≤ K) (hS : 0 ≤ S) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hP : SheetPieces a S τ c Sh κ) (hP' : SheetPieces a S τ' c' Sh' κ') (hκ : ∀ j, 1 / K ≤ κ j) (hκ' : ∀ j, 1 / K ≤ κ' j) (hKr : 1 / K ≤ r) (hShr : ∀ j, 2 * Sh j ≤ r)
    (hu : IsSheetHeight α δ a S τ' c' Sh' κ' u M) (hc : ContinuousToEdge a τ' c' Sh' u) :
    IsSheetHeight α δ a S τ c Sh κ (fun p => u (D p)) (26738688000 * 256 * (1024 * 4 * (2 * (C * (217600 * 8))) * 64 + 26738688000 * 256) * K ^ 8 * M) ∧ ContinuousToEdge a τ c Sh (fun p => u (D p)) := by
  set C₂ := 2 * (C * (217600 * 8)) with hC2
  have hC20 : 0 ≤ C₂ := by positivity
  set C₁ := 1024 * 4 * C₂ * 64 + 26738688000 * 256 with hC1
  have hK0 : 0 < K := by linarith
  have hKi : 0 < 1 / K := by positivity
  have h4K : 1 / (4 * K) = 1 / K / 4 := by field_simp
  have pos (j) : 0 < m j := by linarith [(h.factor j).1]
  -- matching radii of the annuli
  let η : ι → ℝ := fun j => min (min (κ j) r) (κ' j / m j)
  have η1 (j) : η j ≤ κ j := (min_le_left _ _).trans (min_le_left _ _)
  have η2 (j) : η j ≤ r := (min_le_left _ _).trans (min_le_right _ _)
  have η3 (j) : m j * η j ≤ κ' j := by
    have := mul_le_mul_of_nonneg_left (min_le_right (min (κ j) r) (κ' j / m j)) (pos j).le
    rwa [mul_div_cancel₀ _ (pos j).ne'] at this
  have ηl (j) : 1 / K / 2 ≤ η j := by
    refine le_min (le_min (by linarith [hκ j]) (by linarith)) ?_
    rw [le_div_iff₀ (pos j)]
    nlinarith [hκ' j, (h.factor j).2]
  have ηg (j) : 2 * Sh j ≤ η j := by
    refine le_min (le_min (hP.gap j) (hShr j)) ?_
    rw [le_div_iff₀ (pos j)]
    have := hP'.gap j
    rw [hSh] at this
    linarith
  have Pη : SheetPieces a S τ c Sh η := ⟨hP.hole_pos, ηg, fun j => (η1 j).trans (hP.le_one j), fun i j hij p hp => (η1 j).trans_lt (hP.disjoint i j hij p (hp.trans (η1 i))), hP.top, hP.side, hP.left⟩
  have Pη' : SheetPieces a S τ' c' Sh' fun j => m j * η j :=
    ⟨hP'.hole_pos, fun j => by rw [hSh]; nlinarith [ηg j, pos j], fun j => (η3 j).trans (hP'.le_one j), fun i j hij p hp => (η3 j).trans_lt (hP'.disjoint i j hij p (hp.trans (η3 i))), hP'.top, hP'.side, hP'.left⟩
  have l1 (j) : 1 / (4 * K) ≤ η j := by rw [h4K]; linarith [ηl j]
  have l2 (j) : 1 / (4 * K) ≤ m j * η j := by rw [h4K]; nlinarith [ηl j, (h.factor j).1]
  have l3 (j) : 1 / (4 * K) ≤ κ j := by rw [h4K]; linarith [hκ j]
  have l4 (j) : 1 / (4 * K) ≤ κ' j := by rw [h4K]; linarith [hκ' j]
  -- the function on the original sheet
  have holes {p : ℝ × ℝ} (hp : ∀ j, Sh j < holeDist (τ j) (c j) p) (j) : Sh' j < holeDist (τ' j) (c' j) (D p) := by
    rw [hSh]; exact h.away j _ p (by linarith [hShr j, hP.hole_pos j]) (hp j)
  have reg (p) (hp : p ∈ openSheet a τ c Sh) : ContDiffAt ℝ 2 (fun p => u (D p)) p :=
    (hu.regular _ ⟨h.left p hp.1, holes hp.2⟩).comp p h.smooth.contDiffAt
  have per (t θ : ℝ) : u (D (t, θ + 2 * Real.pi)) = u (D (t, θ)) := by
    have := h.periodic (t, θ)
    rw [this, show D (t, θ) + (0, 2 * Real.pi) = ((D (t, θ)).1, (D (t, θ)).2 + 2 * Real.pi) from Prod.ext (add_zero _) rfl, hu.periodic]
  have edge : ContinuousToEdge a τ c Sh fun p => u (D p) := fun p hp hj =>
    (hc (D p) (h.half p hp) (holes hj)).comp h.smooth.continuous.continuousWithinAt fun q hq => h.half q hq
  refine ⟨⟨reg, per, ?_⟩, edge⟩
  -- the norm with the matching radii
  have k4 : 1 ≤ K ^ 4 := one_le_pow₀ hK
  have km : 0 ≤ K ^ 4 * M := by positivity
  have hC₁ : 26738688000 * 256 ≤ C₁ := by rw [hC1]; linarith [show 0 ≤ 1024 * 4 * C₂ * 64 by positivity]
  have hC₂ : 1024 * 4 * C₂ * 64 ≤ C₁ := by rw [hC1]; linarith
  have b1 := hu.change_radii hα hα1 hM (show 1 ≤ 4 * K by linarith) hP' Pη' l4 l2 hc hS hδ hδ1
  have b2 : SheetHeightBound α δ a τ c Sh η S (fun p => u (D p)) (C₁ * K ^ 4 * M) := by
    have big : 26738688000 * (4 * K) ^ 4 * M ≤ C₁ * K ^ 4 * M := by
      have := mul_le_mul_of_nonneg_right hC₁ km
      linarith
    obtain ⟨an, -, l, w, q1, q2, q3⟩ := b1
    refine ⟨fun j => ?_, ?_, l, w, q1.trans big, fun p hp => ?_, q3.mono big⟩
    · obtain ⟨n, hn⟩ := h.polar j
      refine (((an j).comp_sub (Real.log (m j), 0) (D := {z | a ≤ (centrePolar (τ j) (c j) z).1 ∧ Sh j ≤ Real.exp (-z.1) ∧ Real.exp (-z.1) ≤ η j}) fun z hz => ?_).congr fun z hz => ?_).mono big
      · have e1 : Real.exp (-(z - (Real.log (m j), (0 : ℝ))).1) = m j * Real.exp (-z.1) := by
          change Real.exp (-(z.1 - Real.log (m j))) = _
          rw [neg_sub, sub_eq_add_neg, Real.exp_add, Real.exp_log (pos j)]
        refine ⟨?_, ?_, ?_⟩
        · have h1 := h.half _ hz.1
          rw [hn z (hz.2.2.trans (η2 j))] at h1
          exact h1.trans_eq (add_zero _)
        · rw [e1, hSh]; exact mul_le_mul_of_nonneg_left hz.2.1 (pos j).le
        · rw [e1]; exact mul_le_mul_of_nonneg_left hz.2.2 (pos j).le
      · beta_reduce
        rw [hn z (hz.2.2.trans (η2 j)), height_periodic_int hu.periodic]
    · have i1 := h.interior hα hα1 hC hSh hM (show 1 ≤ 4 * K by linarith) hS hδ hδ1 hP' hu ηg η2 l1
      refine (i1.middle hα hα1 (by positivity) (by rw [div_le_one (by positivity)]; linarith) (by positivity) hP.left (fun j => by linarith [ηg j, hP.hole_pos j]) (fun j => by linarith [l1 j, show 0 < 1 / (4 * K) by positivity]) edge).mono ?_
      have := mul_le_mul_of_nonneg_right hC₂ km
      calc _ = 1024 * 4 * C₂ * 64 * (K ^ 4 * M) := by rw [div_div_eq_mul_div]; ring
        _ ≤ _ := this
        _ = _ := by ring
    · beta_reduce
      rw [h.ends p hp]
      exact q2 p hp
  have hv : IsSheetHeight α δ a S τ c Sh η (fun p => u (D p)) (C₁ * K ^ 4 * M) := ⟨reg, per, b2⟩
  have hC₁0 : 0 ≤ C₁ := by positivity
  exact (hv.change_radii hα hα1 (by positivity) (show 1 ≤ 4 * K by linarith) Pη hP l1 l3 edge hS hδ hδ1).mono (le_of_eq (by ring))

/-- Two sheets that are identified by `moveMap`: small displacements, tangential at the edge, in disjoint disks that lie before the end. -/
structure MovedSheet {ι : Type*} [Fintype ι] (a S ρ : ℝ) (τ c : ι → ℝ) (Δ : ι → ℝ × ℝ) (μ : ι → ℝ) : Prop where
  small : SmallMove ρ τ c Δ μ
  apart : MovesApart ρ τ c
  edge : EdgeMoves a ρ τ Δ
  sum_le : ∑ j, (‖Δ j‖ + |μ j|) ≤ 1 / 2
  top : ∀ j, τ j + 2 * ρ ≤ S

section
variable {ι : Type*} [Fintype ι] {a S ρ : ℝ} {τ c Sh κ : ι → ℝ} {Δ : ι → ℝ × ℝ} {μ : ι → ℝ}

theorem MovedSheet.mu_le (h : MovedSheet a S ρ τ c Δ μ) (j : ι) : |μ j| ≤ 1 / 2 :=
  (le_trans (by linarith [norm_nonneg (Δ j)]) (Finset.single_le_sum (f := fun j => ‖Δ j‖ + |μ j|) (fun j _ => by positivity) (Finset.mem_univ j))).trans h.sum_le

theorem MovedSheet.factor (h : MovedSheet a S ρ τ c Δ μ) (j : ι) : 1 / 2 ≤ 1 + μ j ∧ 1 + μ j ≤ 3 / 2 := by
  have := abs_le.mp (h.mu_le j)
  constructor <;> linarith

theorem MovedSheet.end_eq (h : MovedSheet a S ρ τ c Δ μ) (hρ : 0 < ρ) {p : ℝ × ℝ} (hp : S ≤ p.1) : moveMap ρ τ c Δ μ p = p :=
  moveMap_far hρ Δ μ fun j => le_trans (by linarith [h.top j, le_abs_self (p.1 - τ j)]) (abs_height_le_holeDist _ _ _)

theorem MovedSheet.lt_edge (h : MovedSheet a S ρ τ c Δ μ) (hρ : 0 < ρ) {p : ℝ × ℝ} (hp : a < p.1) : a < (moveMap ρ τ c Δ μ p).1 := by
  have h1 := h.small.edge_lower hρ h.edge p
  rw [abs_of_pos (sub_pos.mpr hp)] at h1
  linarith [(abs_le.mp h1).1]

theorem MovedSheet.lt_end (h : MovedSheet a S ρ τ c Δ μ) (hρ : 0 < ρ) {p : ℝ × ℝ} (hp : p.1 < S) : (moveMap ρ τ c Δ μ p).1 < S := by
  have h1 := h.small p (S, p.2)
  have e1 : ‖p - (S, p.2)‖ = |p.1 - S| := by simp [Prod.norm_def]
  have e2 : moveSum ρ τ c Δ μ (S, p.2) = 0 := by
    have := h.end_eq hρ (p := (S, p.2)) le_rfl
    unfold moveMap at this
    exact add_eq_left.mp this
  rw [e1, e2, sub_zero, abs_of_neg (sub_neg.mpr hp)] at h1
  have h2 := (abs_le.mp ((norm_fst_le _).trans h1)).2
  change p.1 + (moveSum ρ τ c Δ μ p).1 < S
  linarith

/-- The distance to a moved centre from below. -/
theorem MovedSheet.lt_holeDist (h : MovedSheet a S ρ τ c Δ μ) (hρ : 0 < ρ) (hπ : 2 * ρ < Real.pi) (j : ι) {r : ℝ} (hr : r ≤ ρ) {p : ℝ × ℝ} (hp : r < holeDist (τ j) (c j) p) :
    (1 + μ j) * r < holeDist (τ j + (Δ j).1) (c j + (Δ j).2) (moveMap ρ τ c Δ μ p) := by
  by_contra hcon
  exact absurd ((h.small.outside hρ hπ h.apart (fun j => by linarith [(h.factor j).1]) (fun j => by nlinarith [(h.factor j).2]) j hr p).mp (not_lt.mp hcon)) (not_le.mpr hp)

/-- **Near a centre the identification is a translation in log-polar coordinates.** -/
theorem MovedSheet.polar (h : MovedSheet a S ρ τ c Δ μ) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (j : ι) {z : ℝ × ℝ} (hz : Real.exp (-z.1) ≤ ρ) :
    moveMap ρ τ c Δ μ (centrePolar (τ j) (c j) z) = centrePolar (τ j + (Δ j).1) (c j + (Δ j).2) (z - (Real.log (1 + μ j), 0)) := by
  have hE := Real.exp_pos (-z.1)
  have hm : 0 < 1 + μ j := by linarith [(h.factor j).1]
  have e1 : Real.exp (-(z.1 - Real.log (1 + μ j))) = (1 + μ j) * Real.exp (-z.1) := by
    rw [neg_sub, sub_eq_add_neg, Real.exp_add, Real.exp_log hm]
  have e2 : wrap ((centrePolar (τ j) (c j) z).2 - c j) = Real.exp (-z.1) * Real.sin z.2 := by
    change wrap (c j + Real.exp (-z.1) * Real.sin z.2 - c j) = _
    rw [add_sub_cancel_left, wrap_of_abs_lt]
    rw [abs_mul, abs_of_pos hE]
    exact ((mul_le_of_le_one_right hE.le (Real.abs_sin_le_one _)).trans (hz.trans hρ1)).trans_lt (by linarith [Real.pi_gt_three])
  rw [moveMap_near hρ Δ μ h.apart j (by rw [holeDist_centrePolar (hz.trans hρ1)]; exact hz)]
  refine Prod.ext ?_ ?_
  · change τ j + Real.exp (-z.1) * Real.cos z.2 + ((Δ j).1 + μ j * (τ j + Real.exp (-z.1) * Real.cos z.2 - τ j)) = τ j + (Δ j).1 + Real.exp (-(z.1 - Real.log (1 + μ j))) * Real.cos (z.2 - 0)
    rw [e1, sub_zero]; ring
  · change c j + Real.exp (-z.1) * Real.sin z.2 + ((Δ j).2 + μ j * wrap ((centrePolar (τ j) (c j) z).2 - c j)) = c j + (Δ j).2 + Real.exp (-(z.1 - Real.log (1 + μ j))) * Real.sin (z.2 - 0)
    rw [e1, e2, sub_zero]; ring
end

/-- **The identification `moveMap` is a map of sheets.** -/
theorem exists_moved_sheetMap {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1) {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hπ : 2 * ρ < Real.pi) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {ι : Type*} [Fintype ι] {a S : ℝ} {τ c : ι → ℝ} {Δ : ι → ℝ × ℝ} {μ : ι → ℝ}, MovedSheet a S ρ τ c Δ μ →
      SheetMap α C a S ρ τ c (fun j => τ j + (Δ j).1) (fun j => c j + (Δ j).2) (fun j => 1 + μ j) (moveMap ρ τ c Δ μ) := by
  obtain ⟨C, hC, comp⟩ := exists_comp_moveMap_bound hα1 hρ hπ
  refine ⟨C, by linarith, fun {ι} _ {a S τ c Δ μ} h => ⟨contDiff_infty.mp (moveMap_contDiff_point hρ hπ τ c Δ μ) 2, fun p q => ?_, moveMap_periodic ρ τ c Δ μ, fun p => (h.small.half_plane hρ h.edge p).mpr,
    fun p => h.lt_edge hρ, fun p => h.lt_end hρ, fun p => h.end_eq hρ, fun j => ⟨(h.factor j).1, (h.factor j).2.trans (by norm_num)⟩, fun j s p hs hp => h.lt_holeDist hρ hπ j hs hp, fun j => ⟨0, fun z hz => by rw [h.polar hρ hρ1 j hz]; simp⟩,
    fun D E g M hM hE hD hg => comp τ c Δ μ h.small (h.sum_le.trans (by norm_num)) D E g M hM hE hD hg⟩⟩
  rw [dist_eq_norm, dist_eq_norm]
  exact (h.small.upper p q).trans (by linarith [norm_nonneg (p - q)])


end Steklov.Realization.Analytic
