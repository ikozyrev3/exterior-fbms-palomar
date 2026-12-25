module

public import SteklovLean.Realization.Analytic.ChartOperator
public import SteklovLean.Realization.Analytic.DoublingEndOperator
public import SteklovLean.Realization.Analytic.SheetConvexPatch
public import SteklovLean.Realization.Analytic.SheetForwardSource

@[expose] public section

/-! **From patches to the sheet.** If two charts `Y`, `Y'` over a sheet with holes are compared on convex patches, of a size comparable to the scale function, with the error
`ε e^{-δt}`, then the difference of the normalized operators maps heights of norm `M` to sources of norm `C ε M`. The constant is a polynomial in the constants of the scale and
in `e^{δ S}`. The patches may be different near the holes, on the compact part and on the end. -/
noncomputable section
open scoped NNReal Topology ContDiff
namespace Steklov.Realization.Analytic
open Holder Neck Set Filter Jets Metric SteklovLean.Realization.Finite
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local instance localInstance_e1e10e8e_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
variable {ι : Type*} {a S : ℝ} {τ c Sh κ : ι → ℝ}

/-- **The comparison of two charts on the patches of a sheet.** At every point there is a size `r`, at most the distance to every centre and at least `ρ/K`, such that on convex
patches of size `r` the operators at the scale `lam r` differ by `ε e^{-δt}`. -/
def SheetChartComparison (α δ a : ℝ) (τ c Sh : ι → ℝ) (lam : ℝ → ℝ) (ρ : ℝ × ℝ → ℝ) (K ε : ℝ) (Y Y' : ℝ × ℝ → ExteriorAmbient) : Prop :=
  ∀ p ∈ openSheet a τ c Sh, ∃ r, IsScaleAt τ c r p ∧ ρ p ≤ K * r ∧ ∀ E : Set (ℝ × ℝ), IsOpen E → Convex ℝ E → E ⊆ ball 0 1 →
    (∀ v ∈ E, patchPoint p.1 p.2 r v ∈ openSheet a τ c Sh) →
    ChartComparison α (lam p.1 * r) (ε * Real.exp (-δ * p.1)) E (fun v => Y (patchPoint p.1 p.2 r v)) fun v => Y' (patchPoint p.1 p.2 r v)

/-- The jets on patches of size `r` on which the distance to the centres is at least `r/2`. -/
theorem IsSheetHeight.patch_bound_half [Finite ι] {α : ℝ≥0} {δ M : ℝ} {u : ℝ × ℝ → ℝ} (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) ≤ 1) (hM : 0 ≤ M) (hP : SheetPieces a S τ c Sh κ)
    (hu : IsSheetHeight α δ a S τ c Sh κ u M) (hS : 0 ≤ S) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) {t θ r : ℝ} {D : Set (ℝ × ℝ)} (hr : 0 < r) (hr1 : r ≤ 1)
    (hD : ∀ v ∈ D, patchPoint t θ r v ∈ openSheet a τ c Sh ∧ ∀ j, r / 2 ≤ holeDist (τ j) (c j) (patchPoint t θ r v)) (m : Fin 6) :
    HB D (hd α) (217600 * M) (patchJet t θ r u m) := by
  have e (v : ℝ × ℝ) : patchPoint t θ (r / 2) ((2 : ℝ) • v) = patchPoint t θ r v := by
    simp only [patchPoint, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    exact Prod.ext (by ring) (by ring)
  have h := hu.patch_bound (t := t) (θ := θ) (r := r / 2) (D := (fun v : ℝ × ℝ => (2 : ℝ) • v) '' D) hα hα1 hM hP hS hδ hδ1 (by linarith) (by linarith)
    (by rintro _ ⟨v, hv, rfl⟩; dsimp only; rw [e]; exact hD v hv) m
  have f (v : ℝ × ℝ) : patchJet t θ r u m v = 2 ^ jetOrder m * patchJet t θ (r / 2) u m ((2 : ℝ) • v) := by
    unfold patchJet
    rw [e, div_pow]
    field_simp
  have h4 : (2 : ℝ) ^ jetOrder m ≤ 4 := by fin_cases m <;> norm_num [jetOrder]
  have h0 : (0 : ℝ) < 2 ^ jetOrder m := by positivity
  refine ⟨fun v hv => ?_, fun v hv w hw => ?_⟩
  · rw [f, abs_mul, abs_of_pos h0]
    exact (mul_le_mul h4 (h.bound _ (mem_image_of_mem _ hv)) (abs_nonneg _) (by norm_num)).trans (by linarith)
  · rw [f, f, ← mul_sub, abs_mul, abs_of_pos h0]
    have h1 := h.incr _ (mem_image_of_mem _ hv) _ (mem_image_of_mem _ hw)
    have h2 : hd (α : ℝ) ((2 : ℝ) • v) ((2 : ℝ) • w) ≤ 2 * hd (α : ℝ) v w := by
      unfold hd
      rw [dist_smul₀, Real.norm_eq_abs, abs_two, Real.mul_rpow zero_le_two dist_nonneg]
      refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg dist_nonneg _)
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hα1
    refine (mul_le_mul h4 (h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))) (abs_nonneg _) (by norm_num)).trans (le_of_eq ?_)
    ring

/-- The operator of a periodic chart on a periodic height is periodic. -/
theorem chartJacobi_periodic {Y : ℝ × ℝ → ExteriorAmbient} {u : ℝ × ℝ → ℝ} (hY : ∀ t θ, Y (t, θ + 2 * Real.pi) = Y (t, θ))
    (hu : ∀ t θ, u (t, θ + 2 * Real.pi) = u (t, θ)) (t θ : ℝ) : chartJacobi Y u (t, θ + 2 * Real.pi) = chartJacobi Y u (t, θ) := by
  have e (v : ℝ × ℝ) : patchPoint 0 (2 * Real.pi) 1 v = (v.1, v.2 + 2 * Real.pi) := by
    simp only [patchPoint, one_mul, zero_add]
    exact Prod.ext rfl (add_comm _ _)
  have h := chartJacobi_patch Y u 0 (2 * Real.pi) one_pos (t, θ)
  have h' := chartJacobi_patch Y u 0 0 one_pos (t, θ)
  have k (m : Fin 6) (v : ℝ × ℝ) : patchJet 0 (2 * Real.pi) 1 u m v = patchJet 0 0 1 u m v := by
    have h1 := partialD_periodic hu
    have h2 (v v' : ℝ × ℝ) := partialD_periodic (g := partialD v u) (h1 v) v'
    have e0 : patchPoint 0 0 1 v = (v.1, v.2) := by simp [patchPoint]
    unfold patchJet
    rw [e, e0]
    congr 1
    fin_cases m
    exacts [hu _ _, h1 _ _ _, h1 _ _ _, h2 _ _ _ _, h2 _ _ _ _, h2 _ _ _ _]
  have e0 (v : ℝ × ℝ) : patchPoint 0 0 1 v = v := by simp [patchPoint]
  simp only [k, e, hY] at h
  simp only [e0] at h'
  rw [← h, ← h']

/-- The constant of the assembly. -/
def patchAssemblyConstant (δ S c0 K Λ : ℝ) : ℝ := 128 * K * (1 + Real.exp (δ * (S + 2 * c0))) * ((4 * (K + Λ)) ^ 2 * 217600)

/-- **From the patches to the sheet.** -/
theorem exists_source_of_charts [Finite ι] (D : SheetSourceData ι a) {Cu Λ K ε M : ℝ} {lam : ℝ → ℝ} {u : ℝ × ℝ → ℝ} {Y Y' : ℝ × ℝ → ExteriorAmbient}
    (ha : 0 ≤ a) (hα : 0 < (D.α : ℝ)) (hα1 : (D.α : ℝ) ≤ 1) (hM : 0 ≤ M) (hS : 0 ≤ S) (hδ : 0 ≤ D.δ) (hδ1 : D.δ ≤ 1) (hc0 : 0 < D.c0) (hK : 1 ≤ K) (hε : 0 ≤ ε)
    (hP : SheetPieces a S D.τ D.c D.Sh κ) (hu : IsSheetHeight D.α D.δ a S D.τ D.c D.Sh κ u M)
    (hρ : IsUpperScale a S D.τ D.c D.Sh Cu Λ fun p => D.ρ (sheetJetPoint a p)) (hρ0 : ∀ P ∈ sheetClosedDomain D.τ D.c D.Sh, 0 < D.ρ P)
    (hρc : ContinuousOn D.ρ (sheetClosedDomain D.τ D.c D.Sh)) (hl : ∀ t, a ≤ t → 0 < lam t)
    (hlam : ∀ t t', a ≤ t → a ≤ t' → |t - t'| ≤ 1 → |lam t - lam t'| ≤ 3 * lam t * |t - t'|)
    (hY : ∀ t θ, Y (t, θ + 2 * Real.pi) = Y (t, θ)) (hY' : ∀ t θ, Y' (t, θ + 2 * Real.pi) = Y' (t, θ))
    (hC : SheetChartComparison D.α D.δ a D.τ D.c D.Sh lam (fun p => D.ρ (sheetJetPoint a p)) K ε Y Y') :
    ∃ q : D.Space, ‖q‖ ≤ patchAssemblyConstant D.δ S D.c0 K Λ * ε * M ∧ ∀ p ∈ openSheet a D.τ D.c D.Sh,
      D.toFun q (sheetJetPoint a p) = (D.ρ (sheetJetPoint a p) * lam p.1) ^ 2 * (chartJacobi Y u p - chartJacobi Y' u p) := by
  have hΛ := hρ.lip_nonneg
  set ρ : ℝ × ℝ → ℝ := fun p => D.ρ (sheetJetPoint a p) with hρd
  set F : ℝ × ℝ → ℝ := fun p => (ρ p * lam p.1) ^ 2 * (chartJacobi Y u p - chartJacobi Y' u p) with hF
  set W := 4 * (K + Λ) with hW
  have W0 : 0 ≤ W := by positivity
  set E := Real.exp (D.δ * (S + 2 * D.c0)) with hE
  have E0 : 0 < E := Real.exp_pos _
  set N := W ^ 2 * (ε * (217600 * M)) with hN
  have N0 : 0 ≤ N := by positivity
  -- two points in one convex patch
  have pair {p : ℝ × ℝ} (hp : p ∈ openSheet a D.τ D.c D.Sh) {r : ℝ} (hr : IsScaleAt D.τ D.c r p) (hρr : ρ p ≤ K * r)
      (hE : ∀ E : Set (ℝ × ℝ), IsOpen E → Convex ℝ E → E ⊆ ball 0 1 → (∀ v ∈ E, patchPoint p.1 p.2 r v ∈ openSheet a D.τ D.c D.Sh) →
        ChartComparison D.α (lam p.1 * r) (ε * Real.exp (-D.δ * p.1)) E (fun v => Y (patchPoint p.1 p.2 r v)) fun v => Y' (patchPoint p.1 p.2 r v))
      {Q : Set (ℝ × ℝ)} (oQ : IsOpen Q) (cQ : Convex ℝ Q) (bQ : Q ⊆ ball p (r / 16)) (sQ : Q ⊆ openSheet a D.τ D.c D.Sh) {y z : ℝ × ℝ} (hy : y ∈ Q) (hz : z ∈ Q) :
      |F y| ≤ N * Real.exp (-D.δ * p.1) ∧ |F y - F z| ≤ 9 * N * Real.exp (-D.δ * p.1) * (dist y z / r) ^ (D.α : ℝ) := by
    have r0 := hr.pos
    have r1 := hr.le_one
    have hlp := hl p.1 hp.1.le
    have hR : 0 < lam p.1 * r := mul_pos hlp r0
    have ex := Real.exp_pos (-D.δ * p.1)
    let ψ : ℝ × ℝ → ℝ × ℝ := fun y => ((y.1 - p.1) / r, (y.2 - p.2) / r)
    have hψ (y : ℝ × ℝ) : patchPoint p.1 p.2 r (ψ y) = y := Prod.ext (by simp only [patchPoint, ψ]; field_simp; ring) (by simp only [patchPoint, ψ]; field_simp; ring)
    let V : Set (ℝ × ℝ) := patchPoint p.1 p.2 r ⁻¹' Q
    have cp : Continuous (patchPoint p.1 p.2 r) := by unfold patchPoint; fun_prop
    have oV : IsOpen V := oQ.preimage cp
    have cV : Convex ℝ V := by
      intro v hv w hw b d hb hd hbd
      have := cQ hv hw hb hd hbd
      change patchPoint p.1 p.2 r (b • v + d • w) ∈ Q
      convert this using 1
      refine Prod.ext ?_ ?_ <;> simp only [patchPoint, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      · linear_combination (-p.1) * hbd
      · linear_combination (-p.2) * hbd
    have pz : patchPoint p.1 p.2 r 0 = p := by simp [patchPoint]
    have bV : V ⊆ ball 0 1 := fun v hv => by
      have h1 := bQ hv
      have h2 := dist_patchPoint (t := p.1) (θ := p.2) r0.le v 0
      rw [pz] at h2
      rw [mem_ball, h2] at h1
      rw [mem_ball]
      nlinarith
    have near {y : ℝ × ℝ} (hy : y ∈ Q) (j) : r / 2 ≤ holeDist (D.τ j) (D.c j) y := by
      have h1 := holeDist_sub_le (D.τ j) (D.c j) p y
      have h2 := bQ hy
      rw [mem_ball, dist_comm] at h2
      linarith [hr.le_dist j]
    have jb (m) := hu.patch_bound_half (t := p.1) (θ := p.2) (D := V) hα hα1 hM hP hS hδ hδ1 r0 r1 (fun v hv => ⟨sQ hv, near hv⟩) m
    obtain ⟨-, -, -, -, main⟩ := hE V oV cV bV fun v hv => sQ hv
    obtain ⟨b1, -⟩ := main (217600 * M) (patchJet p.1 p.2 r u) (by positivity) jb
    simp only [chartJacobi_patch _ u p.1 p.2 r0] at b1
    have hyV : ψ y ∈ V := by change patchPoint _ _ _ _ ∈ Q; rwa [hψ]
    have hzV : ψ z ∈ V := by change patchPoint _ _ _ _ ∈ Q; rwa [hψ]
    have g1 := b1.bound _ hyV
    have g2 := b1.bound _ hzV
    have g3 := b1.incr _ hyV _ hzV
    have hdψ : dist (ψ y) (ψ z) = dist y z / r := by
      have := dist_patchPoint (t := p.1) (θ := p.2) r0.le (ψ y) (ψ z)
      rw [hψ, hψ] at this
      rw [this, mul_div_cancel_left₀ _ r0.ne']
    unfold hd at g3
    rw [hdψ] at g3
    simp only [hψ] at g1 g2 g3
    set X := dist y z / r with hX
    have dyz : dist y z ≤ r / 8 := by
      have h1 := bQ hy
      have h2 := bQ hz
      rw [mem_ball] at h1 h2
      have := dist_triangle_right y z p
      linarith
    have X0 : 0 ≤ X := div_nonneg dist_nonneg r0.le
    have X1 : X ≤ 1 := by rw [hX, div_le_one r0]; linarith
    have XP := le_rpow_of_le_one X0 X1 hα1
    set P := X ^ (D.α : ℝ)
    have P0 : 0 ≤ P := X0.trans XP
    set R := lam p.1 * r with hRd
    let G : ℝ × ℝ → ℝ := fun y => R ^ 2 * chartJacobi Y u y - R ^ 2 * chartJacobi Y' u y
    let w : ℝ × ℝ → ℝ := fun y => ρ y * lam y.1 / R
    have hFG (y) : F y = w y ^ 2 * G y := by
      simp only [F, w, G]
      field_simp
    -- the scale on the patch
    have fst {y z : ℝ × ℝ} : |y.1 - z.1| ≤ dist y z := by rw [← Real.dist_eq]; exact le_max_left _ _
    have lz {y : ℝ × ℝ} (hy : y ∈ Q) : lam y.1 ≤ 4 * lam p.1 := by
      have h1 := bQ hy
      rw [mem_ball, dist_comm] at h1
      have h2 : |p.1 - y.1| ≤ 1 := fst.trans (by linarith)
      have h3 := (abs_le.mp (hlam p.1 y.1 hp.1.le (sQ hy).1.le h2)).1
      nlinarith [abs_nonneg (p.1 - y.1)]
    have rz {y : ℝ × ℝ} (hy : y ∈ Q) : ρ y ≤ (K + Λ) * r := by
      have h1 := bQ hy
      rw [mem_ball] at h1
      have h2 := (abs_le.mp (hρ.lipschitz y (sQ hy) p hp)).2
      have h3 : Λ * dist y p ≤ Λ * r := mul_le_mul_of_nonneg_left (by linarith) hΛ
      change ρ y - ρ p ≤ _ at h2
      linarith
    have rp {y : ℝ × ℝ} (hy : y ∈ Q) : 0 < ρ y := hρ.pos y (sQ hy)
    have wb {y : ℝ × ℝ} (hy : y ∈ Q) : 0 ≤ w y ∧ w y ≤ W := by
      have h1 := hl y.1 (sQ hy).1.le
      refine ⟨div_nonneg (mul_nonneg (rp hy).le h1.le) hR.le, (div_le_iff₀ hR).mpr ?_⟩
      calc _ ≤ (K + Λ) * r * (4 * lam p.1) := mul_le_mul (rz hy) (lz hy) h1.le (by positivity)
        _ = _ := by rw [hW, hRd]; ring
    have wd : |w y - w z| ≤ 4 * W * X := by
      have k1 : |ρ y - ρ z| ≤ Λ * dist y z := hρ.lipschitz y (sQ hy) z (sQ hz)
      have k2 : |lam y.1 - lam z.1| ≤ 12 * lam p.1 * dist y z := by
        refine (hlam y.1 z.1 (sQ hy).1.le (sQ hz).1.le (fst.trans (by linarith))).trans ?_
        exact mul_le_mul (by linarith [lz hy]) fst (abs_nonneg _) (by positivity)
      have e1 : w y - w z = ((ρ y - ρ z) * lam y.1 + ρ z * (lam y.1 - lam z.1)) / R := by simp only [w]; ring
      rw [e1, abs_div, abs_of_pos hR, div_le_iff₀ hR]
      have h1 := hl y.1 (sQ hy).1.le
      have k3 : |(ρ y - ρ z) * lam y.1| ≤ Λ * dist y z * (4 * lam p.1) := by
        rw [abs_mul, abs_of_pos h1]
        exact mul_le_mul k1 (lz hy) h1.le (by positivity)
      have k4 : |ρ z * (lam y.1 - lam z.1)| ≤ (K + Λ) * r * (12 * lam p.1 * dist y z) := by
        rw [abs_mul, abs_of_pos (rp hz)]
        exact mul_le_mul (rz hz) k2 (abs_nonneg _) (by positivity)
      have e2 : 4 * W * X * R = 16 * (K + Λ) * (lam p.1 * dist y z) := by rw [hW, hRd, hX]; field_simp; ring
      rw [e2]
      refine (abs_add_le _ _).trans ((add_le_add k3 k4).trans ?_)
      have q : 0 ≤ lam p.1 * dist y z := by positivity
      have q1 : Λ * (lam p.1 * dist y z) ≤ (K + Λ) * (lam p.1 * dist y z) := mul_le_mul_of_nonneg_right (by linarith) q
      have q2 : (K + Λ) * r * (lam p.1 * dist y z) ≤ (K + Λ) * (lam p.1 * dist y z) :=
        mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by linarith) r1) q
      linarith
    set B := ε * Real.exp (-D.δ * p.1) * (217600 * M) with hB
    have B0 : 0 ≤ B := by positivity
    have NB : N * Real.exp (-D.δ * p.1) = W ^ 2 * B := by rw [hN, hB]; ring
    have sq {y : ℝ × ℝ} (hy : y ∈ Q) : w y ^ 2 ≤ W ^ 2 := pow_le_pow_left₀ (wb hy).1 (wb hy).2 2
    refine ⟨?_, ?_⟩
    · rw [hFG, abs_mul, abs_of_nonneg (sq_nonneg _), NB]
      exact mul_le_mul (sq hy) g1 (abs_nonneg _) (sq_nonneg _)
    · have e1 : F y - F z = w y ^ 2 * (G y - G z) + (w y - w z) * (w y + w z) * G z := by rw [hFG, hFG]; ring
      have k1 : |w y ^ 2 * (G y - G z)| ≤ W ^ 2 * (B * P) := by
        rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
        exact mul_le_mul (sq hy) g3 (abs_nonneg _) (sq_nonneg _)
      have k2 : |(w y - w z) * (w y + w z) * G z| ≤ 4 * W * X * (2 * W) * B := by
        rw [abs_mul, abs_mul, abs_of_nonneg (add_nonneg (wb hy).1 (wb hz).1)]
        exact mul_le_mul (mul_le_mul wd (by linarith [(wb hy).2, (wb hz).2]) (add_nonneg (wb hy).1 (wb hz).1) (by positivity)) g2 (abs_nonneg _) (by positivity)
      have k3 : W ^ 2 * B * X ≤ W ^ 2 * B * P := mul_le_mul_of_nonneg_left XP (by positivity)
      rw [e1, show 9 * N * Real.exp (-D.δ * p.1) * P = 9 * (N * Real.exp (-D.δ * p.1)) * P by ring, NB]
      refine (abs_add_le _ _).trans ((add_le_add k1 k2).trans ?_)
      linarith
  -- the size
  have size (p : ℝ × ℝ) (hp : p ∈ openSheet a D.τ D.c D.Sh) : |F p| ≤ N * Real.exp (-D.δ * p.1) := by
    obtain ⟨r, hr, hρr, hE⟩ := hC p hp
    obtain ⟨x, Q, Q', ⟨o, cv, b, s, h1, h2⟩, -⟩ := exists_convex_patches hP hp hp hr (η := r / 16) (by linarith [hr.pos]) (by linarith) (by rw [dist_self]; linarith [hr.pos])
    exact (pair hp hr hρr hE o cv b s h1 h1).1
  have hNE : N ≤ 128 * K * (1 + E) * N := by
    have : 1 ≤ 128 * K * (1 + E) := by nlinarith
    exact le_mul_of_one_le_left N0 this
  obtain ⟨q, hq1, hq2⟩ := exists_source_of_bounds D (F := F) (N := 128 * K * (1 + E) * N) hα hc0 (by positivity) hP
    (fun t θ => by
      have e : sheetJetPoint a (t, θ + 2 * Real.pi) = sheetJetPoint a (t, θ) := Prod.ext rfl (AddCircle.coe_add_period (2 * Real.pi) θ)
      simp only [hF, hρd]
      rw [e, chartJacobi_periodic hY hu.periodic, chartJacobi_periodic hY' hu.periodic]) hρ0 hρc
    (fun p hp => (size p hp).trans (mul_le_mul_of_nonneg_right hNE (Real.exp_pos _).le))
    (fun p hp p' hp' hd => by
      obtain ⟨r, hr, hρr, hEE⟩ := hC p hp
      have r0 := hr.pos
      have ρ0 : 0 < ρ p := hρ.pos p hp
      have K0 : 0 < K := by linarith
      have ex := Real.exp_pos (-D.δ * p.1)
      change _ ≤ _ * (dist p p' / ρ p) ^ (D.α : ℝ)
      set Z := dist p p' / ρ p with hZ
      have Z0 : 0 ≤ Z := div_nonneg dist_nonneg ρ0.le
      have root {k : ℝ} (hk : 1 ≤ k) : k ^ (D.α : ℝ) ≤ k := by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hk hα1
      have Zα : 0 ≤ Z ^ (D.α : ℝ) := Real.rpow_nonneg Z0 _
      have sc {k y : ℝ} (hk : 1 ≤ k) (hy0 : 0 ≤ y) (hy : y ≤ k * Z) : y ^ (D.α : ℝ) ≤ k * Z ^ (D.α : ℝ) := by
        refine (Real.rpow_le_rpow hy0 hy hα.le).trans ?_
        rw [Real.mul_rpow (by linarith) Z0]
        exact mul_le_mul_of_nonneg_right (root hk) Zα
      by_cases hn : 128 * dist p p' < r
      · -- nearby points
        obtain ⟨x, Q, Q', ⟨o, cv, b, s, h1, h2⟩, ⟨o', cv', b', s', h1', h2'⟩, d1, d2⟩ :=
          exists_convex_patches hP hp hp' hr (η := r / 16) (by linarith) (by linarith) (by linarith)
        have f1 := (pair hp hr hρr hEE o cv b s h1 h2).2
        have f2 := (pair hp hr hρr hEE o' cv' b' s' h1' h2').2
        have t0 {y : ℝ} {k : ℝ} (hk : 0 ≤ k) (hy : y ≤ k * dist p p') : y / r ≤ k * K * Z := by
          rw [div_le_iff₀ r0]
          have h3 : dist p p' = Z * ρ p := (div_mul_cancel₀ _ ρ0.ne').symm
          rw [h3] at hy
          have h4 := mul_le_mul_of_nonneg_left hρr (mul_nonneg hk Z0)
          linarith
        have g1 := sc (by linarith) (div_nonneg dist_nonneg r0.le) (t0 zero_le_two d1)
        have g2 := sc (by linarith) (div_nonneg dist_nonneg r0.le) (t0 (by norm_num) d2)
        have q : 0 ≤ 9 * N * Real.exp (-D.δ * p.1) := by positivity
        refine (abs_sub_le (F p) (F x) (F p')).trans ?_
        rw [abs_sub_comm (F x)]
        have f1' := f1.trans (mul_le_mul_of_nonneg_left g1 q)
        have f2' := f2.trans (mul_le_mul_of_nonneg_left g2 q)
        have q2 : 0 ≤ N * Real.exp (-D.δ * p.1) * K * Z ^ (D.α : ℝ) := by positivity
        have q3 : 0 ≤ E * (N * Real.exp (-D.δ * p.1) * K * Z ^ (D.α : ℝ)) := by positivity
        linarith
      · -- distant points
        push Not at hn
        have z1 : 1 ≤ 128 * K * Z := by
          have h3 : dist p p' = Z * ρ p := (div_mul_cancel₀ _ ρ0.ne').symm
          have h4 : r ≤ 128 * K * Z * r := by
            rw [h3] at hn
            have h4 := mul_le_mul_of_nonneg_left hρr (mul_nonneg (by norm_num : (0 : ℝ) ≤ 128) Z0)
            linarith
          exact le_of_mul_le_mul_right (by linarith) r0
        have z2 := sc (k := 128 * K) (by linarith) zero_le_one z1
        rw [Real.one_rpow] at z2
        have he : Real.exp (-D.δ * p'.1) ≤ E * Real.exp (-D.δ * p.1) := by
          rw [hE, ← Real.exp_add]
          refine Real.exp_le_exp.mpr ?_
          have h5 : p.1 - p'.1 ≤ S + 2 * D.c0 := by
            rcases le_or_gt S p.1 with h | h
            · have h6 : ρ p = 1 := hρ.ends p h
              have h7 : |p.1 - p'.1| ≤ dist p p' := by rw [← Real.dist_eq]; exact le_max_left _ _
              change dist p p' ≤ 2 * D.c0 * ρ p at hd
              rw [h6] at hd
              linarith [(abs_le.mp h7).2]
            · linarith [hp'.1]
          nlinarith
        refine (abs_sub _ _).trans ((add_le_add (size p hp) (size p' hp')).trans ?_)
        have h8 : N * Real.exp (-D.δ * p'.1) ≤ N * (E * Real.exp (-D.δ * p.1)) := mul_le_mul_of_nonneg_left he N0
        have h9 : 0 ≤ (1 + E) * N * Real.exp (-D.δ * p.1) := by positivity
        have h10 := mul_le_mul_of_nonneg_left z2 h9
        linarith)
  refine ⟨q, hq1.trans (le_of_eq ?_), hq2⟩
  rw [hN, patchAssemblyConstant]
  ring


end Steklov.Realization.Analytic
