module

public import SteklovLean.Realization.Analytic.ReferenceSheetPerturbation

@[expose] public section

/-! **From patches to the sheet, for a function.** If `G` satisfies on convex patches of size `r` around every point `p` of a sheet with holes the bound `‖(λ r)² G‖ ≤ B e^{-δt}` in `C^{0,α}`, then `(ρ λ)² G` is a source
of norm at most `C B`. For the difference of two chart operators this is `exists_source_of_charts`; the proof is the same. Here it is used for the nonlinear remainder, which is not linear in the height. -/
noncomputable section
open scoped NNReal Topology ContDiff
namespace Steklov.Realization.Nonlinear
open Analytic Analytic.Holder Analytic.Neck Set Filter Analytic.Jets Metric SteklovLean.Realization.Finite
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
local instance localInstance_9df3c4da_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

section
variable {ι : Type*} {a S : ℝ} {τ c Sh κ : ι → ℝ}

/-- **The bound of a function on the patches of a sheet**: at every point there is a size `r`, at most the distance to every centre and at least `ρ/K`, such that `(λ r)² G` is bounded by `B e^{-δt}` in `C^{0,α}`
on convex patches of size `r` at distance at least `r/2` from the centres. -/
def SheetPatchBound (α δ a : ℝ) (τ c Sh : ι → ℝ) (lam : ℝ → ℝ) (ρ : ℝ × ℝ → ℝ) (K B : ℝ) (G : ℝ × ℝ → ℝ) : Prop :=
  ∀ p ∈ openSheet a τ c Sh, ∃ r, IsScaleAt τ c r p ∧ ρ p ≤ K * r ∧ ∀ E : Set (ℝ × ℝ), IsOpen E → Convex ℝ E → E ⊆ ball 0 1 →
    (∀ v ∈ E, patchPoint p.1 p.2 r v ∈ openSheet a τ c Sh ∧ ∀ j, r / 2 ≤ holeDist (τ j) (c j) (patchPoint p.1 p.2 r v)) →
    HB E (hd α) (B * Real.exp (-δ * p.1)) fun v => (lam p.1 * r) ^ 2 * G (patchPoint p.1 p.2 r v)

/-- **From the patches to the sheet.** -/
theorem exists_source_of_patches [Finite ι] (D : SheetSourceData ι a) {Cu Λ K B₁ : ℝ} {lam : ℝ → ℝ} {G₀ : ℝ × ℝ → ℝ}
    (ha : 0 ≤ a) (hα : 0 < (D.α : ℝ)) (hα1 : (D.α : ℝ) ≤ 1) (hδ : 0 ≤ D.δ) (hδ1 : D.δ ≤ 1) (hc0 : 0 < D.c0) (hS : 0 ≤ S) (hK : 1 ≤ K) (hB₁ : 0 ≤ B₁)
    (hP : SheetPieces a S D.τ D.c D.Sh κ) (hρ : IsUpperScale a S D.τ D.c D.Sh Cu Λ fun p => D.ρ (sheetJetPoint a p)) (hρ0 : ∀ P ∈ sheetClosedDomain D.τ D.c D.Sh, 0 < D.ρ P)
    (hρc : ContinuousOn D.ρ (sheetClosedDomain D.τ D.c D.Sh)) (hl : ∀ t, a ≤ t → 0 < lam t)
    (hlam : ∀ t t', a ≤ t → a ≤ t' → |t - t'| ≤ 1 → |lam t - lam t'| ≤ 3 * lam t * |t - t'|)
    (hG₀ : ∀ t θ, G₀ (t, θ + 2 * Real.pi) = G₀ (t, θ)) (hC : SheetPatchBound D.α D.δ a D.τ D.c D.Sh lam (fun p => D.ρ (sheetJetPoint a p)) K B₁ G₀) :
    ∃ q : D.Space, ‖q‖ ≤ patchAssemblyConstant D.δ S D.c0 K Λ * B₁ ∧ ∀ p ∈ openSheet a D.τ D.c D.Sh,
      D.toFun q (sheetJetPoint a p) = (D.ρ (sheetJetPoint a p) * lam p.1) ^ 2 * G₀ p := by
  have hΛ := hρ.lip_nonneg
  set ρ : ℝ × ℝ → ℝ := fun p => D.ρ (sheetJetPoint a p) with hρd
  set F : ℝ × ℝ → ℝ := fun p => (ρ p * lam p.1) ^ 2 * G₀ p with hF
  set W := 4 * (K + Λ) with hW
  have W0 : 0 ≤ W := by positivity
  set E := Real.exp (D.δ * (S + 2 * D.c0)) with hE
  have E0 : 0 < E := Real.exp_pos _
  set N := W ^ 2 * (217600 * B₁) with hN
  have N0 : 0 ≤ N := by positivity
  -- two points in one convex patch
  have pair {p : ℝ × ℝ} (hp : p ∈ openSheet a D.τ D.c D.Sh) {r : ℝ} (hr : IsScaleAt D.τ D.c r p) (hρr : ρ p ≤ K * r)
      (hE : ∀ E : Set (ℝ × ℝ), IsOpen E → Convex ℝ E → E ⊆ ball 0 1 → (∀ v ∈ E, patchPoint p.1 p.2 r v ∈ openSheet a D.τ D.c D.Sh ∧ ∀ j, r / 2 ≤ holeDist (D.τ j) (D.c j) (patchPoint p.1 p.2 r v)) →
        HB E (hd D.α) (B₁ * Real.exp (-D.δ * p.1)) fun v => (lam p.1 * r) ^ 2 * G₀ (patchPoint p.1 p.2 r v))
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
    have b1 := hE V oV cV bV fun v hv => ⟨sQ hv, near hv⟩
    have hyV : ψ y ∈ V := by change patchPoint _ _ _ _ ∈ Q; rwa [hψ]
    have hzV : ψ z ∈ V := by change patchPoint _ _ _ _ ∈ Q; rwa [hψ]
    have bb : 0 ≤ B₁ * Real.exp (-D.δ * p.1) := by positivity
    have b1 := b1.mono (hd_nonneg _) (show B₁ * Real.exp (-D.δ * p.1) ≤ 217600 * (B₁ * Real.exp (-D.δ * p.1)) by linarith)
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
    let G : ℝ × ℝ → ℝ := fun y => R ^ 2 * G₀ y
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
    set B := 217600 * (B₁ * Real.exp (-D.δ * p.1)) with hB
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
      rw [e, hG₀]) hρ0 hρc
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
end

section
open ReferenceSheet
variable {α : ℝ≥0}

/-- **The same on a reference sheet.** `K1 Y^N0` bounds the constants of the scale function and of the patches. -/
theorem exists_source_of_reference_patches (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) ≤ 1) {δ C Λ0 c0 K1 : ℝ} (N0 : ℕ) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) (hC : 1 ≤ C)
    (hΛ0 : 0 ≤ Λ0) (hc0 : 0 < c0) (hK1 : 1 ≤ K1) :
    ∃ (A : ℝ) (N : ℕ), 0 ≤ A ∧ ∀ (T : ReferenceSheet) {R Kκ r1 K Kp Y B : ℝ} (𝔯 : FilledCylinder (filledDoublingA T.d) → ℝ)
      (h𝔯 : ∀ p ∈ sheetClosedDomain (sheetTau T.tF) (mixAngle T.θF T.θH) (sheetHole R T.tF), 0 ≤ 𝔯 p) {G : ℝ × ℝ → ℝ},
      0 < R → 4 * R * Kκ ≤ 1 → (∀ j, filledDoublingA T.d + 1 ≤ (T.tF j).val) → (∀ j, (T.tF j).val + 1 < filledDoublingT T.d + 12) →
      SheetHeightRadii (sheetTau T.tF) (mixAngle T.θF T.θH) (sheetHole R T.tF) T.κ Kκ → 1 / |T.d| ≤ Y → 0 < r1 → r1 ≤ 1 → 1 ≤ K →
      r1⁻¹ ≤ K1 * Y ^ N0 → K ≤ K1 * Y ^ N0 → 1 ≤ Kp → Kp ≤ K1 * Y ^ N0 →
      IsPregluingSheetScale T.d (sheetTau T.tF) (mixAngle T.θF T.θH) (sheetHole R T.tF) (filledDoublingT T.d + 12) C K r1 Λ0 𝔯 →
      0 ≤ B → (∀ t θ, G (t, θ + 2 * Real.pi) = G (t, θ)) →
      SheetPatchBound α δ (filledDoublingA T.d) (sheetTau T.tF) (mixAngle T.θF T.θH) (sheetHole R T.tF) (filledDoublingScale T.d)
        (fun p => (T.sourceData R α δ c0 𝔯 h𝔯).ρ (sheetJetPoint (filledDoublingA T.d) p)) Kp B G →
      ∃ q : (T.sourceData R α δ c0 𝔯 h𝔯).Space, ‖q‖ ≤ A * Y ^ N * B ∧ ∀ p, filledDoublingA T.d < p.1 → T.outside R p →
        (T.sourceData R α δ c0 𝔯 h𝔯).toFun q (sheetJetPoint (filledDoublingA T.d) p) = 𝔯 (sheetJetPoint (filledDoublingA T.d) p) ^ 2 * G p := by
  set q := 3 * Real.exp 12 with hq
  have hq1 : 1 ≤ q := by linarith [Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 12)]
  set Q := K1 + 2 * q * Λ0 + 2 * (K1 + C * q) with hQ
  set E := Real.exp (14 + 2 * c0) with hE
  have hE0 : 0 ≤ E := (Real.exp_pos _).le
  have hQ0 : 0 ≤ Q := by positivity
  refine ⟨128 * K1 * (1 + E) * ((4 * Q) ^ 2 * 217600), N0 + 10 + (10 + N0) * 2, by positivity, ?_⟩
  intro T R Kκ r1 K Kp Y B 𝔯 h𝔯 G hR hRK hfar htop hr hY hr0 hr1 hK hrY hKY hKp hKpY hs hB hG hcomp
  have hP := sheetPieces hR hRK hfar htop hr
  have hd0 := T.pole.le
  have hd := T.le_half
  have hA := filledDoublingA_nonneg hd
  have hY1 : 1 ≤ Y := (T.pole.one_le_inv hd).trans hY
  have hY0 : 0 ≤ Y := by linarith
  have hS0 : 0 ≤ filledDoublingT T.d + 12 := hA.trans hP.left.le
  set Lm := q * Y ^ 10 with hLm
  have hY10 : 1 ≤ Y ^ 10 := one_le_pow₀ hY1
  have hLm1 : 1 ≤ Lm := one_le_mul_of_one_le_of_one_le hq1 hY10
  have hL (t : ℝ) (h1 : filledDoublingA T.d ≤ t) (h2 : t ≤ filledDoublingT T.d + 12) : filledDoublingScale T.d t ≤ Lm :=
    (filledDoublingScale_truncated_bound T.pole hd h1 h2).2.trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (one_div_nonneg.mpr (abs_nonneg _)) hY 10) (by positivity))
  have hτ (j : Fin T.γ ⊕ Fin T.β) : filledDoublingA T.d ≤ sheetTau T.tF j := by
    rcases hP.side j with h | h <;> linarith
  have hmix := hs.isMixScale hd0 hd hτ (fun j => by linarith [hP.top j]) hC hK hr1 hΛ0 hLm1 hL
  have hopen {p : ℝ × ℝ} (h1 : filledDoublingA T.d < p.1) (h2 : T.outside R p) :
      p ∈ openSheet (filledDoublingA T.d) (sheetTau T.tF) (mixAngle T.θF T.θH) (sheetHole R T.tF) := ⟨h1, h2.2⟩
  have hfst {p : ℝ × ℝ} (hp : filledDoublingA T.d < p.1) : (sheetJetPoint (filledDoublingA T.d) p).1.val = p.1 := halfLineRetraction_eq hp.le
  set D := T.sourceData R α δ c0 𝔯 h𝔯 with hD
  have e {p : ℝ × ℝ} (hp : filledDoublingA T.d < p.1) : D.ρ (sheetJetPoint (filledDoublingA T.d) p) =
      𝔯 (sheetJetPoint (filledDoublingA T.d) p) / filledDoublingScale T.d p.1 := by
    change 𝔯 _ / filledDoublingScale T.d (sheetJetPoint (filledDoublingA T.d) p).1.val = _
    rw [hfst hp]
  have hup' := source_isUpperScale (α := α) (δ := δ) (c0 := c0) hC hΛ0 𝔯 h𝔯 hR hRK hfar htop hr hY hr0 hr1 hK hs
  have hK0 : 0 < K := by linarith
  have hC0 : 0 < C := by linarith
  have hΛn : 0 ≤ 2 * Lm * Λ0 + 2 * (K + C * Lm) := hup'.lip_nonneg
  have hpos (P : FilledCylinder (filledDoublingA T.d)) (hp : P ∈ sheetClosedDomain D.τ D.c D.Sh) : 0 < D.ρ P :=
    div_pos (hs.pos hd0 hd hC0 hK0 hP.hole_pos hp) (filledDoublingScale_pos_all hd0 hd _)
  have hcont : ContinuousOn D.ρ (sheetClosedDomain D.τ D.c D.Sh) := by
    refine (LipschitzOnWith.of_dist_le_mul (K := ⟨2 * Lm * Λ0 + 2 * (K + C * Lm), hΛn⟩) fun P hp P' hp' => ?_).continuousOn
    rw [Real.dist_eq]
    exact hmix.lipschitz P P' hp hp'
  obtain ⟨g, hg1, hg2⟩ := exists_source_of_patches (κ := T.κ) (lam := filledDoublingScale T.d) D hA hα hα1 hδ hδ1 hc0 hS0
    hKp hB hP hup' hpos hcont (fun t _ => filledDoublingScale_pos_all hd0 hd t) (fun t t' _ _ h => filledDoublingScale_sub_le hd0 hd h) hG hcomp
  refine ⟨g, hg1.trans (mul_le_mul_of_nonneg_right ?_ hB), fun p hp hout => ?_⟩
  · have hYN : 1 ≤ Y ^ N0 := one_le_pow₀ hY1
    set Z := Y ^ (10 + N0) with hZ
    have hZ1 : 1 ≤ Z := one_le_pow₀ hY1
    have z10 : Y ^ 10 ≤ Z := pow_le_pow_right₀ hY1 (by omega)
    have zN : Y ^ N0 ≤ Z := pow_le_pow_right₀ hY1 (by omega)
    have hZ0 : 0 ≤ Z := by linarith
    have hLZ : Lm ≤ q * Z := mul_le_mul_of_nonneg_left z10 (by linarith)
    have hKZ : K ≤ K1 * Z := hKY.trans (mul_le_mul_of_nonneg_left zN (by linarith))
    have hKpZ : Kp ≤ K1 * Z := hKpY.trans (mul_le_mul_of_nonneg_left zN (by linarith))
    have b2 : Kp + (2 * Lm * Λ0 + 2 * (K + C * Lm)) ≤ Q * Z := by
      have m1 : C * Lm ≤ C * (q * Z) := mul_le_mul_of_nonneg_left hLZ hC0.le
      have m2 : Lm * Λ0 ≤ q * Z * Λ0 := mul_le_mul_of_nonneg_right hLZ hΛ0
      rw [hQ]
      linarith
    have hx : Real.exp (δ * (filledDoublingT T.d + 12 + 2 * c0)) ≤ E * Y ^ 10 := exp_end_le T.pole hd hδ1 (by linarith) hY
    have b3 : 1 + Real.exp (δ * (filledDoublingT T.d + 12 + 2 * c0)) ≤ (1 + E) * Y ^ 10 := by linarith
    have b0 : 0 ≤ Kp + (2 * Lm * Λ0 + 2 * (K + C * Lm)) := by linarith
    unfold patchAssemblyConstant
    change 128 * Kp * (1 + Real.exp (δ * (filledDoublingT T.d + 12 + 2 * c0))) * _ ≤ _
    calc _ ≤ 128 * (K1 * Y ^ N0) * ((1 + E) * Y ^ 10) * ((4 * (Q * Z)) ^ 2 * 217600) := by
          refine mul_le_mul (mul_le_mul (by linarith) b3 (by positivity) (by positivity)) ?_ (by positivity) (by positivity)
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by linarith) 2) (by norm_num)
      _ = _ := by rw [hZ, mul_pow, mul_pow, ← pow_mul, pow_add, pow_add]; ring
  · rw [hg2 p (hopen hp hout), e hp,
      div_mul_cancel₀ _ (filledDoublingScale_pos_all hd0 hd p.1).ne']

/-- **The same when the patches are given for every scale function.** -/
theorem exists_source_of_scaled_patches (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) ≤ 1) {δ C Λ0 c0 K1 : ℝ} (N0 : ℕ) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) (hC : 1 ≤ C)
    (hΛ0 : 0 ≤ Λ0) (hc0 : 0 < c0) (hK1 : 1 ≤ K1) :
    ∃ (A : ℝ) (N : ℕ), 0 ≤ A ∧ ∀ (T : ReferenceSheet) {R Kκ r1 K Y B : ℝ} (𝔯 : FilledCylinder (filledDoublingA T.d) → ℝ)
      (h𝔯 : ∀ p ∈ sheetClosedDomain (sheetTau T.tF) (mixAngle T.θF T.θH) (sheetHole R T.tF), 0 ≤ 𝔯 p) {G : ℝ × ℝ → ℝ},
      0 < R → 4 * R * Kκ ≤ 1 → (∀ j, filledDoublingA T.d + 1 ≤ (T.tF j).val) → (∀ j, (T.tF j).val + 1 < filledDoublingT T.d + 12) →
      SheetHeightRadii (sheetTau T.tF) (mixAngle T.θF T.θH) (sheetHole R T.tF) T.κ Kκ → 1 / |T.d| ≤ Y → 0 < r1 → r1 ≤ 1 → 1 ≤ K →
      r1⁻¹ ≤ K1 * Y ^ N0 → K ≤ K1 * Y ^ N0 →
      IsPregluingSheetScale T.d (sheetTau T.tF) (mixAngle T.θF T.θH) (sheetHole R T.tF) (filledDoublingT T.d + 12) C K r1 Λ0 𝔯 →
      0 ≤ B → (∀ t θ, G (t, θ + 2 * Real.pi) = G (t, θ)) →
      (∀ (K' : ℝ) (ρ : ℝ × ℝ → ℝ), 0 < K' → (∀ p ∈ openSheet (filledDoublingA T.d) (sheetTau T.tF) (mixAngle T.θF T.θH) (sheetHole R T.tF),
          ρ p ≤ K' ∧ ∀ j, ρ p ≤ K' * holeDist (sheetTau T.tF j) (mixAngle T.θF T.θH j) p) →
        SheetPatchBound α δ (filledDoublingA T.d) (sheetTau T.tF) (mixAngle T.θF T.θH) (sheetHole R T.tF) (filledDoublingScale T.d) ρ (90 * K') B G) →
      ∃ q : (T.sourceData R α δ c0 𝔯 h𝔯).Space, ‖q‖ ≤ A * Y ^ N * B ∧ ∀ p, filledDoublingA T.d < p.1 → T.outside R p →
        (T.sourceData R α δ c0 𝔯 h𝔯).toFun q (sheetJetPoint (filledDoublingA T.d) p) = 𝔯 (sheetJetPoint (filledDoublingA T.d) p) ^ 2 * G p := by
  set q := 3 * Real.exp 12 with hq
  have hq1 : 1 ≤ q := by linarith [Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 12)]
  set K2 := 90 * (2 * C * q + 2 * K1 ^ 2) with hK2
  have hCq : 0 ≤ C * q := by positivity
  have hK12 : K1 ≤ K1 ^ 2 := by nlinarith
  have hle : K1 ≤ K2 := by rw [hK2]; linarith
  obtain ⟨A, N, hA, main⟩ := exists_source_of_reference_patches (α := α) hα hα1 (10 + 2 * N0) hδ hδ1 hC hΛ0 hc0 (hK1.trans hle)
  refine ⟨A, N, hA, ?_⟩
  intro T R Kκ r1 K Y B 𝔯 h𝔯 G hR hRK hfar htop hr hY hr0 hr1 hK hrY hKY hs hB hG hcomp
  have hY1 : 1 ≤ Y := (T.pole.one_le_inv T.le_half).trans hY
  have hY0 : 0 ≤ Y := by linarith
  have up := source_isUpperScale (α := α) (δ := δ) (c0 := c0) hC hΛ0 𝔯 h𝔯 hR hRK hfar htop hr hY hr0 hr1 hK hs
  have p1 : Y ^ N0 ≤ Y ^ (10 + 2 * N0) := pow_le_pow_right₀ hY1 (by omega)
  have p2 : Y ^ 10 ≤ Y ^ (10 + 2 * N0) := pow_le_pow_right₀ hY1 (by omega)
  have p3 : (Y ^ N0) ^ 2 ≤ Y ^ (10 + 2 * N0) := by rw [← pow_mul]; exact pow_le_pow_right₀ hY1 (by omega)
  have mono : K1 * Y ^ N0 ≤ K2 * Y ^ (10 + 2 * N0) := mul_le_mul hle p1 (by positivity) (by linarith)
  refine main T 𝔯 h𝔯 hR hRK hfar htop hr hY hr0 hr1 hK (hrY.trans mono) (hKY.trans mono) (by linarith [up.one_le]) ?_ hs hB hG
    (hcomp _ _ (by linarith [up.one_le]) fun p hp => ⟨up.le p hp, up.le_dist p hp⟩)
  have h1 : K / r1 ≤ (K1 * Y ^ N0) * (K1 * Y ^ N0) := by
    rw [div_eq_mul_inv]
    exact mul_le_mul hKY hrY (inv_nonneg.mpr hr0.le) (by positivity)
  have h2 : (K1 * Y ^ N0) * (K1 * Y ^ N0) ≤ K1 ^ 2 * Y ^ (10 + 2 * N0) := by
    calc _ = K1 ^ 2 * (Y ^ N0) ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left p3 (by positivity)
  have h3 : C * q * Y ^ 10 ≤ C * q * Y ^ (10 + 2 * N0) := mul_le_mul_of_nonneg_left p2 hCq
  calc 90 * (2 * C * (q * Y ^ 10) + 2 * K / r1) = 90 * (2 * (C * q * Y ^ 10) + 2 * (K / r1)) := by ring
    _ ≤ 90 * (2 * (C * q * Y ^ (10 + 2 * N0)) + 2 * (K1 ^ 2 * Y ^ (10 + 2 * N0))) := by linarith
    _ = _ := by rw [hK2]; ring
end


end Steklov.Realization.Nonlinear
