module

public import SteklovLean.Realization.Nonlinear.SheetEstimate

/-! This module is a part of a module of the full development: only the declarations needed for the main theorem are kept.
A name mentioned in a comment below and not declared in this repository belongs to the full development. -/
@[expose] public section

/-! **lem:nonlinear, first assertion: the sheets are immersed with a derivative of the size of the scale.** `cross_lower` bounds a linear map from below by its cross product. `graph_lower` applies it to a small graph over the critical catenoid. `doubling_sheet_lower`,
`doubling_end_lower` and `stacking_sheet_lower` give `‖dX(q) w‖ ≥ m λ(q₁) ‖w‖` for the sheets of the constructed surfaces at the distance `ρ` from the centres, and on the ends. The number `m` does not depend on `τ`, `d`, `ρ`. -/
noncomputable section
open Set Metric Filter Topology
open scoped ContDiff
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.AnnulusGraph SteklovLean.Realization.Finite.FreeBoundary SteklovLean.Realization.Finite.BridgeScale
open SteklovLean.Realization.Finite.StackOuter SteklovLean.Realization.Finite.FieldChord
namespace Steklov.Realization.Nonlinear
open Analytic Analytic.Jets
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option maxHeartbeats 1600000
local notation "T₀" => Real.artanh (4 / 5 : ℝ)

theorem ambientCross_norm_le (u v : ExteriorAmbient) : ‖articleAmbientCross u v‖ ≤ ‖u‖ * ‖v‖ := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs, articleAmbientCross, cross_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  nlinarith [sq_nonneg (u 0 * v 0 + u 1 * v 1 + u 2 * v 2)]

/-- A linear map of the plane is bounded from below by its cross product. -/
theorem cross_lower (D : ℝ × ℝ →L[ℝ] ExteriorAmbient) (v : ℝ × ℝ) : ‖crossOf D‖ * ‖v‖ ≤ ‖D‖ * ‖D v‖ := by
  have e : D v = v.1 • D (1, 0) + v.2 • D (0, 1) := by
    rw [← map_smul, ← map_smul, ← map_add]
    congr 1
    ext <;> simp
  have n1 : ‖D (1, 0)‖ ≤ ‖D‖ := (D.le_opNorm _).trans_eq (by simp [Prod.norm_def])
  have n2 : ‖D (0, 1)‖ ≤ ‖D‖ := (D.le_opNorm _).trans_eq (by simp [Prod.norm_def])
  have c1 : articleAmbientCross (D v) (D (0, 1)) = v.1 • crossOf D := by
    have := articleAmbientCross_change_frame (D (1, 0)) (D (0, 1)) v.1 v.2 0 1
    rw [zero_smul, zero_add, one_smul, ← e] at this
    rw [this]; simp [crossOf]
  have c2 : articleAmbientCross (D (1, 0)) (D v) = v.2 • crossOf D := by
    have := articleAmbientCross_change_frame (D (1, 0)) (D (0, 1)) 1 0 v.1 v.2
    rw [zero_smul, add_zero, one_smul, ← e] at this
    rw [this]; simp [crossOf]
  have b1 : |v.1| * ‖crossOf D‖ ≤ ‖D‖ * ‖D v‖ := by
    have := ambientCross_norm_le (D v) (D (0, 1))
    rw [c1, norm_smul, Real.norm_eq_abs] at this
    nlinarith [mul_le_mul_of_nonneg_left n2 (norm_nonneg (D v))]
  have b2 : |v.2| * ‖crossOf D‖ ≤ ‖D‖ * ‖D v‖ := by
    have := ambientCross_norm_le (D (1, 0)) (D v)
    rw [c2, norm_smul, Real.norm_eq_abs] at this
    nlinarith [mul_le_mul_of_nonneg_right n1 (norm_nonneg (D v))]
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, mul_comm]
  rcases max_cases |v.1| |v.2| with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> assumption

/-- `X` is `C²` at `q` with derivative at least `m`. -/
def LowerAt (X : ℝ × ℝ → ExteriorAmbient) (m : ℝ) (q : ℝ × ℝ) : Prop := ContDiffAt ℝ 2 X q ∧ ∀ w, m * ‖w‖ ≤ ‖fderiv ℝ X q w‖

/-- `X` is `C²` at `q` with derivative between `m` and `K`. -/
def BoundedAt (X : ℝ × ℝ → ExteriorAmbient) (m K : ℝ) (q : ℝ × ℝ) : Prop := LowerAt X m q ∧ ∀ w, ‖fderiv ℝ X q w‖ ≤ K * ‖w‖

/-- **A small graph over the critical catenoid** has at the centre of the patch a derivative between `m λ(t)` and `M λ(t)`. -/
theorem graph_bounds : ∃ ε m M : ℝ, 0 < ε ∧ 0 < m ∧ 0 < M ∧ ∀ (c t θ r κ : ℝ) (h : ℝ × ℝ → ℝ) (D : Set (ℝ × ℝ)) (X : ℝ × ℝ → ExteriorAmbient), 0 < c → c < 1 → 0 < r → r ≤ 1 → IsOpen D → D ⊆ ball 0 1 → (0 : ℝ × ℝ) ∈ D → 0 < κ →
    κ ≤ ε * (annulusRadius c t * r) → C4Bound D κ h → (∀ v ∈ D, 1 ≤ ‖(patchPhase c t θ r v).1‖) → (∀ v ∈ D, X (t + r * v.1, θ + r * v.2) = sheetPatch c t θ r h v) →
    BoundedAt X (m * annulusRadius c t) (M * annulusRadius c t) (t, θ) := by
  obtain ⟨ε₁, M₁, hε₁, hM₁, near⟩ := exists_sheet_jets
  obtain ⟨ε₂, M₂, hε₂, hM₂, far⟩ := exists_end_jets
  let M := max M₁ M₂
  have hM : 0 < M := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  refine ⟨min (ε₁ / 30) ε₂, 1 / (18 * M), M, by positivity, by positivity, hM, ?_⟩
  intro c t θ r κ h D X hc hc1 hr hr1 hD hDb h0 hκ hκR hh ext eq
  have l0 := annulusRadius_pos hc hc1 t
  have R0 : 0 < annulusRadius c t * r := mul_pos l0 hr
  have key : ContDiffOn ℝ 4 (sheetScaled c t θ r h) D ∧ ‖fderiv ℝ (sheetScaled c t θ r h) 0‖ ≤ M ∧ (1 / 18) ^ 2 ≤ ‖crossOf (fderiv ℝ (sheetScaled c t θ r h) 0)‖ ^ 2 := by
    have nf {M' : ℝ} (b : C4Bound D M' (sheetScaled c t θ r h)) : ‖fderiv ℝ (sheetScaled c t θ r h) 0‖ ≤ M' := by
      have := b.bound 1 (by norm_num) 0 h0
      rwa [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_zero] at this
    rcases lt_or_ge (annulusRadius c t) 30 with l | l
    · have k1 := hκR.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) R0.le)
      have R1 : annulusRadius c t * r ≤ 30 := (mul_le_of_le_one_right l0.le hr1).trans l.le
      have k2 : ε₁ / 30 * (annulusRadius c t * r) ≤ ε₁ / 30 * 30 := mul_le_mul_of_nonneg_left R1 (by positivity)
      have k3 : ε₁ / 30 * (annulusRadius c t * r) ≤ ε₁ * (annulusRadius c t * r) := mul_le_mul_of_nonneg_right (by linarith) R0.le
      obtain ⟨a1, a2, -⟩ := near c t θ r κ h D hc hc1 hr hr1 hD hDb hκ (by linarith) (k1.trans k3) hh ext
      exact ⟨a1.smooth, (nf a1).trans (le_max_left _ _), a2 0 h0⟩
    · obtain ⟨a1, a2, -⟩ := far c t θ r κ h D hc hc1 hr hr1 hD hDb l hκ (hκR.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) R0.le)) hh
      exact ⟨a1.smooth, (nf a1).trans (le_max_right _ _), a2 0 h0⟩
  obtain ⟨sm, up, lo⟩ := key
  have lo' : 1 / 18 ≤ ‖crossOf (fderiv ℝ (sheetScaled c t θ r h) 0)‖ := le_of_sq_le_sq lo (norm_nonneg _)
  let S := sheetScaled c t θ r h
  let back : ℝ × ℝ → ℝ × ℝ := fun q => r⁻¹ • (q - (t, θ))
  have b0 : back (t, θ) = 0 := by simp only [back, sub_self, smul_zero]
  have bs : ContDiff ℝ 4 back := (contDiff_id.sub contDiff_const).const_smul _
  have bd : HasFDerivAt back (r⁻¹ • ContinuousLinearMap.id ℝ (ℝ × ℝ)) (t, θ) :=
    ((hasFDerivAt_id (𝕜 := ℝ) (t, θ)).sub_const (t, θ)).const_smul r⁻¹
  have sS : ContDiffAt ℝ 4 S (back (t, θ)) := by rw [b0]; exact sm.contDiffAt (hD.mem_nhds h0)
  have loc : X =ᶠ[𝓝 (t, θ)] fun q => (patchPhase c t θ r 0).1 + (annulusRadius c t * r) • S (back q) := by
    have n : ∀ᶠ q in 𝓝 (t, θ), back q ∈ D := bs.continuous.continuousAt.eventually_mem (by rw [b0]; exact hD.mem_nhds h0)
    filter_upwards [n] with q hq
    rw [← sheetPatch_eq hc hc1 hr, ← eq _ hq]
    congr 1
    ext <;> simp only [back, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub, Prod.snd_sub, smul_eq_mul] <;> field_simp <;> ring
  have dS : HasFDerivAt S (fderiv ℝ S 0) (back (t, θ)) := by rw [b0]; exact (sm.contDiffAt (hD.mem_nhds h0)).differentiableAt (by norm_num) |>.hasFDerivAt
  have dX := (((dS.comp (t, θ) bd).const_smul (annulusRadius c t * r)).const_add (patchPhase c t θ r 0).1).congr_of_eventuallyEq loc
  have e (w : ℝ × ℝ) : fderiv ℝ X (t, θ) w = annulusRadius c t • fderiv ℝ S 0 w := by
    rw [dX.fderiv]
    change (annulusRadius c t * r) • fderiv ℝ S 0 (r⁻¹ • w) = _
    rw [map_smul, smul_smul, mul_assoc, mul_inv_cancel₀ hr.ne', mul_one]
  refine ⟨⟨((contDiffAt_const.add ((sS.comp (t, θ) bs.contDiffAt).const_smul _)).congr_of_eventuallyEq loc).of_le (by norm_num), fun w => ?_⟩, fun w => ?_⟩
  swap
  · rw [e, norm_smul, Real.norm_of_nonneg l0.le, mul_comm M, mul_assoc]
    exact mul_le_mul_of_nonneg_left ((fderiv ℝ S 0).le_of_opNorm_le up w) l0.le
  rw [e, norm_smul, Real.norm_of_nonneg l0.le, mul_right_comm, mul_comm _ (annulusRadius c t)]
  refine mul_le_mul_of_nonneg_left ?_ l0.le
  have c1 := cross_lower (fderiv ℝ S 0) w
  have c2 := mul_le_mul_of_nonneg_right lo' (norm_nonneg w)
  have c3 := mul_le_mul_of_nonneg_right up (norm_nonneg (fderiv ℝ S 0 w))
  rw [one_div_mul_eq_div, div_le_iff₀ (by positivity)]
  change _ ≤ ‖crossOf (fderiv ℝ S 0)‖ * ‖w‖ at c2
  linarith

/-- The patch of size `r` at a point of an open set. -/
theorem patch_open {U : Set (ℝ × ℝ)} (hU : IsOpen U) {t θ : ℝ} (h : (t, θ) ∈ U) (r : ℝ) : IsOpen (ball (0 : ℝ × ℝ) 1 ∩ (fun v => (t + r * v.1, θ + r * v.2)) ⁻¹' U) ∧
    (0 : ℝ × ℝ) ∈ ball (0 : ℝ × ℝ) 1 ∩ (fun v => (t + r * v.1, θ + r * v.2)) ⁻¹' U :=
  ⟨isOpen_ball.inter (hU.preimage (by fun_prop)), mem_ball_self one_pos, by simpa using h⟩

section Doubling
variable {I J : Type} [Fintype I] [Fintype J]

/-- **The sheets of the doubling at the distance `ρ` from the centres.** -/
theorem doubling_sheet_bounds {L : ℝ} (hL : 0 < L) :
    ∃ ε m M : ℝ, 0 < ε ∧ 0 < m ∧ 0 < M ∧ ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ A : FiniteDoublingData (realizationCriticalParameter d) I J, mass A ≤ L → (∀ i, |((A.fullPole i).1.1 : ℝ) - realizationCriticalHeight d| ≤ 1) →
      ∀ (τ ρ : ℝ) (i : Fin 2), 0 < τ → 0 < ρ → ρ ≤ 1 → τ * (d⁻¹ + |Real.log ρ|) ≤ ε * ρ → ∀ q ∈ interior (chordRegion A ρ),
        BoundedAt (fun q => outerSheet (realizationCriticalParameter d) (doublingSheets τ d A i) (cylinderPoint (Real.artanh (realizationCriticalParameter d)) q)) (m * annulusRadius (realizationCriticalParameter d) q.1) (M * annulusRadius (realizationCriticalParameter d) q.1) q := by
  obtain ⟨ε, m, M, hε, hm0, hM0, main⟩ := graph_bounds
  obtain ⟨H, hH, bound⟩ := doubling_height_bound_four (I := I) (J := J)
  refine ⟨ε / (4 * (H * (1 + L))), m, M, by positivity, hm0, hM0, ?_⟩
  filter_upwards [bound, self_mem_nhdsWithin, (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 2)).filter_mono nhdsWithin_le_nhds] with d hb hd hd1
  change 0 < d at hd
  rintro A hm hA τ ρ i hτ hρ hρ1 hκ ⟨t, θ⟩ hq
  let c := realizationCriticalParameter d
  have hc : c ∈ Ioo (0 : ℝ) 1 := realizationCriticalParameter_mem_Ioo (show d ∈ Ioo (0 : ℝ) 1 from ⟨hd, by linarith⟩)
  obtain ⟨hD, h0⟩ := patch_open isOpen_interior hq ρ
  set D := ball (0 : ℝ × ℝ) 1 ∩ (fun v => (t + ρ * v.1, θ + ρ * v.2)) ⁻¹' interior (chordRegion A ρ)
  have hreg (v) (hv : v ∈ D) : (t + ρ * v.1, θ + ρ * v.2) ∈ chordRegion A ρ := interior_subset hv.2
  obtain ⟨b1, b2⟩ := hb A hA τ ρ ρ t θ i D hτ hρ hρ1 hρ le_rfl hreg
  have m0 := mass_nonneg A
  let σ := τ * (d⁻¹ + |Real.log ρ|)
  have σ0 : 0 < σ := by positivity
  have le : H * heightBound τ d ρ A ≤ H * (1 + L) * σ := by
    have : heightBound τ d ρ A = (1 + mass A) * σ := by simp only [heightBound, σ]; ring
    rw [this, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith) σ0.le) hH.le
  have l4 : 1 / 4 ≤ annulusRadius c t := (critical_neck_lower hd hd1).trans (le_mul_of_one_le_right (neckScale_pos hc.1 hc.2).le (Real.one_le_cosh t))
  have small : H * (1 + L) * σ ≤ ε * (annulusRadius c t * ρ) := by
    have h1 := mul_le_mul_of_nonneg_left hκ (by positivity : 0 ≤ H * (1 + L))
    have h2 : H * (1 + L) * (ε / (4 * (H * (1 + L))) * ρ) = ε * (1 / 4 * ρ) := by field_simp
    rw [h2] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right l4 hρ.le) hε.le)
  refine main c t θ ρ (H * (1 + L) * σ) (doublingHeight τ d A i t θ ρ) D _ hc.1 hc.2 hρ hρ1 hD inter_subset_left h0 (by positivity) small (b1.mono le) (fun v hv => ?_) fun v hv => ?_
  · exact annulusPosition_norm_ge_one_of_boundary hc.1 hc.2 (hreg v hv).1
  · exact outerSheet_lift (c := c) (doublingSheets τ d A i) (fun _ => doublingHeight τ d A i t θ ρ v) (x := (t + ρ * v.1, θ + ρ * v.2)) (hreg v hv).1 (b2 v hv)


/-- **The ends of the doubling.** -/
theorem doubling_end_bounds {L : ℝ} (hL : 0 < L) :
    ∃ ε m M : ℝ, 0 < ε ∧ 0 < m ∧ 0 < M ∧ ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ A : FiniteDoublingData (realizationCriticalParameter d) I J, mass A ≤ L → (∀ i, |((A.fullPole i).1.1 : ℝ) - realizationCriticalHeight d| ≤ 1) →
      (∀ e, ((seamPole A e).1 : ℝ) ≤ realizationCriticalHeight d + 1) → ∀ (τ : ℝ) (i : Fin 2), 0 < τ → τ / d ≤ ε → ∀ q : ℝ × ℝ, realizationCriticalHeight d + 3 / 2 < q.1 →
        BoundedAt (fun q => outerSheet (realizationCriticalParameter d) (doublingSheets τ d A i) (cylinderPoint (Real.artanh (realizationCriticalParameter d)) q)) (m * annulusRadius (realizationCriticalParameter d) q.1) (M * annulusRadius (realizationCriticalParameter d) q.1) q := by
  obtain ⟨ε, m, M, hε, hm0, hM0, main⟩ := graph_bounds
  obtain ⟨H, hH, bound⟩ := end_height_bound_four (I := I) (J := J) hL
  refine ⟨ε / (8 * H), m, M, by positivity, hm0, hM0, ?_⟩
  filter_upwards [bound, self_mem_nhdsWithin, (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 2)).filter_mono nhdsWithin_le_nhds] with d hb hd hd1
  change 0 < d at hd
  rintro A hm hA top τ i hτ hκ ⟨t, θ⟩ hq
  change realizationCriticalHeight d + 3 / 2 < t at hq
  let c := realizationCriticalParameter d
  have hc : c ∈ Ioo (0 : ℝ) 1 := realizationCriticalParameter_mem_Ioo (show d ∈ Ioo (0 : ℝ) 1 from ⟨hd, by linarith⟩)
  have a0 : 0 ≤ Real.artanh c := Real.artanh_nonneg hc.1.le
  have hHt : realizationCriticalHeight d = Real.artanh c + 10 * Real.log (1 / d) := rfl
  have g0 : 0 ≤ Real.log (1 / d) := Real.log_nonneg (by rw [one_div]; exact (one_le_inv₀ hd).mpr (by linarith))
  obtain ⟨hD, h0⟩ := patch_open (isOpen_lt continuous_const continuous_fst : IsOpen {p : ℝ × ℝ | realizationCriticalHeight d + 3 / 2 < p.1}) (t := t) (θ := θ) hq 1
  set D := ball (0 : ℝ × ℝ) 1 ∩ (fun v : ℝ × ℝ => (t + 1 * v.1, θ + 1 * v.2)) ⁻¹' {p : ℝ × ℝ | realizationCriticalHeight d + 3 / 2 < p.1}
  have hreg (v) (hv : v ∈ D) : realizationCriticalHeight d + 3 / 2 < t + v.1 := by simpa using hv.2
  have hh := hb A hm hA top τ t θ i D hτ (by linarith) inter_subset_left fun v hv => (hreg v hv).le
  have n4 : 1 / 4 ≤ neckScale c := critical_neck_lower hd hd1
  have small : H * (τ / d) * (1 + t) ≤ ε * (annulusRadius c t * 1) := by
    have h1 : 1 + t ≤ 2 / (1 / 4) * annulusRadius c t := one_add_le_radius (by norm_num) n4
    calc H * (τ / d) * (1 + t) ≤ H * (ε / (8 * H)) * (2 / (1 / 4) * annulusRadius c t) := by gcongr; linarith
      _ = _ := by field_simp; ring
  have up (v) (hv : v ∈ D) : Real.artanh c < t + v.1 := by linarith [hreg v hv]
  refine main c t θ 1 (H * (τ / d) * (1 + t)) _ D _ hc.1 hc.2 one_pos le_rfl hD inter_subset_left h0 (by have : 0 < 1 + t := by linarith
                                                                                                         positivity) small hh (fun v hv => ?_) fun v hv => ?_
  · refine annulusPosition_norm_ge_one_of_boundary hc.1 hc.2 ?_
    simpa using (up v hv).le
  · have e := outerSheet_lift (c := c) (doublingSheets τ d A i) (fun _ => sheetFactor τ i * StripJacobi.translated d A (t + v.1, θ + v.2)) (x := (t + v.1, θ + v.2)) (up v hv).le
      (by rw [doublingSheets_factor]; exact congrArg _ (end_field_value hd hd1 A hA (up v hv)))
    simp only [one_mul]
    rw [e]
    simp only [auxSheet, sheetPatch, patchPhase, one_mul]


end Doubling

/-- **The sheets and the ends of the stacking**, at the distance `ρ` from the marks. -/
theorem stacking_sheet_bounds {L : ℝ} (hL : 0 < L) :
    ∃ ε m M : ℝ, 0 < ε ∧ 0 < m ∧ 0 < M ∧ ∀ τ : ℝ, 0 < τ → τ ≤ Real.exp (-1) → ∀ {J : Type} [Fintype J] (b : ℝ) (v w : J → ℝ) (u : stackCylinder → ℝ), |b| ≤ L * (τ * |Real.log τ|) → ∑ j, |w j| ≤ L * τ →
      (∀ r : ℝ, 0 < r → ∀ (x : ℝ × ℝ) (hx : x ∈ wallRegion v r), u (⟨x.1, hx.1⟩, (x.2 : AddCircle (2 * Real.pi))) = wallField b v w x) →
      ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 → τ * |Real.log τ| * (1 + |Real.log ρ|) ≤ ε * ρ → ∀ q ∈ interior (wallRegion v ρ),
        BoundedAt (fun q => outerSheet (4 / 5) u (cylinderPoint T₀ q)) (m * annulusRadius (4 / 5) q.1) (M * annulusRadius (4 / 5) q.1) q := by
  obtain ⟨ε, m, M, hε, hm0, hM0, main⟩ := graph_bounds
  obtain ⟨H, hH, height⟩ := wall_height_bound_four
  let E := H * (3 * L) * (2 / (12 / 25))
  have E0 : 0 < E := by positivity
  refine ⟨ε / E, m, M, by positivity, hm0, hM0, ?_⟩
  rintro τ hτ hτ1 J _ b v w u hb hw hu ρ hρ hρ1 hκ ⟨t, θ⟩ hq
  have ht : T₀ ≤ t := (interior_subset hq).1
  have l0 := annulusRadius_pos (c := 4 / 5) (by norm_num) (by norm_num) t
  have l1 : 1 ≤ |Real.log τ| := by
    have := (Real.log_le_iff_le_exp hτ).mpr hτ1
    rw [abs_of_nonpos (by linarith)]; linarith
  let σ := τ * |Real.log τ|
  have σ0 : 0 < σ := by positivity
  have hw' : ∑ j, |w j| ≤ L * σ := hw.trans (mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hτ.le l1) hL.le)
  have t0 : 0 ≤ t := wall_pos.trans ht
  obtain ⟨hD, h0⟩ := patch_open isOpen_interior hq ρ
  set D := ball (0 : ℝ × ℝ) 1 ∩ (fun v => (t + ρ * v.1, θ + ρ * v.2)) ⁻¹' interior (wallRegion v ρ)
  have hreg (x) (hx : x ∈ D) : (t + ρ * x.1, θ + ρ * x.2) ∈ wallRegion v ρ := interior_subset hx.2
  let h : ℝ × ℝ → ℝ := fun x => wallField b v w (t + ρ * x.1, θ + ρ * x.2)
  have top (x) (hx : x ∈ D) : t + ρ * x.1 ≤ t + 1 := by
    have h3 : |ρ * x.1| ≤ 1 := by
      rw [abs_mul, abs_of_pos hρ]
      exact (mul_le_mul hρ1 ((norm_fst_le x).trans (mem_ball_zero_iff.mp hx.1).le) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
    linarith [(abs_le.mp h3).2]
  have hh : C4Bound D (H * (|b| * (1 + (t + 1)) + ∑ j, |w j|) * (1 + |Real.log ρ|)) h := height b v w ρ ρ t θ (t + 1) D hρ hρ1 hρ le_rfl fun x hx => ⟨hreg x hx, top x hx⟩
  let κ := E * (σ * (1 + |Real.log ρ|)) * annulusRadius (4 / 5) t
  have κ0 : 0 < κ := by positivity
  have le : H * (|b| * (1 + (t + 1)) + ∑ j, |w j|) * (1 + |Real.log ρ|) ≤ κ := by
    have a1 : |b| * (1 + (t + 1)) + ∑ j, |w j| ≤ 3 * L * σ * (1 + t) := by
      have := mul_le_mul_of_nonneg_right hb (by linarith : 0 ≤ 1 + (t + 1))
      have p : 0 ≤ L * σ := by positivity
      nlinarith [mul_nonneg p t0]
    have a2 : 1 + t ≤ 2 / (12 / 25) * annulusRadius (4 / 5) t := one_add_le_radius (by norm_num) stack_scale.ge
    calc _ ≤ H * (3 * L * σ * (2 / (12 / 25) * annulusRadius (4 / 5) t)) * (1 + |Real.log ρ|) := by
          gcongr
          exact a1.trans (mul_le_mul_of_nonneg_left a2 (by positivity))
      _ = κ := by simp only [κ, E]; ring
  have small : κ ≤ ε * (annulusRadius (4 / 5) t * ρ) := by
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hκ E0.le) l0.le
    rwa [show E * (ε / E * ρ) * annulusRadius (4 / 5) t = ε * (annulusRadius (4 / 5) t * ρ) by field_simp] at this
  refine main (4 / 5) t θ ρ κ h D _ (by norm_num) (by norm_num) hρ hρ1 hD inter_subset_left h0 κ0 small (hh.mono le) (fun x hx => ?_) fun x hx => ?_
  · exact annulusPosition_norm_ge_one_of_boundary (by norm_num) (by norm_num) (hreg x hx).1
  · rw [cylinderPoint_eq (hreg x hx).1]
    exact outerSheet_planar u (wallField b v w) _ (hreg x hx).1 (hu ρ hρ _ (hreg x hx))

theorem stacking_sheet_lower {L : ℝ} (hL : 0 < L) :
    ∃ ε m : ℝ, 0 < ε ∧ 0 < m ∧ ∀ τ : ℝ, 0 < τ → τ ≤ Real.exp (-1) → ∀ {J : Type} [Fintype J] (b : ℝ) (v w : J → ℝ) (u : stackCylinder → ℝ), |b| ≤ L * (τ * |Real.log τ|) → ∑ j, |w j| ≤ L * τ →
      (∀ r : ℝ, 0 < r → ∀ (x : ℝ × ℝ) (hx : x ∈ wallRegion v r), u (⟨x.1, hx.1⟩, (x.2 : AddCircle (2 * Real.pi))) = wallField b v w x) →
      ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 → τ * |Real.log τ| * (1 + |Real.log ρ|) ≤ ε * ρ → ∀ q ∈ interior (wallRegion v ρ),
        LowerAt (fun q => outerSheet (4 / 5) u (cylinderPoint T₀ q)) (m * annulusRadius (4 / 5) q.1) q := by
  obtain ⟨ε, m, M, h1, h2, -, h⟩ := stacking_sheet_bounds hL
  exact ⟨ε, m, h1, h2, fun τ a1 a2 J _ b v w u a3 a4 a5 ρ a6 a7 a8 q hq => (h τ a1 a2 b v w u a3 a4 a5 ρ a6 a7 a8 q hq).1⟩


end Steklov.Realization.Nonlinear
