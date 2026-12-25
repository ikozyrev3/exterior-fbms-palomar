module

public import SteklovLean.Realization.Analytic.SheetPerturbationMap
public import SteklovLean.Realization.Nonlinear.SheetEstimate
public import SteklovLean.Realization.Nonlinear.SheetSource
public import SteklovLean.Realization.Nonlinear.WholeNeck

@[expose] public section

/-! **lem:nonlinear on a whole sheet from its patches.** The remainder of the normalized curvature of the chart `X` of a sheet with holes, read at the interior points as the operators of `IsPerturbation` are, is
an element of the source space of the sheet, and it satisfies the quadratic estimate there. The gain `1/(λ r)` of the patches pays for the weight `e^{δ t}` on the end, since `λ` grows like `eᵗ` and `δ ≤ 1`;
no decay of the heights is needed, so the free constant on the end is allowed. -/
noncomputable section
open Set Metric Filter
open scoped ContDiff Topology NNReal
namespace Steklov.Realization.Nonlinear
open Analytic Analytic.Jets Analytic.Neck Analytic.Holder
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.FreeBoundary
open SteklovLean.Realization.Finite.BridgeScale (crossOf unitCross)
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
local notation "Phase" => ExteriorAmbient × ExteriorAmbient
local notation "W" => articleAuxiliaryRadialOmegaAmbient
local instance localInstance_fbf8e3c4_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

section Dilation

/-- The mean curvature does not change under a dilation of the coordinates. -/
theorem mean_dilate {a b : Entry → ℝ} {r : ℝ} (hr : 0 < r) (hb : ∀ k j, b (.inl (k, j)) = r ^ jetOrder j.succ * a (.inl (k, j))) : mean b = mean a := by
  have o0 : jetOrder (0 : Fin 5).succ = 1 := rfl
  have o1 : jetOrder (1 : Fin 5).succ = 1 := rfl
  have o2 : jetOrder (2 : Fin 5).succ = 2 := rfl
  have o3 : jetOrder (3 : Fin 5).succ = 2 := rfl
  have o4 : jetOrder (4 : Fin 5).succ = 2 := rfl
  have hr0 := hr.ne'
  have d (i j : Fin 5) : dot b i j = r ^ jetOrder i.succ * r ^ jetOrder j.succ * dot a i j := by simp only [dot, hb]; ring
  have g : gdet b = (r ^ 2) ^ 2 * gdet a := by simp only [gdet, d, o0, o1]; ring
  have gi : (gdet b)⁻¹ = (r⁻¹ ^ 2) ^ 2 * (gdet a)⁻¹ := by rw [g, mul_inv, ← inv_pow, ← inv_pow]
  have j1 : i11 b = r⁻¹ ^ 2 * i11 a := by simp only [i11, d, gi, o1]; field_simp
  have j2 : i12 b = r⁻¹ ^ 2 * i12 a := by simp only [i12, d, gi, o0, o1]; field_simp
  have j3 : i22 b = r⁻¹ ^ 2 * i22 a := by simp only [i22, d, gi, o0]; field_simp
  have sq : (Real.sqrt (gdet b))⁻¹ = r⁻¹ ^ 2 * (Real.sqrt (gdet a))⁻¹ := by
    rw [g, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity), mul_inv, inv_pow]
  have s (i : Fin 5) : sff b i = r ^ jetOrder i.succ * sff a i := by
    have t : trip b i = r ^ 2 * r ^ jetOrder i.succ * trip a i := by simp only [trip, hb, o0, o1]; ring
    simp only [sff, t, sq]
    field_simp
  simp only [mean, j1, j2, j3, s, o2, o3, o4]
  field_simp

variable (t θ : ℝ) {r : ℝ}

theorem surfaceEntries_patch (Y : ℝ × ℝ → ExteriorAmbient) (v : ℝ × ℝ) (k : Fin 3) (j : Fin 5) :
    surfaceEntries (fun v => Y (patchPoint t θ r v)) v (.inl (k, j)) = r ^ jetOrder j.succ * surfaceEntries Y (patchPoint t θ r v) (.inl (k, j)) := jetOf_patch Y t θ r k j.succ v

theorem vjet_patch (u : ℝ × ℝ → ℝ) (v : ℝ × ℝ) (m : Fin 6) : vjet (fun v => u (patchPoint t θ r v)) v m = r ^ jetOrder m * vjet u (patchPoint t θ r v) m := by
  have h1 : fderiv ℝ (fun v => u (patchPoint t θ r v)) = fun v => r • fderiv ℝ u (patchPoint t θ r v) := funext (fderiv_patch u t θ r)
  have h2 (v) : fderiv ℝ (fun v => r • fderiv ℝ u (patchPoint t θ r v)) v = r • (r • fderiv ℝ (fderiv ℝ u) (patchPoint t θ r v)) := by
    rw [← fderiv_patch (fderiv ℝ u)]
    exact congrFun (fderiv_const_smul_field (𝕜 := ℝ) (f := fun v => fderiv ℝ u (patchPoint t θ r v)) r) v
  fin_cases m <;> simp [vjet, jetOrder, h1, h2] <;> ring

theorem chartNormal_patch (hr : 0 < r) (X : ℝ × ℝ → ExteriorAmbient) : chartNormal (fun v => X (patchPoint t θ r v)) = fun v => chartNormal X (patchPoint t θ r v) := by
  funext v
  have c : crossOf (r • fderiv ℝ X (patchPoint t θ r v)) = r ^ 2 • crossOf (fderiv ℝ X (patchPoint t θ r v)) := by
    ext i
    fin_cases i <;> simp [crossOf, articleAmbientCross, cross_apply] <;> ring
  have p : (0 : ℝ) < r ^ 2 := by positivity
  simp only [chartNormal, fderiv_patch, unitCross, c]
  rw [norm_smul, Real.norm_of_nonneg p.le, smul_smul]
  congr 1
  rcases eq_or_ne ‖crossOf (fderiv ℝ X (patchPoint t θ r v))‖ 0 with h | h
  · simp [h]
  · field_simp

/-- **The remainder on a patch**: at the scale `R` it is `R²` times the remainder of the chart itself. No regularity is used. -/
theorem chartRemainder_patch (hr : 0 < r) (β : Phase × ℝ → Phase) (X : ℝ × ℝ → ExteriorAmbient) (R : ℝ) (u : ℝ × ℝ → ℝ) (v : ℝ × ℝ) :
    Nonlinear.chartRemainder β (fun v => X (patchPoint t θ r v)) R (fun v => u (patchPoint t θ r v)) v = R ^ 2 * Nonlinear.chartRemainder β X 1 u (patchPoint t θ r v) := by
  have m (w : ℝ × ℝ → ℝ) : mean (surfaceEntries (auxiliaryChartGraph β (fun v => X (patchPoint t θ r v)) (chartNormal fun v => X (patchPoint t θ r v)) fun v => w (patchPoint t θ r v)) v) =
      mean (surfaceEntries (auxiliaryChartGraph β X (chartNormal X) w) (patchPoint t θ r v)) := by
    rw [chartNormal_patch t θ hr]
    exact mean_dilate hr fun k j => surfaceEntries_patch t θ (auxiliaryChartGraph β X (chartNormal X) w) v k j
  have j : conjJacobi (surfaceEntries (fun v => X (patchPoint t θ r v)) v) (vjet (fun v => u (patchPoint t θ r v)) v) = conjJacobi (surfaceEntries X (patchPoint t θ r v)) (vjet u (patchPoint t θ r v)) := by
    rw [show vjet (fun v => u (patchPoint t θ r v)) v = fun m => r ^ jetOrder m * vjet u (patchPoint t θ r v) m from funext (vjet_patch t θ u v)]
    exact conjJacobi_dilate hr (fun k j => surfaceEntries_patch t θ X v k j) (fun j => jetOf_patch (fun v => scalarEmb (W (X v))) t θ r 0 j v) _
  have m0 := m fun _ => 0
  simp only [Nonlinear.chartRemainder]
  rw [m u, m0, j]
  ring

/-- The remainder of a periodic chart at a periodic height is periodic. -/
theorem chartRemainder_periodic {β : Phase × ℝ → Phase} {X : ℝ × ℝ → ExteriorAmbient} {u : ℝ × ℝ → ℝ} (hX : ∀ t θ, X (t, θ + 2 * Real.pi) = X (t, θ)) (hu : ∀ t θ, u (t, θ + 2 * Real.pi) = u (t, θ)) (t θ : ℝ) :
    Nonlinear.chartRemainder β X 1 u (t, θ + 2 * Real.pi) = Nonlinear.chartRemainder β X 1 u (t, θ) := by
  have e (v : ℝ × ℝ) : patchPoint 0 (2 * Real.pi) 1 v = (v.1, v.2 + 2 * Real.pi) := Prod.ext (by simp [patchPoint]) (by simp [patchPoint, add_comm])
  have h := chartRemainder_patch 0 (2 * Real.pi) one_pos β X 1 u (t, θ)
  simp only [e, hX, hu, one_pow, one_mul] at h
  exact h.symm

theorem vjet_eq_smoothJet {u : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (h : ContDiffAt ℝ 2 u p) (m : Fin 6) : vjet u p m = smoothJet u m p := by
  have d : DifferentiableAt ℝ (fderiv ℝ u) p := (h.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have k (x y : ℝ × ℝ) : fderiv ℝ (fderiv ℝ u) p x y = partialD x (partialD y u) p := by
    change _ = fderiv ℝ (fun q => fderiv ℝ u q y) p x
    rw [fderiv_clm_apply d (differentiableAt_const y)]
    simp
  fin_cases m
  exacts [rfl, rfl, rfl, k _ _, k _ _, k _ _]
end Dilation

section Sheet
variable {ι : Type*} {a S : ℝ} {τ c Sh κ : ι → ℝ}

/-- **The quadratic estimate on the patches of a sheet**: at every point there is a size `r` as in `SheetPatchBound`, with `μ e^{δt} ≤ λ r`, such that the chart satisfies `QuadraticOn` at the scale `λ r` on the convex
patches of size `r`. -/
def SheetQuadratic (β : Phase × ℝ → Phase) (α δ a : ℝ) (τ c Sh : ι → ℝ) (lam : ℝ → ℝ) (ρ : ℝ × ℝ → ℝ) (K μ ρ₀ K₀ : ℝ) (X : ℝ × ℝ → ExteriorAmbient) : Prop :=
  ∀ p ∈ openSheet a τ c Sh, ∃ r, IsScaleAt τ c r p ∧ ρ p ≤ K * r ∧ μ * Real.exp (δ * p.1) ≤ lam p.1 * r ∧ ∀ E : Set (ℝ × ℝ), IsOpen E → Convex ℝ E → E ⊆ ball 0 1 →
    (∀ v ∈ E, patchPoint p.1 p.2 r v ∈ openSheet a τ c Sh) → QuadraticOn β α (lam p.1 * r) ρ₀ K₀ E fun v => X (patchPoint p.1 p.2 r v)

/-- **From the quadratic estimate on patches to the bounds of the difference of the remainders.** -/
theorem SheetQuadratic.patchBound [Finite ι] {α : ℝ≥0} {β : Phase × ℝ → Phase} {δ K μ ρ₀ K₀ M M' e : ℝ} {lam : ℝ → ℝ} {ρ : ℝ × ℝ → ℝ} {X : ℝ × ℝ → ExteriorAmbient} {u u' : ℝ × ℝ → ℝ}
    (h : SheetQuadratic β α δ a τ c Sh lam ρ K μ ρ₀ K₀ X) (ha : 0 ≤ a) (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) ≤ 1) (hS : 0 ≤ S) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) (hP : SheetPieces a S τ c Sh κ)
    (hμ : 0 < μ) (hρ₀ : 0 < ρ₀) (hK₀ : 0 ≤ K₀) (hM : 0 ≤ M) (hM' : 0 ≤ M') (he : 0 ≤ e) (hu : IsSheetHeight α δ a S τ c Sh κ u M) (hu' : IsSheetHeight α δ a S τ c Sh κ u' M')
    (hd : IsSheetHeight α δ a S τ c Sh κ (fun q => u q - u' q) e) (s1 : 217600 * M ≤ ρ₀ * min 1 μ) (s1' : 217600 * M' ≤ ρ₀ * min 1 μ) :
    SheetPatchBound α δ a τ c Sh lam ρ K (217600 ^ 2 * (K₀ / μ * ((M + M') * e))) fun p => Nonlinear.chartRemainder β X 1 u p - Nonlinear.chartRemainder β X 1 u' p := by
  intro p hp
  obtain ⟨r, hr, hρr, hμr, main⟩ := h p hp
  refine ⟨r, hr, hρr, fun E oE cE bE sE => ?_⟩
  have r0 := hr.pos
  have R0 : 0 < lam p.1 * r := (mul_pos hμ (Real.exp_pos _)).trans_le hμr
  have e1 : 1 ≤ Real.exp (δ * p.1) := Real.one_le_exp (mul_nonneg hδ (ha.trans hp.1.le))
  have μR : μ ≤ lam p.1 * r := (le_mul_of_one_le_right hμ.le e1).trans hμr
  have m1 : ρ₀ * min 1 μ ≤ ρ₀ := mul_le_of_le_one_right hρ₀.le (min_le_left _ _)
  have m2 : ρ₀ * min 1 μ ≤ ρ₀ * (lam p.1 * r) := mul_le_mul_of_nonneg_left ((min_le_right _ _).trans μR) hρ₀.le
  have jb {w : ℝ × ℝ → ℝ} {N : ℝ} (hN : 0 ≤ N) (hw : IsSheetHeight α δ a S τ c Sh κ w N) (m) := hw.patch_bound_half (t := p.1) (θ := p.2) (D := E) hα hα1 hN hP hS hδ hδ1 r0 hr.le_one sE m
  have cw {w : ℝ × ℝ → ℝ} {N : ℝ} (hw : IsSheetHeight α δ a S τ c Sh κ w N) (v) (hv : v ∈ E) : ContDiffAt ℝ 2 w (patchPoint p.1 p.2 r v) := hw.regular _ (sE v hv).1
  have cp : ContDiff ℝ 2 (patchPoint p.1 p.2 r) := by unfold patchPoint; fun_prop
  have ej {w : ℝ × ℝ → ℝ} {N : ℝ} (hw : IsSheetHeight α δ a S τ c Sh κ w N) (v) (hv : v ∈ E) (m : Fin 6) : vjet (fun v => w (patchPoint p.1 p.2 r v)) v m = patchJet p.1 p.2 r w m v := by
    rw [vjet_patch, vjet_eq_smoothJet (cw hw v hv)]; rfl
  have q := main E oE cE bE (fun v hv => (sE v hv).1) (fun v => u (patchPoint p.1 p.2 r v)) (fun v => u' (patchPoint p.1 p.2 r v)) (217600 * M) (217600 * M') (217600 * e)
    (fun v hv => (cw hu v hv).comp v cp.contDiffAt) (fun v hv => (cw hu' v hv).comp v cp.contDiffAt) (by positivity) (by positivity) (by positivity) (s1.trans m1) (s1'.trans m1) (s1.trans m2) (s1'.trans m2)
    (vb_of_coordinates (by positivity) (jb hM hu) (ej hu)) (vb_of_coordinates (by positivity) (jb hM' hu') (ej hu')) (vb_of_coordinates (by positivity) (jb he hd) fun v hv m => by
      rw [Pi.sub_apply, ej hu v hv, ej hu' v hv]
      simp only [patchJet]
      have := smoothJet_combination (-1) (cw hu' v hv) (cw hu v hv) m
      rw [show (fun q => u q - u' q) = fun q => -1 * u' q + u q from funext fun q => by ring, this]
      ring)
  refine (q.congr fun v _ => ?_).mono (hd_nonneg _) ?_
  · rw [chartRemainder_patch _ _ r0, chartRemainder_patch _ _ r0]; ring
  · have k : K₀ / (lam p.1 * r) ≤ K₀ / μ * Real.exp (-δ * p.1) := by
      calc K₀ / (lam p.1 * r) ≤ K₀ / (μ * Real.exp (δ * p.1)) := div_le_div_of_nonneg_left hK₀ (by positivity) hμr
        _ = _ := by rw [neg_mul, Real.exp_neg]; field_simp
    have n : 0 ≤ (217600 * M + 217600 * M') * (217600 * e) := by positivity
    refine (mul_le_mul_of_nonneg_right k n).trans (le_of_eq (by ring))
end Sheet


end Steklov.Realization.Nonlinear
