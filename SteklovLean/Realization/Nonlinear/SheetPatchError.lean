module

public import SteklovLean.Realization.Nonlinear.NeckInitialError

@[expose] public section

/-! **The initial error on a sheet, from the surface to the patches.** `SheetError` collects what is used of the chart `X` of a sheet: the bound of its derivative by the reference scale `λ`, the comparison of `λ` with the scale `R` of the surface,
and the bounds of `q = Ω R² H` along the sheet. `SheetError.patchBound`: then `chartCurvature X` satisfies the bound of `exists_source_of_patches` on patches whose size is smaller by the factor `Q`, polynomial in the constants. -/
noncomputable section
open scoped NNReal Topology ContDiff
namespace Steklov.Realization.Nonlinear
open Analytic Analytic.Holder Analytic.Neck Set Filter Analytic.Jets Metric Function SteklovLean.Realization.Finite
open SteklovLean.Realization.Finite.BridgeCurvature SteklovLean.Realization.Finite.FreeBoundary SteklovLean.Realization.Finite.InitialError SteklovLean.Realization.Finite.StackOuter
open SteklovLean.Realization.Finite.BridgeScale hiding patchPoint
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
local instance localInstance_e76831eb_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
local notation "Pl" => ℝ × ℝ
local notation "Phase" => ExteriorAmbient × ExteriorAmbient
local notation "Ω" => articleSectionTwoAuxiliaryAmbientOmega
local notation "W" => articleAuxiliaryRadialOmegaAmbient

/-- The curvature of a periodic chart is periodic. -/
theorem chartCurvature_periodic {β : Phase × ℝ → Phase} {X : Pl → ExteriorAmbient} (hX : ∀ t θ, X (t, θ + 2 * Real.pi) = X (t, θ)) (t θ : ℝ) :
    chartCurvature β X 1 (fun _ => 0) (t, θ + 2 * Real.pi) = chartCurvature β X 1 (fun _ => 0) (t, θ) := by
  have e (v : Pl) : patchPoint 0 (2 * Real.pi) 1 v = (v.1, v.2 + 2 * Real.pi) := Prod.ext (by simp [patchPoint]) (by simp [patchPoint, add_comm])
  have eX : (fun v => X (patchPoint 0 (2 * Real.pi) 1 v)) = X := funext fun v => by rw [e, hX]
  have n := chartNormal_patch 0 (2 * Real.pi) one_pos X
  have m : mean (surfaceEntries (auxiliaryChartGraph β X (chartNormal X) fun _ => 0) (t, θ)) = mean (surfaceEntries (auxiliaryChartGraph β X (chartNormal X) fun _ => 0) (patchPoint 0 (2 * Real.pi) 1 (t, θ))) := by
    refine mean_dilate one_pos fun k j => ?_
    rw [← surfaceEntries_patch 0 (2 * Real.pi) (auxiliaryChartGraph β X (chartNormal X) fun _ => 0) (t, θ) k j]
    have g : auxiliaryChartGraph β X (chartNormal X) (fun _ => 0) = fun v => auxiliaryChartGraph β X (chartNormal X) (fun _ => 0) (patchPoint 0 (2 * Real.pi) 1 v) := by
      funext v
      have n' := congrFun n v
      rw [eX] at n'
      change (β ((X v, (Ω (X v))⁻¹ • chartNormal X v), 0)).1 = (β ((X (patchPoint 0 (2 * Real.pi) 1 v), (Ω (X (patchPoint 0 (2 * Real.pi) 1 v)))⁻¹ • chartNormal X (patchPoint 0 (2 * Real.pi) 1 v)), 0)).1
      rw [← n', show X (patchPoint 0 (2 * Real.pi) 1 v) = X v from congrFun eX v]
    exact congrArg (fun Y => surfaceEntries Y (t, θ) (.inl (k, j))) g
  rw [e] at m
  simp only [chartCurvature]
  rw [← m, hX]

section
variable {ι : Type*} {a : ℝ} {τ c Sh : ι → ℝ} {lam : ℝ → ℝ}

/-- What is used of a chart `X` of a sheet in the surface `M` with the scale `R` and the function `q`. `L` bounds the derivative, `Kr` the reference scale by the scale of the surface, `Λ` the variation of the scale, `κ` is the size of the patches of the surface,
`B e^{-δt}` bounds `q`. -/
structure SheetError (M : Set ExteriorAmbient) (R q : ExteriorAmbient → ℝ) (α δ a : ℝ) (τ c Sh : ι → ℝ) (lam : ℝ → ℝ) (L Kr Λ κ B : ℝ) (X : Pl → ExteriorAmbient) : Prop where
  smooth : ∀ p ∈ openSheet a τ c Sh, ContDiffAt ℝ 2 X p
  inj : ∀ p ∈ openSheet a τ c Sh, Injective (fderiv ℝ X p)
  mem : ∀ p ∈ openSheet a τ c Sh, X p ∈ M
  upper : ∀ p ∈ openSheet a τ c Sh, ∀ v, ‖fderiv ℝ X p v‖ ≤ L * lam p.1 * ‖v‖
  ratio : ∀ p ∈ openSheet a τ c Sh, ∀ s, IsScaleAt τ c s p → lam p.1 * s ≤ Kr * R (X p)
  lip : ∀ p ∈ openSheet a τ c Sh, ∀ p' ∈ openSheet a τ c Sh, segment ℝ p p' ⊆ openSheet a τ c Sh → ∀ s, IsScaleAt τ c s p → 400 * dist p p' ≤ s → |R (X p) - R (X p')| ≤ Λ * (lam p.1 * dist p p')
  size : ∀ p ∈ openSheet a τ c Sh, |q (X p)| ≤ B * Real.exp (-δ * p.1)
  holder : ∀ p ∈ openSheet a τ c Sh, ∀ p' ∈ openSheet a τ c Sh, segment ℝ p p' ⊆ openSheet a τ c Sh → ∀ s, 0 ≤ s → s ≤ 1 → s ≤ κ → dist p p' ≤ s → 4 * L * (lam p.1 * dist p p') ≤ s * R (X p) → 4 * L * (lam p'.1 * dist p p') ≤ s * R (X p') →
    |q (X p) - q (X p')| ≤ B * Real.exp (-δ * p.1) * s ^ α

/-- The factor by which the patches are smaller than the distance to the centres. -/
def sheetErrorFactor (L Kr κ : ℝ) : ℝ := 8 * Kr * (256 + 128 * (L + 1) / min κ 1)

/-- There is a largest scale at a point outside the holes. -/
theorem exists_scaleAt [Finite ι] (hSh : ∀ j, 0 ≤ Sh j) {p : Pl} (hp : p ∈ openSheet a τ c Sh) : ∃ s, IsScaleAt τ c s p ∧ ∀ (ρ K : ℝ), ρ ≤ K → (∀ j, ρ ≤ K * holeDist (τ j) (c j) p) → ρ ≤ K * s := by
  rcases isEmpty_or_nonempty ι with h | h
  · exact ⟨1, ⟨one_pos, le_rfl, fun j => h.elim j⟩, fun ρ K h1 _ => by rwa [mul_one]⟩
  · obtain ⟨j, hj⟩ := Finite.exists_min fun j => holeDist (τ j) (c j) p
    refine ⟨min 1 (holeDist (τ j) (c j) p), ⟨lt_min one_pos ((hSh j).trans_lt (hp.2 j)), min_le_left _ _, fun k => (min_le_right _ _).trans (hj k)⟩, fun ρ K h1 h2 => ?_⟩
    rcases min_cases 1 (holeDist (τ j) (c j) p) with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e]
    · rwa [mul_one]
    · exact h2 j

theorem sheetErrorFactor_ge {L Kr κ : ℝ} (hL : 0 ≤ L) (hK : 1 ≤ Kr) (hκ : 0 < κ) : 2048 ≤ sheetErrorFactor L Kr κ := by
  have m0 : 0 < min κ 1 := lt_min hκ one_pos
  have : 0 ≤ 128 * (L + 1) / min κ 1 := by positivity
  unfold sheetErrorFactor
  nlinarith

/-- **From the surface to the patches.** -/
theorem SheetError.patchBound [Finite ι] {η : ℝ} {V : Set Phase} {β : Phase × ℝ → Phase} (fl : auxiliaryFlow η V β) (hV : ∀ x n : ExteriorAmbient, 1 ≤ ‖x‖ → ‖n‖ = 1 → (x, (Ω x)⁻¹ • n) ∈ V) {M : Set ExteriorAmbient} {ν : ExteriorAmbient → ExteriorAmbient}
    {H R : ExteriorAmbient → ℝ} (hν : unitNormalOn M ν) (hH : ∀ Y ∈ M, curvatureAt M (ν Y) Y (H Y)) (ext : ∀ Y ∈ M, 1 ≤ ‖Y‖) (hR : ∀ Y ∈ M, 0 < R Y) {α δ L Kr Λ κ B : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) (hL : 0 ≤ L) (hK : 1 ≤ Kr)
    (hΛ : 0 ≤ Λ) (hκ : 0 < κ) (hB : 0 ≤ B) (hSh : ∀ j, 0 ≤ Sh j) (hl : ∀ t, 0 < lam t) (hlam : ∀ t t', |t - t'| ≤ 1 → |lam t - lam t'| ≤ 3 * lam t * |t - t'|) {X : Pl → ExteriorAmbient}
    (h : SheetError M R (fun Y => W Y * R Y ^ 2 * H Y) α δ a τ c Sh lam L Kr Λ κ B X) {K' : ℝ} (hK' : 0 ≤ K') {ρ : Pl → ℝ} (hρ : ∀ p ∈ openSheet a τ c Sh, ρ p ≤ K' ∧ ∀ j, ρ p ≤ K' * holeDist (τ j) (c j) p) :
    SheetPatchBound α δ a τ c Sh lam ρ (K' * sheetErrorFactor L Kr κ) (Real.exp 1 * (1 + 4 * Λ) * 4 * B) (chartCurvature β X 1 fun _ => 0) := by
  intro p hp
  obtain ⟨s, hs, big⟩ := exists_scaleAt hSh hp
  have m0 : 0 < min κ 1 := lt_min hκ one_pos
  set Q₁ := 256 + 128 * (L + 1) / min κ 1 with eQ₁
  have eQ : sheetErrorFactor L Kr κ = 8 * Kr * Q₁ := rfl
  have q1 : 256 ≤ Q₁ := by
    have : 0 ≤ 128 * (L + 1) / min κ 1 := by positivity
    linarith
  have q2 : 128 * (L + 1) ≤ min κ 1 * Q₁ := by
    have : min κ 1 * (128 * (L + 1) / min κ 1) = 128 * (L + 1) := by field_simp
    have e : min κ 1 * Q₁ = min κ 1 * 256 + min κ 1 * (128 * (L + 1) / min κ 1) := by rw [eQ₁, mul_add]
    rw [e, this]
    linarith
  set Q := sheetErrorFactor L Kr κ
  have Q256 : 2048 ≤ Q := sheetErrorFactor_ge hL hK hκ
  have Q0 : 0 < Q := by linarith
  have QQ : Q₁ ≤ Q := by rw [eQ]; nlinarith
  have s0 := hs.pos
  let r := s / Q
  have r0 : 0 < r := by positivity
  have rs : Q * r = s := by simp only [r]; field_simp
  have rs' : 2048 * r ≤ s := by rw [← rs]; exact mul_le_mul_of_nonneg_right Q256 r0.le
  refine ⟨r, ⟨r0, by linarith [hs.le_one], fun j => by linarith [hs.le_dist j]⟩, ?_, fun E hE hEc hEb hEp => ?_⟩
  · rw [mul_assoc, rs]
    exact big _ _ (hρ p hp).1 (hρ p hp).2
  let P : Pl → Pl := patchPoint p.1 p.2 r
  have dP (v w : Pl) : dist (P v) (P w) = r * dist v w := dist_patchPoint r0.le v w
  have P0 : P 0 = p := Prod.ext (by simp [P, patchPoint]) (by simp [P, patchPoint])
  have near (v) (hv : v ∈ E) : dist p (P v) ≤ r := by
    have := dP 0 v
    rw [P0] at this
    rw [this, dist_zero_left]
    exact mul_le_of_le_one_right r0.le (mem_ball_zero_iff.mp (hEb hv)).le
  have near1 (v) (hv : v ∈ E) : |p.1 - (P v).1| ≤ r := by
    have := near v hv
    rw [Prod.dist_eq, Real.dist_eq] at this
    exact (le_max_left _ _).trans this
  have r1 : r ≤ 1 / 2048 := by linarith [hs.le_one]
  have mO (v) (hv : v ∈ E) : P v ∈ openSheet a τ c Sh := (hEp v hv).1
  have sc (v) (hv : v ∈ E) : IsScaleAt τ c (s / 2) (P v) := by
    refine ⟨by positivity, by linarith [hs.le_one], fun j => ?_⟩
    have := holeDist_sub_le (τ j) (c j) p (P v)
    linarith [near v hv, hs.le_dist j]
  let A := lam p.1 * r
  have A0 : 0 < A := mul_pos (hl _) r0
  have lam1 (v) (hv : v ∈ E) : lam p.1 ≤ 4 * lam (P v).1 ∧ lam (P v).1 ≤ 4 * lam p.1 := by
    have d1 := near1 v hv
    have k1 := hlam p.1 (P v).1 (by linarith)
    have k2 := hlam (P v).1 p.1 (by rw [abs_sub_comm]; linarith)
    rw [abs_sub_comm (P v).1 p.1] at k2
    have l1 := hl p.1
    have l2 := hl (P v).1
    have n1 := mul_le_mul_of_nonneg_left (show |p.1 - (P v).1| ≤ 1 by linarith) (show 0 ≤ 3 * lam p.1 by positivity)
    have n2 := mul_le_mul_of_nonneg_left (show |p.1 - (P v).1| ≤ 1 by linarith) (show 0 ≤ 3 * lam (P v).1 by positivity)
    constructor <;> linarith [(abs_le.mp k1).1, (abs_le.mp k2).1]
  have AR (v) (hv : v ∈ E) : Q₁ * A ≤ R (X (P v)) := by
    have k := h.ratio _ (mO v hv) _ (sc v hv)
    have k2 : 8 * Kr * (Q₁ * A) ≤ 8 * Kr * R (X (P v)) := by
      calc 8 * Kr * (Q₁ * A) = lam p.1 * (Q * r) := by rw [eQ]; simp only [A]; ring
        _ = lam p.1 * s := by rw [rs]
        _ ≤ 4 * lam (P v).1 * s := mul_le_mul_of_nonneg_right (lam1 v hv).1 s0.le
        _ ≤ _ := by linarith
    exact le_of_mul_le_mul_left k2 (by positivity)
  have RX (v) (hv : v ∈ E) : 0 < R (X (P v)) := hR _ (h.mem _ (mO v hv))
  -- the segments of the patch
  let D : Set Pl := P '' E
  have eP : P = fun v => p + r • v := funext fun v => Prod.ext rfl rfl
  have Dc : Convex ℝ D := by simp only [D, eP]; exact hEc.affinity p r
  have Do : IsOpen D := by
    simp only [D, eP]
    exact ((isOpenMap_add_left p).comp (isOpenMap_smul₀ r0.ne')) E hE
  have DO : D ⊆ openSheet a τ c Sh := by rintro _ ⟨v, hv, rfl⟩; exact mO v hv
  have pc : SurfacePiece M X D (fun _ => 1) (L * (4 * lam p.1)) 1 := by
    refine ⟨Do, Dc, fun x hx => h.smooth x (DO hx), fun x hx => h.inj x (DO hx), fun x hx => h.mem x (DO hx), fun _ _ => one_pos, ?_⟩
    rintro _ - _ ⟨v, hv, rfl⟩ - w
    refine (h.upper _ (mO v hv) w).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg w))
    rw [mul_one]
    exact mul_le_mul_of_nonneg_left (lam1 v hv).2 hL
  have into (x) (hx : x ∈ D) : ∀ᶠ q in 𝓝 x, X q ∈ M := by filter_upwards [Do.mem_nhds hx] with q hq using h.mem q (DO hq)
  have rd (x) (hx : x ∈ D) := chartCurvature_surface fl hV hν hH A (h.smooth x (DO hx)) (h.inj x (DO hx)) (into x hx) ((into x hx).mono fun q hq => ext _ hq)
  obtain ⟨σ, s1, s2⟩ := pc.sign hν fun x hx => (rd x hx).1
  let q := fun Y => W Y * R Y ^ 2 * H Y
  have eq (v) (hv : v ∈ E) : A ^ 2 * chartCurvature β X 1 (fun _ => 0) (P v) = σ * ((A / R (X (P v))) ^ 2 * q (X (P v))) := by
    have R0 := (RX v hv).ne'
    have e1 : A ^ 2 * chartCurvature β X 1 (fun _ => 0) (P v) = chartCurvature β X A (fun _ => 0) (P v) := by simp only [chartCurvature]; ring
    rw [e1, (rd _ (mem_image_of_mem P hv)).2, s2 _ (mem_image_of_mem P hv)]
    simp only [q]
    field_simp
  have mm (v) (hv : v ∈ E) : 0 < A / R (X (P v)) ∧ A / R (X (P v)) ≤ 1 := by
    refine ⟨div_pos A0 (RX v hv), (div_le_one (RX v hv)).mpr ?_⟩
    nlinarith [AR v hv]
  -- the weight
  let B' := Real.exp 1 * B * Real.exp (-δ * p.1)
  have B0 : 0 ≤ B' := by positivity
  have wt (v) (hv : v ∈ E) : B * Real.exp (-δ * (P v).1) ≤ B' := by
    have : Real.exp (-δ * (P v).1) ≤ Real.exp 1 * Real.exp (-δ * p.1) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have d1 := (abs_le.mp (near1 v hv)).2
      nlinarith
    calc _ ≤ B * (Real.exp 1 * Real.exp (-δ * p.1)) := mul_le_mul_of_nonneg_left this hB
      _ = B' := by simp only [B']; ring
  have sz (v) (hv : v ∈ E) : |q (X (P v))| ≤ B' := (h.size _ (mO v hv)).trans (wt v hv)
  have fin : B' * (1 + 4 * Λ) ≤ Real.exp 1 * (1 + 4 * Λ) * 4 * B * Real.exp (-δ * p.1) := by
    have : 0 ≤ B' * (1 + 4 * Λ) := by positivity
    calc B' * (1 + 4 * Λ) ≤ 4 * (B' * (1 + 4 * Λ)) := by linarith
      _ = _ := by simp only [B']; ring
  refine ⟨fun v hv => ?_, fun v hv w hw => ?_⟩
  · change |A ^ 2 * chartCurvature β X 1 (fun _ => 0) (P v)| ≤ _
    rw [eq v hv, abs_mul, s1, one_mul, abs_mul, abs_of_nonneg (sq_nonneg _)]
    have m2 : (A / R (X (P v))) ^ 2 ≤ 1 := pow_le_one₀ (mm v hv).1.le (mm v hv).2
    calc _ ≤ 1 * B' := mul_le_mul m2 (sz v hv) (abs_nonneg _) zero_le_one
      _ ≤ B' * (1 + 4 * Λ) := by nlinarith [mul_nonneg B0 hΛ]
      _ ≤ _ := fin
  · change |A ^ 2 * chartCurvature β X 1 (fun _ => 0) (P v) - A ^ 2 * chartCurvature β X 1 (fun _ => 0) (P w)| ≤ _ * dist v w ^ α
    rw [eq v hv, eq w hw]
    let e := dist v w
    have e0 : 0 ≤ e := dist_nonneg
    have e2 : e ≤ 2 := by
      have a1 := mem_ball_zero_iff.mp (hEb hv)
      have a2 := mem_ball_zero_iff.mp (hEb hw)
      calc e ≤ ‖v‖ + ‖w‖ := by simp only [e, dist_eq_norm]; exact norm_sub_le v w
        _ ≤ 2 := by linarith
    have sg : segment ℝ (P v) (P w) ⊆ openSheet a τ c Sh := (Dc.segment_subset (mem_image_of_mem P hv) (mem_image_of_mem P hw)).trans DO
    have dd : dist (P v) (P w) = r * e := dP v w
    let x := 64 * (L + 1) / Q₁ * e
    have x0 : 0 ≤ x := by positivity
    have xm : x ≤ min κ 1 := by
      have : 64 * (L + 1) / Q₁ ≤ min κ 1 / 2 := by rw [div_le_iff₀ (by linarith)]; linarith
      calc x ≤ min κ 1 / 2 * 2 := mul_le_mul this e2 e0 (by positivity)
        _ = _ := by ring
    have xe : x ≤ e := by
      have : 64 * (L + 1) / Q₁ ≤ 1 := by
        rw [div_le_one (by linarith)]
        nlinarith [min_le_right κ 1]
      exact mul_le_of_le_one_left e0 this
    have key (u) (hu : u ∈ E) : 4 * L * (lam (P u).1 * dist (P v) (P w)) ≤ x * R (X (P u)) := by
      have k1 := AR u hu
      have k2 := (lam1 u hu).2
      calc 4 * L * (lam (P u).1 * dist (P v) (P w)) ≤ 4 * L * (4 * lam p.1 * (r * e)) := by rw [dd]; gcongr
        _ = 16 * L * e * A := by simp only [A]; ring
        _ ≤ 64 * (L + 1) * e * A := by have : 0 ≤ e * A := by positivity
                                       nlinarith
        _ = x * (Q₁ * A) := by simp only [x]; field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left k1 x0
    have dx : dist (P v) (P w) ≤ x := by
      rw [dd]
      refine mul_le_mul_of_nonneg_right ?_ e0
      rw [le_div_iff₀ (by linarith)]
      calc r * Q₁ ≤ Q * r := by rw [mul_comm]; exact mul_le_mul_of_nonneg_right QQ r0.le
        _ ≤ 1 := by rw [rs]; exact hs.le_one
        _ ≤ _ := by linarith
    have hq : |q (X (P v)) - q (X (P w))| ≤ B' * e ^ α := by
      refine (h.holder _ (mO v hv) _ (mO w hw) sg x x0 (xm.trans (min_le_right _ _)) (xm.trans (min_le_left _ _)) dx (key v hv) (key w hw)).trans ?_
      exact mul_le_mul (wt v hv) (Real.rpow_le_rpow x0 xe hα.le) (Real.rpow_nonneg x0 _) B0
    have hm : |A / R (X (P v)) - A / R (X (P w))| ≤ Λ * e := by
      have R1 := RX v hv
      have R2 := RX w hw
      have k := h.lip _ (mO v hv) _ (mO w hw) sg _ (sc v hv) (by rw [dd]; nlinarith)
      have e1 : A / R (X (P v)) - A / R (X (P w)) = -(A / R (X (P v)) * ((R (X (P v)) - R (X (P w))) / R (X (P w)))) := by field_simp; ring
      rw [e1, abs_neg, abs_mul, abs_of_pos (mm v hv).1, abs_div, abs_of_pos R2]
      have k3 : |R (X (P v)) - R (X (P w))| / R (X (P w)) ≤ Λ * e := by
        rw [div_le_iff₀ R2]
        have k4 := AR w hw
        calc _ ≤ Λ * (4 * lam p.1 * (r * e)) := k.trans (by rw [dd]; gcongr; exact (lam1 v hv).2)
          _ = Λ * e * (4 * A) := by simp only [A]; ring
          _ ≤ _ := mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
      calc _ ≤ 1 * (Λ * e) := mul_le_mul (mm v hv).2 k3 (by positivity) zero_le_one
        _ = _ := one_mul _
    have ab (u) (hu : u ∈ E) : |A / R (X (P u))| ≤ 1 := by rw [abs_of_pos (mm u hu).1]; exact (mm u hu).2
    refine (ratio_holder zero_le_one s1 (ab v hv) (ab w hw) (sz w hw) hm hq hΛ e0).trans ?_
    have ee : e ≤ 2 * e ^ α := by
      rcases e0.eq_or_lt with z | z
      · rw [← z]; positivity
      · have k1 : e = e ^ α * e ^ (1 - α) := by rw [← Real.rpow_add z]; simp
        have k2 : e ^ (1 - α) ≤ 2 := (Real.rpow_le_rpow e0 e2 (by linarith)).trans (by
          calc (2 : ℝ) ^ (1 - α) ≤ 2 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
            _ = 2 := Real.rpow_one 2)
        calc e = e ^ α * e ^ (1 - α) := k1
          _ ≤ e ^ α * 2 := mul_le_mul_of_nonneg_left k2 (Real.rpow_nonneg e0 _)
          _ = _ := by ring
    have p0 : 0 ≤ e ^ α := Real.rpow_nonneg e0 _
    calc B' * (1 ^ 2 * e ^ α + 2 * 1 * (Λ * e)) ≤ B' * (1 ^ 2 * e ^ α + 2 * 1 * (Λ * (2 * e ^ α))) := by gcongr
      _ = B' * (1 + 4 * Λ) * e ^ α := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right fin p0

end

/-- **The source of the initial error on a reference sheet.** All constants that depend on the sheet are bounded by `K1 Y^N0`. -/
theorem exists_source_of_sheetError {α : ℝ≥0} (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) ≤ 1) {δ C Λ0 c0 K1 L Λ κ : ℝ} (N0 : ℕ) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) (hC : 1 ≤ C)
    (hΛ0 : 0 ≤ Λ0) (hc0 : 0 < c0) (hK1 : 1 ≤ K1) (hL : 0 ≤ L) (hΛ : 0 ≤ Λ) (hκ : 0 < κ) :
    ∃ (A : ℝ) (N : ℕ), 0 ≤ A ∧ ∀ (O : SheetOperatorData) {K r1 Kκ Y Kr B : ℝ} {X : Pl → ExteriorAmbient}, O.α = α → O.δ = δ → O.c0 = c0 → O.Admissible C Λ0 K r1 Kκ →
      1 / |O.T.d| ≤ Y → r1⁻¹ ≤ K1 * Y ^ N0 → K ≤ K1 * Y ^ N0 → 1 ≤ Kr → Kr ≤ K1 * Y ^ N0 → 0 ≤ B → (∀ t θ, X (t, θ + 2 * Real.pi) = X (t, θ)) →
      ∀ {η : ℝ} {V : Set Phase} {β : Phase × ℝ → Phase}, auxiliaryFlow η V β → (∀ x n : ExteriorAmbient, 1 ≤ ‖x‖ → ‖n‖ = 1 → (x, (Ω x)⁻¹ • n) ∈ V) → ∀ {M : Set ExteriorAmbient} {ν : ExteriorAmbient → ExteriorAmbient}
        {H R : ExteriorAmbient → ℝ}, unitNormalOn M ν → (∀ Y ∈ M, curvatureAt M (ν Y) Y (H Y)) → (∀ Y ∈ M, 1 ≤ ‖Y‖) → (∀ Y ∈ M, 0 < R Y) →
        SheetError M R (fun Y => W Y * R Y ^ 2 * H Y) α δ (filledDoublingA O.T.d) (sheetTau O.T.tF) (mixAngle O.T.θF O.T.θH) (sheetHole O.R O.T.tF) (filledDoublingScale O.T.d) L Kr Λ κ B X →
        ∃ q : O.src.Space, ‖q‖ ≤ A * Y ^ N * B ∧ ∀ p, filledDoublingA O.T.d < p.1 → O.T.outside O.R p →
          O.src.toFun q (sheetJetPoint (filledDoublingA O.T.d) p) = O.𝔯 (sheetJetPoint (filledDoublingA O.T.d) p) ^ 2 * chartCurvature β X 1 (fun _ => 0) p := by
  set q := 3 * Real.exp 12 with hq
  have hq1 : 1 ≤ q := by linarith [Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 12)]
  set F := 8 * (256 + 128 * (L + 1) / min κ 1) with hF
  have m0 : 0 < min κ 1 := lt_min hκ one_pos
  have hF1 : 1 ≤ F := by
    have : 0 ≤ 128 * (L + 1) / min κ 1 := by positivity
    linarith
  set K2 := (2 * C * q + 2 * K1 ^ 2) * (F * K1) with hK2
  have hCq : 0 ≤ C * q := by positivity
  have K1F : K1 ≤ F * K1 := le_mul_of_one_le_left (by linarith) hF1
  have hle : K1 ≤ K2 := by
    have : 1 ≤ 2 * C * q + 2 * K1 ^ 2 := by nlinarith
    exact K1F.trans (le_mul_of_one_le_left (by linarith) this)
  obtain ⟨A, N, hA, main⟩ := exists_source_of_reference_patches (α := α) hα hα1 (10 + 3 * N0) hδ hδ1 hC hΛ0 hc0 (hK1.trans hle)
  refine ⟨A * (Real.exp 1 * (1 + 4 * Λ) * 4), N, by positivity, ?_⟩
  intro O K r1 Kκ Y Kr B X e1 e2 e3 h hY hrY hKY hKr hKrY hB hX η V β fl hV M ν H R hν hH ext hR err
  subst e1 e2 e3
  have hY1 : 1 ≤ Y := (O.T.pole.one_le_inv O.T.le_half).trans hY
  have hY0 : 0 ≤ Y := by linarith
  have up := ReferenceSheet.source_isUpperScale (α := O.α) (δ := O.δ) (c0 := O.c0) hC hΛ0 O.𝔯 O.𝔯_nonneg O.pos h.small h.far h.top h.radii hY h.r1_pos h.r1_le h.one_le_K h.scale
  have y0 : 1 ≤ Y ^ N0 := one_le_pow₀ hY1
  have p1 : Y ^ N0 ≤ Y ^ (10 + 3 * N0) := pow_le_pow_right₀ hY1 (by omega)
  have mono : K1 * Y ^ N0 ≤ K2 * Y ^ (10 + 3 * N0) := mul_le_mul hle p1 (by positivity) (by linarith)
  set K' := 2 * C * (q * Y ^ 10) + 2 * K / r1
  have K'1 : 1 ≤ K' := up.one_le
  have Fr : 1 ≤ sheetErrorFactor L Kr κ := by linarith [sheetErrorFactor_ge hL hKr hκ]
  have hP := h.pieces
  have b1 : K' ≤ (2 * C * q + 2 * K1 ^ 2) * Y ^ (10 + 2 * N0) := by
    have h1 : K / r1 ≤ (K1 * Y ^ N0) * (K1 * Y ^ N0) := by
      rw [div_eq_mul_inv]
      exact mul_le_mul hKY hrY (inv_nonneg.mpr h.r1_pos.le) (by positivity)
    have p2 : Y ^ 10 ≤ Y ^ (10 + 2 * N0) := pow_le_pow_right₀ hY1 (by omega)
    have p3 : (Y ^ N0) ^ 2 ≤ Y ^ (10 + 2 * N0) := by rw [← pow_mul]; exact pow_le_pow_right₀ hY1 (by omega)
    have h2 := mul_le_mul_of_nonneg_left p3 (sq_nonneg K1)
    have h3 := mul_le_mul_of_nonneg_left p2 hCq
    calc K' = 2 * (C * q * Y ^ 10) + 2 * (K / r1) := by simp only [K']; ring
      _ ≤ 2 * (C * q * Y ^ (10 + 2 * N0)) + 2 * (K1 ^ 2 * Y ^ (10 + 2 * N0)) := by linarith
      _ = _ := by ring
  have b2 : sheetErrorFactor L Kr κ ≤ F * K1 * Y ^ N0 := by
    calc sheetErrorFactor L Kr κ = F * Kr := by simp only [sheetErrorFactor, F]; ring
      _ ≤ F * (K1 * Y ^ N0) := mul_le_mul_of_nonneg_left hKrY (by linarith)
      _ = _ := by ring
  have bound : K' * sheetErrorFactor L Kr κ ≤ K2 * Y ^ (10 + 3 * N0) := by
    calc _ ≤ (2 * C * q + 2 * K1 ^ 2) * Y ^ (10 + 2 * N0) * (F * K1 * Y ^ N0) := mul_le_mul b1 b2 (by linarith) (by positivity)
      _ = K2 * (Y ^ (10 + 2 * N0) * Y ^ N0) := by rw [hK2]; ring
      _ = _ := by rw [← pow_add]; congr 2; omega
  obtain ⟨g, g1, g2⟩ := main O.T O.𝔯 O.𝔯_nonneg O.pos h.small h.far h.top h.radii hY h.r1_pos h.r1_le h.one_le_K (hrY.trans mono) (hKY.trans mono) (one_le_mul_of_one_le_of_one_le K'1 Fr) bound h.scale
    (B := Real.exp 1 * (1 + 4 * Λ) * 4 * B) (by positivity) (chartCurvature_periodic hX)
    (err.patchBound fl hV hν hH ext hR hα hα1 hδ hδ1 hL hKr hΛ hκ hB (fun j => (hP.hole_pos j).le) (fun t => filledDoublingScale_pos_all O.T.pole.le O.T.le_half t) (fun t t' => filledDoublingScale_sub_le O.T.pole.le O.T.le_half) (by linarith)
      fun p hp => ⟨up.le p hp, up.le_dist p hp⟩)
  exact ⟨g, g1.trans_eq (by ring), g2⟩


end Steklov.Realization.Nonlinear
