module

public import SteklovLean.Realization.Analytic.StackingCutConormal

@[expose] public section

/-! **prop:operator, the coefficients of the auxiliary conormal on a cut.** The derivative traces are taken along the auxiliary conormal `Ω⁻¹ η` (lem:conormal). In the logarithmic polar
coordinates `(ρ, φ)` at the cut the derivative is `R Ω⁻¹ con₁ ∂_ρ u + R Ω⁻¹ con₂ ∂_φ u`, with coefficients that depend only on the chart. The bounds on arcs of fixed length are glued by
`HB1.glue`. `CollarPiece.cut_coefficients`: on a whole open half cut of the stacking the coefficients differ from those of the catenoid by `C √τ |log τ|` in `C^{1,α}`. -/
noncomputable section
open scoped NNReal Topology ContDiff
namespace Steklov.Realization.Analytic
open Holder Neck Set Filter Jets Metric Collar SteklovLean.Realization.Finite SteklovLean.Realization.Finite.AnnulusGraph SteklovLean.Realization.Finite.StackOuter
open SteklovLean.Realization.Finite.BridgeScale
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "T₀" => Real.artanh (4 / 5 : ℝ)

/-- The entries of a chart with the factor `Ω`. -/
def chartEntries (Y : ℝ × ℝ → ExteriorAmbient) (p : ℝ × ℝ) : Entry → ℝ := entries (jetOf Y) (scalarJet fun v => articleAuxiliaryRadialOmegaAmbient (Y v)) p

/-- **Gluing of `C^{1,α}` bounds** on arcs of length `ρ` about the points of an open set. -/
theorem HB1.glue {J : Set ℝ} (hJ : IsOpen J) {α B ρ : ℝ} {f : ℝ → ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hB : 0 ≤ B)
    (h : ∀ x ∈ J, HB1 {s | |s| < 1 ∧ x + ρ * s ∈ J} α B fun s => f (x + ρ * s)) : HB1 J α (2 * ρ⁻¹ ^ 2 * B) f := by
  have ρ1 : 1 ≤ ρ⁻¹ := (one_le_inv₀ hρ).mpr hρ1
  have hh := hd_nonneg (Y := ℝ) α
  -- a local bound at the size `ρ` gives a bound on `J`
  have key (g : ℝ → ℝ) (b : ℝ) (hb : 0 ≤ b) (hg : ∀ x ∈ J, |g x| ≤ b ∧ ∀ s, |s| < 1 → x + ρ * s ∈ J → |g x - g (x + ρ * s)| ≤ b * |s| ^ α) : HB J (hd α) (2 * ρ⁻¹ * b) g := by
    have r1 : b ≤ 2 * ρ⁻¹ * b := le_mul_of_one_le_left hb (by linarith)
    refine ⟨fun x hx => (hg x hx).1.trans r1, fun x hx y hy => ?_⟩
    have e : x + ρ * (ρ⁻¹ * (y - x)) = y := by field_simp; ring
    have n : |ρ⁻¹ * (y - x)| = ρ⁻¹ * dist x y := by rw [abs_mul, abs_of_pos (by positivity), dist_comm, Real.dist_eq]
    have pw : (ρ⁻¹ * dist x y) ^ α ≤ ρ⁻¹ * dist x y ^ α := by
      rw [Real.mul_rpow (by positivity) dist_nonneg]
      refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg dist_nonneg _)
      exact (Real.rpow_le_rpow_of_exponent_le ρ1 hα1).trans_eq (Real.rpow_one _)
    have pd : 0 ≤ dist x y ^ α := Real.rpow_nonneg dist_nonneg _
    change _ ≤ _ * dist x y ^ α
    rcases lt_or_ge (ρ⁻¹ * dist x y) 1 with h1 | h1
    · have := (hg x hx).2 (ρ⁻¹ * (y - x)) (by rwa [n]) (by rwa [e])
      rw [e, n] at this
      refine this.trans ((mul_le_mul_of_nonneg_left pw hb).trans ?_)
      have : 0 ≤ b * (ρ⁻¹ * dist x y ^ α) := by positivity
      linarith
    · have h2 := (Real.one_le_rpow h1 hα).trans pw
      have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 2 * b)
      have h4 : |g x - g y| ≤ 2 * b := (abs_sub _ _).trans (by linarith [(hg x hx).1, (hg y hy).1])
      linarith
  have zero (x : ℝ) (hx : x ∈ J) : (0 : ℝ) ∈ {s | |s| < 1 ∧ x + ρ * s ∈ J} := ⟨by simp, by simpa using hx⟩
  -- the derivative
  have dv (x : ℝ) (hx : x ∈ J) : ∃ F' : ℝ → ℝ, HB {s | |s| < 1 ∧ x + ρ * s ∈ J} (hd α) B F' ∧ ∀ s, |s| < 1 → x + ρ * s ∈ J → HasDerivAt f (ρ⁻¹ * F' s) (x + ρ * s) := by
    obtain ⟨-, F', h2, h3⟩ := h x hx
    refine ⟨F', h3, fun s hs hs' => ?_⟩
    have o : IsOpen {s : ℝ | |s| < 1 ∧ x + ρ * s ∈ J} := (isOpen_lt continuous_abs continuous_const).inter (hJ.preimage (by fun_prop))
    have d := (h2 s ⟨hs, hs'⟩).hasDerivAt (o.mem_nhds ⟨hs, hs'⟩)
    have l : HasDerivAt (fun y : ℝ => ρ⁻¹ * (y - x)) ρ⁻¹ (x + ρ * s) := by simpa using ((hasDerivAt_id (x + ρ * s)).sub_const x).const_mul ρ⁻¹
    have es : ρ⁻¹ * (x + ρ * s - x) = s := by field_simp; ring
    have c := HasDerivAt.comp_of_eq (x + ρ * s) d l es.symm
    have ef : (fun s => f (x + ρ * s)) ∘ (fun y => ρ⁻¹ * (y - x)) = f := by
      funext y
      change f (x + ρ * (ρ⁻¹ * (y - x))) = f y
      congr 1; field_simp; ring
    rw [ef, mul_comm] at c
    exact c
  have sub0 (s : ℝ) : hd α (0 : ℝ) s = |s| ^ α := by rw [hd, dist_comm, Real.dist_eq, sub_zero]
  refine ⟨(key f B hB fun x hx => ⟨?_, fun s hs hs' => ?_⟩).mono hh ?_, deriv f, fun x hx => ?_, (key (deriv f) (ρ⁻¹ * B) (by positivity) fun x hx => ?_).mono hh (le_of_eq (by ring))⟩
  · simpa using (h x hx).1.bound 0 (zero x hx)
  · have := (h x hx).1.incr 0 (zero x hx) s ⟨hs, hs'⟩
    rw [sub0] at this
    simpa using this
  · have : ρ⁻¹ ≤ ρ⁻¹ ^ 2 := le_self_pow₀ ρ1 two_ne_zero
    exact mul_le_mul_of_nonneg_right (by linarith) hB
  · obtain ⟨F', -, h2⟩ := dv x hx
    have := h2 0 (by simp) (by simpa using hx)
    rw [mul_zero, add_zero] at this
    exact this.differentiableAt.hasDerivAt.hasDerivWithinAt
  · obtain ⟨F', h1, h2⟩ := dv x hx
    have d0 := (h2 0 (by simp) (by simpa using hx)).deriv
    rw [mul_zero, add_zero] at d0
    refine ⟨?_, fun s hs hs' => ?_⟩
    · rw [d0, abs_mul, abs_of_pos (by positivity : 0 < ρ⁻¹)]
      exact mul_le_mul_of_nonneg_left (h1.bound 0 (zero x hx)) (by positivity)
    · rw [d0, (h2 s hs hs').deriv, ← mul_sub, abs_mul, abs_of_pos (by positivity : 0 < ρ⁻¹), mul_assoc]
      have := h1.incr 0 (zero x hx) s ⟨hs, hs'⟩
      rw [sub0] at this
      exact mul_le_mul_of_nonneg_left this (by positivity)

/-- The coefficients of the auxiliary conormal in the coordinates of a patch of size `r`. -/
theorem aux_patch (Y : ℝ × ℝ → ExteriorAmbient) (t θ : ℝ) {r : ℝ} (hr : 0 < r) (v : ℝ × ℝ) :
    aux1 (chartEntries (fun v => Y (patchPoint t θ r v)) v) = r⁻¹ * aux1 (chartEntries Y (patchPoint t θ r v)) ∧
    aux2 (chartEntries (fun v => Y (patchPoint t θ r v)) v) = r⁻¹ * aux2 (chartEntries Y (patchPoint t θ r v)) := by
  have hw (j : Fin 6) : chartEntries (fun v => Y (patchPoint t θ r v)) v (.inr j) = r ^ jetOrder j * chartEntries Y (patchPoint t θ r v) (.inr j) :=
    jetOf_patch (fun v => scalarEmb (articleAuxiliaryRadialOmegaAmbient (Y v))) t θ r 0 j v
  have k (u : Fin 6 → ℝ) := conormal_dilate (a := chartEntries Y (patchPoint t θ r v)) (b := chartEntries (fun v => Y (patchPoint t θ r v)) v) hr (fun k j => jetOf_patch Y t θ r k j.succ v) hw u
  have k1 := k ![0, 1, 0, 0, 0, 0]
  have k2 := k ![0, 0, 1, 0, 0, 0]
  simp [conormal, jetOrder] at k1 k2
  have w0 := hw 0
  simp only [jetOrder, Matrix.cons_val_zero, pow_zero, one_mul] at w0
  simp only [aux1, aux2, w0, ← k1, ← k2]
  constructor <;> field_simp

/-- A function of the coordinate of a mark in the logarithmic polar coordinates: `(ρ, φ)` is the point `R e^{ρ + iφ}`, and `{ρ = 0}` is the cut. -/
def cutChart (R : ℝ) (Z : ℂ → ExteriorAmbient) (x : ℝ × ℝ) : ExteriorAmbient := Z ((R : ℂ) * Complex.exp (Jets.planeC x))

theorem polarCutPoint_patch (R φ : ℝ) (v : ℝ × ℝ) : polarCutPoint R φ v = (R : ℂ) * Complex.exp (Jets.planeC (patchPoint 0 φ (1 / 40) v)) := by
  rw [polarCutPoint, polarExp, mul_assoc, ← Complex.exp_add]
  congr 2
  refine Complex.ext ?_ ?_ <;> simp [patchPoint, Jets.planeC_apply]

/-- **The coefficients of the auxiliary conormal on a half cut of the stacking.** The first chart is the critical catenoid, the second the surface read through its collar map. -/
theorem CollarPiece.cut_coefficients {σ C₁ : ℝ} (hσ : σ ≤ 1 / 5) (hC₁ : 0 ≤ C₁) : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ (θ : ℝ) (u : stackCylinder → ℝ) (Z : ℂ → ExteriorAmbient), CollarPiece σ C₁ τ θ u Z →
    ∀ α : ℝ, 0 ≤ α → α ≤ 1 → let R := 5 / 2 * Real.sqrt τ
      let Y := cutChart R fun y => (normalPhase (4 / 5) (markPoint (4 / 5) θ y)).1
      HB1 (Ioo (-(Real.pi / 2)) (Real.pi / 2)) α (C * (Real.sqrt τ * |Real.log τ|)) (fun φ => R * aux1 (chartEntries Y (0, φ)) - R * aux1 (chartEntries (cutChart R Z) (0, φ))) ∧
      HB1 (Ioo (-(Real.pi / 2)) (Real.pi / 2)) α (C * (Real.sqrt τ * |Real.log τ|)) (fun φ => R * aux2 (chartEntries Y (0, φ)) - R * aux2 (chartEntries (cutChart R Z) (0, φ))) := by
  obtain ⟨C, hC, main⟩ := CollarPiece.polar hσ hC₁
  refine ⟨2 * (1 / 40 : ℝ)⁻¹ ^ 2 * C, by positivity, ?_⟩
  filter_upwards [main, self_mem_nhdsWithin] with τ main ht
  have ht : 0 < τ := ht
  intro θ u Z hZ α hα hα1 R Y
  have hR : 0 < R := by positivity
  set e := C * (Real.sqrt τ * |Real.log τ|) with he
  have e0 : 0 ≤ e := by positivity
  have loc (φ : ℝ) (hφ : φ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
      HB1 {s | |s| < 1 ∧ φ + 1 / 40 * s ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)} α e (fun s => R * aux1 (chartEntries Y (0, φ + 1 / 40 * s)) - R * aux1 (chartEntries (cutChart R Z) (0, φ + 1 / 40 * s))) ∧
      HB1 {s | |s| < 1 ∧ φ + 1 / 40 * s ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)} α e (fun s => R * aux2 (chartEntries Y (0, φ + 1 / 40 * s)) - R * aux2 (chartEntries (cutChart R Z) (0, φ + 1 / 40 * s))) := by
    have c := main θ u Z hZ α φ hα hα1 (abs_le.mpr ⟨hφ.1.le, hφ.2.le⟩)
    set S := annulusRadius (4 / 5) (T₀ + R * Real.cos φ / (4 / 5)) * (R / 4) with hS
    have cs : 0 ≤ Real.cos φ := (Real.cos_pos_of_mem_Ioo hφ).le
    have l := radius_half (c := 4 / 5) (by norm_num) (by norm_num) (t := T₀ + R * Real.cos φ / (4 / 5)) (le_add_of_nonneg_right (by positivity))
    have hS8 : R / 8 ≤ S := by have := mul_le_mul_of_nonneg_right l (by positivity : 0 ≤ R / 4); linarith
    have S0 : 0 < S := by linarith
    have slice : {s | ((0 : ℝ), s) ∈ polarCutDomain φ} = {s | |s| < 1 ∧ φ + 1 / 40 * s ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)} := by
      ext s
      change (0, s) ∈ ball (0 : ℝ × ℝ) 1 ∧ |φ + s / 40| < Real.pi / 2 ↔ _
      rw [mem_ball_zero_iff, Prod.norm_def, abs_lt, show φ + s / 40 = φ + 1 / 40 * s by ring]
      simp
    have pp (s : ℝ) : patchPoint 0 φ (1 / 40) (0, s) = (0, φ + 1 / 40 * s) := by simp [patchPoint]
    have ch (W : ℂ → ExteriorAmbient) : (fun v => W (polarCutPoint R φ v)) = fun v => cutChart R W (patchPoint 0 φ (1 / 40) v) := funext fun v => by rw [polarCutPoint_patch]; rfl
    obtain ⟨c1, c2⟩ : HB1 {s | ((0 : ℝ), s) ∈ polarCutDomain φ} α e (fun s => S * aux1 (chartEntries (fun v => (normalPhase (4 / 5) (markPoint (4 / 5) θ (polarCutPoint R φ v))).1) (0, s)) - S * aux1 (chartEntries (fun v => Z (polarCutPoint R φ v)) (0, s))) ∧
        HB1 {s | ((0 : ℝ), s) ∈ polarCutDomain φ} α e (fun s => S * aux2 (chartEntries (fun v => (normalPhase (4 / 5) (markPoint (4 / 5) θ (polarCutPoint R φ v))).1) (0, s)) - S * aux2 (chartEntries (fun v => Z (polarCutPoint R φ v)) (0, s))) := c.2.1 0
    rw [slice] at c1 c2
    have f0 : 0 ≤ R / (40 * S) := by positivity
    have f1 : R / (40 * S) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    have alg (R S a b : ℝ) (h : S ≠ 0) : R * a - R * b = R / (40 * S) * (S * ((1 / 40 : ℝ)⁻¹ * a) - S * ((1 / 40 : ℝ)⁻¹ * b)) := by field_simp
    constructor
    · refine ((c1.const_mul f0 f1 (by positivity)).mono' (one_mul _).le).congr_on fun s _ => ?_
      rw [ch fun y => (normalPhase (4 / 5) (markPoint (4 / 5) θ y)).1, ch Z, (aux_patch _ 0 φ (by norm_num) _).1, (aux_patch _ 0 φ (by norm_num) _).1, pp]
      exact alg R S _ _ S0.ne'
    · refine ((c2.const_mul f0 f1 (by positivity)).mono' (one_mul _).le).congr_on fun s _ => ?_
      rw [ch fun y => (normalPhase (4 / 5) (markPoint (4 / 5) θ y)).1, ch Z, (aux_patch _ 0 φ (by norm_num) _).2, (aux_patch _ 0 φ (by norm_num) _).2, pp]
      exact alg R S _ _ S0.ne'
  have ee : 2 * (1 / 40 : ℝ)⁻¹ ^ 2 * e = 2 * (1 / 40 : ℝ)⁻¹ ^ 2 * C * (Real.sqrt τ * |Real.log τ|) := by rw [he]; ring
  rw [← ee]
  exact ⟨HB1.glue isOpen_Ioo hα hα1 (by norm_num) (by norm_num) (by positivity) fun φ hφ => (loc φ hφ).1, HB1.glue isOpen_Ioo hα hα1 (by norm_num) (by norm_num) (by positivity) fun φ hφ => (loc φ hφ).2⟩


end Steklov.Realization.Analytic
