module

public import SteklovLean.Realization.Finite.DoublingNorm
public import SteklovLean.Realization.Nonlinear.DoublingSheetCharts
public import SteklovLean.Realization.Nonlinear.HalfNeckInitial
public import SteklovLean.Realization.Nonlinear.SheetPatchError

@[expose] public section

/-! **The scale of a doubling along the glued chart of a sheet.** `SheetMembers`: the collar maps have values in the bridge of their centre or in the sheet, where the scale of the surface is the radius of the centre. `doubling_sheetError`: the glued chart of a sheet of
a doubling satisfies `SheetError`, with constants polynomial in `d⁻¹`, for every function bounded in the norm of the source space of the surface. -/
noncomputable section
open scoped NNReal ContDiff Topology
open Set Filter Metric Function
namespace Steklov.Realization.Nonlinear
open Analytic Holder Neck Collar
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.AnnulusGraph SteklovLean.Realization.Finite.FreeBoundary SteklovLean.Realization.Finite.InitialError
open SteklovLean.Realization.Finite.StackOuter hiding planeC
open SteklovLean.Realization.Finite.BridgeScale hiding patchPoint
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option autoImplicit false
local instance localInstance_ab79d0fc_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
local notation "Pl" => ℝ × ℝ

theorem annulusRadius_near {c x y : ℝ} (hc : 0 < c) (hc1 : c < 1) (h : |x - y| ≤ 1) : annulusRadius c y ≤ 3 * annulusRadius c x := by
  have := mul_le_mul_of_nonneg_left (cosh_near h) (neckScale_pos hc hc1).le
  calc annulusRadius c y ≤ neckScale c * (3 * Real.cosh x) := this
    _ = _ := by simp only [annulusRadius]; ring

theorem catPos_upper {c : ℝ} (hc : 0 < c) (hc1 : c < 1) (q w : Pl) : ‖fderiv ℝ (catPos c) q w‖ ≤ 3 / 2 * annulusRadius c q.1 * ‖w‖ := by
  have l0 := annulusRadius_pos hc hc1 q.1
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [catPos_fderiv_norm, mul_pow, mul_pow]
  have a : w.1 ^ 2 ≤ ‖w‖ ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (norm_fst_le w) 2
  have b : w.2 ^ 2 ≤ ‖w‖ ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (norm_snd_le w) 2
  have : annulusRadius c q.1 ^ 2 * (w.1 ^ 2 + w.2 ^ 2) ≤ annulusRadius c q.1 ^ 2 * (2 * ‖w‖ ^ 2) := mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
  nlinarith [mul_nonneg (sq_nonneg (annulusRadius c q.1)) (sq_nonneg ‖w‖)]

theorem fst_le_holeDist (t θ : ℝ) (p : Pl) : |p.1 - t| ≤ holeDist t θ p := by
  unfold holeDist
  exact Real.abs_le_sqrt (by nlinarith [sq_nonneg (wrap (p.2 - θ))])

theorem snd_le_holeDist (t θ : ℝ) (p : Pl) : |wrap (p.2 - θ)| ≤ holeDist t θ p := by
  unfold holeDist
  exact Real.abs_le_sqrt (by nlinarith [sq_nonneg (p.1 - t)])

/-- The catenoid near a centre. -/
theorem catPos_centre {c t θ : ℝ} (hc : 0 < c) (hc1 : c < 1) {p : Pl} (h : holeDist t θ p ≤ 1) : ‖catPos c p - catPos c (t, θ)‖ ≤ 9 / 2 * (annulusRadius c t * holeDist t θ p) := by
  have l0 := annulusRadius_pos hc hc1 t
  have h0 : 0 ≤ holeDist t θ p := Real.sqrt_nonneg _
  let p' : Pl := (p.1, θ + wrap (p.2 - θ))
  have e : catPos c p = catPos c p' := by
    have k := catPos_shift c p.1 p.2 (round ((p.2 - θ) / (2 * Real.pi)))
    have k2 : p' = (p.1, p.2 - 2 * Real.pi * (round ((p.2 - θ) / (2 * Real.pi)) : ℤ)) := Prod.ext rfl (by simp only [p', wrap]; ring)
    rw [k2]
    exact k.symm
  have dp : dist p' (t, θ) ≤ holeDist t θ p := by
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    refine max_le (fst_le_holeDist t θ p) ?_
    simp only [p', add_sub_cancel_left]
    exact snd_le_holeDist t θ p
  have cv : Convex ℝ (closedBall ((t, θ) : Pl) (holeDist t θ p)) := convex_closedBall _ _
  have := cv.norm_image_sub_le_of_norm_hasFDerivWithin_le (f := catPos c) (f' := fun z => fderiv ℝ (catPos c) z) (C := 9 / 2 * annulusRadius c t)
    (fun z _ => ((catPos_contDiff c).differentiable (by simp) z).hasFDerivAt.hasFDerivWithinAt)
    (fun z hz => ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => (catPos_upper hc hc1 z v).trans (mul_le_mul_of_nonneg_right (by
      have d1 : |t - z.1| ≤ 1 := by
        rw [abs_sub_comm]
        have := mem_closedBall.mp hz
        rw [Prod.dist_eq, Real.dist_eq] at this
        exact ((le_max_left _ _).trans this).trans h
      linarith [annulusRadius_near hc hc1 d1]) (norm_nonneg v))) (mem_closedBall_self h0) (mem_closedBall.mpr dp)
  rw [e]
  refine this.trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by rwa [← dist_eq_norm]) l0.le) (by norm_num)

theorem critical_height_exp {d : ℝ} (hd : 0 < d) (hd1 : d < 1 / 2) : Real.exp (realizationCriticalHeight d + 3) ≤ Real.exp 5 * d⁻¹ ^ 10 := by
  have u3 : realizationCriticalParameter d ≤ 3 / 4 := by
    have : realizationCriticalParameter d ^ 2 = (1 - d) / 2 := Real.sq_sqrt (by linarith)
    nlinarith
  obtain ⟨c0, c1⟩ : realizationCriticalParameter d ∈ Ioo (0 : ℝ) 1 := realizationCriticalParameter_mem_Ioo ⟨hd, by linarith⟩
  have at3 : Real.artanh (realizationCriticalParameter d) ≤ 2 := by
    unfold Real.artanh
    have hq : (1 + realizationCriticalParameter d) / (1 - realizationCriticalParameter d) ≤ 9 := by rw [div_le_iff₀ (by linarith)]; linarith
    have hq0 : 0 < (1 + realizationCriticalParameter d) / (1 - realizationCriticalParameter d) := div_pos (by linarith) (by linarith)
    have hs : Real.sqrt ((1 + realizationCriticalParameter d) / (1 - realizationCriticalParameter d)) ≤ 3 := Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
    linarith [Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hq0)]
  have e : Real.exp (5 + 10 * Real.log (1 / d)) = Real.exp 5 * d⁻¹ ^ 10 := by
    rw [Real.exp_add, show (10 : ℝ) * Real.log (1 / d) = ((10 : ℕ) : ℝ) * Real.log (1 / d) by norm_num, Real.exp_nat_mul, Real.exp_log (by positivity), one_div]
  rw [← e]
  refine Real.exp_le_exp.mpr ?_
  unfold realizationCriticalHeight
  linarith

theorem annulusRadius_le_exp {c t : ℝ} (hc : 0 < c) (hc1 : c < 1) (ht : 0 ≤ t) : annulusRadius c t ≤ Real.exp t := by
  unfold annulusRadius
  refine (mul_le_of_le_one_left (Real.cosh_pos t).le (neckScale_le_one hc hc1)).trans ?_
  rw [Real.cosh_eq]
  linarith [Real.exp_le_exp.mpr (show -t ≤ t by linarith)]

section Members
variable {U W : Type} [Fintype U] [Fintype W] {d : ℝ}

/-- The collar maps of the sheet number `i` have values in the bridge of their centre or in the sheet, at distance at least `2√τ` from the axis of the centre. -/
def SheetMembers {J : Type} (A : FiniteDoublingData (realizationCriticalParameter d) U W) (τ : ℝ) (P : U ⊕ W → Set ExteriorAmbient) (e : J ≃ U ⊕ W) (t : J → ℝ) (i : Fin 2) (Z : J → ℂ → ExteriorAmbient) : Prop :=
  ∀ j, ∀ y : ℂ, (t j = Real.artanh (realizationCriticalParameter d) → y ∈ Analytic.Collar.side true) → 17 / 20 * (5 / 2 * Real.sqrt τ) ≤ ‖y‖ → ‖y‖ < 7 / 4 * (5 / 2 * Real.sqrt τ) →
    2 * Real.sqrt τ ≤ centreRadius A (e j) (Z j y) ∧
      (Z j y ∈ P (e j) ∨ Z j y ∈ outerSheet (realizationCriticalParameter d) (doublingSheets τ d A i) '' verticalSheets A τ d i)

/-- **The half collars.** -/
theorem half_collar_members {τ r₃ C sign : ℝ} {A : FiniteDoublingData (realizationCriticalParameter d) U W} {h : collarAtlas A τ d r₃} {i : W} {B : ℝ → ℝ → ℝ} {gap : ℂ → ℝ} {Z : ℂ → ExteriorAmbient}
    (hZ : IsHalfCollarChart h i B gap sign C Z) (hsg : |sign| = 1) (ht : 0 < τ) (small : 5 * Real.sqrt τ < 1) (hC : C * τ ≤ Real.sqrt τ / 10) (hc : 1 / 2 ≤ realizationCriticalParameter d) (hc1 : realizationCriticalParameter d < 1)
    {χ : ℝ → ℝ} {a c' : ℝ} (hv : (halfBridgeOf χ a c' B gap (h.outerData i)).valid (Real.sqrt τ)) (ha : a * 16 ≤ Real.sqrt τ) {P M : Set ExteriorAmbient}
    (hM : halfFrame (realizationCriticalParameter d) (A.boundaryAngle i) '' range ((halfBridgeOf χ a c' B gap (h.outerData i)).rectangle (Real.sqrt τ)) ⊆ P)
    {J : Type} {e : J ≃ U ⊕ W} {t θ : J → ℝ} (marks : DoublingMarks A e t θ) (ret : SheetRetained A τ e t θ (sideSheet sign) M) (hl : ∀ j, 0 < annulusRadius (realizationCriticalParameter d) (t j))
    (apart : CentresApart (5 * Real.sqrt τ) t θ fun j => annulusRadius (realizationCriticalParameter d) (t j)) {j : J} (hj : e j = .inr i)
    {y : ℂ} (y0 : y ∈ Analytic.Collar.side true) (y1 : 17 / 20 * (5 / 2 * Real.sqrt τ) ≤ ‖y‖) (y2 : ‖y‖ < 7 / 4 * (5 / 2 * Real.sqrt τ)) : 2 * Real.sqrt τ ≤ centreRadius A (.inr i) (Z y) ∧ (Z y ∈ P ∨ Z y ∈ M) := by
  have s0 : 0 < Real.sqrt τ := Real.sqrt_pos.mpr ht
  refine ⟨?_, half_collar_mem hZ hsg ht small hC hc hc1 hv ha (M := P ∪ M) (hM.trans subset_union_left) marks (fun q a1 a2 a3 => .inr (ret q a1 a2 a3)) hl apart hj y0 y1 y2⟩
  obtain ⟨f, Ψ, -, -, -, f4, -⟩ := hZ
  obtain ⟨-, p1, p2⟩ := f4 y y0 (by linarith) y2
  have x1 : ‖Ψ y‖ ≤ ‖y‖ + Real.sqrt τ / 10 := by linarith [norm_sub_norm_le (Ψ y) y]
  have x2 : ‖y‖ - Real.sqrt τ / 10 ≤ ‖Ψ y‖ := by have := norm_sub_norm_le y (Ψ y); rw [norm_sub_rev] at this; linarith
  rw [p2]
  change _ ≤ flatRadius (chartPlane ((halfFrame _ (A.boundaryAngle i)).symm (halfFrame _ (A.boundaryAngle i) _)))
  rw [LinearIsometryEquiv.symm_apply_apply, (chartPlane_chart (by rw [articlePregluingVerticalGraphPoint_coord0]; exact (Complex.re_le_norm (Ψ y)).trans_lt (by linarith))).1, articlePregluingVerticalGraphProjection_point, flatRadius_complex]
  linarith

end Members

theorem marks_centre {U W J : Type} [Fintype U] [Fintype W] {d : ℝ} {A : FiniteDoublingData (realizationCriticalParameter d) U W} {e : J ≃ U ⊕ W} {t θ : J → ℝ} (h : DoublingMarks A e t θ) (j : J) :
    centrePoint A (e j) = catPos (realizationCriticalParameter d) (t j, θ j) := by
  have k := annulusCylinderPosition_coe (realizationCriticalParameter d) (seamPole A (e j)).1 (θ j)
  have e2 : ((θ j : ℝ) : AddCircle (2 * Real.pi)) = (seamPole A (e j)).2 := h.angle j
  rw [e2] at k
  change annulusCylinderPosition _ (seamPole A (e j)) = annulusPosition _ (t j) (θ j)
  rw [h.height j]
  exact k

/-- Upper bounds of the scale `Rs` of a surface along a sheet `X`: at most twice the scale `lam` of the sheet, and at most `C (1 + k) lam` times the distance to every near centre. -/
def SheetScaleUpper {J : Type} (Rs : ExteriorAmbient → ℝ) (C k a : ℝ) (t θ l Sh : J → ℝ) (lam : ℝ → ℝ) (X : Pl → ExteriorAmbient) : Prop :=
  ∀ p ∈ openSheet a t θ Sh, Rs (X p) ≤ 2 * lam p.1 ∧ ∀ j, holeDist (t j) (θ j) p ≤ 1 → Rs (X p) ≤ C * (1 + k) * (lam p.1 * (l j * holeDist (t j) (θ j) p))

/-- **The scale and the source along the glued chart of a sheet of a doubling**, with the upper bounds of the scale. -/
theorem doubling_sheetError_scale {U W : Type} [Fintype U] [Fintype W] {G₀ : ℝ} {Fm : DoublingDataFamily U W} (DF : DoublingFamily G₀ Fm) {δ δ' α κ C₀ : ℝ} (hδ : 0 < δ) (hδ1 : 2 * δ ≤ 1 / 8192) (hα : 0 < α) (hα1 : α ≤ 1) (hδ0 : 0 ≤ δ') (hδ' : δ' ≤ 1) :
    ∃ L Λ C : ℝ, 0 ≤ L ∧ 0 ≤ Λ ∧ 1 ≤ C ∧ ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ A v₀, Fm d A v₀ →
      let c := realizationCriticalParameter d
      let τ := finiteDoublingWaistScale v₀ d
      let R := 5 / 2 * Real.sqrt τ
      ∀ P : U ⊕ W → Set ExteriorAmbient, doublingSetting A τ d P → nearCentres A τ d → sheetExterior A τ d → (∀ X ∈ doublingSurface A τ d P, 1 ≤ ‖X‖) →
      ∀ (s : U ⊕ W → ExteriorAmbient → ℝ) (Rs : ExteriorAmbient → ℝ), doublingScale A τ d δ P s Rs → doublingScaleEnds A τ δ C₀ Rs → (∀ e, centreScale A (Real.sqrt τ) e (P e) (s e)) →
      ∀ (i : Fin 2) {J : Type} [Finite J] (e : J ≃ U ⊕ W) (t θ : J → ℝ), DoublingMarks A e t θ → ∀ (Z : J → ℂ → ExteriorAmbient) (ε : ℝ), ε ≤ 1 / 20 → (∀ j, ε * annulusRadius c (t j) ≤ δ) →
        CollarPieces ε c R t θ (doublingOuter d τ A i) Z →
        (SheetRetained A τ e t θ i (outerSheet c (doublingSheets τ d A i) '' verticalSheets A τ d i) → (∀ j, 0 < annulusRadius c (t j)) → CentresApart (5 * Real.sqrt τ) t θ (fun j => annulusRadius c (t j)) → SheetMembers A τ P e t i Z) →
        ∀ (q : ExteriorAmbient → ℝ) (B : ℝ), 0 ≤ B → doublingNormLE A τ d P Rs α κ δ' B q →
          SheetError (doublingSurface A τ d P) Rs q α δ' (Real.artanh c) t θ (fun j => R / annulusRadius c (t j)) (annulusRadius c) L (C * d⁻¹ ^ 10) Λ κ (C * d⁻¹ ^ 10 * B)
            (gluedChart R t θ (fun j => annulusRadius c (t j)) (doublingOuter d τ A i) Z) ∧
          SheetScaleUpper Rs (20 + 10 / δ) (|ε| / R) (Real.artanh c) t θ (fun j => annulusRadius c (t j)) (fun j => R / annulusRadius c (t j)) (annulusRadius c) (gluedChart R t θ (fun j => annulusRadius c (t j)) (doublingOuter d τ A i) Z) := by
  obtain ⟨m, hm, edge⟩ := doubling_sheet_edgeChart DF
  obtain ⟨m', K, -, hK, away⟩ := doubling_sheets_away_bounds DF
  obtain ⟨Ks, hKs, lipS⟩ := doublingScale_lipschitz (U := U) (V := W) hδ hδ1
  obtain ⟨Kc, hKc, lipC⟩ := centreRadius_lipschitz (U := U) (V := W)
  obtain ⟨ε₁, hε₁, seam⟩ := DF.seam
  let L := max 2 K
  have L2 : 2 ≤ L := le_max_left _ _
  have LK : K ≤ L := le_max_right _ _
  let C := 10 + 256 * Real.exp 5 + 8 / δ * Real.exp 5
  have C10 : 10 ≤ C := by have : 0 ≤ 256 * Real.exp 5 + 8 / δ * Real.exp 5 := by positivity
                          linarith
  refine ⟨L, (Kc + Ks) * (3 * L) + Ks, C, by linarith, by positivity, by linarith, ?_⟩
  filter_upwards [edge, away, seam, DF.waist, waist_power DF.pos (show 0 < min (min (ε₁ / 15) (1 / 1000)) (δ / 100) by positivity) 0 0, self_mem_nhdsWithin, (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 2)).filter_mono nhdsWithin_le_nhds]
    with d edge away seam wv small hd hd1 A v₀ hA c τ R P set N ext out s Rs hRs hEnds hs i J _ e t θ marks Z ε hε hεl pieces mem q B hB norm
  change 0 < d at hd
  have hcc : c ∈ Ioo (0 : ℝ) 1 := realizationCriticalParameter_mem_Ioo (show d ∈ Ioo (0 : ℝ) 1 from ⟨hd, by linarith⟩)
  have c2 : 1 / 2 ≤ c := realizationCriticalParameter_ge_half hd1.le
  have hn : 1 / 4 ≤ neckScale c := critical_neck_lower hd hd1
  have ht : 0 < τ := finiteDoublingWaistScale_pos _ _
  have hq : 0 < Real.sqrt τ := Real.sqrt_pos.mpr ht
  have sm := small v₀ (wv A v₀ hA)
  simp only [pow_zero, mul_one] at sm
  change Real.sqrt τ ≤ _ at sm
  simp only [le_min_iff] at sm
  obtain ⟨⟨s1, s2⟩, s3⟩ := sm
  have eR : R = 5 / 2 * Real.sqrt τ := rfl
  have hR : 0 < R := by positivity
  let l := fun j => annulusRadius c (t j)
  have a0 : 0 ≤ Real.artanh c := Real.artanh_nonneg hcc.1.le
  have low (j : J) : 1 / 2 ≤ l j := by
    have h : Real.artanh c ≤ t j := by rw [marks.height j]; exact (seamPole A (e j)).1.2
    have b := annulusRadius_boundary hcc.1 hcc.2
    refine (c2.trans_eq b.symm).trans ?_
    exact mul_le_mul_of_nonneg_left (Real.cosh_le_cosh.mpr (by rw [abs_of_nonneg a0, abs_of_nonneg (a0.trans h)]; exact h)) (neckScale_pos hcc.1 hcc.2).le
  have pos (j : J) : 0 < l j := by linarith [low j]
  have gap := seam A v₀ hA
  have top (j) : t j ≤ realizationCriticalHeight d + 1 := by rw [marks.height]; exact gap.1 _
  have apart5 : CentresApart (5 * Real.sqrt τ) t θ l := marks.apart gap low (by positivity) (by linarith)
  have apart : CentresApart R t θ l := marks.apart gap low hR (by linarith)
  obtain ⟨ret, up, -⟩ := away A v₀ hA P set N ext i e t θ marks
  have mem := mem (fun y a1 a2 a3 => mem_image_of_mem _ (ret y a1 a2 a3)) pos apart5
  let M := doublingSurface A τ d P
  let O := doublingOuter d τ A i
  let X := gluedChart R t θ l O Z
  let S := openSheet (Real.artanh c) t θ fun j => R / l j
  have edge := edge A v₀ hA P set N ext out i e t θ marks Z ε hε pieces fun _ _ _ j y b1 b2 b3 => (mem j y b1 b2 b3).2.elim (fun h => .inr (mem_iUnion.mpr ⟨e j, h⟩)) fun h => .inl (mem_iUnion.mpr ⟨i, h⟩)
  have nrm (j) (p : Pl) : ‖centreCoord (t j) (θ j) (l j) p‖ = l j * holeDist (t j) (θ j) p := norm_centreCoord (pos j) _ _ _
  have far0 (p) (hp : p ∈ S) (j) : R < ‖centreCoord (t j) (θ j) (l j) p‖ := by
    rw [nrm]; exact (div_lt_iff₀' (pos j)).mp (hp.2 j)
  have lp (x : ℝ) : 0 < annulusRadius c x := annulusRadius_pos hcc.1 hcc.2 x
  have cont (j) : Continuous fun p => ‖centreCoord (t j) (θ j) (l j) p‖ := by
    simp only [nrm]
    exact continuous_const.mul (holeDist_continuous _ _)
  have ec (p) (hp : p ∈ S) := edge p hp.1.le fun j => (far0 p hp j).le
  have ei (p) (hp : p ∈ S) : 𝓝[{q : Pl | Real.artanh c ≤ q.1}] p = 𝓝 p :=
    nhdsWithin_eq_nhds.mpr (mem_of_superset ((isOpen_lt continuous_const continuous_fst).mem_nhds hp.1) fun z (hz : Real.artanh c < z.1) => hz.le)
  have memM (p) (hp : p ∈ S) : X p ∈ M := by
    have h := (ec p hp).into
    rw [ei p hp] at h
    exact h.self_of_nhds
  -- near a centre
  have nearX (p) (j) (h : ‖centreCoord (t j) (θ j) (l j) p‖ < 7 / 4 * R) : X p = Z j (centreCoord (t j) (θ j) (l j) p) := gluedChart_near apart (by linarith)
  have hd2 (p) (j) (h : ‖centreCoord (t j) (θ j) (l j) p‖ < 7 / 4 * R) : holeDist (t j) (θ j) p < 1 := by
    rw [nrm] at h
    have h0 : 0 ≤ holeDist (t j) (θ j) p := Real.sqrt_nonneg _
    nlinarith [low j]
  have patch (p) (hp : p ∈ S) (j) (h : ‖centreCoord (t j) (θ j) (l j) p‖ < 7 / 4 * R) := collar_patch (pieces j).1 hcc.1 hcc.2 (pos j) hR (by linarith [low j]) hp.1 (by linarith [far0 p hp j]) h
  have lam3 (p) (j) (h : ‖centreCoord (t j) (θ j) (l j) p‖ < 7 / 4 * R) : annulusRadius c p.1 ≤ 3 * l j := annulusRadius_near hcc.1 hcc.2 (by rw [abs_sub_comm]; exact (fst_le_holeDist _ _ p).trans (hd2 p j h).le)
  have nearC (p) (hp : p ∈ S) (j) (h : ‖centreCoord (t j) (θ j) (l j) p‖ < 7 / 4 * R) : ‖X p - centrePoint A (e j)‖ ≤ δ := by
    have a := (patch p hp j h).2.2
    have b := catPos_centre hcc.1 hcc.2 (hd2 p j h).le
    rw [← nrm] at b
    have e1 : X p - centrePoint A (e j) = (Z j (centreCoord (t j) (θ j) (l j) p) - catPos c p) + (catPos c p - catPos c (t j, θ j)) := by rw [nearX p j h, marks_centre marks j]; abel
    rw [e1]
    have a2 : ε * annulusRadius c p.1 ≤ 3 * δ := by
      rcases le_total 0 ε with hε0 | hε0
      · calc _ ≤ ε * (3 * l j) := mul_le_mul_of_nonneg_left (lam3 p j h) hε0
          _ ≤ 3 * δ := by linarith [hεl j]
      · exact (mul_nonpos_of_nonpos_of_nonneg hε0 (lp _).le).trans (by positivity)
    refine (norm_add_le _ _).trans ((add_le_add a b).trans ?_)
    linarith
  have nearR (p) (hp : p ∈ S) (j) (h : ‖centreCoord (t j) (θ j) (l j) p‖ < 7 / 4 * R) : 2 * Real.sqrt τ ≤ Rs (X p) ∧ Rs (X p) = centreRadius A (e j) (X p) := by
    have hy : t j = Real.artanh c → centreCoord (t j) (θ j) (l j) p ∈ Analytic.Collar.side true := fun e => by
      change 0 ≤ l j * (p.1 - t j)
      exact mul_nonneg (pos j).le (by rw [e]; linarith [hp.1])
    obtain ⟨a, b⟩ := mem j _ hy (by linarith [far0 p hp j]) h
    rw [← nearX p j h] at a b
    have k : Rs (X p) = centreRadius A (e j) (X p) := by
      rcases b with b | ⟨z, hz, ez⟩
      · rw [hRs.2.1 _ _ b]; exact (hs (e j)).2 _ b a
      · have := ((hRs.2.2 i z hz).1 (e j) (by rw [ez]; exact nearC p hp j h)).1
        rwa [ez] at this
    exact ⟨k ▸ a, k⟩
  -- a point of the sheet
  have farX (p) (hp : p ∈ S) (h : ∀ j, 173 / 100 * R ≤ ‖centreCoord (t j) (θ j) (l j) p‖) : X p = O p := gluedChart_away pos (doublingOuter_periodic A i) (fun j => (pieces j).1) hp.1.le fun j => by linarith [h j]
  have farS (p) (hp : p ∈ S) (h : ∀ j, 173 / 100 * R ≤ ‖centreCoord (t j) (θ j) (l j) p‖) : StackOuter.cylinderPoint (Real.artanh c) p ∈ verticalSheets A τ d i :=
    ret p hp.1.le (fun j => by have := h j; rw [nrm] at this; change _ < l j * _; linarith) fun j => .inl (by have := h j; rw [nrm] at this; change _ < l j * _; linarith)
  have e1 (p : Pl) (hp : p ∈ S) : ((StackOuter.cylinderPoint (Real.artanh c) p).1 : ℝ) = p.1 := max_eq_right hp.1.le
  have high (p) (h : realizationCriticalHeight d + 2 ≤ p.1) (j) : 7 / 4 * R ≤ ‖centreCoord (t j) (θ j) (l j) p‖ := by
    rw [nrm]
    have k := (le_abs_self _).trans (fst_le_holeDist (t j) (θ j) p)
    have : 1 ≤ holeDist (t j) (θ j) p := by linarith [top j]
    nlinarith [low j]
  -- the upper bounds of the scale
  have lh (x : ℝ) (hx : Real.artanh c ≤ x) : 1 / 2 ≤ annulusRadius c x := by
    refine (c2.trans_eq (annulusRadius_boundary hcc.1 hcc.2).symm).trans ?_
    exact mul_le_mul_of_nonneg_left (Real.cosh_le_cosh.mpr (by rw [abs_of_nonneg a0, abs_of_nonneg (a0.trans hx)]; exact hx)) (neckScale_pos hcc.1 hcc.2).le
  have scaleUp : SheetScaleUpper Rs (20 + 10 / δ) (|ε| / R) (Real.artanh c) t θ l (fun j => R / l j) (annulusRadius c) X := by
    intro p hp
    have l2 := lh p.1 hp.1.le
    have first : Rs (X p) ≤ 2 * annulusRadius c p.1 := by
      by_cases near : ∃ j, ‖centreCoord (t j) (θ j) (l j) p‖ < 7 / 4 * R
      · obtain ⟨j, hj⟩ := near
        have a := nearC p hp j hj
        rw [(nearR p hp j hj).2]
        have := centreRadius_upper hcc.1 hcc.2 A (e j) (a.trans (by linarith))
        linarith
      · push Not at near
        have f1 (j) : 173 / 100 * R ≤ ‖centreCoord (t j) (θ j) (l j) p‖ := by linarith [near j]
        have hz := farS p hp f1
        have eX : X p = outerSheet c (doublingSheets τ d A i) (StackOuter.cylinderPoint (Real.artanh c) p) := farX p hp f1
        rw [eX]
        by_cases cl : ∃ f, ‖outerSheet c (doublingSheets τ d A i) (StackOuter.cylinderPoint (Real.artanh c) p) - centrePoint A f‖ ≤ δ
        · obtain ⟨f, hf⟩ := cl
          have := ((hRs.2.2 i _ hz).1 f hf).2.2
          linarith
        · push Not at cl
          have k := ((hRs.2.2 i _ hz).2.2.1 fun f => (cl f).le).2
          rw [e1 p hp] at k
          linarith
    refine ⟨first, fun j hj => ?_⟩
    have aj : R < l j * holeDist (t j) (θ j) p := by rw [← nrm]; exact far0 p hp j
    set a := l j * holeDist (t j) (θ j) p with ha
    have a0' : 0 < a := hR.trans aj
    have x0 : 0 ≤ |ε| / R := by positivity
    have la : a ≤ 2 * (annulusRadius c p.1 * a) := by nlinarith
    have la0 : 0 < annulusRadius c p.1 * a := mul_pos (lp _) a0'
    have goal' (y : ℝ) (hy : y ≤ 20 * (1 + |ε| / R) * (annulusRadius c p.1 * a)) : y ≤ (20 + 10 / δ) * (1 + |ε| / R) * (annulusRadius c p.1 * a) :=
      hy.trans (by gcongr; exact le_add_of_nonneg_right (by positivity))
    by_cases near : ∃ j, ‖centreCoord (t j) (θ j) (l j) p‖ < 7 / 4 * R
    · obtain ⟨i₀, hi⟩ := near
      refine goal' _ ?_
      rw [(nearR p hp i₀ hi).2]
      have b1 := centreRadius_upper hcc.1 hcc.2 A (e i₀) ((nearC p hp i₀ hi).trans (by linarith))
      have b2 := (patch p hp i₀ hi).2.2
      have b3 := catPos_centre hcc.1 hcc.2 (hd2 p i₀ hi).le
      rw [← nrm] at b3
      have b4 : X p - centrePoint A (e i₀) = (Z i₀ (centreCoord (t i₀) (θ i₀) (l i₀) p) - catPos c p) + (catPos c p - catPos c (t i₀, θ i₀)) := by rw [nearX p i₀ hi, marks_centre marks i₀]; abel
      have b5 := norm_add_le (Z i₀ (centreCoord (t i₀) (θ i₀) (l i₀) p) - catPos c p) (catPos c p - catPos c (t i₀, θ i₀))
      rw [← b4] at b5
      have b6 : ε * annulusRadius c p.1 ≤ |ε| / R * (annulusRadius c p.1 * a) := by
        calc ε * annulusRadius c p.1 ≤ |ε| * annulusRadius c p.1 := mul_le_mul_of_nonneg_right (le_abs_self ε) (lp _).le
          _ = |ε| / R * (annulusRadius c p.1 * R) := by field_simp
          _ ≤ _ := by gcongr
      have b7 : 0 ≤ |ε| / R * (annulusRadius c p.1 * a) := by positivity
      have b8 : ‖Z i₀ (centreCoord (t i₀) (θ i₀) (l i₀) p) - catPos c p‖ ≤ ε * annulusRadius c p.1 * (1 / 20) := b2
      linarith
    · push Not at near
      have f1 (j) : 173 / 100 * R ≤ ‖centreCoord (t j) (θ j) (l j) p‖ := by linarith [near j]
      have hz := farS p hp f1
      have eX : X p = outerSheet c (doublingSheets τ d A i) (StackOuter.cylinderPoint (Real.artanh c) p) := farX p hp f1
      have pt : p.1 ≤ realizationCriticalHeight d + 2 := by
        have := (le_abs_self _).trans (fst_le_holeDist (t j) (θ j) p)
        linarith [top j]
      have b1 := (abs_le.mp (set.distance i hz.1 (by rw [e1 p hp]; linarith) (e j))).2
      have b2 : annulusCylinderPosition c (StackOuter.cylinderPoint (Real.artanh c) p) = catPos c p := by
        have k := annulusCylinderPosition_coe c (StackOuter.cylinderPoint (Real.artanh c) p).1 p.2
        rw [e1 p hp] at k
        exact k
      have b3 := catPos_centre hcc.1 hcc.2 hj
      rw [centreDistance_norm, b2, marks_centre marks j] at b1
      change _ ≤ 9 / 2 * a at b3
      have D : ‖outerSheet c (doublingSheets τ d A i) (StackOuter.cylinderPoint (Real.artanh c) p) - centrePoint A (e j)‖ ≤ 5 * a := by
        rw [marks_centre marks j]; linarith
      rcases le_total ‖outerSheet c (doublingSheets τ d A i) (StackOuter.cylinderPoint (Real.artanh c) p) - centrePoint A (e j)‖ δ with cl | cl
      · refine goal' _ ?_
        rw [eX]
        have := ((hRs.2.2 i _ hz).1 (e j) cl).2.2
        have : 0 ≤ |ε| / R * (annulusRadius c p.1 * a) := by positivity
        linarith
      · refine first.trans ?_
        have q1 : 1 ≤ 5 / δ * a := by rw [div_mul_eq_mul_div, le_div_iff₀ hδ]; linarith
        have q2 := mul_le_mul_of_nonneg_left q1 (show 0 ≤ 2 * annulusRadius c p.1 by linarith)
        have q3 : 2 * annulusRadius c p.1 * (5 / δ * a) = 10 / δ * (annulusRadius c p.1 * a) := by ring
        have q4 : 0 ≤ 20 * (annulusRadius c p.1 * a) := by positivity
        have q5 : 0 ≤ (20 + 10 / δ) * (|ε| / R) * (annulusRadius c p.1 * a) := by positivity
        linarith
  -- the derivative
  have upper (p) (hp : p ∈ S) (v : Pl) : ‖fderiv ℝ X p v‖ ≤ L * annulusRadius c p.1 * ‖v‖ := by
    have lv : 0 ≤ annulusRadius c p.1 * ‖v‖ := mul_nonneg (lp _).le (norm_nonneg v)
    by_cases near : ∃ j, ‖centreCoord (t j) (θ j) (l j) p‖ < 7 / 4 * R
    · obtain ⟨j, hj⟩ := near
      have germ : X =ᶠ[𝓝 p] fun z => Z j (centreCoord (t j) (θ j) (l j) z) := by
        filter_upwards [(cont j).continuousAt.eventually (gt_mem_nhds hj)] with z hz using nearX z j hz
      rw [germ.fderiv_eq]
      have a := (fderiv ℝ (fun z => Z j (centreCoord (t j) (θ j) (l j) z)) p - fderiv ℝ (catPos c) p).le_of_opNorm_le (patch p hp j hj).2.1 v
      have b := catPos_upper hcc.1 hcc.2 p v
      have k := norm_add_le (fderiv ℝ (fun z => Z j (centreCoord (t j) (θ j) (l j) z)) p v - fderiv ℝ (catPos c) p v) (fderiv ℝ (catPos c) p v)
      rw [sub_add_cancel] at k
      change ‖fderiv ℝ (fun z => Z j (centreCoord (t j) (θ j) (l j) z)) p v - fderiv ℝ (catPos c) p v‖ ≤ _ at a
      have a' : ε * annulusRadius c p.1 * ‖v‖ ≤ 1 / 20 * (annulusRadius c p.1 * ‖v‖) := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_right hε lv
      have b' := mul_le_mul_of_nonneg_right L2 lv
      linarith
    · push Not at near
      have germ : X =ᶠ[𝓝 p] O := by
        filter_upwards [eventually_all.mpr fun j => (cont j).continuousAt.eventually (lt_mem_nhds (show 33 / 20 * R < ‖centreCoord (t j) (θ j) (l j) p‖ by linarith [near j])), (isOpen_lt continuous_const continuous_fst).mem_nhds hp.1] with z hz hz'
        exact gluedChart_away pos (doublingOuter_periodic A i) (fun j => (pieces j).1) (le_of_lt hz') fun j => (hz j).le
      rw [germ.fderiv_eq]
      refine (up p hp.1 (fun j => by linarith [near j]) v).trans ?_
      have := mul_le_mul_of_nonneg_right LK lv
      linarith
  have smooth (p) (hp : p ∈ S) : ContDiffAt ℝ 2 X p ∧ Injective (fderiv ℝ X p) := by
    obtain ⟨E, sE, qE, lE, -⟩ := (ec p hp).extends_
    rw [ei p hp] at qE
    refine ⟨sE.congr_of_eventuallyEq qE, ?_⟩
    have : fderiv ℝ X p = fderiv ℝ E p := qE.fderiv_eq
    rw [this]
    refine (injective_iff_map_eq_zero _).mpr fun v hv => ?_
    have k := lE v
    rw [hv, norm_zero] at k
    have : 0 < m * annulusRadius c p.1 := mul_pos hm (lp _)
    exact norm_eq_zero.mp (le_antisymm (nonpos_of_mul_nonpos_right k this) (norm_nonneg v))
  -- the distance along a segment
  have along (p p' : Pl) (sg : segment ℝ p p' ⊆ S) (h1 : dist p p' ≤ 1) : ‖X p - X p'‖ ≤ 3 * L * annulusRadius c p.1 * dist p p' := by
    have := (convex_segment p p').norm_image_sub_le_of_norm_hasFDerivWithin_le (f := X) (f' := fun z => fderiv ℝ X z) (C := 3 * L * annulusRadius c p.1)
      (fun z hz => ((smooth z (sg hz)).1.differentiableAt (by norm_num)).hasFDerivAt.hasFDerivWithinAt)
      (fun z hz => ContinuousLinearMap.opNorm_le_bound _ (by have := lp p.1; positivity) fun v => (upper z (sg hz) v).trans (mul_le_mul_of_nonneg_right (by
        have d1 : |p.1 - z.1| ≤ 1 := by
          have d2 := (convex_closedBall p (dist p p')).segment_subset (mem_closedBall_self dist_nonneg) (by rw [mem_closedBall, dist_comm]) hz
          rw [mem_closedBall, dist_comm, Prod.dist_eq, Real.dist_eq] at d2
          exact ((le_max_left _ _).trans d2).trans h1
        have := mul_le_mul_of_nonneg_left (annulusRadius_near hcc.1 hcc.2 d1) (show 0 ≤ L by linarith)
        linarith) (norm_nonneg v))) (right_mem_segment ℝ p p') (left_mem_segment ℝ p p')
    simpa only [← dist_eq_norm] using this
  have E5 := critical_height_exp hd hd1
  have di0 : 0 < d⁻¹ ^ 10 := by positivity
  have di1 : 1 ≤ d⁻¹ ^ 10 := one_le_pow₀ ((one_le_inv₀ hd).mpr (by linarith))
  have CE : Real.exp 5 * d⁻¹ ^ 10 * 3 ≤ C * d⁻¹ ^ 10 := by
    have : 0 ≤ 8 / δ * Real.exp 5 := by positivity
    have : Real.exp 5 * 3 ≤ C := by simp only [C]; linarith [Real.exp_pos 5]
    nlinarith
  -- the bounds of the source below the height `T + 2`
  have lowq (p) (hp : p ∈ S) (h : p.1 ≤ realizationCriticalHeight d + 2) : sourceBoundAt M (Rs (X p)) α κ B q (X p) := by
    by_cases near : ∃ j, ‖centreCoord (t j) (θ j) (l j) p‖ < 7 / 4 * R
    · obtain ⟨j, hj⟩ := near
      have hy : t j = Real.artanh c → centreCoord (t j) (θ j) (l j) p ∈ Analytic.Collar.side true := fun e => by
        change 0 ≤ l j * (p.1 - t j)
        exact mul_nonneg (pos j).le (by rw [e]; linarith [hp.1])
      have b := (mem j _ hy (by linarith [far0 p hp j]) hj).2
      rw [← nearX p j hj] at b
      rcases b with b | ⟨z, hz, ez⟩
      · exact norm.1 _ _ b
      · have k := nearC p hp j hj
        rw [← ez] at k ⊢
        refine norm.2.1 i z hz ?_
        have r2 := ((N i z hz (e j)).1 (k.trans (by linarith))).2.1
        have r3 := ambient_chord_lower hn (seamPole A (e j)) z
        have r4 : |(z.1 : ℝ) - (seamPole A (e j)).1| ≤ cylinderPoleChordSeparation (seamPole A (e j)) z := le_add_of_nonneg_right (norm_nonneg _)
        change _ ≤ 8 * centreDistance _ _ at r3
        have r5 := le_abs_self ((z.1 : ℝ) - (seamPole A (e j)).1)
        have r6 := gap.1 (e j)
        linarith
    · push Not at near
      have f1 (j) : 173 / 100 * R ≤ ‖centreCoord (t j) (θ j) (l j) p‖ := by linarith [near j]
      rw [show X p = outerSheet c (doublingSheets τ d A i) (StackOuter.cylinderPoint (Real.artanh c) p) from farX p hp f1]
      exact norm.2.1 i _ (farS p hp f1) (by rw [e1 p hp]; exact h)
  have highq (p) (h : realizationCriticalHeight d + 2 ≤ p.1) : |Real.exp (δ' * p.1) * q (O p)| ≤ B ∧ ∀ y : Pl, realizationCriticalHeight d + 2 ≤ y.1 → dist p y ≤ 1 → |Real.exp (δ' * p.1) * q (O p) - Real.exp (δ' * y.1) * q (O y)| ≤ B * dist p y ^ α := norm.2.2 i p h
  have highX (p) (hp : p ∈ S) (h : realizationCriticalHeight d + 2 ≤ p.1) : X p = O p := farX p hp fun j => by linarith [high p h j]
  let E := Real.exp 5 * d⁻¹ ^ 10
  have E0 : 0 < E := by positivity
  have wt (x : ℝ) (hx0 : 0 ≤ x) (hx : x ≤ realizationCriticalHeight d + 3) : 1 ≤ E * Real.exp (-δ' * x) := by
    have k : Real.exp (δ' * x) ≤ E := (Real.exp_le_exp.mpr (by nlinarith)).trans E5
    calc (1 : ℝ) = Real.exp (δ' * x) * Real.exp (-δ' * x) := by rw [← Real.exp_add]; simp
      _ ≤ _ := mul_le_mul_of_nonneg_right k (Real.exp_pos _).le
  have pp0 (p) (hp : p ∈ S) : 0 ≤ p.1 := a0.trans hp.1.le
  have unw (x y : ℝ) : y = Real.exp (-δ' * x) * (Real.exp (δ' * x) * y) := by rw [← mul_assoc, ← Real.exp_add]; simp
  have BE : B * (3 * E) ≤ C * d⁻¹ ^ 10 * B := by
    have := mul_le_mul_of_nonneg_left CE hB
    simp only [E]; linarith
  have E1 : 1 ≤ 3 * E := by
    have a := Real.one_le_exp (show (0 : ℝ) ≤ 5 by norm_num)
    have := mul_le_mul a di1 zero_le_one (by linarith)
    simp only [E]; linarith
  have B3 (x : ℝ) : B * 3 * Real.exp (-δ' * x) ≤ C * d⁻¹ ^ 10 * B * Real.exp (-δ' * x) := by
    refine mul_le_mul_of_nonneg_right (le_trans ?_ BE) (Real.exp_pos _).le
    have := Real.one_le_exp (show (0 : ℝ) ≤ 5 by norm_num)
    have := mul_le_mul this di1 zero_le_one (by linarith)
    exact mul_le_mul_of_nonneg_left (by simp only [E]; linarith) hB
  have Bw (x : ℝ) (hx0 : 0 ≤ x) (hx : x ≤ realizationCriticalHeight d + 3) : B ≤ C * d⁻¹ ^ 10 * B * Real.exp (-δ' * x) := by
    have k := mul_le_mul_of_nonneg_left (wt x hx0 hx) hB
    have k2 := mul_le_mul_of_nonneg_right BE (Real.exp_pos (-δ' * x)).le
    have k3 : 0 ≤ B * (E * Real.exp (-δ' * x)) := by positivity
    linarith
  refine ⟨?_, scaleUp⟩
  refine ⟨fun p hp => (smooth p hp).1, fun p hp => (smooth p hp).2, memM, upper, fun p hp x hx => ?_, fun p hp p' hp' sg x hx dx => ?_, fun p hp => ?_, fun p hp p' hp' sg x x0 x1 xκ dx k1 k2 => ?_⟩
  · -- the reference scale and the scale of the surface
    have R0 : 0 < Rs (X p) := (hRs.1 _ (memM p hp)).2
    by_cases near : ∃ j, ‖centreCoord (t j) (θ j) (l j) p‖ < 7 / 4 * R
    · obtain ⟨j, hj⟩ := near
      have k1 := (nearR p hp j hj).1
      have k2 : annulusRadius c p.1 * x ≤ 3 * (l j * holeDist (t j) (θ j) p) := by
        calc _ ≤ 3 * l j * holeDist (t j) (θ j) p := mul_le_mul (lam3 p j hj) (hx.le_dist j) hx.pos.le (by linarith [pos j])
          _ = _ := by ring
      rw [← nrm] at k2
      have k3 : (10 : ℝ) * 1 ≤ C * d⁻¹ ^ 10 := mul_le_mul C10 di1 zero_le_one (by linarith)
      nlinarith
    · push Not at near
      have hz := farS p hp fun j => by linarith [near j]
      have eX : X p = outerSheet c (doublingSheets τ d A i) (StackOuter.cylinderPoint (Real.artanh c) p) := farX p hp fun j => by linarith [near j]
      have p0 : 0 ≤ p.1 := a0.trans hp.1.le
      rcases le_total (realizationCriticalHeight d + 2) p.1 with h | h
      · have k := (hEnds i _ hz).1 (by rw [e1 p hp]; exact h)
        rw [e1 p hp, ← eX] at k
        rw [k]
        have k3 : (1 : ℝ) * 1 ≤ C * d⁻¹ ^ 10 := mul_le_mul (by linarith) di1 zero_le_one (by linarith)
        have := lp p.1
        nlinarith [hx.le_one]
      · have lE : annulusRadius c p.1 ≤ Real.exp 5 * d⁻¹ ^ 10 := (annulusRadius_le_exp hcc.1 hcc.2 p0).trans ((Real.exp_le_exp.mpr (by linarith)).trans E5)
        have key : ∃ k : ℝ, 0 ≤ k ∧ x ≤ k * Rs (X p) ∧ k * Real.exp 5 ≤ C := by
          by_cases cl : ∃ f, ‖X p - centrePoint A f‖ ≤ δ
          · obtain ⟨f, hf⟩ := cl
            rw [eX] at hf
            have r1 := ((hRs.2.2 i _ hz).1 f hf).2.1
            have r2 := ((N i _ hz f).1 (hf.trans (by linarith))).2.2
            have r3 := ambient_chord_lower hn (seamPole A f) (StackOuter.cylinderPoint (Real.artanh c) p)
            have r4 := holeDist_le_chord (seamPole A f) (t := t (e.symm f)) (θ := θ (e.symm f)) (by rw [marks.height, e.apply_symm_apply]) (by rw [marks.angle, e.apply_symm_apply]) hp.1.le
            have r5 := hx.le_dist (e.symm f)
            change _ ≤ 8 * centreDistance _ _ at r3
            have r6 := norm_sub_norm_le (annulusCylinderPosition c (StackOuter.cylinderPoint (Real.artanh c) p) - centrePoint A f) (outerSheet c (doublingSheets τ d A i) (StackOuter.cylinderPoint (Real.artanh c) p) - centrePoint A f)
            rw [← centreDistance_norm, sub_sub_sub_cancel_right, norm_sub_rev (annulusCylinderPosition c _)] at r6
            rw [← eX] at r1 r2 r6
            refine ⟨256, by norm_num, by linarith, ?_⟩
            have : 0 ≤ 8 / δ * Real.exp 5 := by positivity
            simp only [C]; linarith
          · push Not at cl
            have r1 := ((hRs.2.2 i _ hz).2.2.1 fun f => by rw [← eX]; exact (cl f).le).1
            rw [← eX] at r1
            refine ⟨8 / δ, by positivity, ?_, by simp only [C]; linarith [Real.exp_pos 5]⟩
            have : 8 / δ * (δ / 8) = 1 := by field_simp
            linarith [mul_le_mul_of_nonneg_left r1 (show 0 ≤ 8 / δ by positivity), hx.le_one]
        obtain ⟨k, k0, k1, k2⟩ := key
        calc annulusRadius c p.1 * x ≤ Real.exp 5 * d⁻¹ ^ 10 * (k * Rs (X p)) := mul_le_mul lE k1 hx.pos.le (by positivity)
          _ = k * Real.exp 5 * (d⁻¹ ^ 10 * Rs (X p)) := by ring
          _ ≤ C * (d⁻¹ ^ 10 * Rs (X p)) := mul_le_mul_of_nonneg_right k2 (by positivity)
          _ = _ := by ring
  · -- the variation of the scale
    have dd : 0 ≤ dist p p' := dist_nonneg
    have d1 : dist p p' ≤ 1 := by linarith [hx.le_one]
    have dX := along p p' sg d1
    have ld : 0 ≤ annulusRadius c p.1 * dist p p' := mul_nonneg (lp _).le dd
    have move (j) : |‖centreCoord (t j) (θ j) (l j) p'‖ - ‖centreCoord (t j) (θ j) (l j) p‖| ≤ ‖centreCoord (t j) (θ j) (l j) p‖ / 200 := by
      rw [nrm, nrm, ← mul_sub, abs_mul, abs_of_pos (pos j), mul_div_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (pos j).le
      have h1 := holeDist_sub_le (t j) (θ j) p p'
      have h2 := holeDist_sub_le (t j) (θ j) p' p
      rw [dist_comm] at h2
      have h3 := hx.le_dist j
      rw [abs_le]; constructor <;> linarith
    by_cases near : ∃ j, ‖centreCoord (t j) (θ j) (l j) p‖ < 174 / 100 * R
    · obtain ⟨j, hj⟩ := near
      have hj1 : ‖centreCoord (t j) (θ j) (l j) p‖ < 7 / 4 * R := by linarith
      have hj2 : ‖centreCoord (t j) (θ j) (l j) p'‖ < 7 / 4 * R := by linarith [(abs_le.mp (move j)).2]
      rw [(nearR p hp j hj1).2, (nearR p' hp' j hj2).2]
      refine (lipC hcc.1 hcc.2 A (e j) _ _ ((nearC p hp j hj1).trans (by linarith)) ((nearC p' hp' j hj2).trans (by linarith))).2.trans ?_
      have k1 := mul_le_mul_of_nonneg_left dX hKc
      have k2 : 0 ≤ Ks * (3 * L) * (annulusRadius c p.1 * dist p p') + Ks * (annulusRadius c p.1 * dist p p') := by positivity
      linarith
    · push Not at near
      have f1 (j) : 173 / 100 * R ≤ ‖centreCoord (t j) (θ j) (l j) p‖ := by linarith [near j]
      have f2 (j) : 173 / 100 * R ≤ ‖centreCoord (t j) (θ j) (l j) p'‖ := by linarith [near j, (abs_le.mp (move j)).1]
      have d2 : |p'.1 - p.1| ≤ dist p p' := by rw [abs_sub_comm, ← Real.dist_eq]; exact le_max_left _ _
      have k := lipS hcc.1 hcc.2 hn N gap.1 hRs i _ (farS p hp f1) _ (farS p' hp' f2) (by rw [e1 p hp, e1 p' hp']; exact d2.trans d1)
      rw [e1 p hp, e1 p' hp'] at k
      have x1 : X p = outerSheet c (doublingSheets τ d A i) (StackOuter.cylinderPoint (Real.artanh c) p) := farX p hp f1
      have x2 : X p' = outerSheet c (doublingSheets τ d A i) (StackOuter.cylinderPoint (Real.artanh c) p') := farX p' hp' f2
      rw [← x1, ← x2] at k
      refine k.trans ?_
      have k1 := mul_le_mul_of_nonneg_left dX (show 0 ≤ Ks by linarith)
      have k2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left d2 (lp p.1).le) (show 0 ≤ Ks by linarith)
      have k3 : 0 ≤ Kc * (3 * L) * (annulusRadius c p.1 * dist p p') := by positivity
      linarith
  · -- the size of the source
    rcases le_total p.1 (realizationCriticalHeight d + 2) with h | h
    · exact (lowq p hp h).1.trans (Bw _ (pp0 p hp) (by linarith))
    · have k := (highq p h).1
      rw [← highX p hp h] at k
      rw [unw p.1 (q (X p)), abs_mul, abs_of_pos (Real.exp_pos _)]
      calc _ ≤ Real.exp (-δ' * p.1) * B := mul_le_mul_of_nonneg_left k (Real.exp_pos _).le
        _ ≤ B * 3 * Real.exp (-δ' * p.1) := by have : 0 ≤ Real.exp (-δ' * p.1) * B := by positivity
                                               linarith
        _ ≤ _ := B3 _
  · -- the variation of the source
    have dd : 0 ≤ dist p p' := dist_nonneg
    have d1 : dist p p' ≤ 1 := dx.trans x1
    have xa : 0 ≤ x ^ α := Real.rpow_nonneg x0 _
    have hx1 : |p.1 - p'.1| ≤ dist p p' := by rw [← Real.dist_eq]; exact le_max_left _ _
    -- from a point below the height `T + 2`
    have one (a b : Pl) (ha : a ∈ S) (hb : b ∈ S) (sg : segment ℝ a b ⊆ S) (h : a.1 ≤ realizationCriticalHeight d + 2) (da : dist a b ≤ x) (ka : 4 * L * (annulusRadius c a.1 * dist a b) ≤ x * Rs (X a)) : |q (X a) - q (X b)| ≤ B * x ^ α := by
      rcases (dist_nonneg (x := a) (y := b)).eq_or_lt with z | z
      · rw [dist_eq_zero.mp z.symm, sub_self, abs_zero]; positivity
      have R0 : 0 < Rs (X a) := (hRs.1 _ (memM a ha)).2
      have := surface_holder_chart (L := x / dist a b) R0 hα.le hB (by positivity) (lowq a ha h) (fun y hy => memM y (sg hy)) (fun y hy => (smooth y (sg hy)).1.continuousAt.continuousWithinAt) (fun y hy => by
        have d2 := (convex_closedBall a (dist a b)).segment_subset (mem_closedBall_self dist_nonneg) (by rw [mem_closedBall, dist_comm]) hy
        rw [mem_closedBall, dist_comm] at d2
        refine (along a y ((convex_segment a b).segment_subset (left_mem_segment ℝ a b) hy |>.trans sg) (d2.trans (da.trans x1))).trans (mul_le_mul_of_nonneg_right ?_ dist_nonneg)
        rw [div_mul_eq_mul_div, le_div_iff₀ z]
        have : 0 ≤ L * (annulusRadius c a.1 * dist a b) := mul_nonneg (by linarith) (mul_nonneg (lp _).le z.le)
        linarith) (by rw [div_mul_cancel₀ _ z.ne']; exact xκ)
      rwa [div_mul_cancel₀ _ z.ne'] at this
    have fin (h : p.1 ≤ realizationCriticalHeight d + 3) (k : |q (X p) - q (X p')| ≤ B * x ^ α) : |q (X p) - q (X p')| ≤ C * d⁻¹ ^ 10 * B * Real.exp (-δ' * p.1) * x ^ α :=
      k.trans (mul_le_mul_of_nonneg_right (Bw _ (pp0 p hp) h) xa)
    rcases le_total p.1 (realizationCriticalHeight d + 2) with h | h
    · exact fin (by linarith) (one p p' hp hp' sg h dx k1)
    rcases le_total p'.1 (realizationCriticalHeight d + 2) with h' | h'
    · refine fin (by linarith [(abs_le.mp hx1).2]) ?_
      rw [abs_sub_comm]
      rw [segment_symm] at sg
      rw [dist_comm] at dx k2
      exact one p' p hp' hp sg h' dx k2
    · have a1 := (highq p h).2 p' h' d1
      have a2 := (highq p' h').1
      rw [← highX p hp h, ← highX p' hp' h'] at a1
      rw [← highX p' hp' h'] at a2
      have dα : dist p p' ^ α ≤ x ^ α := Real.rpow_le_rpow dd dx hα.le
      have dle : dist p p' ≤ x ^ α := by
        refine le_trans ?_ dα
        calc dist p p' = dist p p' ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge' dd d1 hα.le hα1
      let u := δ' * (p.1 - p'.1)
      have u1 : |u| ≤ dist p p' := by
        simp only [u]
        rw [abs_mul, abs_of_nonneg hδ0]
        exact (mul_le_of_le_one_left (abs_nonneg _) hδ').trans hx1
      have u2 : |1 - Real.exp u| ≤ 2 * x ^ α := by
        rw [abs_sub_comm]
        refine (Real.abs_exp_sub_one_le (u1.trans d1)).trans ?_
        linarith
      have id : q (X p) - q (X p') = Real.exp (-δ' * p.1) * ((Real.exp (δ' * p.1) * q (X p) - Real.exp (δ' * p'.1) * q (X p')) + Real.exp (δ' * p'.1) * q (X p') * (1 - Real.exp u)) := by
        have f1 : Real.exp (-δ' * p.1) * Real.exp (δ' * p.1) = 1 := by rw [← Real.exp_add]; simp
        have f2 : Real.exp (-δ' * p.1) * (Real.exp (δ' * p'.1) * Real.exp u) = 1 := by rw [← Real.exp_add, ← Real.exp_add]; simp only [u]; ring_nf; simp
        linear_combination (-(q (X p))) * f1 + q (X p') * f2
      rw [id, abs_mul, abs_of_pos (Real.exp_pos _)]
      have k3 : |(Real.exp (δ' * p.1) * q (X p) - Real.exp (δ' * p'.1) * q (X p')) + Real.exp (δ' * p'.1) * q (X p') * (1 - Real.exp u)| ≤ B * 3 * x ^ α := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul]
        have b1 := a1.trans (mul_le_mul_of_nonneg_left dα hB)
        have b2 := mul_le_mul a2 u2 (abs_nonneg _) hB
        linarith
      calc _ ≤ Real.exp (-δ' * p.1) * (B * 3 * x ^ α) := mul_le_mul_of_nonneg_left k3 (Real.exp_pos _).le
        _ = B * 3 * Real.exp (-δ' * p.1) * x ^ α := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (B3 _) xa

/-- **The scale and the source along the glued chart of a sheet of a doubling.** -/
theorem doubling_sheetError {U W : Type} [Fintype U] [Fintype W] {G₀ : ℝ} {Fm : DoublingDataFamily U W} (DF : DoublingFamily G₀ Fm) {δ δ' α κ C₀ : ℝ} (hδ : 0 < δ) (hδ1 : 2 * δ ≤ 1 / 8192) (hα : 0 < α) (hα1 : α ≤ 1) (hδ0 : 0 ≤ δ') (hδ' : δ' ≤ 1) :
    ∃ L Λ C : ℝ, 0 ≤ L ∧ 0 ≤ Λ ∧ 1 ≤ C ∧ ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ A v₀, Fm d A v₀ →
      let c := realizationCriticalParameter d
      let τ := finiteDoublingWaistScale v₀ d
      let R := 5 / 2 * Real.sqrt τ
      ∀ P : U ⊕ W → Set ExteriorAmbient, doublingSetting A τ d P → nearCentres A τ d → sheetExterior A τ d → (∀ X ∈ doublingSurface A τ d P, 1 ≤ ‖X‖) →
      ∀ (s : U ⊕ W → ExteriorAmbient → ℝ) (Rs : ExteriorAmbient → ℝ), doublingScale A τ d δ P s Rs → doublingScaleEnds A τ δ C₀ Rs → (∀ e, centreScale A (Real.sqrt τ) e (P e) (s e)) →
      ∀ (i : Fin 2) {J : Type} [Finite J] (e : J ≃ U ⊕ W) (t θ : J → ℝ), DoublingMarks A e t θ → ∀ (Z : J → ℂ → ExteriorAmbient) (ε : ℝ), ε ≤ 1 / 20 → (∀ j, ε * annulusRadius c (t j) ≤ δ) →
        CollarPieces ε c R t θ (doublingOuter d τ A i) Z →
        (SheetRetained A τ e t θ i (outerSheet c (doublingSheets τ d A i) '' verticalSheets A τ d i) → (∀ j, 0 < annulusRadius c (t j)) → CentresApart (5 * Real.sqrt τ) t θ (fun j => annulusRadius c (t j)) → SheetMembers A τ P e t i Z) →
        ∀ (q : ExteriorAmbient → ℝ) (B : ℝ), 0 ≤ B → doublingNormLE A τ d P Rs α κ δ' B q →
          SheetError (doublingSurface A τ d P) Rs q α δ' (Real.artanh c) t θ (fun j => R / annulusRadius c (t j)) (annulusRadius c) L (C * d⁻¹ ^ 10) Λ κ (C * d⁻¹ ^ 10 * B)
            (gluedChart R t θ (fun j => annulusRadius c (t j)) (doublingOuter d τ A i) Z) := by
  obtain ⟨L, Λ, C, a, b, c', h⟩ := doubling_sheetError_scale DF (δ' := δ') (α := α) (κ := κ) (C₀ := C₀) hδ hδ1 hα hα1 hδ0 hδ'
  refine ⟨L, Λ, C, a, b, c', ?_⟩
  filter_upwards [h] with d h A v₀ hA c τ R P s1 s2 s3 s4 s Rs h1 h2 h3 i J _ e t θ mk Z ε e1 e2 pc mem q B hB nm
  exact (h A v₀ hA P s1 s2 s3 s4 s Rs h1 h2 h3 i e t θ mk Z ε e1 e2 pc mem q B hB nm).1


end Steklov.Realization.Nonlinear
