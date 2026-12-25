module

public import SteklovLean.Realization.Nonlinear.CutAssembly
public import SteklovLean.Realization.Nonlinear.CutCollar
public import SteklovLean.Realization.Nonlinear.CutSheet

@[expose] public section

/-! **The charts of a doubling at a half cut are regular** (`RegularCut`). The neck and the glued sheet are the collar chart after a coordinate change, so their smoothness is that of the collar chart; the collar chart is an immersion since it is close to the
identity in the plane of the centre, and it lies outside the ball since the common graph is over the half plane. -/
noncomputable section
open scoped ContDiff Topology
open Set Filter
namespace Steklov.Realization.Nonlinear
open Analytic Analytic.Interface Analytic.Neck Analytic.Jets Analytic.Collar
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.StackOuter SteklovLean.Realization.Finite.BridgeScale
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
local instance localInstance_e9b61dac_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
local notation "Pl" => ℝ × ℝ

theorem map_nhds_of_jacobian {m : Pl → Pl} {p : Pl} (hm : ContDiffAt ℝ 3 m p) (hJ : planeJac m p ≠ 0) : Filter.map m (𝓝 p) = 𝓝 (m p) := by
  have inj : Function.Injective (fderiv ℝ m p) := by
    refine (injective_iff_map_eq_zero _).mpr fun w hw => ?_
    have b : w = w.1 • ((1 : ℝ), (0 : ℝ)) + w.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
    rw [b, map_add, map_smul, map_smul] at hw
    have e1 := congrArg Prod.fst hw
    have e2 := congrArg Prod.snd hw
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Prod.fst_zero, Prod.snd_zero] at e1 e2
    have k1 : w.1 * planeJac m p = 0 := by rw [planeJac]; linear_combination (fderiv ℝ m p (0, 1)).2 * e1 - (fderiv ℝ m p (0, 1)).1 * e2
    have k2 : w.2 * planeJac m p = 0 := by rw [planeJac]; linear_combination (fderiv ℝ m p (1, 0)).1 * e2 - (fderiv ℝ m p (1, 0)).2 * e1
    exact Prod.ext ((mul_eq_zero.mp k1).resolve_right hJ) ((mul_eq_zero.mp k2).resolve_right hJ)
  have sur : Function.Surjective (fderiv ℝ m p) := LinearMap.injective_iff_surjective.mp (show Function.Injective (fderiv ℝ m p : Pl →ₗ[ℝ] Pl) from inj)
  exact (hm.hasStrictFDerivAt (by norm_num)).map_nhds_eq_of_surj (LinearMap.range_eq_top.mpr sur)

/-- **A chart is as smooth as its composition with a coordinate change.** -/
theorem smooth_of_comp {X Zc : Pl → ExteriorAmbient} {m : Pl → Pl} {p : Pl} (hm : ContDiffAt ℝ 3 m p) (hJ : planeJac m p ≠ 0) (e : ∀ᶠ x in 𝓝 p, X (m x) = Zc x) (hZ : ContDiffAt ℝ 3 Zc p) : ContDiffAt ℝ 3 X (m p) := by
  obtain ⟨f, sf, hf⟩ := exists_local_inverse hm hJ
  have fp : f (m p) = p := hf.self_of_nhds
  refine (ContDiffAt.comp (g := Zc) (m p) (by rw [fp]; exact hZ) sf).congr_of_eventuallyEq ?_
  rw [EventuallyEq, ← map_nhds_of_jacobian hm hJ, eventually_map]
  filter_upwards [e, hf] with x h1 h2
  change X (m x) = Zc (f (m x))
  rw [h1, h2]

/-- Points of the graph over the half plane are outside the open ball. -/
theorem graph_exterior (f : Pl → ℝ) {x : ℂ} (h0 : 0 ≤ x.re) (h1 : ‖x‖ < 1) (L : ExteriorAmbient ≃ₗᵢ[ℝ] ExteriorAmbient) : 1 ≤ ‖L (sphereChart (articlePregluingVerticalGraphPoint f (x.re, x.im)))‖ := by
  rw [L.norm_map]
  set Y := articlePregluingVerticalGraphPoint f (x.re, x.im) with hY
  have Y0 : Y.ofLp 0 = x.re := by simp [hY, articlePregluingVerticalGraphPoint]
  have den : 0 < sphereChartDenom Y := by
    have := (Complex.re_le_norm x).trans_lt h1
    rw [sphereChartDenom, Y0]
    nlinarith [sq_nonneg ‖Y‖]
  have n := sphereChart_norm_sq_sub_one Y den.ne'
  rw [Y0] at n
  have p : 0 ≤ 2 * x.re / sphereChartDenom Y := by positivity
  by_contra h
  nlinarith [norm_nonneg (sphereChart Y), not_le.mp h]

theorem collar_exterior {N : Pl → ExteriorAmbient} {Z : ℂ → ExteriorAmbient} {a S s ρ₀ ε R : ℝ} {f : Pl → ℝ} {Ψ : ℂ → ℂ} {L : ExteriorAmbient ≃ₗᵢ[ℝ] ExteriorAmbient} (hRd : R = 5 / 2 * ρ₀)
    (h : HalfCutGraph N Z a S s ρ₀ ε (fun x => L (sphereChart (articlePregluingVerticalGraphPoint f (x.re, x.im)))) Ψ) (small : 7 / 4 * R + ε < 1) {y : ℂ} (y0 : 0 ≤ y.re) (y1 : 3 / 4 * R < ‖y‖) (y2 : ‖y‖ < 7 / 4 * R) : 1 ≤ ‖Z y‖ := by
  obtain ⟨p1, p2, p3⟩ := h.collar y y0 (by rw [← hRd]; exact y1) (by rw [← hRd]; exact y2)
  rw [p3]
  exact graph_exterior f p1 (by linarith [norm_le_norm_add_norm_sub' (Ψ y) y]) L

/-- The collar chart is an immersion at the cut. -/
theorem collar_immersion {Z : ℂ → ExteriorAmbient} {L : ExteriorAmbient ≃ₗᵢ[ℝ] ExteriorAmbient} {R : ℝ} (hR : 0 < R) {p : Pl} {f : Pl → ℝ} {x₀ : ℂ} (hx : ‖x₀‖ < 1)
    (hz : cutChart R Z p = L (sphereChart (articlePregluingVerticalGraphPoint f (x₀.re, x₀.im)))) (sZ : ContDiffAt ℝ 3 (cutChart R Z) p)
    (cl : DifferentiableAt ℝ (fun y => planeProj (L.symm (Z y))) (polarPoint R p) ∧ ‖fderiv ℝ (fun y => planeProj (L.symm (Z y))) (polarPoint R p) - ContinuousLinearMap.id ℝ ℂ‖ ≤ 1 / 2) : crossOf (fderiv ℝ (cutChart R Z) p) ≠ 0 := by
  refine crossOf_ne_zero ((injective_iff_map_eq_zero _).mpr fun v hv => ?_)
  let W : ℂ → ℂ := fun y => planeProj (L.symm (Z y))
  have lt : (articlePregluingVerticalGraphPoint f (x₀.re, x₀.im)).ofLp 0 < 1 := by
    have : (articlePregluingVerticalGraphPoint f (x₀.re, x₀.im)).ofLp 0 = x₀.re := by simp [articlePregluingVerticalGraphPoint]
    rw [this]; exact (Complex.re_le_norm x₀).trans_lt hx
  have cP : DifferentiableAt ℝ (fun X => chartPlane (L.symm X)) (cutChart R Z p) := by
    have c := ((chartPlane_chart lt).2.of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)).differentiableAt (by norm_num)
    refine DifferentiableAt.comp (g := chartPlane) _ ?_ L.symm.differentiableAt
    rw [hz, L.symm_apply_apply]
    exact c
  have d1 : fderiv ℝ (fun x => chartPlane (L.symm (cutChart R Z x))) p v = 0 := by
    have k := (cP.hasFDerivAt.comp p (sZ.differentiableAt (by norm_num)).hasFDerivAt).fderiv
    have k' : fderiv ℝ (fun x => chartPlane (L.symm (cutChart R Z x))) p = _ := k
    rw [k']
    change fderiv ℝ (fun X => chartPlane (L.symm X)) (cutChart R Z p) (fderiv ℝ (cutChart R Z) p v) = 0
    rw [hv, map_zero]
  have hW : HasFDerivAt (fun x => W (polarPoint R x)) ((fderiv ℝ W (polarPoint R p)).comp ((polarPoint R p) • Jets.planeC)) p := HasFDerivAt.comp (g := W) p cl.1.hasFDerivAt (polarPoint_hasFDerivAt R p)
  have dP : DifferentiableAt ℝ (fun x => chartPlane (L.symm (cutChart R Z x))) p := DifferentiableAt.comp (g := fun X => chartPlane (L.symm X)) p cP (sZ.differentiableAt (by norm_num))
  have e1 : (fderiv ℝ W (polarPoint R p) (polarPoint R p * Jets.planeC v)).re = 0 := by
    have a := (Complex.reCLM.hasFDerivAt.comp p hW).unique (dP.hasFDerivAt.fst)
    have b := congrArg (fun T : Pl →L[ℝ] ℝ => T v) a
    refine b.trans ?_
    change (fderiv ℝ (fun x => chartPlane (L.symm (cutChart R Z x))) p v).1 = 0
    rw [d1]; rfl
  have e2 : (fderiv ℝ W (polarPoint R p) (polarPoint R p * Jets.planeC v)).im = 0 := by
    have a := (Complex.imCLM.hasFDerivAt.comp p hW).unique (dP.hasFDerivAt.snd)
    have b := congrArg (fun T : Pl →L[ℝ] ℝ => T v) a
    refine b.trans ?_
    change (fderiv ℝ (fun x => chartPlane (L.symm (cutChart R Z x))) p v).2 = 0
    rw [d1]; rfl
  have e3 : fderiv ℝ W (polarPoint R p) (polarPoint R p * Jets.planeC v) = 0 := Complex.ext e1 e2
  have e4 : polarPoint R p * Jets.planeC v = 0 := by
    have k := (fderiv ℝ W (polarPoint R p) - ContinuousLinearMap.id ℝ ℂ).le_of_opNorm_le cl.2 (polarPoint R p * Jets.planeC v)
    rw [sub_apply, e3, zero_sub, norm_neg, ContinuousLinearMap.id_apply] at k
    exact norm_le_zero_iff.mp (by linarith [norm_nonneg (polarPoint R p * Jets.planeC v)])
  have y0 : polarPoint R p ≠ 0 := norm_pos_iff.mp (by rw [norm_polarPoint hR]; positivity)
  have e5 := (mul_eq_zero.mp e4).resolve_left y0
  rw [Jets.planeC_apply] at e5
  exact Prod.ext (congrArg Complex.re e5) (congrArg Complex.im e5)

/-- **The points of the sheet next to a half cut are outside all holes.** -/
theorem cutPoint_outside {T : ReferenceSheet} {R : ℝ} (hR : 0 < R) (hRc : 37 / 20 * R ≤ filledDoublingC T.d * Real.pi) (apart : CentresApart R (sheetTau T.tF) (mixAngle T.θF T.θH) fun j => filledDoublingScale T.d (sheetTau T.tF j)) (j : Fin T.β) {x : Pl}
    (h0 : 0 < x.1) (h1 : Real.exp x.1 < 37 / 20) (h2 : |x.2| < Real.pi / 2) : filledDoublingA T.d < (cutPoint (filledDoublingC T.d) (T.θH j) R x).1 ∧ T.outside R (cutPoint (filledDoublingC T.d) (T.θH j) R x) := by
  have hs := filledDoublingScale_side T.pole.le T.le_half
  have hc : 0 < filledDoublingC T.d := hs ▸ filledDoublingScale_pos_all T.pole.le T.le_half _
  have lt : filledDoublingA T.d < (cutPoint (filledDoublingC T.d) (T.θH j) R x).1 := by
    change Real.artanh _ < Real.artanh _ + (polarPoint R x).re / _
    refine lt_add_of_pos_right _ (div_pos ?_ hc)
    rw [polarPoint_re]
    exact mul_pos hR (mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ⟨(abs_lt.mp h2).1, (abs_lt.mp h2).2⟩))
  have e : centreCoord (sheetTau T.tF (.inr j)) (mixAngle T.θF T.θH (.inr j)) (filledDoublingScale T.d (sheetTau T.tF (.inr j))) (cutPoint (filledDoublingC T.d) (T.θH j) R x) = polarPoint R x := by
    change centreCoord (Real.artanh (filledDoublingC T.d)) (T.θH j) (filledDoublingScale T.d (filledDoublingA T.d)) _ = _
    rw [hs]
    exact centreCoord_cutPoint hc hR _ (by nlinarith)
  have ex := Real.one_lt_exp_iff.mpr h0
  refine ⟨lt, lt.le, fun k => ?_⟩
  have pk := filledDoublingScale_pos_all T.pole.le T.le_half (sheetTau T.tF k)
  change R / filledDoublingScale T.d (sheetTau T.tF k) < _
  rw [div_lt_iff₀ pk, mul_comm, ← norm_centreCoord pk]
  by_cases hk : k = .inr j
  · rw [hk, e, norm_polarPoint hR]
    nlinarith
  · have := (apart (cutPoint (filledDoublingC T.d) (T.θH j) R x) (.inr j) k (Ne.symm hk) (by rw [e, norm_polarPoint hR]; nlinarith)).1
    linarith

/-- **The charts of a doubling at a half cut are regular.** `ε₀`, `R₀` do not depend on the surface; `j` is the half centre on the sheet `T`, whose glued chart has the collar charts `Zs`. -/
theorem regularCut_doubling : ∃ ε₀ R₀ : ℝ, 0 < ε₀ ∧ 0 < R₀ ∧ ∀ (T : ReferenceSheet) (N : Pl → ExteriorAmbient) (O : Pl → ExteriorAmbient) (Zs : Fin T.γ ⊕ Fin T.β → ℂ → ExteriorAmbient) (j : Fin T.β) (θ : Real.Angle) (a S s ρ₀ ε ε' R : ℝ)
    (f : Pl → ℝ) (Ψ : ℂ → ℂ), T.θH j = θ.toReal → 1 / 2 ≤ filledDoublingC T.d → filledDoublingC T.d ≤ 3 / 4 → R = 5 / 2 * ρ₀ →
    HalfCutGraph N (Zs (.inr j)) a S s ρ₀ ε (fun x => halfFrame (filledDoublingC T.d) θ (sphereChart (articlePregluingVerticalGraphPoint f (x.re, x.im)))) Ψ → 0 < a → 0 < S → |s| = 1 → 0 < ρ₀ → a * Real.cosh S = R → R ≤ R₀ →
    0 ≤ ε → ε ≤ 1 / 4 → 0 ≤ ε' → ε' ≤ ε₀ → HalfPiece (1 / 20) ε' (filledDoublingC T.d) θ.toReal R (Zs (.inr j)) → CentresApart R (sheetTau T.tF) (mixAngle T.θF T.θH) (fun j => filledDoublingScale T.d (sheetTau T.tF j)) →
    ∀ φ : ℝ, |φ| < Real.pi / 2 → RegularCut N (gluedChart R (sheetTau T.tF) (mixAngle T.θF T.θH) (fun j => filledDoublingScale T.d (sheetTau T.tF j)) O Zs) (cutChart R (Zs (.inr j)))
      (cutChange (halfFrame (filledDoublingC T.d) θ) a s R (Zs (.inr j))) (cutPoint (filledDoublingC T.d) (T.θH j) R) s S φ {q | filledDoublingA T.d < q.1 ∧ T.outside R q} := by
  obtain ⟨ε₁, R₁, h1, h2, H⟩ := halfCut_coordinates
  obtain ⟨ε₂, R₂, h3, h4, K⟩ := collar_plane_deriv
  refine ⟨min ε₁ ε₂, min (min R₁ R₂) (1 / 4), lt_min h1 h3, lt_min (lt_min h2 h4) (by norm_num), ?_⟩
  intro T N O Zs j θ a S s ρ₀ ε ε' R f Ψ hθ c2 c3 hRd h ha hS hs hρ hcut hR0 hε hε1 hε' hε0 hZ apart φ hφ
  have hR : 0 < R := by rw [hRd]; positivity
  have r1 : R ≤ R₁ := hR0.trans ((min_le_left _ _).trans (min_le_left _ _))
  have r2 : R ≤ R₂ := hR0.trans ((min_le_left _ _).trans (min_le_right _ _))
  have r3 : R ≤ 1 / 4 := hR0.trans (min_le_right _ _)
  have c0 : 0 < filledDoublingC T.d := by linarith
  have hRc : 37 / 20 * R ≤ filledDoublingC T.d * Real.pi := by nlinarith [Real.pi_gt_three]
  obtain ⟨C, eN⟩ := H _ θ N _ a S s ρ₀ ε ε' R f Ψ c2 c3 hRd h ha hS hs hρ hcut r1 hε hε1 hε' (hε0.trans (min_le_left _ _)) hZ φ hφ
  have g0 : cutChange (halfFrame (filledDoublingC T.d) θ) a s R (Zs (.inr j)) (0, φ) = (s * S, φ) := C.cut.self_of_nhds rfl
  have ny {ψ : ℝ} : ‖polarPoint R (0, ψ)‖ = R := by rw [norm_polarPoint hR]; simp
  have ry {x : Pl} (hx : |x.2| < Real.pi / 2) : 0 < (polarPoint R x).re := by
    rw [polarPoint_re]
    exact mul_pos hR (mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ⟨(abs_lt.mp hx).1, (abs_lt.mp hx).2⟩))
  have sZ := cutChart_interior hZ hR hφ
  have cl := K ε' _ R θ _ c2 c3 hR r2 hε' (hε0.trans (min_le_right _ _)) hZ (polarPoint R (0, φ)) (ry hφ) (by rw [ny]; linarith) (by rw [ny]; linarith)
  have imm := collar_immersion hR (x₀ := polarPoint R (0, φ)) (by rw [ny]; linarith) (h.cut _ (ry (x := (0, φ)) hφ).le ((ny (ψ := φ)).trans hRd)) sZ cl
  -- a neighbourhood of the point
  have near : ∀ᶠ x in 𝓝 ((0, φ) : Pl), |x.2| < Real.pi / 2 := (isOpen_lt (by fun_prop : Continuous fun x : Pl => |x.2|) continuous_const).mem_nhds hφ
  have ce : ContinuousAt (fun x : Pl => Real.exp x.1) (0, φ) := by fun_prop
  have e1 : ∀ᶠ x in 𝓝 ((0, φ) : Pl), Real.exp x.1 < 7 / 4 := ce.eventually (gt_mem_nhds (by simp; norm_num))
  have e2 : ∀ᶠ x in 𝓝 ((0, φ) : Pl), 3 / 4 < Real.exp x.1 := ce.eventually (lt_mem_nhds (by simp; norm_num))
  have glued : ∀ᶠ x in 𝓝 ((0, φ) : Pl), gluedChart R (sheetTau T.tF) (mixAngle T.θF T.θH) (fun j => filledDoublingScale T.d (sheetTau T.tF j)) O Zs (cutPoint (filledDoublingC T.d) (T.θH j) R x) = cutChart R (Zs (.inr j)) x := by
    filter_upwards [e1] with x hx
    exact gluedChart_cutPoint apart c0 hR hRc (j := .inr j) rfl (filledDoublingScale_side T.pole.le T.le_half) (by linarith)
  have jac := C.jacobian.self_of_nhds
  have sN : ContDiffAt ℝ 3 N (cutChange (halfFrame (filledDoublingC T.d) θ) a s R (Zs (.inr j)) (0, φ)) := smooth_of_comp C.smooth jac eN sZ
  have iN := immersion_of_comp eN (sN.differentiableAt (by norm_num)) (C.smooth.differentiableAt (by norm_num)) imm
  rw [g0] at sN iN
  refine ⟨C, eN, sN, iN, glued, ?_, ?_, ?_⟩
  · filter_upwards [eventually_eventually_nhds.mpr glued, sZ.eventually (by simp)] with x a b
    exact smooth_of_comp (cutPoint_contDiff _ _ _).contDiffAt (cutPoint_jacobian c0.ne' hR _ x) a b
  · filter_upwards [near, e1, e2] with x a b c
    refine collar_exterior hRd h (by linarith) (ry a).le ?_ ?_
    · change _ < ‖polarPoint R x‖; rw [norm_polarPoint hR]; nlinarith
    · change ‖polarPoint R x‖ < _; rw [norm_polarPoint hR]; nlinarith
  · filter_upwards [near, e1] with x a b c
    exact cutPoint_outside hR hRc apart j c (by linarith) a


end Steklov.Realization.Nonlinear
