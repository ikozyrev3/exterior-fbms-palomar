module

public import SteklovLean.Realization.Analytic.BridgeFactor
public import SteklovLean.Realization.Finite.ArticleNormalPieces
public import SteklovLean.Realization.Nonlinear.MeanCurvatureVariation

@[expose] public section

/-! **The jet of the unit normal of a chart**, for lem:nonlinear: for a chart `X` of class `C³` with injective differential the jet of `unitCross (fderiv ℝ X ·)` satisfies the relations
`IsNormalJet`. So `hasDerivAt_mean` applies to the charts of the surface. -/
noncomputable section
namespace Steklov.Realization.Nonlinear
open Analytic Analytic.Jets SteklovLean.Realization.Finite SteklovLean.Realization.Finite.BridgeScale Filter Set
open scoped Topology ContDiff RealInnerProductSpace
set_option autoImplicit false

/-- The jet of a chart and of the conformal factor along it: the entries used by `chartJacobi` (and `chartEntries`). -/
def surfaceEntries (Y : ℝ × ℝ → ExteriorAmbient) (p : ℝ × ℝ) : Entry → ℝ := entries (jetOf Y) (scalarJet fun v => articleAuxiliaryRadialOmegaAmbient (Y v)) p

/-- The unit normal `(X_v × X_φ)/|X_v × X_φ|` of a chart. -/
def chartNormal (X : ℝ × ℝ → ExteriorAmbient) (q : ℝ × ℝ) : ExteriorAmbient := unitCross (fderiv ℝ X q)

theorem inner_eq_sp (x y : ExteriorAmbient) : ⟪x, y⟫ = sp x y := by
  simp only [sp, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_three]
  ring

theorem crossOf_sp (D : ℝ × ℝ →L[ℝ] ExteriorAmbient) (x : ExteriorAmbient) : ⟪x, crossOf D⟫ = tp x (D (1, 0)) (D (0, 1)) := by
  rw [inner_eq_sp]
  simp only [sp, tp, crossOf, articleAmbientCross]
  simp [cross_apply]

/-- The derivatives of the chart as vectors. -/
theorem vec_chart (X : ℝ × ℝ → ExteriorAmbient) (p : ℝ × ℝ) :
    vec (surfaceEntries X p) 0 = fderiv ℝ X p (1, 0) ∧ vec (surfaceEntries X p) 1 = fderiv ℝ X p (0, 1) ∧ vec (surfaceEntries X p) 2 = fderiv ℝ (fderiv ℝ X) p (1, 0) (1, 0) ∧
      vec (surfaceEntries X p) 3 = fderiv ℝ (fderiv ℝ X) p (0, 1) (1, 0) ∧ vec (surfaceEntries X p) 4 = fderiv ℝ (fderiv ℝ X) p (0, 1) (0, 1) :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem gdet_chart (X : ℝ × ℝ → ExteriorAmbient) (p : ℝ × ℝ) : gdet (surfaceEntries X p) = ‖crossOf (fderiv ℝ X p)‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, crossOf_sp, gdet, dot_eq, dot_eq, dot_eq, (vec_chart X p).1, (vec_chart X p).2.1]
  simp only [sp, tp, crossOf, articleAmbientCross]
  simp [cross_apply]
  ring

theorem gdet_chart_pos {X : ℝ × ℝ → ExteriorAmbient} {p : ℝ × ℝ} (h : Function.Injective (fderiv ℝ X p)) : 0 < gdet (surfaceEntries X p) := by
  rw [gdet_chart]
  exact pow_pos (norm_pos_iff.mpr (crossOf_ne_zero h)) 2

theorem chartNormal_contDiffAt {X : ℝ × ℝ → ExteriorAmbient} {p : ℝ × ℝ} (hX : ContDiffAt ℝ 3 X p) (h : Function.Injective (fderiv ℝ X p)) : ContDiffAt ℝ 2 (chartNormal X) p := by
  have d : ContDiffAt ℝ 2 (fderiv ℝ X) p := hX.fderiv_right (by norm_num)
  have e (v : ℝ × ℝ) (k : Fin 3) : ContDiffAt ℝ 2 (fun q => fderiv ℝ X q v k) p :=
    (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.contDiffAt.comp p (d.clm_apply contDiffAt_const)
  have c : ContDiffAt ℝ 2 (fun q => crossOf (fderiv ℝ X q)) p := by
    rw [contDiffAt_euclidean]
    intro k
    fin_cases k <;> simp only [crossOf, articleAmbientCross] <;> simp [cross_apply] <;>
      exact ((e _ _).mul (e _ _)).sub ((e _ _).mul (e _ _))
  exact ((c.norm ℝ (crossOf_ne_zero h)).inv (norm_ne_zero_iff.mpr (crossOf_ne_zero h))).smul c

/-- **The jet of the unit normal satisfies the relations of `hasDerivAt_mean`.** -/
theorem isNormalJet_chart {X : ℝ × ℝ → ExteriorAmbient} {p : ℝ × ℝ} (hX : ContDiffAt ℝ 3 X p) (h : Function.Injective (fderiv ℝ X p)) :
    IsNormalJet (surfaceEntries X p) fun k m => jetOf (chartNormal X) k m p := by
  set N := chartNormal X with hN
  have cN := chartNormal_contDiffAt hX h
  have dN : ∀ᶠ q in 𝓝 p, HasFDerivAt N (fderiv ℝ N q) q := (cN.eventually (by simp)).mono fun q hq => (hq.differentiableAt (by norm_num)).hasFDerivAt
  have ddN : HasFDerivAt (fderiv ℝ N) (fderiv ℝ (fderiv ℝ N) p) p := ((cN.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
  have ddX : HasFDerivAt (fderiv ℝ X) (fderiv ℝ (fderiv ℝ X) p) p := ((hX.fderiv_right (m := 2) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
  have inj : ∀ᶠ q in 𝓝 p, crossOf (fderiv ℝ X q) ≠ 0 :=
    (crossOf_continuous.continuousAt.comp (hX.fderiv_right (m := 2) (by norm_num)).continuousAt).eventually_ne (crossOf_ne_zero h)
  -- the unit length and the orthogonality near the point
  have u0 : ∀ᶠ q in 𝓝 p, ⟪N q, N q⟫ = 1 := inj.mono fun q hq => by
    rw [real_inner_self_eq_norm_sq, hN, chartNormal, unitCross, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hq), one_pow]
  have o0 (v) (q) : ⟪N q, fderiv ℝ X q v⟫ = 0 := by rw [real_inner_comm]; exact unitCross_orthogonal _ v
  have u1 (w) : ∀ᶠ q in 𝓝 p, ⟪fderiv ℝ N q w, N q⟫ = 0 := by
    filter_upwards [u0.eventually_nhds, dN] with q h1 h2
    have e := (h2.inner ℝ h2).unique ((hasFDerivAt_const (1 : ℝ) q).congr_of_eventuallyEq h1)
    have e' := congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ => L w) e
    simp only [fderivInnerCLM_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, zero_apply] at e'
    rw [real_inner_comm] at e'
    linarith
  have o1 (v w) : ⟪fderiv ℝ N p w, fderiv ℝ X p v⟫ = -⟪fderiv ℝ (fderiv ℝ X) p w v, N p⟫ := by
    have e := (dN.self_of_nhds.inner ℝ (ddX.clm_apply (hasFDerivAt_const v p))).unique ((hasFDerivAt_const (0 : ℝ) p).congr_of_eventuallyEq (Eventually.of_forall (o0 v)))
    have e' := congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ => L w) e
    simp only [fderivInnerCLM_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, zero_apply, add_apply, ContinuousLinearMap.flip_apply, map_zero, zero_add] at e'
    rw [real_inner_comm (N p)]
    linarith
  have u2 (v w) : ⟪fderiv ℝ (fderiv ℝ N) p w v, N p⟫ = -⟪fderiv ℝ N p v, fderiv ℝ N p w⟫ := by
    have e := ((ddN.clm_apply (hasFDerivAt_const v p)).inner ℝ dN.self_of_nhds).unique ((hasFDerivAt_const (0 : ℝ) p).congr_of_eventuallyEq (u1 v))
    have e' := congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ => L w) e
    simp only [fderivInnerCLM_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, zero_apply, add_apply, ContinuousLinearMap.flip_apply, map_zero, zero_add] at e'
    linarith
  -- the second fundamental form
  have r : Real.sqrt (gdet (surfaceEntries X p)) = ‖crossOf (fderiv ℝ X p)‖ := by rw [gdet_chart, Real.sqrt_sq (norm_nonneg _)]
  have val (x : ExteriorAmbient) : ⟪x, N p⟫ = tp x (fderiv ℝ X p (1, 0)) (fderiv ℝ X p (0, 1)) * (Real.sqrt (gdet (surfaceEntries X p)))⁻¹ := by
    rw [r, hN, chartNormal, unitCross, inner_smul_right, crossOf_sp, mul_comm]
  have sf (i : Fin 5) (x : ExteriorAmbient) (hx : vec (surfaceEntries X p) i = x) : ⟪x, N p⟫ = sff (surfaceEntries X p) i := by
    rw [val, sff, trip_eq, hx]
    rfl
  obtain ⟨v0, v1, v2, v3, v4⟩ := vec_chart X p
  refine ⟨fun x => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := val (WithLp.toLp 2 x)
    rwa [inner_eq_sp] at this
  · exact (inner_eq_sp _ _).symm.trans (u1 (1, 0)).self_of_nhds
  · exact (inner_eq_sp _ _).symm.trans (u1 (0, 1)).self_of_nhds
  · exact (inner_eq_sp _ _).symm.trans ((o1 (1, 0) (1, 0)).trans (congrArg _ (sf 2 _ v2)))
  · refine (inner_eq_sp _ _).symm.trans ((o1 (0, 1) (1, 0)).trans (congrArg _ ?_))
    rw [((hX.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)).isSymmSndFDerivAt (by simp)).eq]
    exact sf 3 _ v3
  · exact (inner_eq_sp _ _).symm.trans ((o1 (1, 0) (0, 1)).trans (congrArg _ (sf 3 _ v3)))
  · exact (inner_eq_sp _ _).symm.trans ((o1 (0, 1) (0, 1)).trans (congrArg _ (sf 4 _ v4)))
  · exact (inner_eq_sp _ _).symm.trans ((u2 (1, 0) (1, 0)).trans (congrArg _ (inner_eq_sp _ _)))
  · exact (inner_eq_sp _ _).symm.trans ((u2 (1, 0) (0, 1)).trans (congrArg _ (inner_eq_sp _ _)))
  · exact (inner_eq_sp _ _).symm.trans ((u2 (0, 1) (0, 1)).trans (congrArg _ (inner_eq_sp _ _)))


end Steklov.Realization.Nonlinear
