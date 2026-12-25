module

public import SteklovLean.Realization.Nonlinear.CollarEdgeCharts

@[expose] public section

/-! **The collar chart at a full centre in the tangent plane of the centre is close to the identity with one derivative.** For the catenoid this is `D fullModel (0) = id` at the scale `λ(t)` of the centre; the collar chart is close to the
catenoid by `FullPiece`. -/
noncomputable section
open scoped ContDiff
open Set Filter Topology Function Metric
namespace Steklov.Realization.Nonlinear
open Analytic Analytic.Interface Analytic.Neck Analytic.Jets Analytic.Collar
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.StackOuter SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.AnnulusGraph
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option maxHeartbeats 1000000
local instance localInstance_5d0673fe_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
local notation "Pl" => ℝ × ℝ
local notation "V" => ℂ × ℝ

/-- The catenoid in the coordinate of the full centre `(t, θ)`, at the scale `l`. -/
def fullCat (c t θ l : ℝ) (y : ℂ) : ExteriorAmbient := catPos c (centreMark t θ l y)

theorem fullCat_contDiff (c t θ l : ℝ) : ContDiff ℝ ∞ (fullCat c t θ l) :=
  (catPos_contDiff c).comp ((contDiff_const.add (Complex.reCLM.contDiff.div_const l)).prodMk (contDiff_const.add (Complex.imCLM.contDiff.div_const l)))

/-- The collar chart is `C³` in the ring and close to the catenoid with one derivative. -/
theorem fullPiece_close {ε c t θ R : ℝ} {Z : ℂ → ExteriorAmbient} (hc : 0 < c) (hc1 : c < 1) (h : FullPiece (1 / 20) ε c t θ (annulusRadius c t) R Z) (hR : 0 < R) (hRl : 4 * R ≤ annulusRadius c t) (hε : 0 ≤ ε) {y : ℂ}
    (y1 : 3 / 4 * R < ‖y‖) (y2 : ‖y‖ < 7 / 4 * R) : ContDiffAt ℝ 3 Z y ∧ ‖fderiv ℝ Z y - fderiv ℝ (fullCat c t θ (annulusRadius c t)) y‖ ≤ 2 * ε := by
  set l := annulusRadius c t with hl
  have l0 : 0 < l := by linarith
  let s := 1 / 20 * R
  have hs : 0 < s := by positivity
  have sz {v : Pl} (hv : v ∈ ball (0 : Pl) 1) : ‖s • Jets.planeC v‖ < 1 / 10 * R := by
    have hv' : ‖v‖ < 1 := by simpa using hv
    have a1 : |v.1| ≤ ‖v‖ := norm_fst_le v
    have a2 : |v.2| ≤ ‖v‖ := norm_snd_le v
    have a3 : ‖Jets.planeC v‖ ≤ |v.1| + |v.2| := by simpa [Jets.planeC_apply] using Complex.norm_le_abs_re_add_abs_im (Jets.planeC v)
    rw [norm_smul, Real.norm_of_nonneg hs.le]
    change 1 / 20 * R * _ < _
    nlinarith
  have cc := (h 1 s y (ball 0 (1 / 2)) (by norm_num) le_rfl le_rfl (by change 1 / 20 * R ≤ _; linarith) isOpen_ball (convex_ball _ _) subset_rfl fun v hv => by
      have b := sz hv
      have c1 := norm_sub_le_norm_add y (s • Jets.planeC v)
      have c2 := norm_add_le y (s • Jets.planeC v)
      constructor <;> linarith).2.2.1
  have z0 : (0 : Pl) ∈ ball (0 : Pl) (1 / 2) := mem_ball_self (by norm_num)
  let F : ℂ → ExteriorAmbient := fun z => Z z - fullCat c t θ l z
  have cp : ContDiff ℝ 3 fun v : Pl => y + s • Jets.planeC v := contDiff_const.add (Jets.planeC.contDiff.const_smul s)
  have sF : ContDiffAt ℝ 3 (fun v : Pl => F (y + s • Jets.planeC v)) 0 := cc.smooth.contDiffAt (isOpen_ball.mem_nhds z0)
  let back : ℂ → Pl := fun z => Complex.equivRealProdCLM (s⁻¹ • (z - y))
  have cb : ContDiff ℝ 3 back := Complex.equivRealProdCLM.contDiff.comp ((contDiff_id.sub contDiff_const).const_smul _)
  have b0 : back y = 0 := by simp [back]
  have eq (z : ℂ) : y + s • Jets.planeC (back z) = z := by
    have : Jets.planeC (back z) = s⁻¹ • (z - y) := by apply Complex.ext <;> simp [back, Jets.planeC_apply]
    rw [this, smul_smul, mul_inv_cancel₀ hs.ne', one_smul, add_sub_cancel]
  have cF : ContDiffAt ℝ 3 F y :=
    (ContDiffAt.comp y (g := fun v : Pl => F (y + s • Jets.planeC v)) (by rw [b0]; exact sF) cb.contDiffAt).congr_of_eventuallyEq (Eventually.of_forall fun z => by simp only [comp_apply, eq])
  have cC : ContDiffAt ℝ 3 (fullCat c t θ l) y := ((fullCat_contDiff c t θ l).of_le (by simp)).contDiffAt
  have cZ : ContDiffAt ℝ 3 Z y := (cF.add cC).congr_of_eventuallyEq (Eventually.of_forall fun z => by simp [F])
  refine ⟨cZ, ?_⟩
  have dF : HasFDerivAt F (fderiv ℝ Z y - fderiv ℝ (fullCat c t θ l) y) y := (cZ.differentiableAt (by norm_num)).hasFDerivAt.sub (cC.differentiableAt (by norm_num)).hasFDerivAt
  have q0 : annulusRadius c (t + y.re / l) ≤ 2 * l := by
    have k : |-(y.re / l)| ≤ 1 / 2 := by
      rw [abs_neg, abs_div, abs_of_pos l0, div_le_iff₀ l0]
      have := Complex.abs_re_le_norm y
      linarith
    have := annulusRadius_half_le hc hc1 (t + y.re / l) (-(y.re / l)) k
    rw [add_neg_cancel_right] at this
    linarith
  have q1 : ε * (annulusRadius c (t + y.re / l) * (s / l)) ≤ 2 * ε * s := by
    calc _ ≤ ε * (2 * l * (s / l)) := by gcongr
      _ = _ := by field_simp
  have b1 : ‖fderiv ℝ (fun v : Pl => F (y + s • Jets.planeC v)) 0‖ ≤ ε * (annulusRadius c (t + y.re / l) * (s / l)) := by have := cc.bound 1 (by norm_num) 0 z0; rwa [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_zero] at this
  have dl : HasFDerivAt (fun v : Pl => y + s • Jets.planeC v) (s • Jets.planeC) 0 := ((Jets.planeC.hasFDerivAt (x := (0 : Pl))).const_smul s).const_add y
  have dc := (HasFDerivAt.comp (0 : Pl) (g := F) (f := fun v : Pl => y + s • Jets.planeC v) (by rw [map_zero, smul_zero, add_zero]; exact dF) dl).fderiv
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
  have e : w = Jets.planeC (w.re, w.im) := by apply Complex.ext <;> simp [Jets.planeC_apply]
  have k : fderiv ℝ (fun v : Pl => F (y + s • Jets.planeC v)) 0 (w.re, w.im) = s • (fderiv ℝ Z y - fderiv ℝ (fullCat c t θ l) y) w := by
    refine (congrArg (fun D : Pl →L[ℝ] ExteriorAmbient => D (w.re, w.im)) dc).trans ?_
    change (fderiv ℝ Z y - fderiv ℝ (fullCat c t θ l) y) (s • Jets.planeC (w.re, w.im)) = _
    rw [map_smul, ← e]
  have k1 := (fderiv ℝ (fun v : Pl => F (y + s • Jets.planeC v)) 0).le_of_opNorm_le (b1.trans q1) (w.re, w.im)
  rw [k, norm_smul, Real.norm_of_nonneg hs.le] at k1
  have k2 : ‖((w.re, w.im) : Pl)‖ ≤ ‖w‖ := max_le (Complex.abs_re_le_norm w) (Complex.abs_im_le_norm w)
  have k3 : 2 * ε * s * ‖((w.re, w.im) : Pl)‖ ≤ s * (2 * ε * ‖w‖) := by
    calc _ ≤ 2 * ε * s * ‖w‖ := mul_le_mul_of_nonneg_left k2 (by positivity)
      _ = _ := by ring
  exact le_of_mul_le_mul_left (k1.trans k3) hs

/-- The projection to the tangent plane of the catenoid at the full centre `(t, θ)`, in the frame of the centre. -/
def fullPlane {c : ℝ} (hc : 0 < c) (hc1 : c < 1) (t θ : ℝ) (X : ExteriorAmbient) : ℂ := (chartSplit ((fullFrame hc hc1 t θ).symm (X - annulusPosition c t θ))).1

theorem fullPlane_contDiff {c : ℝ} (hc : 0 < c) (hc1 : c < 1) (t θ : ℝ) {n : WithTop ℕ∞} : ContDiff ℝ n (fullPlane hc hc1 t θ) :=
  contDiff_fst.comp (chartSplit.contDiff.comp ((fullFrame hc hc1 t θ).symm.contDiff.comp (contDiff_id.sub contDiff_const)))

/-- **The derivative of the collar chart in the tangent plane**, uniformly in the family. -/
theorem full_plane_deriv : ∃ ε₀ R₀ : ℝ, 0 < ε₀ ∧ 0 < R₀ ∧ ∀ (ε c R t θ : ℝ) (hc : 0 < c) (hc1 : c < 1) (Z : ℂ → ExteriorAmbient), 12 ≤ annulusRadius c t → 0 < R → R ≤ R₀ → 0 ≤ ε → ε ≤ ε₀ →
    FullPiece (1 / 20) ε c t θ (annulusRadius c t) R Z → ∀ y : ℂ, 3 / 4 * R < ‖y‖ → ‖y‖ < 7 / 4 * R →
      ContDiffAt ℝ 3 Z y ∧ DifferentiableAt ℝ (fun y => fullPlane hc hc1 t θ (Z y)) y ∧ ‖fderiv ℝ (fun y => fullPlane hc hc1 t θ (Z y)) y - ContinuousLinearMap.id ℝ ℂ‖ ≤ 1 / 2 := by
  let O : Set ((ℝ × ℝ) × V) := {z | shiftCosh z.1.1 z.2.1.re ≠ 0}
  have oO : IsOpen O := by
    refine isOpen_ne_fun ?_ continuous_const
    have h : Continuous fun z : (ℝ × ℝ) × V => z.2.1.re := Complex.continuous_re.comp (continuous_fst.comp continuous_snd)
    exact (Real.continuous_cosh.comp h).add (continuous_fst.fst.mul (Real.continuous_sinh.comp h))
  obtain ⟨r, hr, -, bd⟩ := uniform_slices oO (F := fun z : (ℝ × ℝ) × V => fullModel z.1 z.2) (fun z hz => (fullModel_joint hz).contDiffWithinAt) unitPair_compact
    fun q _ => by change shiftCosh q.1 (0 : V).1.re ≠ 0; simp [shiftCosh]
  obtain ⟨M, hM, bM⟩ := bd 2
  let K := ‖chartSplit‖
  have K0 : 0 ≤ K := norm_nonneg _
  refine ⟨1 / (8 * (K + 1)), min (1 / 4) (min (r / 2) (1 / (8 * (M + 1)))), by positivity, by positivity, ?_⟩
  intro ε c R t θ hc hc1 Z h12 hR hR0 hε hε0 hZ y y1 y2
  set l := annulusRadius c t with hl
  have l0 : 0 < l := by linarith
  have R1 : R ≤ 1 / 4 := hR0.trans (min_le_left _ _)
  have R2 : R ≤ r / 2 := hR0.trans ((min_le_right _ _).trans (min_le_left _ _))
  have R3 : R * (8 * (M + 1)) ≤ 1 := (le_div_iff₀ (by positivity)).mp (hR0.trans ((min_le_right _ _).trans (min_le_right _ _)))
  have e1 : ε * (8 * (K + 1)) ≤ 1 := (le_div_iff₀ (by positivity)).mp hε0
  obtain ⟨cZ, cl⟩ := fullPiece_close hc hc1 hZ hR (by linarith) hε y1 y2
  have dZ := cZ.differentiableAt (by norm_num)
  let Q := fullCat c t θ l
  have dQ : DifferentiableAt ℝ Q y := (fullCat_contDiff c t θ l).differentiable (by simp) y
  let Lin : ExteriorAmbient →L[ℝ] ℂ := (ContinuousLinearMap.fst ℝ ℂ ℝ).comp (chartSplit.comp ((fullFrame hc hc1 t θ).symm.toContinuousLinearEquiv : ExteriorAmbient →L[ℝ] ExteriorAmbient))
  have nLin : ‖Lin‖ ≤ K := by
    refine ContinuousLinearMap.opNorm_le_bound _ K0 fun v => ?_
    change ‖(chartSplit ((fullFrame hc hc1 t θ).symm v)).1‖ ≤ _
    refine (norm_fst_le _).trans ((chartSplit.le_opNorm _).trans_eq ?_)
    rw [LinearIsometryEquiv.norm_map]
  have hd (X : ExteriorAmbient) : HasFDerivAt (fullPlane hc hc1 t θ) Lin X := by
    have := (Lin.hasFDerivAt (x := X - annulusPosition c t θ)).comp X ((hasFDerivAt_id X).sub_const (annulusPosition c t θ))
    exact this
  -- the catenoid
  let q : ℝ × ℝ := (Real.tanh t, (Real.cosh t)⁻¹)
  have hq : q ∈ unitPair := hyperbolic_unitPair t
  let j : ℂ →L[ℝ] V := l⁻¹ • ContinuousLinearMap.inl ℝ ℂ ℝ
  have li : 0 < l⁻¹ := inv_pos.mpr l0
  have l1 : l⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have nj (w : ℂ) : ‖j w‖ = l⁻¹ * ‖w‖ := by
    change ‖l⁻¹ • ((w, 0) : V)‖ = _
    rw [norm_smul, Real.norm_of_nonneg li.le, Prod.norm_def]; simp
  have jy : ‖j y‖ ≤ ‖y‖ := by rw [nj]; exact mul_le_of_le_one_left (norm_nonneg _) l1
  have jb : j y ∈ ball (0 : V) r := by rw [mem_ball_zero_iff]; linarith
  have model : (fun y => fullPlane hc hc1 t θ (Q y)) =ᶠ[𝓝 y] fun y => l • (fullModel q (j y)).1 := by
    have near : ∀ᶠ z : ℂ in 𝓝 y, |z.re| < 1 / 2 := (isOpen_lt (Complex.continuous_re.abs) continuous_const).mem_nhds (by have := Complex.abs_re_le_norm y; change |y.re| < _; linarith)
    filter_upwards [near] with z hz
    have k := fullTube_model hc hc1 t θ (y := ((z, 0) : V)) (far_radius t h12 hz.le) (by simp)
    have big := (far_radius t h12 hz.le).trans (Jets.radius_le_norm c _ (θ + z.im / l))
    have hN : ‖annulusNormal (t + z.re / l) (θ + z.im / l)‖ = 1 := by
      have h := annulusNormal_unit (t + z.re / l) (θ + z.im / l)
      rw [real_inner_self_eq_norm_sq] at h
      nlinarith [norm_nonneg (annulusNormal (t + z.re / l) (θ + z.im / l))]
    have e0 : endpoint (normalPhase c (t + z.re / l, θ + z.im / l), 0) = annulusPosition c (t + z.re / l) (θ + z.im / l) := by
      refine (Jets.endpoint_flat big hN (by norm_num)).trans ?_
      rw [zero_smul, add_zero]
    have k' := congrArg Prod.fst k
    unfold fullTube at k'
    simp only at k'
    rw [e0] at k'
    exact k'
  have dM : HasFDerivAt (fullModel q) (fderiv ℝ (fullModel q) (j y)) (j y) := ((bM 0 (by norm_num) q hq _ jb).1.differentiableAt (by simp)).hasFDerivAt
  have mv : ‖fderiv ℝ (fullModel q) (j y) - ContinuousLinearMap.id ℝ V‖ ≤ M * ‖j y‖ := by
    have h := (convex_ball (0 : V) r).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := fderiv ℝ (fullModel q)) (C := M)
      (fun x hx => (((bM 0 (by norm_num) q hq x hx).1.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)))
      (fun x hx => by
        have h := (bM 2 le_rfl q hq x hx).2
        rwa [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one] at h) (mem_ball_self hr) jb
    rwa [fullModel_deriv hq, sub_zero] at h
  let D := fderiv ℝ (fullModel q) (j y)
  have dc : HasFDerivAt (fun y => l • (fullModel q (j y)).1) (l • (ContinuousLinearMap.fst ℝ ℂ ℝ).comp (D.comp j)) y :=
    ((ContinuousLinearMap.fst ℝ ℂ ℝ).hasFDerivAt.comp y (dM.comp y j.hasFDerivAt)).const_smul l
  have eQ : Lin.comp (fderiv ℝ Q y) = l • (ContinuousLinearMap.fst ℝ ℂ ℝ).comp (D.comp j) :=
    ((hd (Q y)).comp y dQ.hasFDerivAt).unique (dc.congr_of_eventuallyEq model)
  have cat : ‖Lin.comp (fderiv ℝ Q y) - ContinuousLinearMap.id ℝ ℂ‖ ≤ 1 / 4 := by
    rw [eQ]
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun w => ?_
    have e : (l • (ContinuousLinearMap.fst ℝ ℂ ℝ).comp (D.comp j) - ContinuousLinearMap.id ℝ ℂ) w = l • ((D - ContinuousLinearMap.id ℝ V) (j w)).1 := by
      have : w = l • (j w).1 := by change w = l • (l⁻¹ • w); rw [smul_smul, mul_inv_cancel₀ l0.ne', one_smul]
      change l • (D (j w)).1 - w = l • (D (j w) - j w).1
      rw [Prod.fst_sub, smul_sub, ← this]
    rw [e, norm_smul, Real.norm_of_nonneg l0.le]
    have a1 := (norm_fst_le _).trans ((D - ContinuousLinearMap.id ℝ V).le_of_opNorm_le mv (j w))
    have a2 : M * ‖j y‖ ≤ 1 / 4 := by nlinarith [norm_nonneg y]
    calc _ ≤ l * (M * ‖j y‖ * ‖j w‖) := mul_le_mul_of_nonneg_left a1 l0.le
      _ ≤ l * (1 / 4 * ‖j w‖) := by gcongr
      _ = 1 / 4 * ‖w‖ := by rw [nj]; field_simp
  have dW := (hd (Z y)).comp y dZ.hasFDerivAt
  refine ⟨cZ, dW.differentiableAt, ?_⟩
  have eW : fderiv ℝ (fun y => fullPlane hc hc1 t θ (Z y)) y - ContinuousLinearMap.id ℝ ℂ = Lin.comp (fderiv ℝ Z y - fderiv ℝ Q y) + (Lin.comp (fderiv ℝ Q y) - ContinuousLinearMap.id ℝ ℂ) := by
    rw [show fderiv ℝ (fun y => fullPlane hc hc1 t θ (Z y)) y = Lin.comp (fderiv ℝ Z y) from dW.fderiv, ContinuousLinearMap.comp_sub]; abel
  rw [eW]
  have a := (ContinuousLinearMap.opNorm_comp_le Lin (fderiv ℝ Z y - fderiv ℝ Q y)).trans (mul_le_mul nLin cl (norm_nonneg _) K0)
  have := norm_add_le (Lin.comp (fderiv ℝ Z y - fderiv ℝ Q y)) (Lin.comp (fderiv ℝ Q y) - ContinuousLinearMap.id ℝ ℂ)
  nlinarith


end Steklov.Realization.Nonlinear
