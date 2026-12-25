module

public import SteklovLean.Realization.Analytic.DoublingReferencePerturbation
public import SteklovLean.Realization.Analytic.GenusZeroReflections
public import SteklovLean.Realization.Finite.ArticleGenusZeroInputs
public import SteklovLean.Realization.Flux.HalfBase
public import SteklovLean.Realization.Nonlinear.MirrorFrames

@[expose] public section

/-! **The half-bridge data of the polygon doubling are symmetric.** The middle graphs `B` near the marks are read in the native chart, which does not depend on the angle of the mark and is even in `y`: all the graphs agree and are even
(`polygonMarks_even`). The half gaps at the marks `j` and `ς j` are carried to each other by `y ↦ -y` for every mirror `θ ↦ c - θ` of the doubling (`polygonFields_mirror`). The reflections `polygonReflect k` of the `b`-gon are such mirrors
(`genusZero_mirror`). -/
noncomputable section
open Set Filter Topology Function
open SteklovLean.FraserSargentProperEmbedding (HalfCylinder)
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.FreeBoundary SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.InitialError
namespace Steklov.Realization.Nonlinear
open Analytic Analytic.Interface
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "Circ" => AddCircle (2 * Real.pi)
local notation "Pl" => ℝ × ℝ
local notation "crit" => realizationCriticalParameter
local notation "flp" => SteklovLean.Realization.Flux.flip

/-! ### The mirrors of the polygon -/

/-- The reflection of the residues with axis `k`. -/
def residueReflect (b : ℕ) [NeZero b] (k : Fin b) : Equiv.Perm (ZMod b) :=
  (residueEquiv b).symm.trans ((Function.Involutive.toPerm (polygonReflect k) (polygonReflect_invol k)).trans (residueEquiv b))

theorem residueReflect_residue {b : ℕ} [NeZero b] (k j : Fin b) : residueReflect b k (residue b j) = residue b (polygonReflect k j) := by
  change residueEquiv b (polygonReflect k ((residueEquiv b).symm (residueEquiv b j))) = _
  rw [Equiv.symm_apply_apply]
  rfl

/-- **The mirrors of the doubling with genus zero.** -/
theorem genusZero_mirror {b : ℕ} [NeZero b] (d : ℝ) (k : Fin b) {c : ℝ} (hc : (c : Circ) = articleRegularPolygonAngle b k + articleRegularPolygonAngle b k) :
    DoublingMirror (genusZeroNativeData b d) (c : Circ) (residueReflect b k) where
  no_full := inferInstanceAs (IsEmpty (Fin 0))
  angle z := by
    obtain ⟨j, rfl⟩ := (residueEquiv b).surjective z
    change (genusZeroNativeData b d).boundaryAngle (residueReflect b k (residue b j)) = _ - (genusZeroNativeData b d).boundaryAngle (residue b j)
    rw [residueReflect_residue, hc]
    exact ((phase_residue (polygonReflect k j)).trans (polygonReflect_angle k j)).trans (congrArg _ (phase_residue j).symm)
  weight _ := rfl

/-! ### The middle graphs -/

/-- **All middle graphs of the polygon agree near the marks and are even.** -/
theorem polygonMarks_even : ∃ ε : ℝ, 0 < ε ∧ ∀ (b : ℕ) [NeZero b] (d : ℝ), 0 < d → d ≤ 1 / 2 → 4 * Real.sqrt (genusZeroWaist b d) < ε → ∀ B : ZMod b → ℝ → ℝ → ℝ, polygonMarks d B →
    ∀ (j j' : ZMod b) (x : Pl), ‖x‖ ≤ 4 * Real.sqrt (genusZeroWaist b d) → uncurry (B j') (flp x) = uncurry (B j) x ∧ uncurry (B j') x = uncurry (B j) x := by
  obtain ⟨ε, hε, uniq⟩ := criticalBranch_physical_rightInverses_uniform_unique (K := 4) (by norm_num)
  refine ⟨ε, hε, fun b _ d hd hd1 hs B hB j j' x hx => ?_⟩
  have one (i i' : ZMod b) (y y' : Pl) (hy : ‖y‖ ≤ 4 * Real.sqrt (genusZeroWaist b d)) (hy' : ‖y'‖ ≤ 4 * Real.sqrt (genusZeroWaist b d)) (g : Pl → Pl) (gn : ∀ w, ‖g w‖ = ‖w‖)
      (g1 : ∀ w, nativeBoundaryHorizontal (crit d) 0 (g w) = g (nativeBoundaryHorizontal (crit d) 0 w)) (g2 : ∀ w, nativeBoundaryChartHeight (crit d) 0 (g w) = nativeBoundaryChartHeight (crit d) 0 w)
      (e : y' = g y) : uncurry (B i') y' = uncurry (B i) y := by
    obtain ⟨w, w1, w2, w3, -⟩ := (hB i).2.1 y hy
    obtain ⟨w', w1', w2', w3', -⟩ := (hB i').2.1 y' hy'
    rw [nativeBoundaryHorizontal_rotate] at w2 w2'
    rw [nativeBoundaryChartHeight_rotate] at w3 w3'
    have k : w' = g w := by
      refine uniq d hd hd1 0 y' w' (g w) (hy'.trans_lt hs) w1' ?_ ?_ ?_
      · rw [gn, e, gn]; exact w1
      · rw [Real.Angle.toReal_zero]; exact w2'
      · rw [Real.Angle.toReal_zero, g1, w2, e]
    rw [← w3, ← w3', k, g2]
  have nf (θ : ℝ) (w : Pl) : nativeBoundaryHorizontal (crit d) 0 (flp w) = flp (nativeBoundaryHorizontal (crit d) 0 w) ∧ nativeBoundaryChartHeight (crit d) 0 (flp w) = nativeBoundaryChartHeight (crit d) 0 w := by
    have h := SteklovLean.Realization.Flux.native_flip (crit d) 0 w
    rwa [Real.Angle.toReal_zero] at h
  exact ⟨one j j' x _ hx (by rw [SteklovLean.Realization.Flux.flip_norm]; exact hx) flp SteklovLean.Realization.Flux.flip_norm (fun w => (nf 0 w).1) (fun w => (nf 0 w).2) rfl,
    one j j' x x hx hx id (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) rfl⟩

/-- The trace-free coefficient of the middle graph is the same at all marks. -/
theorem traceFree_congr {B B' : ℝ → ℝ → ℝ} {r : ℝ} (hr : 0 < r) (h : ∀ x : Pl, ‖x‖ ≤ r → uncurry B' x = uncurry B x) : articleBridgeMiddleGraphTraceFreeCoefficient B' = articleBridgeMiddleGraphTraceFreeCoefficient B := by
  have e : (fun z : Pl => B' z.1 z.2) =ᶠ[𝓝 (0, 0)] fun z => B z.1 z.2 := by
    filter_upwards [Metric.closedBall_mem_nhds (0 : Pl) hr] with z hz
    exact h z (by simpa using hz)
  unfold articleBridgeMiddleGraphTraceFreeCoefficient articleBridgeMiddleGraphHessian
  rw [((e.fderiv (𝕜 := ℝ)).fderiv (𝕜 := ℝ)).eq_of_nhds]

/-! ### The half gaps -/

/-- The area density of a graph with an even height is even. -/
theorem density_even {f g : ℂ → ℝ} {r : ℝ} (hr : 0 < r) (h : ∀ z : ℂ, |z.re| ≤ r → |z.im| ≤ r → g ((starRingEnd ℂ) z) = f z) {z : ℂ} (h1 : |z.re| ≤ r) (h2 : |z.im| ≤ r)
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g ((starRingEnd ℂ) z)) : heightGraphAreaDensity g ((starRingEnd ℂ) z) = heightGraphAreaDensity f z := by
  let S : Set ℂ := {z | |z.re| ≤ r ∧ |z.im| ≤ r}
  have sc : Convex ℝ S := by
    have e : S = Complex.reCLM ⁻¹' Icc (-r) r ∩ Complex.imCLM ⁻¹' Icc (-r) r := by
      ext z; simp [S, abs_le]
    rw [e]
    exact ((convex_Icc _ _).is_linear_preimage Complex.reCLM.toLinearMap.isLinear).inter ((convex_Icc _ _).is_linear_preimage Complex.imCLM.toLinearMap.isLinear)
  have si : (interior S).Nonempty := by
    refine ⟨0, mem_interior.mpr ⟨{z | |z.re| < r ∧ |z.im| < r}, fun z hz => ⟨hz.1.le, hz.2.le⟩, ?_, by simp [hr]⟩⟩
    exact (isOpen_lt (continuous_abs.comp Complex.continuous_re) continuous_const).inter (isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const)
  have u : UniqueDiffWithinAt ℝ S z := uniqueDiffOn_convex sc si z ⟨h1, h2⟩
  have k1 : HasFDerivAt (fun z => g ((starRingEnd ℂ) z)) ((fderiv ℝ g ((starRingEnd ℂ) z)).comp (Complex.conjCLE : ℂ →L[ℝ] ℂ)) z := hg.hasFDerivAt.comp z Complex.conjCLE.hasFDerivAt
  have k2 : HasFDerivWithinAt f ((fderiv ℝ g ((starRingEnd ℂ) z)).comp (Complex.conjCLE : ℂ →L[ℝ] ℂ)) S z := k1.hasFDerivWithinAt.congr (fun y hy => (h y hy.1 hy.2).symm) (h z h1 h2).symm
  have k := u.eq hf.hasFDerivAt.hasFDerivWithinAt k2
  have a1 : fderiv ℝ f z 1 = fderiv ℝ g ((starRingEnd ℂ) z) 1 := by rw [k]; simp
  have a2 : fderiv ℝ f z Complex.I = -fderiv ℝ g ((starRingEnd ℂ) z) Complex.I := by rw [k]; simp
  unfold heightGraphAreaDensity
  rw [a1, a2, neg_sq]

/-- The half gap in the native chart is carried to the mirror image. -/
theorem halfGap_mirror {c : ℝ} {U W : Type} [Fintype U] [Fintype W] {A : FiniteDoublingData c U W} {ω : Circ} {ς : Equiv.Perm W} (h : DoublingMirror A ω ς) (τ d : ℝ) (j : W) (w : Pl) :
    finiteDoublingVerticalHalfGapPullback (Real.Angle.toReal (A.boundaryAngle (ς j))) τ d A (flp w) = finiteDoublingVerticalHalfGapPullback (Real.Angle.toReal (A.boundaryAngle j)) τ d A w := by
  have t (z : Circ) : ((Real.Angle.toReal z : ℝ) : Circ) = z := Real.Angle.coe_toReal z
  unfold finiteDoublingVerticalHalfGapPullback
  by_cases hw : Real.artanh c ≤ Real.artanh c + w.1
  · rw [dite_eq_left (show Real.artanh c ≤ Real.artanh c + (flp w).1 from hw), dite_eq_left hw]
    have q : ((⟨Real.artanh c + (flp w).1, hw⟩, ((Real.Angle.toReal (A.boundaryAngle (ς j)) + (flp w).2 : ℝ) : Circ)) : HalfCylinder (Real.artanh c)) =
        cylinderMirror ω (⟨Real.artanh c + w.1, hw⟩, ((Real.Angle.toReal (A.boundaryAngle j) + w.2 : ℝ) : Circ)) := by
      refine Prod.ext rfl ?_
      change ((Real.Angle.toReal (A.boundaryAngle (ς j)) + -w.2 : ℝ) : Circ) = ω - ((Real.Angle.toReal (A.boundaryAngle j) + w.2 : ℝ) : Circ)
      rw [AddCircle.coe_add, AddCircle.coe_add, AddCircle.coe_neg, t, t, h.angle]
      abel
    have m : sphereChartDenom (articleActualAnnulusChart c (Real.Angle.toReal (A.boundaryAngle (ς j))) 0 (Real.artanh c + (flp w).1) (Real.Angle.toReal (A.boundaryAngle (ς j)) + (flp w).2)) =
        sphereChartDenom (articleActualAnnulusChart c (Real.Angle.toReal (A.boundaryAngle j)) 0 (Real.artanh c + w.1) (Real.Angle.toReal (A.boundaryAngle j) + w.2)) := by
      rw [articleActualAnnulusChart_rotate, articleActualAnnulusChart_rotate]
      have k := SteklovLean.Realization.Flux.frame_mirror c 0 (Real.artanh c + w.1) w.2
      rw [Real.Angle.toReal_zero, zero_sub, zero_add] at k
      have k' : articleActualAnnulusChart c 0 0 (Real.artanh c + w.1) (-w.2) = SteklovLean.Realization.Flux.mirror (articleActualAnnulusChart c 0 0 (Real.artanh c + w.1) w.2) := by
        unfold articleActualAnnulusChart
        rw [← SteklovLean.Realization.Flux.mirror_inverse]
        refine congrArg sphereChartInverse ?_
        have z := k
        rw [← halfFrame_symm, ← halfFrame_symm] at z
        change rimFrame c 0 _ = SteklovLean.Realization.Flux.mirror (rimFrame c 0 _) at z
        unfold rimFrame at z
        rwa [Real.Angle.toReal_zero, articleAnnulusInverseFrameLinear_apply, articleAnnulusInverseFrameLinear_apply] at z
      change sphereChartDenom (articleActualAnnulusChart c 0 0 (Real.artanh c + w.1) (-w.2)) = _
      rw [k', SteklovLean.Realization.Flux.mirror_denom]
    refine congrArg₂ (· * ·) m ?_
    rw [q]
    simp only [finiteDoublingBridgeUpperGraph, finiteDoublingBridgeLowerGraph, finiteDoublingField, h.field]
  · rw [dite_eq_right (show ¬ Real.artanh c ≤ Real.artanh c + (flp w).1 from hw), dite_eq_right hw]

/-- **The half gaps of the polygon are carried to each other by the mirrors.** -/
theorem polygonFields_mirror : ∃ ε : ℝ, 0 < ε ∧ ∀ (b : ℕ) [NeZero b] (d : ℝ), 0 < d → d ≤ 1 / 2 → 0 < genusZeroWaist b d → 4 * Real.sqrt (genusZeroWaist b d) < ε → ∀ (B : ZMod b → ℝ → ℝ → ℝ) (v : ZMod b → ℂ → ℝ),
    polygonFields d B v → polygonMarks d B → ∀ {ω : Circ} {ς : Equiv.Perm (ZMod b)}, DoublingMirror (genusZeroNativeData b d) ω ς →
    ∀ j, ∀ x ∈ halfCollar (Real.sqrt (genusZeroWaist b d)), gapPlane (v (ς j)) (flp x) = gapPlane (v j) x := by
  obtain ⟨ε₁, hε₁, even⟩ := polygonMarks_even
  obtain ⟨ε₂, hε₂, uniq⟩ := criticalBranch_physical_rightInverses_uniform_unique (K := 4) (by norm_num)
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun b _ d hd hd1 hτ hs B v hv hB ω ς h j x hx => ?_⟩
  have hr : 0 < 4 * Real.sqrt (genusZeroWaist b d) := by have := Real.sqrt_pos.mpr hτ; positivity
  have hE := even b d hd hd1 (hs.trans_le (min_le_left _ _)) B hB
  have hx' : flp x ∈ halfCollar (Real.sqrt (genusZeroWaist b d)) := by
    refine ⟨hx.1, ?_⟩
    have e : articlePregluingRadiusSq (flp x) = articlePregluingRadiusSq x := by simp [articlePregluingRadiusSq, SteklovLean.Realization.Flux.flip]
    rw [e]; exact hx.2
  have sq : x.1 ^ 2 + x.2 ^ 2 ≤ (4 * Real.sqrt (genusZeroWaist b d)) ^ 2 := hx.2.2
  have n1 : |x.1| ≤ 4 * Real.sqrt (genusZeroWaist b d) := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg x.2]) hr.le
  have n2 : |x.2| ≤ 4 * Real.sqrt (genusZeroWaist b d) := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg x.1]) hr.le
  have nx : ‖x‖ ≤ 4 * Real.sqrt (genusZeroWaist b d) := max_le n1 n2
  obtain ⟨c1, w, -, w1, w2, -, w4⟩ := hv.2 j x hx
  obtain ⟨c1', w', -, w1', w2', -, w4'⟩ := hv.2 (ς j) (flp x) hx'
  have k : w' = flp w := by
    rw [nativeBoundaryHorizontal_rotate] at w2 w2'
    have nf := (SteklovLean.Realization.Flux.native_flip (crit d) 0 w).1
    rw [Real.Angle.toReal_zero] at nf
    refine uniq d hd hd1 0 (flp x) w' (flp w) ?_ w1' ?_ ?_ ?_
    · rw [SteklovLean.Realization.Flux.flip_norm]; exact nx.trans_lt (hs.trans_le (min_le_right _ _))
    · rw [SteklovLean.Realization.Flux.flip_norm, SteklovLean.Realization.Flux.flip_norm]; exact w1
    · rw [Real.Angle.toReal_zero]; exact w2'
    · rw [Real.Angle.toReal_zero, nf, w2]
  rw [w4, w4', k, halfGap_mirror h]
  refine congrArg (· * _) ?_
  have df (B : ℝ → ℝ → ℝ) (z : ℂ) (hB : ContDiffAt ℝ 7 (uncurry B) (z.re, z.im)) : DifferentiableAt ℝ (fun z : ℂ => B z.re z.im) z := by
    have q : DifferentiableAt ℝ (uncurry B) (z.re, z.im) := hB.differentiableAt (by norm_num)
    exact q.comp z (Complex.reCLM.differentiableAt.prodMk Complex.imCLM.differentiableAt)
  exact density_even (f := fun z : ℂ => B j z.re z.im) (g := fun z : ℂ => B (ς j) z.re z.im) hr (fun z z1 z2 => (hE j (ς j) (z.re, z.im) (max_le z1 z2)).1) (z := ⟨x.1, x.2⟩) n1 n2 (df _ _ c1) (df _ ((starRingEnd ℂ) ⟨x.1, x.2⟩) c1')


end Steklov.Realization.Nonlinear
