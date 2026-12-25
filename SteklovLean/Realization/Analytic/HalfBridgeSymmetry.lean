module

public import SteklovLean.Realization.Analytic.FullNeckMirror

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace SteklovLean.Realization.Finite.FreeBoundary
end SteklovLean.Realization.Finite.FreeBoundary

@[expose] public section

/-! **The data of the half bridges of a symmetric doubling are reflected.** The middle graphs and the half gaps of matched data at the half centres `j` and `-j` are carried to each other by `y ↦ -y` (`half_bridges_reflected`), with any full centres and forces. Both are read in the chart of the annulus at the centre,
and points of this chart with small coordinates are unique. -/
noncomputable section
open Set Filter Topology Function Metric
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.FreeBoundary SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.InitialError
open SteklovLean.Realization.Finite.ForceBallField SteklovLean.FraserSargentProperEmbedding
namespace Steklov.Realization.Analytic
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "Pl" => ℝ × ℝ
local notation "flp" => SteklovLean.Realization.Flux.flip
local notation "Circ" => AddCircle (2 * Real.pi)

/-- The area density of a graph with an even height is even. -/
theorem areaDensity_conj {f g : ℂ → ℝ} {r : ℝ} (hr : 0 < r) (h : ∀ z : ℂ, |z.re| ≤ r → |z.im| ≤ r → g ((starRingEnd ℂ) z) = f z) {z : ℂ} (h1 : |z.re| ≤ r) (h2 : |z.im| ≤ r)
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
theorem halfGapPullback_reflected {c : ℝ} {γ b : ℕ} [NeZero γ] [NeZero b] {A : FiniteDoublingData c (ZMod γ) (ZMod b)} (h : FiniteDoublingDataReflected A) (τ d : ℝ) (j : ZMod b) (w : Pl) :
    finiteDoublingVerticalHalfGapPullback (Real.Angle.toReal (A.boundaryAngle (-j))) τ d A (flp w) = finiteDoublingVerticalHalfGapPullback (Real.Angle.toReal (A.boundaryAngle j)) τ d A w := by
  have ang : A.boundaryAngle (-j) = -A.boundaryAngle j := h.2.2.2.1 j
  have t (z : Circ) : ((Real.Angle.toReal z : ℝ) : Circ) = z := Real.Angle.coe_toReal z
  unfold finiteDoublingVerticalHalfGapPullback
  by_cases hw : Real.artanh c ≤ Real.artanh c + w.1
  · rw [dite_eq_left (show Real.artanh c ≤ Real.artanh c + (flp w).1 from hw), dite_eq_left hw]
    have q : ((⟨Real.artanh c + (flp w).1, hw⟩, ((Real.Angle.toReal (A.boundaryAngle (-j)) + (flp w).2 : ℝ) : Circ)) : HalfCylinder (Real.artanh c)) =
        cylinderAngularReflection (⟨Real.artanh c + w.1, hw⟩, ((Real.Angle.toReal (A.boundaryAngle j) + w.2 : ℝ) : Circ)) := by
      refine Prod.ext rfl ?_
      change ((Real.Angle.toReal (A.boundaryAngle (-j)) + -w.2 : ℝ) : Circ) = -((Real.Angle.toReal (A.boundaryAngle j) + w.2 : ℝ) : Circ)
      rw [AddCircle.coe_add, AddCircle.coe_add, AddCircle.coe_neg, t, t, ang]
      abel
    have m : sphereChartDenom (articleActualAnnulusChart c (Real.Angle.toReal (A.boundaryAngle (-j))) 0 (Real.artanh c + (flp w).1) (Real.Angle.toReal (A.boundaryAngle (-j)) + (flp w).2)) =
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
    simp only [finiteDoublingBridgeUpperGraph, finiteDoublingBridgeLowerGraph, finiteDoublingField_reflection τ d A h]
  · rw [dite_eq_right (show ¬ Real.artanh c ≤ Real.artanh c + (flp w).1 from hw), dite_eq_right hw]

/-- Points of the native chart at `j` and `-j` with small coordinates are reflected. -/
theorem native_reflected {d ε : ℝ} (uniq : ∀ φ : Real.Angle, ∀ x u v : Pl, ‖x‖ < ε → ‖u‖ ≤ 4 * ‖x‖ → ‖v‖ ≤ 4 * ‖x‖ → nativeBoundaryHorizontal (realizationCriticalParameter d) φ.toReal u = x → nativeBoundaryHorizontal (realizationCriticalParameter d) φ.toReal v = x → u = v)
    (θ θ' : Real.Angle) {x w w' : Pl} (hx : ‖x‖ < ε) (h1 : ‖w‖ ≤ 4 * ‖x‖) (h2 : nativeBoundaryHorizontal (realizationCriticalParameter d) θ.toReal w = x) (h1' : ‖w'‖ ≤ 4 * ‖flp x‖)
    (h2' : nativeBoundaryHorizontal (realizationCriticalParameter d) θ'.toReal w' = flp x) : w' = flp w := by
  refine uniq θ' (flp x) w' (flp w) ?_ h1' ?_ h2' ?_
  · rwa [SteklovLean.Realization.Flux.flip_norm]
  · rwa [SteklovLean.Realization.Flux.flip_norm, SteklovLean.Realization.Flux.flip_norm]
  · rw [(SteklovLean.Realization.Flux.native_flip _ θ' w).1, nativeBoundaryHorizontal_rotate, ← nativeBoundaryHorizontal_rotate _ θ.toReal, h2]

/-- **The middle graphs and the half gaps at `j` and `-j` are reflected.** -/
theorem half_bridges_reflected : ∃ ε : ℝ, 0 < ε ∧ ∀ {γ b : ℕ} [NeZero γ] [NeZero b] {d τ : ℝ}, 0 < d → d ≤ 1 / 2 → 0 < τ → 4 * Real.sqrt τ < ε →
    ∀ {A : FiniteDoublingData (realizationCriticalParameter d) (ZMod γ) (ZMod b)}, FiniteDoublingDataReflected A → ∀ {α K : ℝ} (j : ZMod b) {B B' : ℝ → ℝ → ℝ} {v v' : ℂ → ℝ}, forcedHalfData A τ d α K j B v → forcedHalfData A τ d α K (-j) B' v' →
      (∀ x : Pl, ‖x‖ ≤ 4 * Real.sqrt τ → uncurry B' (flp x) = uncurry B x) ∧ ∀ x ∈ halfCollar (Real.sqrt τ), gapPlane v' (flp x) = gapPlane v x := by
  obtain ⟨ε, hε, uniq⟩ := criticalBranch_physical_rightInverses_uniform_unique (K := 4) (by norm_num)
  refine ⟨ε, hε, fun {γ b} _ _ {d τ} hd hd1 hτ hs {A} hA {α K} j {B B' v v'} H H' => ?_⟩
  obtain ⟨-, -, -, -, -, -, -, -, -, -, ⟨⟨-, m⟩, -⟩, g⟩ := H
  obtain ⟨-, -, -, -, -, -, -, -, -, -, ⟨⟨-, m'⟩, -⟩, g'⟩ := H'
  have key {x w w' : Pl} := native_reflected (x := x) (w := w) (w' := w') (uniq d hd hd1) (A.boundaryAngle j) (A.boundaryAngle (-j))
  have hr : 0 < 4 * Real.sqrt τ := by have := Real.sqrt_pos.mpr hτ; positivity
  have hB : ∀ x : Pl, ‖x‖ ≤ 4 * Real.sqrt τ → uncurry B' (flp x) = uncurry B x := by
    intro x hx
    obtain ⟨w, w1, w2, w3, -⟩ := m x hx
    obtain ⟨w', w1', w2', w3', -⟩ := m' (flp x) (by rwa [SteklovLean.Realization.Flux.flip_norm])
    rw [← w3, ← w3', key (hx.trans_lt hs) w1 w2 w1' w2', (SteklovLean.Realization.Flux.native_flip _ (A.boundaryAngle (-j)) w).2, BridgeScale.nativeBoundaryChartHeight_rotate, ← BridgeScale.nativeBoundaryChartHeight_rotate _ (Real.Angle.toReal (A.boundaryAngle j))]
  refine ⟨hB, fun x hx => ?_⟩
  have hx' : flp x ∈ halfCollar (Real.sqrt τ) := ⟨hx.1, by rw [radiusSq_flp]; exact hx.2⟩
  have sq : x.1 ^ 2 + x.2 ^ 2 ≤ (4 * Real.sqrt τ) ^ 2 := hx.2.2
  have n1 : |x.1| ≤ 4 * Real.sqrt τ := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg x.2]) hr.le
  have n2 : |x.2| ≤ 4 * Real.sqrt τ := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg x.1]) hr.le
  have nx : ‖x‖ ≤ 4 * Real.sqrt τ := max_le n1 n2
  obtain ⟨c1, w, -, w1, w2, -, w4⟩ := g x hx
  obtain ⟨c1', w', -, w1', w2', -, w4'⟩ := g' (flp x) hx'
  rw [w4, w4', key (nx.trans_lt hs) w1 w2 w1' w2', halfGapPullback_reflected hA]
  refine congrArg (· * _) ?_
  have df (B : ℝ → ℝ → ℝ) (z : ℂ) (hB : ContDiffAt ℝ 7 (uncurry B) (z.re, z.im)) : DifferentiableAt ℝ (fun z : ℂ => B z.re z.im) z := by
    have q : DifferentiableAt ℝ (uncurry B) (z.re, z.im) := hB.differentiableAt (by norm_num)
    exact q.comp z (Complex.reCLM.differentiableAt.prodMk Complex.imCLM.differentiableAt)
  exact areaDensity_conj (f := fun z : ℂ => B z.re z.im) (g := fun z : ℂ => B' z.re z.im) hr (fun z z1 z2 => hB (z.re, z.im) (max_le z1 z2)) (z := ⟨x.1, x.2⟩) n1 n2 (df _ _ c1) (df _ ((starRingEnd ℂ) ⟨x.1, x.2⟩) c1')


end Steklov.Realization.Analytic
