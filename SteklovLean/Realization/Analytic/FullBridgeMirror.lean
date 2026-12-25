module

public import SteklovLean.Realization.Analytic.FullCollarOnSurface
public import SteklovLean.Realization.Analytic.FullNeckMirror

@[expose] public section

/-! **The full bridges of a symmetric doubling are mirror images in space.** The placement at the centre `-i` is the reflection of the placement at `i` (`fullPlace_mirror`); the weights and radial forces at `i` and `-i` agree and the angular forces are opposite.
So the bridge at `-i` is the mirror image of that at `i`, if the middle graphs, gaps and outer heights are (`doublingFullNeck_mirror`). -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.FreeBoundary SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.InitialError
open SteklovLean.Realization.Finite.ForceBallField SteklovLean.FraserSargentProperEmbedding
namespace Steklov.Realization.Analytic
open Jets
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "E3" => ExteriorAmbient
local notation "Pl" => ℝ × ℝ
local notation "flp" => SteklovLean.Realization.Flux.flip
local notation "Mir" => SteklovLean.Realization.Flux.mirror

/-- The placement at the reflected centre. -/
theorem fullPlace_mirror {c : ℝ} (hc : 0 < c) (hc1 : c < 1) (p : HalfCylinder (Real.artanh c)) (X : E3) : fullPlace hc hc1 (p.1, -p.2) (Mir X) = Mir (fullPlace hc hc1 p X) := by
  obtain ⟨t, θ⟩ := p
  induction θ using QuotientAddGroup.induction_on with | H a => ?_
  have c1 : Real.cos (Real.Angle.toReal (((a : ℝ) : AddCircle (2 * Real.pi)) : Real.Angle)) = Real.cos a := Real.Angle.cos_toReal (a : Real.Angle)
  have s1 : Real.sin (Real.Angle.toReal (((a : ℝ) : AddCircle (2 * Real.pi)) : Real.Angle)) = Real.sin a := Real.Angle.sin_toReal (a : Real.Angle)
  have c2 : Real.cos (Real.Angle.toReal (-((a : ℝ) : AddCircle (2 * Real.pi)) : Real.Angle)) = Real.cos a := (Real.Angle.cos_toReal (-(a : Real.Angle))).trans (by simp)
  have s2 : Real.sin (Real.Angle.toReal (-((a : ℝ) : AddCircle (2 * Real.pi)) : Real.Angle)) = -Real.sin a := (Real.Angle.sin_toReal (-(a : Real.Angle))).trans (by simp)
  have p2 : annulusCylinderPosition c (t, -((a : ℝ) : AddCircle (2 * Real.pi))) = annulusPosition c t (-a) := annulusCylinderPosition_coe c t (-a)
  rw [fullPlace_apply, fullPlace_apply]
  change annulusCylinderPosition c (t, -((a : ℝ) : AddCircle (2 * Real.pi))) + fullAxes c t (Real.Angle.toReal (-((a : ℝ) : AddCircle (2 * Real.pi)) : Real.Angle)) (Mir X) =
    Mir (annulusCylinderPosition c (t, ((a : ℝ) : AddCircle (2 * Real.pi))) + fullAxes c t (Real.Angle.toReal (((a : ℝ) : AddCircle (2 * Real.pi)) : Real.Angle)) X)
  rw [p2, annulusCylinderPosition_coe]
  ext i
  fin_cases i <;> simp [annulusPosition, annulusCoordinates, fullAxes, annulusTimeVector, annulusAngleVector, annulusNormal, SteklovLean.Realization.Flux.mirror, SteklovLean.Realization.Flux.vec3, c1, s1, c2, s2] <;> ring

/-- The trace-free coefficients of reflected middle graphs agree. -/
theorem traceFree_flp {B B' : Pl → ℝ} {r : ℝ} (hr : 0 < r) (h : ∀ x : Pl, ‖x‖ ≤ r → B' (flp x) = B x) :
    articleBridgeMiddleGraphTraceFreeCoefficient (Function.curry B') = articleBridgeMiddleGraphTraceFreeCoefficient (Function.curry B) := by
  let L : Pl ≃L[ℝ] Pl := (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr (ContinuousLinearEquiv.neg ℝ)
  let A : (Pl →L[ℝ] ℝ) ≃L[ℝ] (Pl →L[ℝ] ℝ) := L.symm.arrowCongr (ContinuousLinearEquiv.refl ℝ ℝ)
  have hA (T : Pl →L[ℝ] ℝ) (v : Pl) : A T v = T (L v) := rfl
  have e : B =ᶠ[𝓝 (0 : Pl)] B' ∘ L := by
    filter_upwards [Metric.closedBall_mem_nhds (0 : Pl) hr] with z hz
    exact (h z (by simpa using hz)).symm
  have e1 : fderiv ℝ B =ᶠ[𝓝 (0 : Pl)] (A ∘ fderiv ℝ B') ∘ L := e.fderiv.trans (.of_forall fun x => by
    rw [L.comp_right_fderiv]
    exact ContinuousLinearMap.ext fun v => (hA _ v).symm)
  have e2 : fderiv ℝ (fderiv ℝ B) 0 = ((A : (Pl →L[ℝ] ℝ) →L[ℝ] Pl →L[ℝ] ℝ).comp (fderiv ℝ (fderiv ℝ B') 0)).comp (L : Pl →L[ℝ] Pl) := by
    rw [e1.fderiv_eq, L.comp_right_fderiv, A.comp_fderiv, map_zero]
  have v1 (v : Pl) : fderiv ℝ (fderiv ℝ B) 0 v v = fderiv ℝ (fderiv ℝ B') 0 (L v) (L v) := by
    rw [e2]; rfl
  have l1 : L (1, 0) = (1, 0) := Prod.ext rfl neg_zero
  have l2 : L (0, 1) = -(0, 1) := Prod.ext neg_zero.symm rfl
  have k1 := v1 (1, 0)
  have k2 := v1 (0, 1)
  rw [l1] at k1
  rw [l2, map_neg, map_neg, neg_apply, neg_neg] at k2
  change (fderiv ℝ (fderiv ℝ B') (0, 0) (1, 0) (1, 0) - fderiv ℝ (fderiv ℝ B') (0, 0) (0, 1) (0, 1)) / 2 = (fderiv ℝ (fderiv ℝ B) (0, 0) (1, 0) (1, 0) - fderiv ℝ (fderiv ℝ B) (0, 0) (0, 1) (0, 1)) / 2
  exact congrArg₂ (fun x y => (x - y) / 2) k1.symm k2.symm

/-- The condition of smallness from bounds of the waist and of the slopes. -/
theorem smallFull_of_le {χ : ℝ → ℝ} (hc : ContDiff ℝ ∞ χ) (he : ∀ x, χ (-x) = χ x) (hs : tsupport χ ⊆ Ioo (-1) 1) (hn : ∀ x, 0 ≤ χ x) (hm : 0 < forceMass χ) {a k b c ρ : ℝ} (ha : 0 < a) (haρ : 2 * a ≤ ρ)
    (hk : a * (10 + |k| / 4) ≤ 1 / 2) (hb : |b| + |c| ≤ 1 / 4) : SmallFull χ a k b c ρ where
  a_pos := ha
  a_le := haρ
  error σ φ := by
    induction φ using Real.Angle.induction_on with
    | h φ =>
      have e : fullRadius χ a k b c (σ, (φ : Real.Angle)) = rawRadius false a k σ φ - forceHeight χ a b c σ φ / Real.cosh σ := (neckRadius_full χ a k b c (σ, φ)).symm
      rw [e, sub_right_comm]
      refine ((abs_sub _ _).trans (add_le_add (raw_radius_error false a k σ φ (by simp)) (force_radial_shift hc he hs hn hm ha b c σ φ))).trans ?_
      nlinarith [mul_le_mul_of_nonneg_left hk ha.le, mul_le_mul_of_nonneg_left hb ha.le]

/-- **The full bridges at `i` and `-i` are mirror images in space.** -/
theorem doublingFullNeck_mirror {γ b : ℕ} [NeZero γ] [NeZero b] {d τ : ℝ} (hc : 0 < realizationCriticalParameter d) (hc1 : realizationCriticalParameter d < 1) {A : FiniteDoublingData (realizationCriticalParameter d) (ZMod γ) (ZMod b)}
    (hA : FiniteDoublingDataReflected A) (h : fullGraphs A τ d) {χ ψ : ℝ → ℝ} (hψ : ∀ x, ψ x ∈ Icc (0 : ℝ) 1) {S : ℝ} (hS : 0 ≤ S - 1) (hS2 : 2 ≤ Real.cosh (S - 1)) (i : ZMod γ) {B B' gap gap' : Pl → ℝ}
    (small : SmallFull χ (τ * A.fullWeight i) (articleBridgeMiddleGraphTraceFreeCoefficient (Function.curry B)) (τ * A.fullWeight i / annulusRadius (realizationCriticalParameter d) (A.fullPole i).val.1 * finiteDoublingFullRadialForce d A i)
      (τ * A.fullWeight i / annulusRadius (realizationCriticalParameter d) (A.fullPole i).val.1 * finiteDoublingFullAngularForce d A i) (Real.sqrt τ))
    (hB : ∀ x : Pl, x.1 ^ 2 + x.2 ^ 2 ≤ (4 * Real.sqrt τ) ^ 2 → B' (flp x) = B x) (hg : ∀ x ∈ fullAnnulus (Real.sqrt τ), gap' (flp x) = gap x)
    (ho : ∀ s, ∀ x ∈ fullAnnulus (Real.sqrt τ), h.outer hc hc1 (-i) s (flp x) = h.outer hc hc1 i s x) {v : Pl} (hv : τ * A.fullWeight i * Real.cosh v.1 ≤ 3 * Real.sqrt τ) :
    fullPlace hc hc1 (A.fullPole (-i)).val (doublingFullNeck hc hc1 h χ ψ S (-i) B' gap' (flp v)) = Mir (fullPlace hc hc1 (A.fullPole i).val (doublingFullNeck hc hc1 h χ ψ S i B gap v)) := by
  have ρ0 : 0 < Real.sqrt τ := by linarith [small.a_pos, small.a_le]
  have w : A.fullWeight (-i) = A.fullWeight i := hA.1 i
  have q : (A.fullPole (-i)).val = ((A.fullPole i).val.1, -(A.fullPole i).val.2) := hA.2.2.1 i
  have k : articleBridgeMiddleGraphTraceFreeCoefficient (Function.curry B') = articleBridgeMiddleGraphTraceFreeCoefficient (Function.curry B) := traceFree_flp ρ0 fun x hx => hB x (by
    have h1 := abs_le.mp ((norm_fst_le x).trans hx)
    have h2 := abs_le.mp ((norm_snd_le x).trans hx)
    nlinarith)
  have e : doublingFullNeck hc hc1 h χ ψ S (-i) B' gap' (flp v) = Mir (doublingFullNeck hc hc1 h χ ψ S i B gap v) := by
    let u := realizationCriticalParameter d
    have r : annulusRadius u (A.fullPole (-i)).val.1 = annulusRadius u (A.fullPole i).val.1 := congrArg (fun p => annulusRadius u p.1) q
    have f1 := finiteDoublingFullRadialForce_reflection d A hA i
    have f2 := finiteDoublingFullAngularForce_reflection d A hA i
    change neckPiece false χ ψ S (τ * A.fullWeight (-i)) (articleBridgeMiddleGraphTraceFreeCoefficient (Function.curry B')) (τ * A.fullWeight (-i) / annulusRadius u (A.fullPole (-i)).val.1 * finiteDoublingFullRadialForce d A (-i))
      (τ * A.fullWeight (-i) / annulusRadius u (A.fullPole (-i)).val.1 * finiteDoublingFullAngularForce d A (-i)) B'
      (fun sign x => fullInterpolant χ (τ * A.fullWeight (-i)) (articleBridgeMiddleGraphTraceFreeCoefficient (Function.curry B')) (τ * A.fullWeight (-i) / annulusRadius u (A.fullPole (-i)).val.1 * finiteDoublingFullRadialForce d A (-i))
        (τ * A.fullWeight (-i) / annulusRadius u (A.fullPole (-i)).val.1 * finiteDoublingFullAngularForce d A (-i)) (Real.sqrt τ) (Function.curry B') gap' (h.outer hc hc1 (-i)) sign (x.re, x.im)) (flp v) = _
    rw [w, k, r, f1, f2, mul_neg]
    exact fullNeckPiece_mirror hψ small hS hS2 hB hg ho hv
  rw [e, q, fullPlace_mirror]


end Steklov.Realization.Analytic
