module

public import SteklovLean.Realization.Analytic.HalfGap

@[expose] public section

/-! **lem:continuity: the numerical data of the bridges of the doubling and the force.** The force residual of the constructed data is `F`, so by the reflection symmetry all bridge forces are explicit linear
functions of `F`. The waists, the coefficients of the middle graphs and the forces enter the bridges as four numbers, and these are continuous in `F` on the force ball. -/
noncomputable section
open scoped Topology ContDiff NNReal Manifold
open Set Filter Metric Function Manifold
namespace Steklov.Realization.Analytic
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.ForceBallField
open SteklovLean.Realization.Finite.InitialError SteklovLean.MazetMendesHalfCylinder
open SteklovLean.FraserSargentProperEmbedding (HalfCylinder)
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section reflection
variable {n : ℕ} [NeZero n]

/-- The even function with the given values on the representatives. -/
def evenValue (v : EvenReflectionIndex n → ℝ) (i : ZMod n) : ℝ := if h : i.val ≤ (-i).val then v ⟨i, h⟩ else v ⟨-i, by rw [neg_neg]; exact (not_le.mp h).le⟩

/-- The odd function with the given values on the representatives. -/
def oddValue (v : FreeReflectionIndex n → ℝ) (i : ZMod n) : ℝ := if h : i.val < (-i).val then v ⟨i, h⟩ else if h' : (-i).val < i.val then -v ⟨-i, by rw [neg_neg]; exact h'⟩ else 0

theorem evenValue_continuous (i : ZMod n) : Continuous fun v : EvenReflectionIndex n → ℝ => evenValue v i := by
  unfold evenValue
  split <;> fun_prop

theorem oddValue_continuous (i : ZMod n) : Continuous fun v : FreeReflectionIndex n → ℝ => oddValue v i := by
  unfold oddValue
  split
  · fun_prop
  · split <;> fun_prop

theorem eq_evenValue {f : ZMod n → ℝ} (hf : ∀ i, f (-i) = f i) (i : ZMod n) : f i = evenValue (fun r => f r.1) i := by
  unfold evenValue
  split
  · rfl
  · exact (hf i).symm

theorem eq_oddValue {f : ZMod n → ℝ} (hf : ∀ i, f (-i) = -f i) (i : ZMod n) : f i = oddValue (fun r => f r.1) i := by
  unfold oddValue
  split
  · rfl
  · split
    · change f i = -f (-i)
      rw [hf, neg_neg]
    · have e : -i = i := ZMod.val_injective n (by omega)
      have := hf i
      rw [e] at this
      linarith
end reflection

/-- **The bridge forces are explicit linear functions of `F`.** -/
theorem matched_forces {γ b : ℕ} [NeZero γ] [NeZero b] {d : ℝ} {F : IndependentDoublingForces γ b} {z : AdmissibleCriticalDoublingCoordinates γ b d} (hz : criticalDoublingResidualMap d z = (0, 0, F)) :
    (∀ i, finiteDoublingFullRadialForce d (ForceBallField.referenceData γ b d z) i = evenValue F.1 i) ∧ (∀ i, finiteDoublingFullAngularForce d (ForceBallField.referenceData γ b d z) i = oddValue F.2.1 i) ∧
      ∀ j, finiteDoublingBoundaryForce d (ForceBallField.referenceData γ b d z) j = oddValue F.2.2 j := by
  have ref := criticalFiniteDoublingData_reflected d z.1 z.2.2.2 z.2.2.1.2.2.1
  have e : independentFiniteDoublingForces d (criticalFiniteDoublingData d z.val z.property.2.2) = F := congrArg (fun r => r.2.2) hz
  refine ⟨fun i => ?_, fun i => ?_, fun j => ?_⟩
  · rw [← reference_radialForce, eq_evenValue (finiteDoublingFullRadialForce_reflection d _ ref) i, ← e]
    rfl
  · rw [← reference_angularForce, eq_oddValue (finiteDoublingFullAngularForce_reflection d _ ref) i, ← e]
    rfl
  · rw [← reference_boundaryForce, eq_oddValue (finiteDoublingBoundaryForce_reflection d _ ref) j, ← e]
    rfl

/-- The numbers `(a, k, b, c)` of the full bridge `i`: the waist, the coefficient of the middle graph and the two forces in the frame. -/
def fullNumbers (γ b : ℕ) [NeZero γ] [NeZero b] (d δ : ℝ) (i : ZMod γ) (F : IndependentDoublingForces γ b) : ℝ × ℝ × ℝ × ℝ :=
  let P := referenceLift γ b d F
  let a := referenceWaist γ b d * P.2.2.1 i
  let l := annulusRadius (realizationCriticalParameter d) (P.1 i).1
  (a, articleBridgeMiddleGraphTraceFreeCoefficient fun x y => fullMiddle (realizationCriticalParameter d) δ ((P.1 i).1, (x, y)), a / l * evenValue F.1 i, a / l * oddValue F.2.1 i)

/-- The numbers `(a, k, c)` of the half bridge `j`. The coefficient of the middle graph does not depend on `F` or `j`. -/
def halfNumbers (γ b : ℕ) [NeZero γ] [NeZero b] (d r : ℝ) (j : ZMod b) (F : IndependentDoublingForces γ b) : ℝ × ℝ × ℝ :=
  let a := referenceWaist γ b d * (referenceLift γ b d F).2.2.2.1 j
  (a, articleBridgeMiddleGraphTraceFreeCoefficient (curry (halfMiddle r (realizationCriticalParameter d))), a * oddValue F.2.2 j / realizationCriticalParameter d)

/-- The coefficient depends on the germ of the middle graph at the centre only. -/
theorem traceFree_congr {B B' : ℝ → ℝ → ℝ} (h : ∀ᶠ x : ℝ × ℝ in 𝓝 0, B x.1 x.2 = B' x.1 x.2) : articleBridgeMiddleGraphTraceFreeCoefficient B = articleBridgeMiddleGraphTraceFreeCoefficient B' := by
  have e : articleBridgeMiddleGraphHessian B = articleBridgeMiddleGraphHessian B' := by
    unfold articleBridgeMiddleGraphHessian
    exact (EventuallyEq.fderiv (𝕜 := ℝ) (f₁ := fun z : ℝ × ℝ => B z.1 z.2) (f := fun z : ℝ × ℝ => B' z.1 z.2) (x := (0, 0)) h).fderiv_eq
  unfold articleBridgeMiddleGraphTraceFreeCoefficient
  rw [e]

/-- The coefficient is continuous in a parameter on which the graph depends smoothly. -/
theorem traceFree_continuousAt {f : ℝ × ℝ × ℝ → ℝ} {t : ℝ} (hf : ContDiffAt ℝ ∞ f (t, 0)) : ContinuousAt (fun t => articleBridgeMiddleGraphTraceFreeCoefficient fun x y => f (t, (x, y))) t := by
  have h1 : ContDiffAt ℝ 2 (fun y : ℝ × ℝ × ℝ => fderiv ℝ (fun x : ℝ × ℝ => f (y.1, x)) y.2) (t, 0) := by
    have g : ContDiffAt ℝ 3 (uncurry fun (y : ℝ × ℝ × ℝ) (x : ℝ × ℝ) => f (y.1, x)) ((t, 0), 0) :=
      ContDiffAt.comp ((t, 0), 0) (g := f) (f := fun q : (ℝ × ℝ × ℝ) × ℝ × ℝ => (q.1.1, q.2)) (hf.of_le (WithTop.coe_le_coe.mpr (le_top : (3 : ℕ∞) ≤ ⊤))) (by fun_prop)
    exact ContDiffAt.fderiv (n := 3) (m := 2) g contDiffAt_snd (by norm_num)
  have h2 : ContDiffAt ℝ 1 (fun s : ℝ => fderiv ℝ (fun x : ℝ × ℝ => fderiv ℝ (fun x : ℝ × ℝ => f (s, x)) x) 0) t :=
    ContDiffAt.fderiv (n := 2) (m := 1) (f := fun (s : ℝ) (x : ℝ × ℝ) => fderiv ℝ (fun x : ℝ × ℝ => f (s, x)) x) (g := fun _ => 0) h1 contDiffAt_const (by norm_num)
  have h3 : ContinuousAt (fun s : ℝ => articleBridgeMiddleGraphHessian fun x y => f (s, (x, y))) t := h2.continuousAt
  unfold articleBridgeMiddleGraphTraceFreeCoefficient
  exact (((h3.clm_apply continuousAt_const).clm_apply continuousAt_const).sub ((h3.clm_apply continuousAt_const).clm_apply continuousAt_const)).div_const 2

/-- **The numerical data of the bridges are continuous in the force** on the force ball, and they are the numbers that enter the constructed bridges. -/
theorem doubling_bridge_numbers (γ b : ℕ) [NeZero γ] [NeZero b] : ∃ δ r : ℝ, 0 < δ ∧ 0 < r ∧ ∀ᶠ d : ℝ in 𝓝[>] 0,
    let τ := referenceWaist γ b d
    let u := realizationCriticalParameter d
    (∀ i, ContinuousOn (fullNumbers γ b d δ i) (closedBall 0 (d ^ 2))) ∧ (∀ j, ContinuousOn (halfNumbers γ b d r j) (closedBall 0 (d ^ 2))) ∧
    ∀ F : IndependentDoublingForces γ b, ‖F‖ ≤ d ^ 2 → ∀ z : AdmissibleCriticalDoublingCoordinates γ b d, z.val = input γ b (branchRadius γ b) d F →
      let A := ForceBallField.referenceData γ b d z
      (∀ (i : ZMod γ) (α K : ℝ) (B gap : ℝ × ℝ → ℝ), fullMatchedData A τ d α K i B gap →
        let a := τ * A.fullWeight i
        let l := annulusRadius u (A.fullPole i).val.1
        (a, articleBridgeMiddleGraphTraceFreeCoefficient (curry B), a / l * finiteDoublingFullRadialForce d A i, a / l * finiteDoublingFullAngularForce d A i) = fullNumbers γ b d δ i F) ∧
      ∀ (j : ZMod b) (α K : ℝ) (B : ℝ → ℝ → ℝ) (v : ℂ → ℝ), forcedHalfData A τ d α K j B v →
        let a := τ * A.boundaryWeight j
        (a, articleBridgeMiddleGraphTraceFreeCoefficient B, a * finiteDoublingBoundaryForce d A j / u) = halfNumbers γ b d r j F := by
  obtain ⟨δ, hδ, full⟩ := doubling_full_bridges_and_force γ b
  obtain ⟨r, hr, half⟩ := doubling_half_bridges_and_force γ b
  obtain ⟨_, _, _, e, he, hdata⟩ := Classical.choose_spec (estimates γ b)
  refine ⟨δ, r, hδ, hr, ?_⟩
  filter_upwards [full, half, hdata, self_mem_nhdsWithin, nhdsWithin_le_nhds (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))] with d full half hest h0 h1
  have d0 : (0 : ℝ) < d := h0
  intro τ u
  have u0 : 0 < u := by linarith [show 1 / 2 ≤ u from realizationCriticalParameter_ge_half h1.le]
  have hu1 : u < 1 := (realizationCriticalParameter_mem_Ioo (show d ∈ Ioo (0 : ℝ) 1 from ⟨d0, by linarith⟩)).2
  have hτ : 0 < τ := referenceWaist_pos (γ := γ) (b := b) d
  have s := Real.sqrt_pos.mpr hτ
  have hR : 0 < articleInitialErrorMatchingRadius τ := mul_pos (by norm_num) s
  obtain ⟨cont, full⟩ := full
  obtain ⟨-, half⟩ := half
  have near {ε : ℝ} (hε : 0 < ε) : ∀ᶠ x : ℝ × ℝ in 𝓝 0, ‖x‖ ≤ ε := Filter.mem_of_superset (closedBall_mem_nhds (0 : ℝ × ℝ) hε) fun x hx => mem_closedBall_zero_iff.mp hx
  refine ⟨fun i => ?_, fun j => ?_, fun F hF z hz => ⟨fun i α K B g hB => ?_, fun j α K B v hB => ?_⟩⟩
  · have c1 : ContinuousOn (fun F => ((referenceLift γ b d F).1 i).1) (closedBall 0 (d ^ 2)) := (by fun_prop : Continuous fun P : LiftedData (ZMod γ) (ZMod b) => (P.1 i).1).comp_continuousOn cont
    have c2 : ContinuousOn (fun F => τ * (referenceLift γ b d F).2.2.1 i) (closedBall 0 (d ^ 2)) := (by fun_prop : Continuous fun P : LiftedData (ZMod γ) (ZMod b) => τ * P.2.2.1 i).comp_continuousOn cont
    have c3 : ContinuousOn (fun F => τ * (referenceLift γ b d F).2.2.1 i / annulusRadius u ((referenceLift γ b d F).1 i).1) (closedBall 0 (d ^ 2)) :=
      c2.div ((continuous_const.mul Real.continuous_cosh).comp_continuousOn c1) fun F _ => (annulusRadius_pos u0 hu1 _).ne'
    refine c2.prodMk (ContinuousOn.prodMk (fun F hF => ?_) ((c3.mul ((evenValue_continuous i).comp continuous_fst).continuousOn).prodMk (c3.mul ((oddValue_continuous i).comp continuous_snd.fst).continuousOn)))
    have h := ((full F (mem_closedBall_zero_iff.mp hF) i).1 0 (by rw [norm_zero]; positivity)).1
    exact (traceFree_continuousAt h).comp_continuousWithinAt (f := fun F => ((referenceLift γ b d F).1 i).1) (c1 F hF)
  · have c2 : ContinuousOn (fun F => τ * (referenceLift γ b d F).2.2.2.1 j) (closedBall 0 (d ^ 2)) := (by fun_prop : Continuous fun P : LiftedData (ZMod γ) (ZMod b) => τ * P.2.2.2.1 j).comp_continuousOn cont
    exact c2.prodMk (continuousOn_const.prodMk ((c2.mul ((oddValue_continuous j).comp continuous_snd.snd).continuousOn).div_const _))
  · obtain ⟨z', h', res, -⟩ := (hest F hF).2.2
    have ez : z' = z := Subtype.ext (h'.trans hz.symm)
    subst ez
    obtain ⟨f1, f2, -⟩ := matched_forces res
    have L := referenceLift_isLift γ b hz
    have k := traceFree_congr (B := curry B) (B' := fun x y => fullMiddle u δ (((referenceLift γ b d F).1 i).1, (x, y)))
      ((near (show 0 < 2 * articleInitialErrorMatchingRadius τ by positivity)).mono fun x hx => ((full F hF i).2 z' hz α K B g hB).1 x hx)
    intro a l
    unfold fullNumbers
    simp only
    rw [k, f1, f2, ← L.height i, ← L.fullWeight]
  · obtain ⟨z', h', res, -⟩ := (hest F hF).2.2
    have ez : z' = z := Subtype.ext (h'.trans hz.symm)
    subst ez
    have f3 := (matched_forces res).2.2
    have L := referenceLift_isLift γ b hz
    have k := traceFree_congr (B := B) (B' := curry (halfMiddle r u)) ((near (show 0 < 4 * Real.sqrt τ by positivity)).mono fun x hx => ((half F hF j).2 z' hz α K B v hB).1 x hx)
    intro a
    unfold halfNumbers
    simp only
    rw [k, f3, ← L.boundaryWeight]


end Steklov.Realization.Analytic
