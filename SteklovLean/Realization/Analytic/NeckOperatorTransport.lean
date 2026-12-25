module

public import SteklovLean.Realization.Analytic.JacobiPullback
public import SteklovLean.Realization.Analytic.NeckContinuity
public import SteklovLean.Realization.Analytic.NeckEndContinuity
public import SteklovLean.Realization.Analytic.NeckIsomorphism

@[expose] public section

/-! **The operators on the necks after the identification of the lengths.** For a chart `X` of the neck of half length `S` with the operator `T`, the operator of the chart `X (h σ, φ)` of the neck of half length `S₀` is the conjugate of `T` by the
isomorphisms `jetEquiv`, `sourceEquiv` of `NeckLink` (`IsNeckOperator.transport`, `IsHalfNeckOperator.transport`); the same for the conormals at the ends. -/
noncomputable section
open scoped NNReal Topology ContDiff
namespace Steklov.Realization.Analytic
open Holder Neck Set Filter Jets Metric
open SteklovLean.Realization.Finite
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
local instance localInstance_da314689_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

namespace Jets
/-- The derivatives of a map of the plane. -/
def planeJet (ψ : ℝ × ℝ → ℝ × ℝ) (v : ℝ × ℝ) : PlaneJet where
  p1 := (fderiv ℝ ψ v (1, 0)).1
  p2 := (fderiv ℝ ψ v (1, 0)).2
  q1 := (fderiv ℝ ψ v (0, 1)).1
  q2 := (fderiv ℝ ψ v (0, 1)).2
  r1 := (fderiv ℝ (fderiv ℝ ψ) v (1, 0) (1, 0)).1
  r2 := (fderiv ℝ (fderiv ℝ ψ) v (1, 0) (1, 0)).2
  s1 := (fderiv ℝ (fderiv ℝ ψ) v (0, 1) (1, 0)).1
  s2 := (fderiv ℝ (fderiv ℝ ψ) v (0, 1) (1, 0)).2
  t1 := (fderiv ℝ (fderiv ℝ ψ) v (0, 1) (0, 1)).1
  t2 := (fderiv ℝ (fderiv ℝ ψ) v (0, 1) (0, 1)).2

/-- **The chain rule of order two.** -/
theorem jetOf_comp {ι : Type*} [Fintype ι] {f : ℝ × ℝ → EuclideanSpace ℝ ι} {ψ : ℝ × ℝ → ℝ × ℝ} {v : ℝ × ℝ} (hf : ContDiffAt ℝ 2 f (ψ v)) (hψ : ContDiffAt ℝ 2 ψ v) (k : ι) :
    (fun m => jetOf (fun q => f (ψ q)) k m v) = (planeJet ψ v).pullJet fun m => jetOf f k m (ψ v) := by
  have split (x : ℝ × ℝ) : x = x.1 • ((1 : ℝ), (0 : ℝ)) + x.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
  have df : ∀ᶠ y in 𝓝 (ψ v), DifferentiableAt ℝ f y := (hf.eventually (by simp)).mono fun y h => h.differentiableAt (by norm_num)
  have dψ : ∀ᶠ y in 𝓝 v, DifferentiableAt ℝ ψ y := (hψ.eventually (by simp)).mono fun y h => h.differentiableAt (by norm_num)
  have first : fderiv ℝ (fun q => f (ψ q)) =ᶠ[𝓝 v] fun q => (fderiv ℝ f (ψ q)).comp (fderiv ℝ ψ q) := by
    filter_upwards [hψ.continuousAt.eventually df, dψ] with q h1 h2 using (h1.hasFDerivAt.comp q h2.hasFDerivAt).fderiv
  have f2 : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) (ψ v)) (ψ v) := ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
  have ψ2 : HasFDerivAt (fderiv ℝ ψ) (fderiv ℝ (fderiv ℝ ψ) v) v := ((hψ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
  have ψ1 : HasFDerivAt ψ (fderiv ℝ ψ v) v := dψ.self_of_nhds.hasFDerivAt
  have second (x y : ℝ × ℝ) : fderiv ℝ (fderiv ℝ fun q => f (ψ q)) v x y =
      fderiv ℝ (fderiv ℝ f) (ψ v) (fderiv ℝ ψ v x) (fderiv ℝ ψ v y) + fderiv ℝ f (ψ v) (fderiv ℝ (fderiv ℝ ψ) v x y) := by
    rw [first.fderiv_eq]
    have := ((f2.comp v ψ1).clm_comp ψ2).fderiv
    rw [show (fun q => (fderiv ℝ f (ψ q)).comp (fderiv ℝ ψ q)) = fun q => ((fderiv ℝ f ∘ ψ) q).comp (fderiv ℝ ψ q) from rfl, this]
    simp [add_comm]
  have sym : fderiv ℝ (fderiv ℝ f) (ψ v) (1, 0) (0, 1) = fderiv ℝ (fderiv ℝ f) (ψ v) (0, 1) (1, 0) := (hf.isSymmSndFDerivAt (by simp)).eq _ _
  have one (x : ℝ × ℝ) : fderiv ℝ f (ψ v) x = x.1 • fderiv ℝ f (ψ v) (1, 0) + x.2 • fderiv ℝ f (ψ v) (0, 1) := by
    conv_lhs => rw [split x, map_add, map_smul, map_smul]
  have two (x y : ℝ × ℝ) : fderiv ℝ (fderiv ℝ f) (ψ v) x y = (x.1 * y.1) • fderiv ℝ (fderiv ℝ f) (ψ v) (1, 0) (1, 0) + (x.1 * y.2 + x.2 * y.1) • fderiv ℝ (fderiv ℝ f) (ψ v) (0, 1) (1, 0) +
      (x.2 * y.2) • fderiv ℝ (fderiv ℝ f) (ψ v) (0, 1) (0, 1) := by
    conv_lhs => rw [split x, split y]
    simp only [map_add, map_smul, _root_.add_apply, _root_.smul_apply, sym]
    module
  have f1 (x : ℝ × ℝ) : fderiv ℝ (fun q => f (ψ q)) v x = fderiv ℝ f (ψ v) (fderiv ℝ ψ v x) := by rw [first.self_of_nhds]; rfl
  funext m
  fin_cases m
  · rfl
  all_goals
    simp [jetOf, PlaneJet.pullJet, planeJet, f1, second]
    first
    | (rw [two (fderiv ℝ ψ v _) (fderiv ℝ ψ v _), one (fderiv ℝ (fderiv ℝ ψ) v _ _)]; simp; ring)
    | (rw [one]; simp; done)

/-- The entries of the chart in the new coordinates. -/
theorem chartEntries_comp {X : ℝ × ℝ → ExteriorAmbient} {ψ : ℝ × ℝ → ℝ × ℝ} {v : ℝ × ℝ} (hX : ContDiffAt ℝ 2 X (ψ v)) (h1 : ContDiffAt ℝ 2 articleAuxiliaryRadialOmegaAmbient (X (ψ v))) (hψ : ContDiffAt ℝ 2 ψ v) :
    chartEntries (fun q => X (ψ q)) v = pullEntries (planeJet ψ v) (chartEntries X (ψ v)) := by
  have hw : ContDiffAt ℝ 2 (fun q => scalarEmb (articleAuxiliaryRadialOmegaAmbient (X q))) (ψ v) :=
    scalarEmb.contDiff.contDiffAt.comp _ (h1.comp _ hX)
  funext i
  rcases i with ⟨k, j⟩ | j
  · have := congrFun (jetOf_comp hX hψ k) j.succ
    refine this.trans ?_
    fin_cases j <;> rfl
  · exact congrFun (jetOf_comp hw hψ 0) j

/-- **The operator of a chart does not depend on the coordinates.** -/
theorem conjJacobi_comp {X : ℝ × ℝ → ExteriorAmbient} {ψ : ℝ × ℝ → ℝ × ℝ} {v : ℝ × ℝ} (hX : ContDiffAt ℝ 2 X (ψ v)) (h1 : ContDiffAt ℝ 2 articleAuxiliaryRadialOmegaAmbient (X (ψ v))) (hg : gdet (chartEntries X (ψ v)) ≠ 0) (hψ : ContDiffAt ℝ 2 ψ v)
    (hD : (planeJet ψ v).det ≠ 0) (u : Fin 6 → ℝ) : conjJacobi (chartEntries (fun q => X (ψ q)) v) ((planeJet ψ v).pullJet u) = conjJacobi (chartEntries X (ψ v)) u := by
  rw [chartEntries_comp hX h1 hψ, conjJacobi_pull hD hg]
end Jets

theorem jetOf_congr {ι : Type*} [Fintype ι] {f g : ℝ × ℝ → EuclideanSpace ℝ ι} {v : ℝ × ℝ} (e : f =ᶠ[𝓝 v] g) (k : ι) (m : Fin 6) : jetOf f k m v = jetOf g k m v := by
  have e1 := e.fderiv (𝕜 := ℝ)
  fin_cases m <;> simp [jetOf, e.eq_of_nhds, e1.eq_of_nhds, e1.fderiv_eq]

theorem chartEntries_congr_nhds {X Y : ℝ × ℝ → ExteriorAmbient} {v : ℝ × ℝ} (e : X =ᶠ[𝓝 v] Y) : chartEntries X v = chartEntries Y v := by
  funext i
  rcases i with ⟨k, j⟩ | j
  · exact jetOf_congr e k j.succ
  · exact jetOf_congr (e.fun_comp fun x => scalarEmb (articleAuxiliaryRadialOmegaAmbient x)) 0 j

theorem jetOf_translate {ι : Type*} [Fintype ι] (f : ℝ × ℝ → EuclideanSpace ℝ ι) (c v : ℝ × ℝ) (k : ι) (m : Fin 6) : jetOf (fun q => f (q + c)) k m v = jetOf f k m (v + c) := by
  have e1 : fderiv ℝ (fun q => f (q + c)) = fun q => fderiv ℝ f (q + c) := funext fun q => fderiv_comp_add_right c
  have e2 : fderiv ℝ (fun q => fderiv ℝ f (q + c)) v = fderiv ℝ (fderiv ℝ f) (v + c) := fderiv_comp_add_right c
  fin_cases m <;> simp [jetOf, e1, e2]

theorem chartEntries_translate (X : ℝ × ℝ → ExteriorAmbient) (c v : ℝ × ℝ) : chartEntries (fun q => X (q + c)) v = chartEntries X (v + c) := by
  funext i
  rcases i with ⟨k, j⟩ | j
  · exact jetOf_translate X c v k j.succ
  · exact jetOf_translate (fun q => scalarEmb (articleAuxiliaryRadialOmegaAmbient (X q))) c v 0 j

namespace Neck
variable {S₀ S B : ℝ} {h h1 h2 : ℝ → ℝ}

/-- The jet of the change of the length. -/
def lengthJet (a b : ℝ) : PlaneJet := ⟨a, 0, 0, 1, b, 0, 0, 0, 0, 0⟩

theorem planeJet_length (H : NeckChange S₀ S B h h1 h2) (v : ℝ × ℝ) : ContDiffAt ℝ 2 (fun q : ℝ × ℝ => (h q.1, q.2)) v ∧ planeJet (fun q : ℝ × ℝ => (h q.1, q.2)) v = lengthJet (h1 v.1) (h2 v.1) := by
  have d1 : deriv h = h1 := funext fun x => (H.deriv1 x).deriv
  have d2 : deriv h1 = h2 := funext fun x => (H.deriv2 x).deriv
  have c1 : ContDiff ℝ 1 h1 := contDiff_one_iff_deriv.mpr ⟨fun x => (H.deriv2 x).differentiableAt, d2 ▸ H.continuous2⟩
  have c : ContDiff ℝ 2 h := by
    rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num, contDiff_succ_iff_deriv]
    exact ⟨fun x => (H.deriv1 x).differentiableAt, by simp, d1 ▸ c1⟩
  refine ⟨((c.comp contDiff_fst).prodMk contDiff_snd).contDiffAt, ?_⟩
  let L : ℝ → (ℝ × ℝ →L[ℝ] ℝ × ℝ) := fun a => (a • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)
  have f1 : fderiv ℝ (fun q : ℝ × ℝ => (h q.1, q.2)) = fun q => L (h1 q.1) := funext fun q => by
    refine ((((H.deriv1 q.1).hasFDerivAt.comp q hasFDerivAt_fst).prodMk hasFDerivAt_snd).congr_fderiv ?_).fderiv
    ext <;> simp [L]
  have ap (x : ℝ × ℝ) (y : ℝ × ℝ) : fderiv ℝ (fun q : ℝ × ℝ => L (h1 q.1)) v x y = (h2 v.1 * x.1 * y.1, 0) := by
    have e : (fun q : ℝ × ℝ => L (h1 q.1)) = fun q => h1 q.1 • (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (0 : ℝ × ℝ →L[ℝ] ℝ) + (0 : ℝ × ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ) := by
      funext q; ext <;> simp [L]
    have d := ((((H.deriv2 v.1).hasFDerivAt.comp v hasFDerivAt_fst).smul_const ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (0 : ℝ × ℝ →L[ℝ] ℝ))).add_const ((0 : ℝ × ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ))).fderiv
    rw [e]
    refine (congrArg (fun M : ℝ × ℝ →L[ℝ] ℝ × ℝ →L[ℝ] ℝ × ℝ => M x y) d).trans ?_
    change (x.1 * h2 v.1) • ((y.1, 0) : ℝ × ℝ) = _
    ext
    · simp only [Prod.smul_fst, smul_eq_mul]
      ring
    · simp

  simp [planeJet, lengthJet, f1, ap, L]

theorem lengthJet_det (a b : ℝ) : (lengthJet a b).det = a := by simp [lengthJet, PlaneJet.det]

/-- The jet of a height after the change of the length. -/
theorem heightJet_change {α : ℝ≥0} (H : NeckChange S₀ S B h h1 h2) (hα1 : (α : ℝ) ≤ 1) (hS₀ : 0 ≤ S₀) (hS : 0 ≤ S) (U : NeckC2HolderJet hS α) {σ : ℝ} (hσ : σ ∈ Icc (-S₀) S₀) (φ : ℝ) :
    (fun m => heightJet hS₀ (H.jetCLM hα1 hS₀ hS U) m (σ, φ)) = (lengthJet (h1 σ) (h2 σ)).pullJet fun m => heightJet hS U m (h σ, φ) := by
  have p0 : projIcc (-S₀) S₀ (by linarith) σ = ⟨σ, hσ⟩ := projIcc_of_mem _ hσ
  have p1 : projIcc (-S) S (by linarith) (h σ) = ⟨h σ, H.mapsTo σ hσ⟩ := projIcc_of_mem _ (H.mapsTo σ hσ)
  funext m
  simp only [heightJet, p0, p1]
  fin_cases m
  · exact (rfl : _ = values U.val.1 _)
  · refine (H.weight1_values hα1 _ _).trans ?_
    simp [PlaneJet.pullJet, lengthJet, neckC2CoordinateLinear]; exact Or.inl rfl
  · simp [PlaneJet.pullJet, lengthJet, neckC2CoordinateLinear]; rfl
  · refine (congrArg₂ (· + ·) ((H.weight1_values hα1 _ _).trans (congrArg (h1 σ * ·) (H.weight1_values hα1 _ _))) (H.weight2_values hα1 _ _) : _ = h1 σ * (h1 σ * values U.val.2.2.2.1 _) + h2 σ * values U.val.2.1 _).trans ?_
    simp only [PlaneJet.pullJet, lengthJet, neckC2CoordinateLinear]
    simp
    rw [pow_two, mul_assoc]; rfl
  · refine (H.weight1_values hα1 _ _).trans ?_
    simp [PlaneJet.pullJet, lengthJet, neckC2CoordinateLinear]; exact Or.inl rfl
  · simp [PlaneJet.pullJet, lengthJet, neckC2CoordinateLinear]; rfl

/-- The derivative of the change of the length does not vanish. -/
theorem NeckLink.deriv_ne_zero {k : ℝ → ℝ} (L : NeckLink S₀ S h k) (x : ℝ) : L.forth.choose x ≠ 0 := by
  intro e
  have d := (L.symm.change.deriv1 (h x)).comp x (L.change.deriv1 x)
  have i : k ∘ h = id := funext L.left
  rw [i] at d
  have := d.unique (hasDerivAt_id x)
  rw [e, mul_zero] at this
  exact zero_ne_one this

theorem NeckLink.mem_interior {k : ℝ → ℝ} (L : NeckLink S₀ S h k) (hl : h (-S₀) = -S) (hr : h S₀ = S) {x : ℝ} (hx : |x| < S₀) : |h x| < S := by
  have m := L.change.mapsTo x (abs_le.mp hx.le)
  obtain ⟨a, b⟩ := abs_lt.mp hx
  refine abs_lt.mpr ⟨lt_of_le_of_ne m.1 fun e => a.ne ?_, lt_of_le_of_ne m.2 fun e => b.ne ?_⟩
  · rw [← L.left x, ← e, ← hl, L.left]
  · rw [← L.left x, e, ← hr, L.left]
end Neck

/-- The chart is an immersion of class `C²` at the point and the conformal factor is of class `C²` at its value. -/
def GoodAt (X : ℝ × ℝ → ExteriorAmbient) (q : ℝ × ℝ) : Prop := ContDiffAt ℝ 2 X q ∧ ContDiffAt ℝ 2 articleAuxiliaryRadialOmegaAmbient (X q) ∧ gdet (chartEntries X q) ≠ 0

section Transport
variable {S₀ S : ℝ} {h k : ℝ → ℝ} (L : NeckLink S₀ S h k) {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1) (hS₀ : 0 < S₀) (hS : 0 < S)
include L

/-- The property of the chart does not depend on the coordinate `σ`. -/
theorem GoodAt.of_length {X : ℝ × ℝ → ExteriorAmbient} {σ φ : ℝ} (g : GoodAt (fun q => X (h q.1, q.2)) (σ, φ)) : GoodAt X (h σ, φ) := by
  obtain ⟨c, e⟩ := planeJet_length L.symm.change (h σ, φ)
  have b : ((k (h σ), φ) : ℝ × ℝ) = (σ, φ) := by rw [L.left]
  have eX : X = fun q => (fun q : ℝ × ℝ => X (h q.1, q.2)) ((fun q : ℝ × ℝ => (k q.1, q.2)) q) := funext fun q => by simp only [L.right]
  have g' : GoodAt (fun q => X (h q.1, q.2)) ((fun q : ℝ × ℝ => (k q.1, q.2)) (h σ, φ)) := by simpa only [b] using g
  have j := chartEntries_comp g'.1 g'.2.1 c
  rw [← eX, e] at j
  refine ⟨?_, g.2.1, ?_⟩
  · rw [eX]; exact ContDiffAt.comp (g := fun q : ℝ × ℝ => X (h q.1, q.2)) (h σ, φ) g'.1 c
  · rw [j, pull_gdet, lengthJet_det]
    exact mul_ne_zero (pow_ne_zero 2 (L.symm.deriv_ne_zero _)) g'.2.2

/-- The operator in the new coordinate `σ`. -/
theorem conjJacobi_length {X : ℝ × ℝ → ExteriorAmbient} (U : NeckC2HolderJet hS.le α) {σ φ : ℝ} (hσ : σ ∈ Icc (-S₀) S₀) (hX : GoodAt X (h σ, φ)) :
    (conjJacobi (chartEntries (fun q => X (h q.1, q.2)) (σ, φ)) fun m => heightJet hS₀.le (L.change.jetCLM hα1 hS₀.le hS.le U) m (σ, φ)) = conjJacobi (chartEntries X (h σ, φ)) fun m => heightJet hS.le U m (h σ, φ) := by
  obtain ⟨c, e⟩ := planeJet_length L.change (σ, φ)
  rw [heightJet_change L.change hα1 hS₀.le hS.le U hσ φ]
  have := conjJacobi_comp (ψ := fun q : ℝ × ℝ => (h q.1, q.2)) (v := (σ, φ)) hX.1 hX.2.1 hX.2.2 c (by rw [e, lengthJet_det]; exact L.deriv_ne_zero σ) fun m => heightJet hS.le U m (h σ, φ)
  rw [e] at this
  exact this

/-- **The operator of a full neck after the change of the length** is the conjugated operator. -/
theorem IsNeckOperator.transport (hl : h (-S₀) = -S) (hr : h S₀ = S) {w : AngularCylinder S → ℝ} {X : ℝ × ℝ → ExteriorAmbient} {T : NeckC2HolderJet hS.le α →L[ℝ] AngularSource S α} (hT : IsNeckOperator hS w X T)
    (good : ∀ q : ℝ × ℝ, |q.1| < S → GoodAt X q) :
    IsNeckOperator hS₀ (fun p => w (L.change.point p)) (fun q => X (h q.1, q.2)) ((L.sourceEquiv hα1 (Y := AddCircle (2 * Real.pi)) : AngularSource S α →L[ℝ] AngularSource S₀ α).comp (T.comp ((L.jetEquiv hα1 hS₀ hS).symm : NeckC2HolderJet hS₀.le α →L[ℝ] NeckC2HolderJet hS.le α))) := by
  intro U₀ p hp φ
  obtain ⟨U, rfl⟩ := (L.jetEquiv hα1 hS₀ hS).surjective U₀
  have hp' := L.mem_interior hl hr hp
  have e1 := hT U (L.change.point (p, (φ : AddCircle (2 * Real.pi)))).1 hp' φ
  have e2 := conjJacobi_length L hα1 hS₀ hS U p.2 (good (h p.1, φ) hp')
  have e0 : (L.jetEquiv hα1 hS₀ hS).symm (L.jetEquiv hα1 hS₀ hS U) = U := ContinuousLinearEquiv.symm_apply_apply _ _
  have e3 : ((L.sourceEquiv hα1 (Y := AddCircle (2 * Real.pi)) : AngularSource S α →L[ℝ] AngularSource S₀ α).comp (T.comp ((L.jetEquiv hα1 hS₀ hS).symm : NeckC2HolderJet hS₀.le α →L[ℝ] NeckC2HolderJet hS.le α))) (L.jetEquiv hα1 hS₀ hS U) = L.sourceEquiv hα1 (T U) :=
    congrArg (fun V => L.sourceEquiv hα1 (T V)) e0
  exact (congrArg (fun q => values q (p, (φ : AddCircle (2 * Real.pi)))) e3).trans (e1.trans (congrArg (w (L.change.point (p, (φ : AddCircle (2 * Real.pi)))) * ·) e2.symm))

/-- **The operator of a half neck after the change of the length.** The height spaces `E`, `E₀` have maps `r`, `r₀` to the heights of the full necks, and `e` is an isomorphism compatible with the change of the length. -/
theorem IsHalfNeckOperator.transport {E E₀ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] {r : E →L[ℝ] NeckC2HolderJet hS.le α} {r₀ : E₀ →L[ℝ] NeckC2HolderJet hS₀.le α}
    (e : E ≃L[ℝ] E₀) (he : ∀ U, r₀ (e U) = L.change.jetCLM hα1 hS₀.le hS.le (r U)) (hl : h (-S₀) = -S) (hr : h S₀ = S) {w : HalfAngularCylinder S → ℝ} {X : ℝ × ℝ → ExteriorAmbient} {T : E →L[ℝ] HalfAngularSource S α}
    (hT : IsHalfNeckOperator hS r w X T) (good : ∀ q : ℝ × ℝ, |q.1| < S → |q.2| < Real.pi / 2 → GoodAt X q) :
    IsHalfNeckOperator hS₀ r₀ (fun p => w (L.change.point p)) (fun q => X (h q.1, q.2))
      ((L.sourceEquiv hα1 (Y := NeckHalfAngle) : HalfAngularSource S α →L[ℝ] HalfAngularSource S₀ α).comp (T.comp (e.symm : E₀ →L[ℝ] E))) := by
  intro U₀ p hp hφ
  obtain ⟨U, rfl⟩ := e.surjective U₀
  have hp' := L.mem_interior hl hr hp
  have e1 := hT U (L.change.point p) hp' hφ
  have e2 := conjJacobi_length L hα1 hS₀ hS (r U) p.1.2 (good (h p.1.1, p.2.1) hp' hφ)
  have e3 : ((L.sourceEquiv hα1 (Y := NeckHalfAngle) : HalfAngularSource S α →L[ℝ] HalfAngularSource S₀ α).comp (T.comp (e.symm : E₀ →L[ℝ] E))) (e U) = L.sourceEquiv hα1 (T U) :=
    congrArg (fun V => L.sourceEquiv hα1 (T V)) (e.symm_apply_apply U)
  rw [he U]
  exact (congrArg (fun q => values q p) e3).trans (e1.trans (congrArg (w (L.change.point p) * ·) e2.symm))

/-- The conormals after the change of the length, where it is a translation. -/
theorem aux_length {X : ℝ × ℝ → ExteriorAmbient} (U : NeckC2HolderJet hS.le α) {σ : ℝ} (hσ : σ ∈ Icc (-S₀) S₀) (φ : ℝ) {s : ℝ} (near : ∀ᶠ x in 𝓝 σ, h x = x + s) :
    aux1 (chartEntries (fun q => X (h q.1, q.2)) (σ, φ)) * heightJet hS₀.le (L.change.jetCLM hα1 hS₀.le hS.le U) 1 (σ, φ) + aux2 (chartEntries (fun q => X (h q.1, q.2)) (σ, φ)) * heightJet hS₀.le (L.change.jetCLM hα1 hS₀.le hS.le U) 2 (σ, φ) =
      aux1 (chartEntries X (h σ, φ)) * heightJet hS.le U 1 (h σ, φ) + aux2 (chartEntries X (h σ, φ)) * heightJet hS.le U 2 (h σ, φ) := by
  have d : L.forth.choose σ = 1 := (L.change.deriv1 σ).unique (((hasDerivAt_id σ).add_const s).congr_of_eventuallyEq near)
  have j := heightJet_change L.change hα1 hS₀.le hS.le U hσ φ
  have j1 := congrFun j 1
  have j2 := congrFun j 2
  simp [PlaneJet.pullJet, lengthJet, d] at j1 j2
  have c : chartEntries (fun q => X (h q.1, q.2)) (σ, φ) = chartEntries X (h σ, φ) := by
    have ev : (fun q : ℝ × ℝ => X (h q.1, q.2)) =ᶠ[𝓝 (σ, φ)] fun q => X (q + (s, 0)) := by
      filter_upwards [(continuous_fst.tendsto (σ, φ)).eventually near] with q hq
      rw [show (h q.1, q.2) = q + (s, 0) by ext <;> simp [hq]]
    rw [chartEntries_congr_nhds ev, chartEntries_translate, near.self_of_nhds]
    congr 1; ext <;> simp
  rw [j1, j2, c]

/-- **The conormal at an end of a full neck after the change of the length.** -/
theorem IsNeckTrace.transport {E E₀ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] {r : E →L[ℝ] NeckC2HolderJet hS.le α} {r₀ : E₀ →L[ℝ] NeckC2HolderJet hS₀.le α}
    (e : E ≃L[ℝ] E₀) (he : ∀ U, r₀ (e U) = L.change.jetCLM hα1 hS₀.le hS.le (r U)) {t : Icc (-S₀) S₀} {t' : Icc (-S) S} (ht : h t.1 = t'.1) {s : ℝ} (near : ∀ᶠ x in 𝓝 t.1, h x = x + s) {c : ℝ} {X : ℝ × ℝ → ExteriorAmbient}
    {T : E →L[ℝ] CircleC1Jet α} (hT : IsNeckTrace hS r t' c X T) : IsNeckTrace hS₀ r₀ t c (fun q => X (h q.1, q.2)) (T.comp (e.symm : E₀ →L[ℝ] E)) := by
  intro U₀ φ
  obtain ⟨U, rfl⟩ := e.surjective U₀
  have e3 : (T.comp (e.symm : E₀ →L[ℝ] E)) (e U) = T U := congrArg T (e.symm_apply_apply U)
  rw [he U, aux_length L hα1 hS₀ hS (r U) t.2 φ near, ht]
  exact (congrArg (fun V : CircleC1Jet α => values V.val.1 (φ : AddCircle (2 * Real.pi))) e3).trans (hT U φ)

/-- **The conormal at an end of a half neck after the change of the length.** -/
theorem IsHalfNeckTrace.transport {E E₀ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] {r : E →L[ℝ] NeckC2HolderJet hS.le α} {r₀ : E₀ →L[ℝ] NeckC2HolderJet hS₀.le α}
    (e : E ≃L[ℝ] E₀) (he : ∀ U, r₀ (e U) = L.change.jetCLM hα1 hS₀.le hS.le (r U)) {t : Icc (-S₀) S₀} {t' : Icc (-S) S} (ht : h t.1 = t'.1) {s : ℝ} (near : ∀ᶠ x in 𝓝 t.1, h x = x + s) {c : ℝ} {X : ℝ × ℝ → ExteriorAmbient}
    {T : E →L[ℝ] HalfNeumannC1Jet α} (hT : IsHalfNeckTrace hS r t' c X T) : IsHalfNeckTrace hS₀ r₀ t c (fun q => X (h q.1, q.2)) (T.comp (e.symm : E₀ →L[ℝ] E)) := by
  intro U₀ x hx
  obtain ⟨U, rfl⟩ := e.surjective U₀
  have e3 : (T.comp (e.symm : E₀ →L[ℝ] E)) (e U) = T U := congrArg T (e.symm_apply_apply U)
  rw [he U, aux_length L hα1 hS₀ hS (r U) t.2 x.1 near, ht]
  exact (congrArg (fun V : HalfNeumannC1Jet α => V.val.val.1 x) e3).trans (hT U x hx)
end Transport


end Steklov.Realization.Analytic
