module

public import SteklovLean.Realization.Analytic.NeckHalfAxisReflection
public import SteklovLean.Realization.Analytic.SheetInhomogeneous

@[expose] public section

/-! **The reflection `(t, θ) ↦ (t, c - θ)` of a sheet without full centres** (prop:matrixzero, `γ = 0`). It maps the half centres to each
other; the reflected height solves the reflected problem, with the traces reflected by `φ ↦ -φ`. -/
noncomputable section
open scoped NNReal Topology
namespace Steklov.Realization.Analytic
open Holder Neck Set Filter Interface
local instance localInstance_231c8159_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- `(t, θ) ↦ (t, c - θ)`. -/
def sheetReflect (c : ℝ) (p : ℝ × ℝ) : ℝ × ℝ := (p.1, c - p.2)
@[simp] theorem sheetReflect_fst (c : ℝ) (p : ℝ × ℝ) : (sheetReflect c p).1 = p.1 := rfl
@[simp] theorem sheetReflect_snd (c : ℝ) (p : ℝ × ℝ) : (sheetReflect c p).2 = c - p.2 := rfl
@[simp] theorem sheetReflect_reflect (c : ℝ) (p : ℝ × ℝ) : sheetReflect c (sheetReflect c p) = p := Prod.ext rfl (sub_sub_cancel _ _)
theorem contDiff_sheetReflect (c : ℝ) {n : WithTop ℕ∞} : ContDiff ℝ n (sheetReflect c) := contDiff_fst.prodMk (contDiff_const.sub contDiff_snd)

theorem holeDist_eq_norm (a c : ℝ) (p : ℝ × ℝ) : holeDist a c p = √((p.1 - a) ^ 2 + ‖((p.2 - c : ℝ) : AddCircle (2 * Real.pi))‖ ^ 2) := by
  unfold holeDist
  rw [← abs_wrap_eq_norm, sq_abs]

/-- The distance to a centre is the distance of the reflected point to the reflected centre. -/
theorem holeDist_reflect {a b b' c : ℝ} (h : (b' : AddCircle (2 * Real.pi)) = ((c - b : ℝ) : AddCircle (2 * Real.pi))) (p : ℝ × ℝ) :
    holeDist a b (sheetReflect c p) = holeDist a b' p := by
  rw [holeDist_eq_norm, holeDist_eq_norm]
  have e : ((c - p.2 - b : ℝ) : AddCircle (2 * Real.pi)) = -((p.2 - b' : ℝ) : AddCircle (2 * Real.pi)) := by
    rw [AddCircle.coe_sub (p := 2 * Real.pi) p.2 b', h, ← AddCircle.coe_sub, ← AddCircle.coe_neg]
    exact congrArg _ (by ring)
  simp only [sheetReflect_fst, sheetReflect_snd]
  rw [e, norm_neg]

section regularity
variable {a c : ℝ} {u : ℝ × ℝ → ℝ} {p : ℝ × ℝ}

theorem radialD_reflect (a c : ℝ) (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : radialD a (fun q => u (sheetReflect c q)) p = radialD a u (sheetReflect c p) := rfl

theorem angularD_reflect (c : ℝ) (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : angularD (fun q => u (sheetReflect c q)) p = -angularD u (sheetReflect c p) :=
  deriv_comp_const_sub (f := fun θ => u (p.1, θ)) c p.2

theorem RegularAt.reflect (h : RegularAt a u (sheetReflect c p)) : RegularAt a (fun q => u (sheetReflect c q)) p := by
  have hc : ContinuousWithinAt (sheetReflect c) {q | a ≤ q.1} p := (contDiff_sheetReflect c (n := 0)).continuous.continuousWithinAt
  have hm : MapsTo (sheetReflect c) {q : ℝ × ℝ | a ≤ q.1} {q | a ≤ q.1} := fun _ hq => hq
  refine ⟨h.value.comp hc hm, h.radial.comp hc hm, ?_, fun hp => (h.interior hp).comp p (contDiff_sheetReflect c).contDiffAt, ?_⟩
  · have e : angularD (fun q => u (sheetReflect c q)) = fun q => -angularD u (sheetReflect c q) := funext (angularD_reflect c u)
    rw [e]
    exact (h.angular.comp hc hm).neg
  · refine ((hc.tendsto_nhdsWithin hm).eventually h.lines).mono fun q hq => ⟨hq.1, ?_⟩
    exact DifferentiableAt.comp (f := fun θ => c - θ) (g := fun θ => u (q.1, θ)) q.2 hq.2 ((differentiableAt_const c).sub differentiableAt_id)

/-- The operator commutes with the reflection. -/
theorem jacobi_reflect {d : ℝ} (hd0 : FilledRange d) (hd : d ≤ 1 / 2) (h : ContDiffAt ℝ 2 u (sheetReflect c p)) :
    filledDoublingNativeGlobalConjugatedJacobi hd0 hd (fun q => u (sheetReflect c q)) p =
      filledDoublingNativeGlobalConjugatedJacobi hd0 hd u (sheetReflect c p) := by
  have h1 := filledDoublingNativeGlobalConjugatedJacobi_formula hd0 hd p (h.comp p (contDiff_sheetReflect c).contDiffAt)
  have h2 := filledDoublingNativeGlobalConjugatedJacobi_formula hd0 hd (sheetReflect c p) h
  have e1 : (fun φ => deriv (fun θ => u (p.1, c - θ)) φ) = fun φ => -deriv (fun θ => u (p.1, θ)) (c - φ) :=
    funext fun φ => deriv_comp_const_sub (f := fun θ => u (p.1, θ)) c φ
  have e2 : deriv (fun φ => deriv (fun θ => u (p.1, c - θ)) φ) p.2 = deriv (fun φ => deriv (fun θ => u (p.1, θ)) φ) (c - p.2) := by
    rw [e1, deriv.fun_neg, deriv_comp_const_sub (f := fun φ => deriv (fun θ => u (p.1, θ)) φ) c p.2, neg_neg]
  refine mul_left_cancel₀ (pow_ne_zero 2 (filledDoublingScale_pos_all hd0 hd p.1).ne') (h1.trans (Eq.trans ?_ h2.symm))
  change _ + deriv (fun φ => deriv (fun θ => u (p.1, c - θ)) φ) p.2 + _ + _ = _
  rw [e2]
  rfl
end regularity

section traces
variable {a c b b' t0 σ Sh : ℝ} {u : ℝ × ℝ → ℝ}

theorem eq_of_coe_eq (hper : ∀ t θ, u (t, θ + 2 * Real.pi) = u (t, θ)) {x y : ℝ} (t : ℝ)
    (h : (x : AddCircle (2 * Real.pi)) = (y : AddCircle (2 * Real.pi))) : u (t, x) = u (t, y) := by
  have hq : Function.Periodic (fun θ => u (t, θ)) (2 * Real.pi) := hper t
  exact (hq.lift_coe x).symm.trans ((congrArg hq.lift h).trans (hq.lift_coe y))

theorem radialD_periodic (a : ℝ) (hper : ∀ t θ, u (t, θ + 2 * Real.pi) = u (t, θ)) (t θ : ℝ) :
    radialD a u (t, θ + 2 * Real.pi) = radialD a u (t, θ) :=
  congrArg (fun f => derivWithin f (Ici a) t) (funext fun s => hper s θ)

theorem angularD_periodic (hper : ∀ t θ, u (t, θ + 2 * Real.pi) = u (t, θ)) (t θ : ℝ) :
    angularD u (t, θ + 2 * Real.pi) = angularD u (t, θ) :=
  (deriv_comp_add_const (fun s => u (t, s)) (2 * Real.pi) θ).symm.trans (congrArg (fun f => deriv f θ) (funext fun s => hper t s))

theorem sideRadial_reflect (hper : ∀ t θ, u (t, θ + 2 * Real.pi) = u (t, θ))
    (h : (b' : AddCircle (2 * Real.pi)) = ((c - b : ℝ) : AddCircle (2 * Real.pi))) (z : ℝ × ℝ) :
    u (sheetReflect c (sidePoint t0 b σ z)) = u (sidePoint t0 b' σ (z.1, -z.2)) ∧
      sideRadial a t0 b σ (fun q => u (sheetReflect c q)) z = sideRadial a t0 b' σ u (z.1, -z.2) := by
  have e : ((c - (b + z.2) : ℝ) : AddCircle (2 * Real.pi)) = ((b' + -z.2 : ℝ) : AddCircle (2 * Real.pi)) := by
    rw [AddCircle.coe_add (p := 2 * Real.pi) b' (-z.2), h, ← AddCircle.coe_add]
    exact congrArg _ (by ring)
  refine ⟨eq_of_coe_eq hper _ e, ?_⟩
  have h1 : radialD a u (sheetReflect c (sidePoint t0 b σ z)) = radialD a u (sidePoint t0 b' σ (z.1, -z.2)) :=
    eq_of_coe_eq (u := radialD a u) (radialD_periodic a hper) _ e
  have h2 : angularD u (sheetReflect c (sidePoint t0 b σ z)) = angularD u (sidePoint t0 b' σ (z.1, -z.2)) :=
    eq_of_coe_eq (u := angularD u) (angularD_periodic hper) _ e
  unfold sideRadial
  rw [radialD_reflect, angularD_reflect, h1, h2]
  simp only [neg_sq, neg_mul, mul_neg]

theorem SideTraceable.reflect (hper : ∀ t θ, u (t, θ + 2 * Real.pi) = u (t, θ))
    (h : (b' : AddCircle (2 * Real.pi)) = ((c - b : ℝ) : AddCircle (2 * Real.pi))) (hu : SideTraceable a t0 b' σ Sh u) :
    SideTraceable a t0 b σ Sh fun q => u (sheetReflect c q) := by
  refine hu.mono fun S0 ⟨D, hD⟩ => ⟨fun z => D (z.1, -z.2), ?_⟩
  have hc : Continuous fun z : ℝ × ℝ => (z.1, -z.2) := continuous_fst.prodMk continuous_snd.neg
  have hm : MapsTo (fun z : ℝ × ℝ => (z.1, -z.2)) (halfAnnulus Sh S0) (halfAnnulus Sh S0) := fun z hz => by
    simpa only [halfAnnulus, mem_ofPred_eq, neg_sq] using! hz
  have k (z : ℝ × ℝ) := sideRadial_reflect (a := a) (t0 := t0) (σ := σ) hper h z
  refine ⟨(hD.value_cont.comp hc.continuousOn hm).congr fun z _ => (k z).1, hD.radial_cont.comp hc.continuousOn hm, fun _ _ _ => rfl,
    fun z hz hr => ?_⟩
  exact (hD.radial_eq _ (hm hz) (by simpa only [neg_sq] using hr)).trans (k z).2.symm

theorem radialCurve_reflect (hper : ∀ t θ, u (t, θ + 2 * Real.pi) = u (t, θ))
    (h : (b' : AddCircle (2 * Real.pi)) = ((c - b : ℝ) : AddCircle (2 * Real.pi))) (k r : ℝ) (φ : AddCircle (2 * Real.pi)) :
    u (sheetReflect c (filledPhysicalRadialCurve k (t0, b) φ r)) = u (filledPhysicalRadialCurve k (t0, b') (-φ) r) := by
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective φ
  change u (t0 + r * 1 * circleCosine (2 * Real.pi) 1 (x : AddCircle (2 * Real.pi)) / k,
      c - (b + r * 1 * circleSine (2 * Real.pi) 1 (x : AddCircle (2 * Real.pi)) / k)) =
    u (t0 + r * 1 * circleCosine (2 * Real.pi) 1 (-(x : AddCircle (2 * Real.pi))) / k,
      b' + r * 1 * circleSine (2 * Real.pi) 1 (-(x : AddCircle (2 * Real.pi))) / k)
  rw [← AddCircle.coe_neg, circleFirstCosine_real, circleFirstCosine_real, circleFirstSine_real, circleFirstSine_real, Real.cos_neg, Real.sin_neg]
  refine eq_of_coe_eq hper _ ?_
  rw [AddCircle.coe_add (p := 2 * Real.pi) b', h, ← AddCircle.coe_add]
  exact congrArg _ (by ring)
end traces

/-- The reflection of families of traces: the centre `j` receives the trace at `ς j`, reflected by `φ ↦ -φ`. (The full centres are not moved;
the maps are used without full centres.) -/
def reflectV {κF κH : Type} (α : ℝ≥0) (ς : κH → κH) (Y : ∀ j, MixV κF κH α j) : ∀ j, MixV κF κH α j
  | .inl k => Y (.inl k)
  | .inr k => halfC2NegCLM α (Y (.inr (ς k)))
def reflectT {κF κH : Type} (α : ℝ≥0) (ς : κH → κH) (W : ∀ j, MixT κF κH α j) : ∀ j, MixT κF κH α j
  | .inl k => W (.inl k)
  | .inr k => halfC1NegCLM α (W (.inr (ς k)))

namespace ReferenceSheet
/-- **A reflection symmetry of a sheet without full centres**: `θ ↦ c - θ` maps the half centre `j` to the half centre `ς j`. -/
structure IsReflection (T : ReferenceSheet) (c : ℝ) (ς : Fin T.β → Fin T.β) : Prop where
  no_full : T.γ = 0
  angle : ∀ j, (T.θH (ς j) : AddCircle (2 * Real.pi)) = ((c - T.θH j : ℝ) : AddCircle (2 * Real.pi))
  invol : ∀ j, ς (ς j) = j

variable {T : ReferenceSheet} {R c : ℝ} {ς : Fin T.β → Fin T.β} {f u : ℝ × ℝ → ℝ} {α : ℝ≥0}

theorem IsReflection.isEmpty (h : T.IsReflection c ς) : IsEmpty (Fin T.γ) := by rw [h.no_full]; infer_instance

theorem IsReflection.outside_reflect (h : T.IsReflection c ς) {p : ℝ × ℝ} (hp : T.outside R p) : T.outside R (sheetReflect c p) := by
  refine ⟨hp.1, fun j => ?_⟩
  match j with
  | .inl k => exact (h.isEmpty.false k).elim
  | .inr k => exact (hp.2 (.inr (ς k))).trans_eq (holeDist_reflect (h.angle k) p).symm

/-- **The reflected field.** -/
theorem IsSourceField.reflect (h : T.IsReflection c ς) (hu : T.IsSourceField R f u) :
    T.IsSourceField R (fun p => f (sheetReflect c p)) fun p => u (sheetReflect c p) where
  regular p hp := (hu.regular _ (h.outside_reflect hp)).reflect
  equation p h1 hp := (jacobi_reflect T.pole.le T.le_half ((hu.regular _ (h.outside_reflect hp)).interior h1)).trans
    (hu.equation _ h1 (h.outside_reflect hp))
  neumann θ hp := hu.neumann (c - θ) (h.outside_reflect hp)
  periodic t θ := by
    change u (t, c - (θ + 2 * Real.pi)) = u (t, c - θ)
    rw [← hu.periodic t (c - (θ + 2 * Real.pi))]
    exact congrArg (fun x => u (t, x)) (by ring)
  bounded := by
    obtain ⟨S, M, hM⟩ := hu.bounded
    exact ⟨S, M, fun p hp => hM _ hp⟩

/-- **The reflected traces.** -/
theorem HasTraces.reflect (h : T.IsReflection c ς) (hper : ∀ t θ, u (t, θ + 2 * Real.pi) = u (t, θ))
    {Y : ∀ j, MixV (Fin T.γ) (Fin T.β) α j} {W : ∀ j, MixT (Fin T.γ) (Fin T.β) α j} (hu : T.HasTraces R u Y W) :
    T.HasTraces R (fun p => u (sheetReflect c p)) (reflectV α ς Y) (reflectT α ς W) := by
  have hj (k : Fin T.β) (x : NeckHalfAngle) (r : ℝ) :
      u (sheetReflect c (filledPhysicalRadialCurve (filledDoublingScale T.d (filledDoublingA T.d)) (filledDoublingA T.d, T.θH k) (x.val : AddCircle (2 * Real.pi)) r)) =
        u (filledPhysicalRadialCurve (filledDoublingScale T.d (filledDoublingA T.d)) (filledDoublingA T.d, T.θH (ς k)) ((halfAngleNeg x).val : AddCircle (2 * Real.pi)) r) :=
    (radialCurve_reflect hper (h.angle k) _ r _).trans (by rw [halfAngleNeg_val, AddCircle.coe_neg])
  refine ⟨fun j => ?_, fun j => ?_, fun j => ?_, fun j => ?_⟩
  all_goals
    match j with
    | .inl k => exact (h.isEmpty.false k).elim
    | .inr k => ?_
  · exact fun σ hσ => (hu.traces (.inr (ς k)) σ hσ).reflect hper (h.angle k)
  · exact fun x => (hj k x R).trans (hu.values (.inr (ς k)) (halfAngleNeg x))
  · exact fun x => (hu.differentiable (.inr (ς k)) (halfAngleNeg x)).congr (fun r _ => hj k x r) (hj k x R)
  · refine fun x => Eq.trans ?_ (hu.normal (.inr (ς k)) (halfAngleNeg x))
    exact congrArg (fun g => -R * derivWithin g (Ici R) R) (funext fun r => hj k x r)
end ReferenceSheet


end Steklov.Realization.Analytic
