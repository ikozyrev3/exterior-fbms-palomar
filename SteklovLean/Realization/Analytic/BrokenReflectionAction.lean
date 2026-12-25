module

public import SteklovLean.Realization.Analytic.BrokenReflection
public import SteklovLean.Realization.Analytic.ReferenceSolvable

@[expose] public section

/-! **The reflections act on the broken spaces and commute with `𝒜₀`** (prop:matrixzero, `γ = 0`). On the data the action is explicit; on the
heights it is `𝒜₀⁻¹ σ 𝒜₀`, and by uniqueness it is the geometric reflection. On the invariant subspace the first-mode source coefficient and
the gauge vanish at every half bridge that is fixed by one of the reflections. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set Interface
local instance localInstance_50c28002_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-! ### Sources on a sheet -/
/-- `(t, θ) ↦ (t, c - θ)` on the cylinder. -/
def cylReflect {a : ℝ} (c : ℝ) (p : FilledCylinder a) : FilledCylinder a := (p.1, (c : AddCircle (2 * Real.pi)) - p.2)

theorem cylReflect_dist {a : ℝ} (c : ℝ) (p q : FilledCylinder a) : dist (cylReflect c p) (cylReflect c q) = dist p q := by
  change max (dist p.1 q.1) (dist ((c : AddCircle (2 * Real.pi)) - p.2) ((c : AddCircle (2 * Real.pi)) - q.2)) = _
  rw [dist_sub_left]
  rfl

theorem cylReflect_reflect {a : ℝ} (c : ℝ) (p : FilledCylinder a) : cylReflect c (cylReflect c p) = p := Prod.ext rfl (sub_sub_cancel _ _)

theorem sheetJetPoint_reflect (a c : ℝ) (p : ℝ × ℝ) : sheetJetPoint a (sheetReflect c p) = cylReflect c (sheetJetPoint a p) :=
  Prod.ext rfl (AddCircle.coe_sub _ _ _)

theorem centreDist_reflect {a t0 b b' c : ℝ} (h : (b' : AddCircle (2 * Real.pi)) = ((c - b : ℝ) : AddCircle (2 * Real.pi))) (p : FilledCylinder a) :
    centreDist t0 b (cylReflect c p) = centreDist t0 b' p := by
  have e : (c : AddCircle (2 * Real.pi)) - p.2 - (b : AddCircle (2 * Real.pi)) = -(p.2 - (b' : AddCircle (2 * Real.pi))) := by
    rw [h, AddCircle.coe_sub (p := 2 * Real.pi) c b]
    abel
  change √((p.1.val - t0) ^ 2 + ‖(c : AddCircle (2 * Real.pi)) - p.2 - (b : AddCircle (2 * Real.pi))‖ ^ 2) = _
  rw [e, norm_neg]
  rfl

/-- The reflection of the sources of a sheet, if it preserves the closed sheet and the scale function. -/
def sourceReflect {ι : Type*} {a : ℝ} (D : SheetSourceData ι a) (c : ℝ)
    (hD : ∀ p : FilledCylinder a, p ∈ sheetClosedDomain D.τ D.c D.Sh → cylReflect c p ∈ sheetClosedDomain D.τ D.c D.Sh) (hρ : ∀ p : FilledCylinder a, D.ρ (cylReflect c p) = D.ρ p) :
    D.Space →L[ℝ] D.Space :=
  have key (q : D.Space) (M : ℝ) (h : D.Bound M (D.toFun q)) : D.Bound M fun p => D.toFun q (cylReflect c p) :=
    ⟨fun p hp => h.size _ (hD p hp), fun p p' hp hp' hd => by
      have := h.holder _ _ (hD p hp) (hD p' hp') (by rw [cylReflect_dist, hρ]; exact hd)
      rw [cylReflect_dist, hρ] at this
      exact this⟩
  LinearMap.mkContinuous
    { toFun := fun q => ⟨fun p => D.toFun q (cylReflect c p),
        fun p hp => D.toFun_off q fun h => hp (by have := hD _ h; rwa [cylReflect_reflect] at this), ‖q‖, norm_nonneg q, key q _ (D.bound_norm q)⟩
      map_add' := fun q q' => rfl
      map_smul' := fun k q => rfl } 1 fun q => by
    rw [one_mul]
    exact D.norm_le (norm_nonneg q) (key q _ (D.bound_norm q))


theorem ReferenceSheet.IsReflection.closed_reflect {T : ReferenceSheet} {R c : ℝ} {ς : Fin T.β → Fin T.β} (h : T.IsReflection c ς)
    (p : FilledCylinder (filledDoublingA T.d)) (hp : p ∈ sheetClosedDomain (sheetTau T.tF) (mixAngle T.θF T.θH) (sheetHole R T.tF)) :
    cylReflect c p ∈ sheetClosedDomain (sheetTau T.tF) (mixAngle T.θF T.θH) (sheetHole R T.tF) := fun j => by
  match j with
  | .inl k => exact (h.isEmpty.false k).elim
  | .inr k => exact (hp (.inr (ς k))).trans_eq (centreDist_reflect (h.angle k) p).symm

/-! ### The action on the jumps -/
section jumps
variable {κF κH : Type}
def reflectVCLM (α : ℝ≥0) (ς : κH → κH) : (∀ j, MixV κF κH α j) →L[ℝ] ∀ j, MixV κF κH α j :=
  ContinuousLinearMap.pi fun j => match j with
    | .inl k => ContinuousLinearMap.proj (φ := fun j => MixV κF κH α j) (.inl k)
    | .inr k => (show HalfNeumannC2Jet α →L[ℝ] HalfNeumannC2Jet α from halfC2NegCLM α).comp (ContinuousLinearMap.proj (φ := fun j => MixV κF κH α j) (.inr (ς k)))
theorem reflectVCLM_apply (α : ℝ≥0) (ς : κH → κH) (Y : ∀ j, MixV κF κH α j) : reflectVCLM α ς Y = reflectV α ς Y := by
  funext j
  match j with
  | .inl k => rfl
  | .inr k => rfl
def reflectTCLM (α : ℝ≥0) (ς : κH → κH) : (∀ j, MixT κF κH α j) →L[ℝ] ∀ j, MixT κF κH α j :=
  ContinuousLinearMap.pi fun j => match j with
    | .inl k => ContinuousLinearMap.proj (φ := fun j => MixT κF κH α j) (.inl k)
    | .inr k => (show HalfNeumannC1Jet α →L[ℝ] HalfNeumannC1Jet α from halfC1NegCLM α).comp (ContinuousLinearMap.proj (φ := fun j => MixT κF κH α j) (.inr (ς k)))
theorem reflectTCLM_apply (α : ℝ≥0) (ς : κH → κH) (Y : ∀ j, MixT κF κH α j) : reflectTCLM α ς Y = reflectT α ς Y := by
  funext j
  match j with
  | .inl k => rfl
  | .inr k => rfl
end jumps


section broken
variable {EF EH I : Type} [Fintype EF] [Fintype EH] [Fintype I] {SF : EF → ℝ} {SH : EH → ℝ} {hF : ∀ e, neckDNThreshold ≤ SF e}
  {hH : ∀ e, neckDNThreshold ≤ SH e} {T : I → ReferenceSheet} {R : ℝ} {hR : 0 < R} {α : ℝ≥0} {δ c0 : ℝ}
  {𝔯 : ∀ i, FilledCylinder (filledDoublingA (T i).d) → ℝ}
  {h𝔯 : ∀ i, ∀ p ∈ sheetClosedDomain (sheetTau (T i).tF) (mixAngle (T i).θF (T i).θH) (sheetHole R (T i).tF), 0 ≤ 𝔯 i p}
  {eF : EF × Bool ≃ Σ i, Fin (T i).γ} {eH : EH × Bool ≃ Σ i, Fin (T i).β} {ς : EH → EH} {c : I → ℝ} {ςS : ∀ i, Fin (T i).β → Fin (T i).β}

/-- The action on the sources and gauges of the necks. -/
def neckDataReflect (α : ℝ≥0) (SF : EF → ℝ) (hς : ∀ e, SH (ς e) = SH e) : NeckData SF SH α →L[ℝ] NeckData SF SH α :=
  (ContinuousLinearMap.id ℝ (∀ e, AngularSource (SF e) α)).prodMap ((ContinuousLinearMap.id ℝ (EF → ℝ × ℝ)).prodMap
    ((ContinuousLinearMap.pi fun e => (halfSourceTo (hς e) α).comp (ContinuousLinearMap.proj (φ := fun e => HalfAngularSource (SH e) α) (ς e))).prodMap
      (ContinuousLinearMap.pi fun e => -ContinuousLinearMap.proj (φ := fun _ : EH => ℝ) (ς e))))

/-- **The action of a reflection on the data** of `𝒜₀`. -/
def dataReflect (hr : IsBrokenReflection SH T eH ς c ςS) (hρ : ∀ i p, 𝔯 i (cylReflect (c i) p) = 𝔯 i p) :
    BrokenData T hR α δ c0 𝔯 h𝔯 SF SH →L[ℝ] BrokenData T hR α δ c0 𝔯 h𝔯 SF SH :=
  (neckDataReflect α SF hr.length).prodMap ((ContinuousLinearMap.pi fun i => (sourceReflect (sheetOperatorData T hR α δ c0 𝔯 h𝔯 i).src (c i)
      ((hr.sheet i).closed_reflect) (fun p => congrArg (· / filledDoublingScale (T i).d p.1.val) (hρ i p))).comp (ContinuousLinearMap.proj (φ := fun i => (sheetOperatorData T hR α δ c0 𝔯 h𝔯 i).src.Space) i)).prodMap
    ((reflectVCLM α (endPerm ς)).prodMap (reflectTCLM α (endPerm ς))))


/-- **`x'` is the geometric reflection of `x`**: `φ ↦ -φ` on the bridges, `θ ↦ c - θ` on the sheets, and the first-mode source coefficients
change sign. (An element of the space is determined by these values.) -/
structure IsReflectedHeight (hr : IsBrokenReflection SH T eH ς c ςS) (x x' : BrokenHeights hF hH T hR α δ) : Prop where
  half : ∀ e, x'.1.2.2.1 e = halfHeightTo (hr.length e) (neckDN_pos (hH (ς e))).le (neckDN_pos (hH e)).le α (x.1.2.2.1 (ς e))
  coefficient : ∀ e, x'.1.2.2.2 e = -x.1.2.2.2 (ς e)
  sheet : ∀ i p, (T i).outside R p → (SheetHeightData.mk (T i) R hR α δ).toFun (x'.2 i) p =
    (SheetHeightData.mk (T i) R hR α δ).toFun (x.2 i) (sheetReflect (c i) p)

variable {χ : ForceProfileCutoff} {hα1 : (α : ℝ) ≤ 1} {C Λ0 : ℝ} {K r1 Kκ : I → ℝ}

omit [Fintype EF] [Fintype EH] [Fintype I] in
/-- Equal data have the same solutions. -/
theorem referenceSolution_congr {qF qF' : ∀ e, AngularSource (SF e) α} {gF gF' : EF → ℝ × ℝ} {qH qH' : ∀ e, HalfAngularSource (SH e) α}
    {gH gH' : EH → ℝ} {f f' : I → ℝ × ℝ → ℝ} {j0 j0' : ∀ j, MixV (EF × Bool) (EH × Bool) α j} {j1 j1' : ∀ j, MixT (EF × Bool) (EH × Bool) α j}
    {UF : ∀ e, NeckC2HolderJet (neckDN_pos (hF e)).le α} {zF : EF → ℝ × ℝ}
    {UH : ∀ e, neckAngularInvariantJetSubmodule (neckDN_pos (hH e)).le α} {zH : EH → ℝ} {u : I → ℝ × ℝ → ℝ}
    {v : ∀ j, MixV (EF × Bool) (EH × Bool) α j} {t : ∀ j, MixT (EF × Bool) (EH × Bool) α j}
    (h : IsReferenceSolution χ hF hH T R eF eH qF gF qH gH f j0 j1 UF zF UH zH u v t) (e1 : qF = qF') (e2 : gF = gF') (e3 : qH = qH')
    (e4 : gH = gH') (e5 : f = f') (e6 : j0 = j0') (e7 : j1 = j1') :
    IsReferenceSolution χ hF hH T R eF eH qF' gF' qH' gH' f' j0' j1' UF zF UH zH u v t := by
  subst e1 e2 e3 e4 e5 e6 e7
  exact h

theorem isReflectedHeight_of_data (h : ∀ i, (sheetOperatorData T hR α δ c0 𝔯 h𝔯 i).Admissible C Λ0 (K i) (r1 i) (Kκ i)) {Kmax b : ℝ}
    (hKmax : ∀ i, K i ≤ Kmax) (hinv : ReferenceSolvable hF hH T R α δ c0 χ eF eH C Λ0 Kmax b)
    (hr : IsBrokenReflection SH T eH ς c ςS) {x x' : BrokenHeights hF hH T hR α δ}
    {y y' : BrokenData T hR α δ c0 𝔯 h𝔯 SF SH} (hx : IsBrokenImage hF hH T hR δ c0 𝔯 h𝔯 χ hα1 eF eH x y)
    (hx' : IsBrokenImage hF hH T hR δ c0 𝔯 h𝔯 χ hα1 eF eH x' y') (e1 : y'.1.1 = y.1.1) (e2 : y'.1.2.1 = y.1.2.1)
    (e3 : y'.1.2.2.1 = fun e => halfSourceTo (hr.length e) α (y.1.2.2.1 (ς e))) (e4 : y'.1.2.2.2 = fun e => -y.1.2.2.2 (ς e))
    (eS : (fun i => (T i).sourceQuotient (𝔯 i) ((sheetOperatorData T hR α δ c0 𝔯 h𝔯 i).src.toFun (y'.2.1 i))) =
      fun i p => (T i).sourceQuotient (𝔯 i) ((sheetOperatorData T hR α δ c0 𝔯 h𝔯 i).src.toFun (y.2.1 i)) (sheetReflect (c i) p))
    (eV : y'.2.2.1 = reflectV α (endPerm ς) y.2.2.1) (eT : y'.2.2.2 = reflectT α (endPerm ς) y.2.2.2) : IsReflectedHeight hr x x' := by
  have s1 := IsBrokenImage.isReferenceSolution h hx'
  have s2 := (IsBrokenImage.isReferenceSolution h hx).reflect hr hα1
  replace s2 := referenceSolution_congr s2 e1.symm e2.symm e3.symm e4.symm eS.symm eV.symm eT.symm
  refine (hinv.apply h hKmax y').elim fun UF k => k.elim fun zF k => k.elim fun UH k => k.elim fun zH k => k.elim fun u k =>
    k.elim fun v k => k.elim fun t k => ?_
  have k1 := k.2.2 _ _ _ _ _ _ _ s1
  have k2 := k.2.2 _ _ _ _ _ _ _ s2
  exact ⟨fun e => congrFun (k1.2.2.1.trans k2.2.2.1.symm) e, fun e => congrFun (k1.2.2.2.1.trans k2.2.2.2.1.symm) e,
    fun i p hp => (k1.2.2.2.2 i p hp).trans (k2.2.2.2.2 i p hp).symm⟩

/-- **The preimage of the reflected data is the reflected height.** -/
theorem IsBrokenImage.isReflectedHeight (h : ∀ i, (sheetOperatorData T hR α δ c0 𝔯 h𝔯 i).Admissible C Λ0 (K i) (r1 i) (Kκ i)) {Kmax b : ℝ}
    (hKmax : ∀ i, K i ≤ Kmax) (hinv : ReferenceSolvable hF hH T R α δ c0 χ eF eH C Λ0 Kmax b)
    (hr : IsBrokenReflection SH T eH ς c ςS) (hρ : ∀ i p, 𝔯 i (cylReflect (c i) p) = 𝔯 i p) {x x' : BrokenHeights hF hH T hR α δ}
    {y : BrokenData T hR α δ c0 𝔯 h𝔯 SF SH} (hx : IsBrokenImage hF hH T hR δ c0 𝔯 h𝔯 χ hα1 eF eH x y)
    (hx' : IsBrokenImage hF hH T hR δ c0 𝔯 h𝔯 χ hα1 eF eH x' (dataReflect hr hρ y)) : IsReflectedHeight hr x x' :=
  isReflectedHeight_of_data h hKmax hinv hr hx hx' rfl rfl rfl rfl (by
    funext i p
    unfold ReferenceSheet.sourceQuotient
    rw [sheetJetPoint_reflect, hρ i]
    rfl) (reflectVCLM_apply α _ _) (reflectTCLM_apply α _ _)

end broken


end Steklov.Realization.Analytic
