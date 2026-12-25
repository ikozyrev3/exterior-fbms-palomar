module

public import SteklovLean.Realization.Analytic.BrokenAssembly

@[expose] public section

/-! **The jumps at the cuts do not depend on the exponent.** One surface, two pairs (exponent, weight) and two choices of the radii of the norm. Two broken heights that are the same functions have the same traces and the same auxiliary
conormals at the cuts. So if one of them has no jumps, the other has none. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set Interface Jets
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.BridgeCurvature SteklovLean.Realization.Finite.BridgeTail SteklovLean.Realization.Finite.BridgeScale
local instance localInstance_df79c6bf_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000

/-- The same sheets with other radii of the norm. -/
abbrev reradius {I : Type} (T : I → ReferenceSheet) (κ' : ∀ i, Fin (T i).γ ⊕ Fin (T i).β → ℝ) (G' : ∀ i, (Fin (T i).γ ⊕ Fin (T i).β → ℝ) ≃L[ℝ] (Fin (T i).γ ⊕ Fin (T i).β → ℝ)) : I → ReferenceSheet :=
  fun i => { T i with κ := κ' i, G := G' i }

/-- The charts do not depend on the radii. -/
def SurfaceCharts.reradius {EF EH I : Type} {T : I → ReferenceSheet} (G : SurfaceCharts EF EH I T) (κ' : ∀ i, Fin (T i).γ ⊕ Fin (T i).β → ℝ) (G' : ∀ i, (Fin (T i).γ ⊕ Fin (T i).β → ℝ) ≃L[ℝ] (Fin (T i).γ ⊕ Fin (T i).β → ℝ)) :
    SurfaceCharts EF EH I (Analytic.reradius T κ' G') := ⟨G.aF, G.YF, G.pF, G.qF, G.aH, G.YH, G.qH, G.X, G.ZF, G.ZH⟩

section traces
variable {T : ReferenceSheet} {κ' : Fin T.γ ⊕ Fin T.β → ℝ} {G' : (Fin T.γ ⊕ Fin T.β → ℝ) ≃L[ℝ] (Fin T.γ ⊕ Fin T.β → ℝ)} {R : ℝ} {α β : ℝ≥0} {u : ℝ × ℝ → ℝ}
  {Y : ∀ j, MixV (Fin T.γ) (Fin T.β) α j} {W : ∀ j, MixT (Fin T.γ) (Fin T.β) α j} {Y' : ∀ j, MixV (Fin T.γ) (Fin T.β) β j} {W' : ∀ j, MixT (Fin T.γ) (Fin T.β) β j}

theorem ReferenceSheet.HasTraces.values_two (h : ReferenceSheet.HasTraces { T with κ := κ', G := G' } R u Y W) (h' : T.HasTraces R u Y' W') (j : Fin T.γ ⊕ Fin T.β) : mixV α j (Y j) = mixV β j (Y' j) :=
  funext fun x => (h.values j x).symm.trans (h'.values j x)

theorem ReferenceSheet.HasTraces.normal_two (h : ReferenceSheet.HasTraces { T with κ := κ', G := G' } R u Y W) (h' : T.HasTraces R u Y' W') (j : Fin T.γ ⊕ Fin T.β) : mixW α j (mixTW α j (W j)) = mixW β j (mixTW β j (W' j)) :=
  funext fun x => (h.normal j x).symm.trans (h'.normal j x)
end traces

section jumps
variable {EF EH I : Type} [Fintype EF] [Fintype EH] [Fintype I] {SF : EF → ℝ} {SH : EH → ℝ} {hF : ∀ e, neckDNThreshold ≤ SF e} {hH : ∀ e, neckDNThreshold ≤ SH e}
  {T : I → ReferenceSheet} {κ' : ∀ i, Fin (T i).γ ⊕ Fin (T i).β → ℝ} {G' : ∀ i, (Fin (T i).γ ⊕ Fin (T i).β → ℝ) ≃L[ℝ] (Fin (T i).γ ⊕ Fin (T i).β → ℝ)}
  {R : ℝ} {hR : 0 < R} {α β : ℝ≥0} {δ δ' c0 c0' : ℝ} {𝔯 𝔯' : ∀ i, FilledCylinder (filledDoublingA (T i).d) → ℝ}
  {h𝔯 : ∀ i, ∀ p ∈ sheetClosedDomain (sheetTau (T i).tF) (mixAngle (T i).θF (T i).θH) (sheetHole R (T i).tF), 0 ≤ 𝔯 i p}
  {h𝔯' : ∀ i, ∀ p ∈ sheetClosedDomain (sheetTau (T i).tF) (mixAngle (T i).θF (T i).θH) (sheetHole R (T i).tF), 0 ≤ 𝔯' i p}
  {χ : ForceProfileCutoff} {hα1 : (α : ℝ) ≤ 1} {hβ1 : (β : ℝ) ≤ 1} {eF : EF × Bool ≃ Σ i, Fin (T i).γ} {eH : EH × Bool ≃ Σ i, Fin (T i).β}

/-- `x` and `u` are the same functions on all pieces. -/
structure SameHeights (x : BrokenHeights hF hH (reradius T κ' G') hR α δ) (u : BrokenHeights hF hH T hR β δ') : Prop where
  neckF : ∀ e, heightJet (neckDN_pos (hF e)).le (x.1.1 e) = heightJet (neckDN_pos (hF e)).le (u.1.1 e)
  zF : x.1.2.1 = u.1.2.1
  neckH : ∀ e, heightJet (neckDN_pos (hH e)).le (x.1.2.2.1 e).val = heightJet (neckDN_pos (hH e)).le (u.1.2.2.1 e).val
  zH : x.1.2.2.2 = u.1.2.2.2
  sheet : ∀ i, (SheetHeightData.mk (reradius T κ' G' i) R hR α δ).toFun (x.2 i) = (SheetHeightData.mk (T i) R hR β δ').toFun (u.2 i)

omit [Fintype EF] [Fintype EH] [Fintype I] in
/-- The sheet traces of an image: the values of the necks minus the value jumps, the derivative jumps minus the conormals. -/
theorem PieceDifferences.IsGluedImage.traces_at {D : PieceDifferences hF hH T hR β δ' c0' 𝔯' h𝔯'} {x : BrokenHeights hF hH T hR β δ'} {y : BrokenData T hR β δ' c0' 𝔯' h𝔯' SF SH} (h : D.IsGluedImage eF eH χ hβ1 x y) (i : I) :
    (T i).HasTraces R ((SheetHeightData.mk (T i) R hR β δ').toFun (x.2 i)) (sheetV eF eH i ((fun j => neckValueAt hF hH j x.1) - y.2.2.1)) (sheetT eF eH i (y.2.2.2 - (D.jump eF eH x + fun j => neckNormalAt hF hH j x.1))) := by
  have t := (IsBrokenImage.sheet h i).traces
  have e1 : (fun j => neckValueAt hF hH j x.1) - (y - D.fn eF eH x).2.2.1 = (fun j => neckValueAt hF hH j x.1) - y.2.2.1 := funext fun j => congrArg (fun b : MixV (EF × Bool) (EH × Bool) β j => neckValueAt hF hH j x.1 - b) (sub_zero (y.2.2.1 j))
  have e2 : (y - D.fn eF eH x).2.2.2 - (fun j => neckNormalAt hF hH j x.1) = y.2.2.2 - (D.jump eF eH x + fun j => neckNormalAt hF hH j x.1) := sub_sub _ _ _
  exact (congrArg₂ (fun V T' => (T i).HasTraces R ((SheetHeightData.mk (T i) R hR β δ').toFun (x.2 i)) (sheetV eF eH i V) (sheetT eF eH i T')) e1 e2).mp t

omit [Fintype EF] [Fintype EH] [Fintype I] in
theorem PieceDifferences.jump_normal_full (D : PieceDifferences hF hH T hR β δ' c0' 𝔯' h𝔯') (x : BrokenHeights hF hH T hR β δ') (p : EF × Bool) :
    (D.jump eF eH x + fun j => neckNormalAt hF hH j x.1) (.inl p) =
      ((neckC2RadialTraceCLM (neckDN_pos (hF p.1)).le β (cylinderEndpoint (neckDN_pos (hF p.1)) p.2) + D.endF p.1 p.2) (x.1.1 p.1) - D.holeF (eF p).1 (eF p).2 (x.2 (eF p).1) : CircleC1Jet β) :=
  jump_sum (E := CircleC1Jet β) (endSign_smul_fullNormal (neckDN_pos (hF p.1)) β p.2 (x.1.1 p.1))

omit [Fintype EF] [Fintype EH] [Fintype I] in
theorem PieceDifferences.jump_normal_half (D : PieceDifferences hF hH T hR β δ' c0' 𝔯' h𝔯') (x : BrokenHeights hF hH T hR β δ') (p : EH × Bool) :
    (D.jump eF eH x + fun j => neckNormalAt hF hH j x.1) (.inr p) =
      ((neckHalfC1RadialTraceCLM (neckDN_pos (hH p.1)).le β (cylinderEndpoint (neckDN_pos (hH p.1)) p.2) + D.endH p.1 p.2) (x.1.2.2.1 p.1) - D.holeH (eH p).1 (eH p).2 (x.2 (eH p).1) : HalfNeumannC1Jet β) :=
  jump_sum (E := HalfNeumannC1Jet β) (endSign_smul_halfNormal (neckDN_pos (hH p.1)) β p.2 (x.1.2.2.1 p.1))

variable {D : PieceDifferences hF hH (reradius T κ' G') hR α δ c0 𝔯 h𝔯} {D' : PieceDifferences hF hH T hR β δ' c0' 𝔯' h𝔯'} {G : SurfaceCharts EF EH I T}
  {x : BrokenHeights hF hH (reradius T κ' G') hR α δ} {u : BrokenHeights hF hH T hR β δ'} {y : BrokenData (reradius T κ' G') hR α δ c0 𝔯 h𝔯 SF SH} {v : BrokenData T hR β δ' c0' 𝔯' h𝔯' SF SH}

omit [Fintype EF] [Fintype EH] [Fintype I] in
/-- The conormals at the ends of the full necks are the same functions. -/
theorem SameHeights.endF (h : SameHeights x u) (r : D.Reads hα1 (G.reradius κ' G')) (r' : D'.Reads hβ1 G) (e : EF) (s : Bool) (φ : ℝ) :
    values ((neckC2RadialTraceCLM (neckDN_pos (hF e)).le α (cylinderEndpoint (neckDN_pos (hF e)) s) + D.endF e s) (x.1.1 e)).val.1 (φ : AddCircle (2 * Real.pi)) =
      values ((neckC2RadialTraceCLM (neckDN_pos (hF e)).le β (cylinderEndpoint (neckDN_pos (hF e)) s) + D'.endF e s) (u.1.1 e)).val.1 (φ : AddCircle (2 * Real.pi)) := by
  have a := r.endF e s (x.1.1 e) φ
  have b := r'.endF e s (u.1.1 e) φ
  rw [h.neckF e] at a
  exact a.trans b.symm

omit [Fintype EF] [Fintype EH] [Fintype I] in
/-- The conormals at the ends of the half necks are the same functions. -/
theorem SameHeights.endH (h : SameHeights x u) (r : D.Reads hα1 (G.reradius κ' G')) (r' : D'.Reads hβ1 G) (e : EH) (s : Bool) (φ : NeckHalfAngle) (hφ : |φ.1| < Real.pi / 2) :
    ((neckHalfC1RadialTraceCLM (neckDN_pos (hH e)).le α (cylinderEndpoint (neckDN_pos (hH e)) s) + D.endH e s) (x.1.2.2.1 e)).val.val.1 φ =
      ((neckHalfC1RadialTraceCLM (neckDN_pos (hH e)).le β (cylinderEndpoint (neckDN_pos (hH e)) s) + D'.endH e s) (u.1.2.2.1 e)).val.val.1 φ := by
  refine (r.endH e s (x.1.2.2.1 e) φ hφ).trans (Eq.trans ?_ (r'.endH e s (u.1.2.2.1 e) φ hφ).symm)
  exact congrArg (fun J : Fin 6 → ℝ × ℝ → ℝ => G.aH e * Real.cosh (cylinderEndpoint (neckDN_pos (hH e)) s).1 * (articleAuxiliaryRadialOmegaAmbient (0 + G.qH e (bridgeCentre true)) / articleAuxiliaryRadialOmegaAmbient (0 + G.qH e (G.YH e ((cylinderEndpoint (neckDN_pos (hH e)) s).1, φ.1))) *
    conormal (entries (jetOf (G.YH e)) (neckFactor 0 (G.qH e) (G.YH e)) ((cylinderEndpoint (neckDN_pos (hH e)) s).1, φ.1)) fun m => J m ((cylinderEndpoint (neckDN_pos (hH e)) s).1, φ.1))) (h.neckH e)

omit [Fintype EF] [Fintype EH] [Fintype I] in
/-- The conormals at the full cuts of the sheets are the same functions. -/
theorem SameHeights.holeF (h : SameHeights x u) (r : D.Reads hα1 (G.reradius κ' G')) (r' : D'.Reads hβ1 G) (hv : D'.IsGluedImage eF eH χ hβ1 u v) (i : I) (j : Fin (T i).γ) (φ : ℝ) :
    values (D.holeF i j (x.2 i)).val.1 (φ : AddCircle (2 * Real.pi)) = values (D'.holeF i j (u.2 i)).val.1 (φ : AddCircle (2 * Real.pi)) := by
  have t := hv.traces_at i
  have a := t.full_radial hR j φ
  have b := t.full_angular j φ
  have e := h.sheet i
  have c := r'.holeF i j (u.2 i) φ _ _ a b
  rw [← e] at a b
  exact (r.holeF i j (x.2 i) φ _ _ a b).trans c.symm

omit [Fintype EF] [Fintype EH] [Fintype I] in
/-- The conormals at the half cuts of the sheets are the same functions. -/
theorem SameHeights.holeH (h : SameHeights x u) (r : D.Reads hα1 (G.reradius κ' G')) (r' : D'.Reads hβ1 G) (hv : D'.IsGluedImage eF eH χ hβ1 u v) (i : I) (j : Fin (T i).β) (φ : NeckHalfAngle) (hφ : |φ.1| < Real.pi / 2) :
    (D.holeH i j (x.2 i)).val.val.1 φ = (D'.holeH i j (u.2 i)).val.val.1 φ := by
  have t := hv.traces_at i
  have a := t.chart_radial hR j φ
  have b := t.chart_angular j φ
  have e := h.sheet i
  have c := r'.holeH i j (u.2 i) φ hφ _ _ a b
  rw [← e] at a b
  exact (r.holeH i j (x.2 i) φ hφ _ _ a b).trans c.symm

omit [Fintype EF] [Fintype EH] [Fintype I] in
/-- The values at the ends of the necks are the same functions. -/
theorem SameHeights.valueF (h : SameHeights x u) (p : EF × Bool) (φ : AddCircle (2 * Real.pi)) : mixV α (.inl p : (EF × Bool) ⊕ (EH × Bool)) (neckValueAt hF hH (.inl p) x.1) φ = mixV β (.inl p : (EF × Bool) ⊕ (EH × Bool)) (neckValueAt hF hH (.inl p) u.1) φ := by
  obtain ⟨φ, rfl⟩ := QuotientAddGroup.mk_surjective φ
  have a := congrFun (congrFun (h.neckF p.1) 0) ((cylinderEndpoint (neckDN_pos (hF p.1)) p.2).1, φ)
  simp only [heightJet, projIcc_val] at a
  exact congrArg (endSign p.2 * ·) a

omit [Fintype EF] [Fintype EH] [Fintype I] in
theorem SameHeights.valueH (h : SameHeights x u) (p : EH × Bool) (φ : NeckHalfAngle) : mixV α (.inr p : (EF × Bool) ⊕ (EH × Bool)) (neckValueAt hF hH (.inr p) x.1) φ = mixV β (.inr p : (EF × Bool) ⊕ (EH × Bool)) (neckValueAt hF hH (.inr p) u.1) φ := by
  have a := congrFun (congrFun (h.neckH p.1) 0) ((cylinderEndpoint (neckDN_pos (hH p.1)) p.2).1, φ.1)
  simp only [heightJet, projIcc_val] at a
  exact congrArg (endSign p.2 * ·) a

omit [Fintype EF] [Fintype EH] [Fintype I] in
/-- **No jumps for one exponent, no jumps for the other.** `x` and `u` are the same functions, `y` and `v` their images under the normalized operators of one surface. -/
theorem SameHeights.jumps_zero (h : SameHeights x u) (r : D.Reads hα1 (G.reradius κ' G')) (r' : D'.Reads hβ1 G) (hy : D.IsGluedImage (T := reradius T κ' G') eF eH χ hα1 x y) (hv : D'.IsGluedImage eF eH χ hβ1 u v) (v0 : v.2.2 = 0) : y.2.2 = 0 := by
  have v1 : v.2.2.1 = 0 := congrArg Prod.fst v0
  have v2 : v.2.2.2 = 0 := congrArg Prod.snd v0
  have t (i : I) := h.sheet i ▸ hy.traces_at i
  have V (i : I) (j) := (t i).values_two (hv.traces_at i) j
  have W (i : I) (j) := (t i).normal_two (hv.traces_at i) j
  rw [v1] at V
  rw [v2] at W
  refine Prod.ext (funext fun j => ?_) (funext fun j => ?_)
  · match j with
    | .inl p =>
      obtain ⟨⟨i, k⟩, rfl⟩ := eF.symm.surjective p
      refine circleC2Jet_ext_value _ _ fun φ => ?_
      have a := congrFun (V i (.inl k)) φ
      have b := h.valueF (eF.symm ⟨i, k⟩) φ
      change mixV α (.inl _ : (EF × Bool) ⊕ (EH × Bool)) (neckValueAt hF hH (.inl _) x.1) φ - mixV α (.inl _ : (EF × Bool) ⊕ (EH × Bool)) (y.2.2.1 (.inl _)) φ = mixV β (.inl _ : (EF × Bool) ⊕ (EH × Bool)) (neckValueAt hF hH (.inl _) u.1) φ - 0 at a
      change mixV α (.inl _ : (EF × Bool) ⊕ (EH × Bool)) (y.2.2.1 (.inl _)) φ = 0
      linarith
    | .inr p =>
      obtain ⟨⟨i, k⟩, rfl⟩ := eH.symm.surjective p
      refine halfValueReading_injective α (funext fun φ => ?_)
      have a := congrFun (V i (.inr k)) φ
      have b := h.valueH (eH.symm ⟨i, k⟩) φ
      change mixV α (.inr _ : (EF × Bool) ⊕ (EH × Bool)) (neckValueAt hF hH (.inr _) x.1) φ - mixV α (.inr _ : (EF × Bool) ⊕ (EH × Bool)) (y.2.2.1 (.inr _)) φ = mixV β (.inr _ : (EF × Bool) ⊕ (EH × Bool)) (neckValueAt hF hH (.inr _) u.1) φ - 0 at a
      change mixV α (.inr _ : (EF × Bool) ⊕ (EH × Bool)) (y.2.2.1 (.inr _)) φ = 0
      linarith
  · match j with
    | .inl p =>
      obtain ⟨⟨i, k⟩, rfl⟩ := eF.symm.surjective p
      refine circleC1Jet_ext fun φ => ?_
      have a := congrFun (W i (.inl k)) (φ : AddCircle (2 * Real.pi))
      have b := h.endF r r' (eF.symm ⟨i, k⟩).1 (eF.symm ⟨i, k⟩).2 φ
      have c := h.holeF r r' hv (eF (eF.symm ⟨i, k⟩)).1 (eF (eF.symm ⟨i, k⟩)).2 φ
      have e1 := congrArg (fun J : CircleC1Jet α => values J.val.1 (φ : AddCircle (2 * Real.pi))) (D.jump_normal_full (T := Analytic.reradius T κ' G') (eF := eF) (eH := eH) x (eF.symm ⟨i, k⟩))
      have e2 := congrArg (fun J : CircleC1Jet β => values J.val.1 (φ : AddCircle (2 * Real.pi))) (D'.jump_normal_full (eF := eF) (eH := eH) u (eF.symm ⟨i, k⟩))
      have f1 := e1.trans ((congrArg₂ (· - ·) b c).trans e2.symm)
      change values (y.2.2.2 (.inl (eF.symm ⟨i, k⟩)) : CircleC1Jet α).val.1 (φ : AddCircle (2 * Real.pi)) - _ = 0 - _ at a
      change values (y.2.2.2 (.inl (eF.symm ⟨i, k⟩)) : CircleC1Jet α).val.1 (φ : AddCircle (2 * Real.pi)) = 0
      exact (sub_left_inj.mp (a.trans (congrArg (0 - ·) f1.symm)))
    | .inr p =>
      obtain ⟨⟨i, k⟩, rfl⟩ := eH.symm.surjective p
      refine halfNeumannC1Jet_ext fun φ hφ => ?_
      have a := congrFun (W i (.inr k)) φ
      have b := h.endH r r' (eH.symm ⟨i, k⟩).1 (eH.symm ⟨i, k⟩).2 φ hφ
      have c := h.holeH r r' hv (eH (eH.symm ⟨i, k⟩)).1 (eH (eH.symm ⟨i, k⟩)).2 φ hφ
      have e1 := congrArg (fun J : HalfNeumannC1Jet α => J.val.val.1 φ) (D.jump_normal_half (T := Analytic.reradius T κ' G') (eF := eF) (eH := eH) x (eH.symm ⟨i, k⟩))
      have e2 := congrArg (fun J : HalfNeumannC1Jet β => J.val.val.1 φ) (D'.jump_normal_half (eF := eF) (eH := eH) u (eH.symm ⟨i, k⟩))
      have f1 := e1.trans ((congrArg₂ (· - ·) b c).trans e2.symm)
      change (y.2.2.2 (.inr (eH.symm ⟨i, k⟩)) : HalfNeumannC1Jet α).val.val.1 φ - _ = 0 - _ at a
      change (y.2.2.2 (.inr (eH.symm ⟨i, k⟩)) : HalfNeumannC1Jet α).val.val.1 φ = 0
      exact (sub_left_inj.mp (a.trans (congrArg (0 - ·) f1.symm)))
end jumps


end Steklov.Realization.Analytic
