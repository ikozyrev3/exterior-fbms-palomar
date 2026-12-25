module

public import SteklovLean.Realization.Analytic.MixTransmission

@[expose] public section

/-! The sheets of a finite family as the second half of the transmission equations. Each incidence is a hole of exactly one sheet;
`𝒢` and the response `N` are the direct sums over the sheets, in the order of the incidences. -/
noncomputable section
open scoped NNReal Topology
namespace Steklov.Realization.Analytic
open Holder Neck Set Filter
local instance localInstance_05907734_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

section index
variable {I κF κH : Type} {γ β : I → ℕ}

/-- The incidence of the hole `j` of the sheet `i`. -/
def sheetInc (eF : κF ≃ Σ i, Fin (γ i)) (eH : κH ≃ Σ i, Fin (β i)) (i : I) : Fin (γ i) ⊕ Fin (β i) → κF ⊕ κH
  | .inl k => .inl (eF.symm ⟨i, k⟩)
  | .inr k => .inr (eH.symm ⟨i, k⟩)
/-- The sheet and the hole of an incidence. -/
def incSheet (eF : κF ≃ Σ i, Fin (γ i)) (eH : κH ≃ Σ i, Fin (β i)) : κF ⊕ κH → Σ i, Fin (γ i) ⊕ Fin (β i)
  | .inl p => ⟨(eF p).1, .inl (eF p).2⟩
  | .inr p => ⟨(eH p).1, .inr (eH p).2⟩

variable (eF : κF ≃ Σ i, Fin (γ i)) (eH : κH ≃ Σ i, Fin (β i))

theorem sheetInc_incSheet : ∀ j : κF ⊕ κH, sheetInc eF eH (incSheet eF eH j).1 (incSheet eF eH j).2 = j
  | .inl p => congrArg Sum.inl (eF.symm_apply_apply p)
  | .inr p => congrArg Sum.inr (eH.symm_apply_apply p)
theorem incSheet_sheetInc (i : I) : ∀ j : Fin (γ i) ⊕ Fin (β i), incSheet eF eH (sheetInc eF eH i j) = ⟨i, j⟩
  | .inl k => by
    have h := eF.apply_symm_apply ⟨i, k⟩
    change (⟨(eF (eF.symm ⟨i, k⟩)).1, .inl (eF (eF.symm ⟨i, k⟩)).2⟩ : Σ i, Fin (γ i) ⊕ Fin (β i)) = _
    rw [h]
  | .inr k => by
    have h := eH.apply_symm_apply ⟨i, k⟩
    change (⟨(eH (eH.symm ⟨i, k⟩)).1, .inr (eH (eH.symm ⟨i, k⟩)).2⟩ : Σ i, Fin (γ i) ⊕ Fin (β i)) = _
    rw [h]

/-- The direct sum of linear maps over the sheets, in the order of the incidences. -/
def sheetSum (G : ∀ i, (Fin (γ i) ⊕ Fin (β i) → ℝ) →ₗ[ℝ] (Fin (γ i) ⊕ Fin (β i) → ℝ)) : (κF ⊕ κH → ℝ) →ₗ[ℝ] (κF ⊕ κH → ℝ) where
  toFun v j := G (incSheet eF eH j).1 (fun k => v (sheetInc eF eH _ k)) (incSheet eF eH j).2
  map_add' v w := funext fun j => congrFun ((G (incSheet eF eH j).1).map_add (fun k => v (sheetInc eF eH _ k)) fun k => w (sheetInc eF eH _ k)) _
  map_smul' c v := funext fun j => congrFun ((G (incSheet eF eH j).1).map_smul c fun k => v (sheetInc eF eH _ k)) _

theorem sheetSum_apply (G : ∀ i, (Fin (γ i) ⊕ Fin (β i) → ℝ) →ₗ[ℝ] (Fin (γ i) ⊕ Fin (β i) → ℝ)) (v : κF ⊕ κH → ℝ) (i : I)
    (j : Fin (γ i) ⊕ Fin (β i)) : sheetSum eF eH G v (sheetInc eF eH i j) = G i (fun k => v (sheetInc eF eH i k)) j := by
  have key : ∀ q : Σ i, Fin (γ i) ⊕ Fin (β i), q = ⟨i, j⟩ →
      G q.1 (fun k => v (sheetInc eF eH _ k)) q.2 = G i (fun k => v (sheetInc eF eH i k)) j := by rintro _ rfl; rfl
  exact key _ (incSheet_sheetInc eF eH i j)

theorem sheetSum_inverse (G G' : ∀ i, (Fin (γ i) ⊕ Fin (β i) → ℝ) →ₗ[ℝ] (Fin (γ i) ⊕ Fin (β i) → ℝ)) (h : ∀ i v, G' i (G i v) = v)
    (v : κF ⊕ κH → ℝ) : sheetSum eF eH G' (sheetSum eF eH G v) = v := by
  funext j
  rw [← sheetInc_incSheet eF eH j, sheetSum_apply]
  have h1 : (fun k => sheetSum eF eH G v (sheetInc eF eH (incSheet eF eH j).1 k)) = G _ fun k => v (sheetInc eF eH (incSheet eF eH j).1 k) :=
    funext fun k => sheetSum_apply eF eH G v _ k
  rw [h1, h]

variable [Fintype κF] [Fintype κH]

/-- **The direct sum of the sheet matrices**, invertible with the direct sum of the inverses. -/
def sheetSumEquiv (G : ∀ i, (Fin (γ i) ⊕ Fin (β i) → ℝ) ≃L[ℝ] (Fin (γ i) ⊕ Fin (β i) → ℝ)) : (κF ⊕ κH → ℝ) ≃L[ℝ] (κF ⊕ κH → ℝ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toLinearMap := sheetSum eF eH fun i => (G i).toLinearEquiv.toLinearMap
      invFun := sheetSum eF eH fun i => (G i).symm.toLinearEquiv.toLinearMap
      left_inv := sheetSum_inverse eF eH _ _ fun i v => (G i).symm_apply_apply v
      right_inv := sheetSum_inverse eF eH _ _ fun i v => (G i).apply_symm_apply v }

theorem sheetSumEquiv_symm_apply (G : ∀ i, (Fin (γ i) ⊕ Fin (β i) → ℝ) ≃L[ℝ] (Fin (γ i) ⊕ Fin (β i) → ℝ)) (v : κF ⊕ κH → ℝ) (i : I)
    (j : Fin (γ i) ⊕ Fin (β i)) : (sheetSumEquiv eF eH G).symm v (sheetInc eF eH i j) = (G i).symm (fun k => v (sheetInc eF eH i k)) j :=
  sheetSum_apply eF eH (fun i => (G i).symm.toLinearEquiv.toLinearMap) v i j

theorem norm_sheetSumEquiv_le {G : ∀ i, (Fin (γ i) ⊕ Fin (β i) → ℝ) ≃L[ℝ] (Fin (γ i) ⊕ Fin (β i) → ℝ)} {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ i v, ‖G i v‖ ≤ B * ‖v‖) (v : κF ⊕ κH → ℝ) : ‖sheetSumEquiv eF eH G v‖ ≤ B * ‖v‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j => ?_
  refine (norm_le_pi_norm (G (incSheet eF eH j).1 fun k => v (sheetInc eF eH _ k)) _).trans ((h _ _).trans ?_)
  exact mul_le_mul_of_nonneg_left ((pi_norm_le_iff_of_nonneg (norm_nonneg v)).mpr fun k => norm_le_pi_norm v _) hB
end index

section traces
variable {I κF κH : Type} {γ β : I → ℕ} {α : ℝ≥0} (eF : κF ≃ Σ i, Fin (γ i)) (eH : κH ≃ Σ i, Fin (β i))

/-- The traces at the holes of the sheet `i`. -/
def sheetV (i : I) (Y : ∀ j, MixV κF κH α j) : ∀ j, MixV (Fin (γ i)) (Fin (β i)) α j
  | .inl k => Y (.inl (eF.symm ⟨i, k⟩))
  | .inr k => Y (.inr (eH.symm ⟨i, k⟩))
def sheetT (i : I) (t : ∀ j, MixT κF κH α j) : ∀ j, MixT (Fin (γ i)) (Fin (β i)) α j
  | .inl k => t (.inl (eF.symm ⟨i, k⟩))
  | .inr k => t (.inr (eH.symm ⟨i, k⟩))

theorem sheetV_combination (i : I) (c : ℝ) (Y Y' : ∀ j, MixV κF κH α j) :
    sheetV eF eH i (c • Y + Y') = c • sheetV eF eH i Y + sheetV eF eH i Y' := funext fun
  | .inl _ => rfl
  | .inr _ => rfl
theorem sheetV_mean (i : I) (Y : ∀ j, MixV κF κH α j) (j) : mixMean α j (sheetV eF eH i Y j) = mixMean α _ (Y (sheetInc eF eH i j)) := by
  cases j <;> rfl

variable [Fintype κF] [Fintype κH]

theorem norm_sheetV_le (i : I) (Y : ∀ j, MixV κF κH α j) : ‖sheetV eF eH i Y‖ ≤ ‖Y‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg Y)).mpr fun
    | .inl k => norm_le_pi_norm Y (.inl (eF.symm ⟨i, k⟩))
    | .inr k => norm_le_pi_norm Y (.inr (eH.symm ⟨i, k⟩))

/-- **The response of all sheets**, with values in `T¹`. -/
theorem exists_family_response {ε : ℝ} (hε : 0 ≤ ε) (N : ∀ i, (∀ j, MixV (Fin (γ i)) (Fin (β i)) α j) →L[ℝ] (∀ j, MixW (Fin (γ i)) (Fin (β i)) α j))
    (hN : ∀ i Y, ‖N i Y‖ ≤ ε * ‖Y‖) (hT : ∀ i Y j, MixNeumann j (N i Y j)) :
    ∃ P : (∀ j, MixV κF κH α j) →L[ℝ] (∀ j, MixT κF κH α j), (∀ Y, ‖P Y‖ ≤ ε * ‖Y‖) ∧
      ∀ Y i j, mixTW α j (sheetT eF eH i (P Y) j) = N i (sheetV eF eH i Y) j := by
  have hex (i) (Y : ∀ j, MixV (Fin (γ i)) (Fin (β i)) α j) (j) : ∃ t, mixTW α j t = N i Y j := (mixNeumann_iff j _).mp (hT i Y j)
  choose T hTe using hex
  let f (Y : ∀ j, MixV κF κH α j) : ∀ j, MixT κF κH α j
    | .inl p => (T (eF p).1 (sheetV eF eH _ Y) (.inl (eF p).2) : CircleC1Jet α)
    | .inr p => (T (eH p).1 (sheetV eF eH _ Y) (.inr (eH p).2) : HalfNeumannC1Jet α)
  have hinj (i) (j : Fin (γ i) ⊕ Fin (β i)) := (mixTW (κF := Fin (γ i)) (κH := Fin (β i)) α j).injective
  have hcomb (i) (c : ℝ) (Y Y') (j) : T i (sheetV eF eH i (c • Y + Y')) j = c • T i (sheetV eF eH i Y) j + T i (sheetV eF eH i Y') j := by
    refine hinj i j ?_
    rw [map_add, map_smul, hTe, hTe, hTe, sheetV_combination, map_add, map_smul]
    rfl
  have hf (c : ℝ) (Y Y') : f (c • Y + Y') = c • f Y + f Y' := funext fun
    | .inl p => hcomb (eF p).1 c Y Y' (.inl (eF p).2)
    | .inr p => hcomb (eH p).1 c Y Y' (.inr (eH p).2)
  have hadd (Y Y') : f (Y + Y') = f Y + f Y' := by
    have h := hf 1 Y Y'
    rwa [one_smul, one_smul] at h
  have h0 : f 0 = 0 := by
    have h := hadd 0 0
    rw [add_zero] at h
    exact left_eq_add.mp h
  have hsmul (c : ℝ) (Y) : f (c • Y) = c • f Y := by
    have h := hf c Y 0
    rwa [add_zero, h0, add_zero] at h
  have hb (i) (Y) (j) : ‖T i (sheetV eF eH i Y) j‖ ≤ ε * ‖Y‖ := by
    rw [← (mixTW α j).norm_map, hTe]
    exact (norm_le_pi_norm _ j).trans ((hN i _).trans (mul_le_mul_of_nonneg_left (norm_sheetV_le eF eH i Y) hε))
  have hbound (Y) : ‖f Y‖ ≤ ε * ‖Y‖ := (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun
    | .inl p => hb (eF p).1 Y (.inl (eF p).2)
    | .inr p => hb (eH p).1 Y (.inr (eH p).2)
  refine ⟨LinearMap.mkContinuous ⟨⟨f, hadd⟩, hsmul⟩ ε hbound, hbound, fun Y i j => ?_⟩
  rw [← hTe]
  refine congrArg _ ?_
  match j with
  | .inl k =>
    have key : ∀ q : Σ i, Fin (γ i), q = ⟨i, k⟩ →
        (T q.1 (sheetV eF eH _ Y) (.inl q.2) : CircleC1Jet α) = T i (sheetV eF eH i Y) (.inl k) := by rintro _ rfl; rfl
    exact key _ (eF.apply_symm_apply ⟨i, k⟩)
  | .inr k =>
    have key : ∀ q : Σ i, Fin (β i), q = ⟨i, k⟩ →
        (T q.1 (sheetV eF eH _ Y) (.inr q.2) : HalfNeumannC1Jet α) = T i (sheetV eF eH i Y) (.inr k) := by rintro _ rfl; rfl
    exact key _ (eH.apply_symm_apply ⟨i, k⟩)


end traces
end Steklov.Realization.Analytic
