module

public import SteklovLean.Realization.Finite.ArticleStackingRobin
public import SteklovLean.Realization.Finite.StackingGapAngles

@[expose] public section

/-! The midpoint of two adjacent stacking sheets near a mark of their interface.
It has no pole at the mark, and it extends to a full neighbourhood by a formula
depending smoothly on finitely many parameters. -/
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
namespace SteklovLean.Realization.Finite.BridgeScale

/-- Radial coefficient, pole weights and lifted pole angles. -/
abbrev MiddleParam (J : Type) := ℝ × (J → ℝ) × (J → ℝ)

/-- The midpoint field and its extension across the rim, in coordinates
`(t - artanh (4/5), φ - θ)` centred at the mark. -/
def middleField {J : Type} [Fintype J] (z : MiddleParam J × (ℝ × ℝ)) : ℝ :=
  z.1.1 * upsilon (4/5) (stackTime + z.2.1) +
    ∑ j, z.1.2.1 j * BoundaryCollar.field (4/5) (stackTime + z.2.1) (z.1.2.2 j + z.2.2)

theorem middleField_smooth {J : Type} [Fintype J] (β : ℝ) (w ψ : J → ℝ)
    (hψ : ∀ j, ψ j ∈ Ioo (0:ℝ) (2*Real.pi)) :
    ContDiffAt ℝ ∞ (middleField (J := J)) ((β,(w,ψ)),0) := by
  let x : MiddleParam J × (ℝ × ℝ) := ((β,(w,ψ)),0)
  have h1 : ContDiffAt ℝ ∞ (fun z : MiddleParam J × (ℝ × ℝ) =>
      z.1.1 * upsilon (4/5) (stackTime + z.2.1)) x := by fun_prop
  refine h1.add (ContDiffAt.sum fun j _ => ?_)
  have hw : ContDiffAt ℝ ∞ (fun z : MiddleParam J × (ℝ × ℝ) => z.1.2.1 j) x := by fun_prop
  have hg : ContDiffAt ℝ ∞ (fun z : MiddleParam J × (ℝ × ℝ) =>
      (stackTime + z.2.1,z.1.2.2 j + z.2.2)) x := by fun_prop
  have hs : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => BoundaryCollar.field (4/5) q.1 q.2)
      ((fun z : MiddleParam J × (ℝ × ℝ) => (stackTime + z.2.1,z.1.2.2 j + z.2.2)) x) := by
    have := (BoundaryCollar.smooth_extension (by norm_num : (0:ℝ) < 4/5) (by norm_num) le_rfl
      (fun _ => hψ j) 0).1
    simpa [x] using this
  exact hw.mul (ContDiffAt.comp (g := fun q : ℝ × ℝ => BoundaryCollar.field (4/5) q.1 q.2)
    (f := fun z : MiddleParam J × (ℝ × ℝ) => (stackTime + z.2.1,z.1.2.2 j + z.2.2)) x hs hg)

theorem collar_field_pole {θ v : AddCircle (2*Real.pi)} {ψ : ℝ}
    (hψ : v + (ψ : AddCircle (2*Real.pi)) = θ) (w : ℝ × ℝ) (hw : 0 ≤ w.1)
    (hr : ψ + w.2 ∈ Ioo (0:ℝ) (2*Real.pi)) :
    BoundaryCollar.field (4/5) (stackTime + w.1) (ψ + w.2) =
      boundaryCylinderPoleFieldExtension (4/5) v
        (⟨stackTime + w.1,le_add_of_nonneg_right hw⟩,θ + (w.2 : AddCircle (2*Real.pi))) := by
  have ht : Real.artanh (4/5) ≤ stackTime + w.1 := le_add_of_nonneg_right hw
  rw [BoundaryCollar.closed_eq (by norm_num) (by norm_num) ht (fun _ => hr) v,
    boundaryCylinderPolePullback,dite_eq_left ht]
  congr 1
  refine Prod.ext rfl ?_
  change v + ((ψ + w.2 : ℝ) : AddCircle (2*Real.pi)) = _
  rw [AddCircle.coe_add,← add_assoc,hψ]

section Sheets
variable {ell : ℕ} {n : ℕ → ℕ} (a : (i : ℕ) → Fin (n i) → Real.Angle)
  (w : (i : ℕ) → Fin (n i) → ℝ) (α : ℕ → ℝ) (i : ℕ)

/-- The poles of the two neighbouring interfaces. -/
abbrev middlePoles (n : ℕ → ℕ) (i : ℕ) := Fin (n (i-1)) ⊕ Fin (n (i+1))

def middleWeight (ell : ℕ) : middlePoles n i → ℝ
  | .inl l => if 0 < i-1 ∧ i-1 < ell then w (i-1) l/2 else 0
  | .inr l => if 0 < i+1 ∧ i+1 < ell then -(w (i+1) l/2) else 0

/-- Compatible lifts of the angles from the active neighbouring poles. -/
def middleLifts (ell : ℕ) (θ : AddCircle (2*Real.pi)) (ψ : middlePoles n i → ℝ) : Prop :=
  (0 < i-1 ∧ i-1 < ell → ∀ l, (show AddCircle (2*Real.pi) from a (i-1) l) +
      (ψ (.inl l) : AddCircle (2*Real.pi)) = θ) ∧
  (0 < i+1 ∧ i+1 < ell → ∀ l, (show AddCircle (2*Real.pi) from a (i+1) l) +
      (ψ (.inr l) : AddCircle (2*Real.pi)) = θ)

theorem middleField_eq {θ : AddCircle (2*Real.pi)} {ψ : middlePoles n i → ℝ}
    (hψ : middleLifts a i ell θ ψ) (x : ℝ × ℝ) (hx : 0 ≤ x.1)
    (hr : ∀ j, ψ j + x.2 ∈ Ioo (0:ℝ) (2*Real.pi)) :
    let q : stackCylinder := (⟨stackTime + x.1,le_add_of_nonneg_right hx⟩,
      θ + (x.2 : AddCircle (2*Real.pi)))
    middleField (((α i + α (i+1))/2,(middleWeight w i ell,ψ)),x) =
      (stackingSheetField ell n a w α i q + stackingSheetField ell n a w α (i+1) q)/2 := by
  intro q
  have h1 : ∑ l, middleWeight w i ell (.inl l) *
      BoundaryCollar.field (4/5) (stackTime + x.1) (ψ (.inl l) + x.2) =
      stackingInterfaceField ell n a w (i-1) q / 2 := by
    unfold stackingInterfaceField
    by_cases h : 0 < i-1 ∧ i-1 < ell
    · simp only [ite_eq_left h,middleWeight]
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [collar_field_pole (hψ.1 h l) x hx (hr _)]
      ring
    · simp only [ite_eq_right h,middleWeight,zero_mul,Finset.sum_const_zero,zero_div,neg_zero]
  have h2 : ∑ l, middleWeight w i ell (.inr l) *
      BoundaryCollar.field (4/5) (stackTime + x.1) (ψ (.inr l) + x.2) =
      -(stackingInterfaceField ell n a w (i+1) q / 2) := by
    unfold stackingInterfaceField
    by_cases h : 0 < i+1 ∧ i+1 < ell
    · simp only [ite_eq_left h,middleWeight]
      rw [Finset.sum_div,← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [collar_field_pole (hψ.2 h l) x hx (hr _)]
      ring
    · simp only [ite_eq_right h,middleWeight,zero_mul,Finset.sum_const_zero,zero_div,neg_zero]
  unfold middleField
  dsimp only
  rw [Fintype.sum_sum_type,h1,h2]
  unfold stackingSheetField
  rw [Nat.add_sub_cancel]
  change _ * upsilon (4/5) (stackTime + x.1) + _ = _
  have e : ((q.1 : ℝ)) = stackTime + x.1 := rfl
  rw [e]
  ring

end Sheets

/-- Separated phases give lifts in one fixed compact interval. -/
theorem exists_middleLifts {N : ℕ → ℕ} {M : ℕ} {v : (i : ℕ) → Fin (N i+1) → Real.Angle}
    {z : StackingNormalizedHeightInput N M} {d : ℝ} (hd : 0 < d) (hd1 : d ≤ Real.pi)
    (sep : stackingPhaseMetricSeparated N M v z.2.1 d) (i : ℕ) (hi : 0 < i ∧ i < M+2)
    (j : Fin (stackingHeightSourceCount N i)) :
    ∃ ψ : middlePoles (stackingHeightSourceCount N) i → ℝ,
      middleLifts (stackingPhysicalAngle N M v z) i (M+2)
        (show AddCircle (2*Real.pi) from stackingPhysicalAngle N M v z i j) ψ ∧
      ∀ l, ψ l ∈ Icc d (2*Real.pi-d) := by
  let a := stackingPhysicalAngle N M v z
  have mid : Real.pi ∈ Icc d (2*Real.pi-d) := ⟨hd1,by linarith⟩
  have h1 : ∃ ψ : Fin (stackingHeightSourceCount N (i-1)) → ℝ,
      (0 < i-1 ∧ i-1 < M+2 → ∀ l, a (i-1) l + (ψ l : Real.Angle) = a i j) ∧
      ∀ l, ψ l ∈ Icc d (2*Real.pi-d) := by
    by_cases h : 0 < i-1 ∧ i-1 < M+2
    · choose ψ h1 h2 using fun l => angle_lift_of_dist_gt
        (stackingPhysicalAngle_prev_dist N M v z sep i hi h j l)
      exact ⟨ψ,fun _ => h1,h2⟩
    · exact ⟨fun _ => Real.pi,fun h' => (h h').elim,fun _ => mid⟩
  have h2 : ∃ ψ : Fin (stackingHeightSourceCount N (i+1)) → ℝ,
      (0 < i+1 ∧ i+1 < M+2 → ∀ l, a (i+1) l + (ψ l : Real.Angle) = a i j) ∧
      ∀ l, ψ l ∈ Icc d (2*Real.pi-d) := by
    by_cases h : 0 < i+1 ∧ i+1 < M+2
    · choose ψ h1 h2 using fun l => angle_lift_of_dist_gt (x := a i j) (y := a (i+1) l) (by
        rw [dist_comm]
        exact stackingPhysicalAngle_prev_dist N M v z sep (i+1) h hi l j)
      exact ⟨ψ,fun _ => h1,h2⟩
    · exact ⟨fun _ => Real.pi,fun h' => (h h').elim,fun _ => mid⟩
  obtain ⟨ψ₁,e₁,b₁⟩ := h1
  obtain ⟨ψ₂,e₂,b₂⟩ := h2
  exact ⟨Sum.elim ψ₁ ψ₂,⟨e₁,e₂⟩,by rintro (l|l); exacts [b₁ l,b₂ l]⟩

end SteklovLean.Realization.Finite.BridgeScale
