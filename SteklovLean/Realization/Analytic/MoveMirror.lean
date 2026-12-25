module

public import SteklovLean.Realization.Analytic.BrokenReflectionAction
public import SteklovLean.Realization.Analytic.GluedChartMirror

@[expose] public section

/-! **The identification of the sheets for different forces commutes with the reflection `θ ↦ -θ`**, `γ, b ≥ 1`. `moveMap_reflect`, `moveInv_reflect`: for centres, shifts and dilations that are symmetric. `forceShift_reflected`: the shifts of the doublings are symmetric.
`doubling_moveInv_reflect`: the statement for the doublings, for all small `d` and all forces `‖F‖ ≤ d²`. -/
noncomputable section
open scoped NNReal Topology ContDiff
namespace Steklov.Realization.Analytic
open Holder Neck Set Filter Metric Function Jets Interface Collar
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.ForceBallField SteklovLean.Realization.Finite.InitialError
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000
local instance localInstance_d1a3ef01_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
local notation "Pl" => ℝ × ℝ
local notation "Circ" => AddCircle (2 * Real.pi)

theorem moveFlat_reflect (ρ : ℝ) (Δ : Pl) (μ : ℝ) (z : Pl) : moveFlat ρ (Δ.1, -Δ.2) μ (z.1, -z.2) = ((moveFlat ρ Δ μ z).1, -(moveFlat ρ Δ μ z).2) := by
  have c : moveCut (ρ⁻¹ • ((z.1, -z.2) : Pl)) = moveCut (ρ⁻¹ • z) := by
    unfold moveCut
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_neg, neg_sq]
  unfold moveFlat
  rw [c]
  refine Prod.ext ?_ ?_
  · simp only [Prod.smul_fst, Prod.fst_add]
  · simp only [Prod.smul_snd, Prod.snd_add, smul_eq_mul]
    ring

theorem moveField_reflect {ρ : ℝ} (hρ : 0 < ρ) (hπ : 2 * ρ < Real.pi) {t θ θ' : ℝ} (hθ : (θ' : Circ) = ((0 - θ : ℝ) : Circ)) (Δ : Pl) (μ : ℝ) (p : Pl) :
    moveField ρ t θ' (Δ.1, -Δ.2) μ (sheetReflect 0 p) = sheetReflect 0 (moveField ρ t θ Δ μ p) := by
  obtain ⟨n, hn⟩ := (QuotientAddGroup.eq_iff_sub_mem.mp hθ : θ' - (0 - θ) ∈ AddSubgroup.zmultiples (2 * Real.pi))
  have hn : (n : ℝ) * (2 * Real.pi) = θ' - (0 - θ) := by simpa using hn
  have e : 0 - p.2 - θ' = -(p.2 - θ) + 2 * Real.pi * ((-n : ℤ) : ℝ) := by push_cast; linarith
  rcases lt_or_ge |wrap (p.2 - θ)| Real.pi with h | h
  · have c : centred t θ' (sheetReflect 0 p) = ((centred t θ p).1, -(centred t θ p).2) := by
      refine Prod.ext rfl ?_
      change wrap (0 - p.2 - θ') = -wrap (p.2 - θ)
      rw [e, wrap_add_int, wrap_neg_of_lt h]
    unfold moveField
    rw [c, moveFlat_reflect]
    exact Prod.ext rfl (zero_sub _).symm
  · have far : 2 * ρ ≤ holeDist t θ p := (hπ.le.trans h).trans (abs_snd_le_radius (centred t θ p))
    have far' : 2 * ρ ≤ holeDist t θ' (sheetReflect 0 p) := by
      rw [holeDist_reflect (b := θ') (b' := θ) (c := 0)]
      · exact far
      · rw [AddCircle.coe_sub, hθ, AddCircle.coe_sub, sub_sub_cancel]
    rw [moveField_far hρ t θ _ _ far, moveField_far hρ t θ' _ _ far']
    exact Prod.ext rfl (sub_zero _).symm

section
variable {ι : Type*} [Fintype ι] {ρ : ℝ} {τ c : ι → ℝ} {Δ : ι → Pl} {μ : ι → ℝ}

/-- **The identification commutes with the reflection** if the centres, the shifts and the dilations are symmetric. -/
theorem moveMap_reflect (hρ : 0 < ρ) (hπ : 2 * ρ < Real.pi) (σ : ι ≃ ι) (hτ : ∀ j, τ (σ j) = τ j) (hc : ∀ j, (c (σ j) : Circ) = ((0 - c j : ℝ) : Circ)) (hΔ : ∀ j, Δ (σ j) = ((Δ j).1, -(Δ j).2)) (hμ : ∀ j, μ (σ j) = μ j) (p : Pl) :
    moveMap ρ τ c Δ μ (sheetReflect 0 p) = sheetReflect 0 (moveMap ρ τ c Δ μ p) := by
  have s : moveSum ρ τ c Δ μ (sheetReflect 0 p) = sheetReflect 0 (moveSum ρ τ c Δ μ p) := by
    unfold moveSum
    rw [← Equiv.sum_comp σ]
    have t (j : ι) : moveField ρ (τ (σ j)) (c (σ j)) (Δ (σ j)) (μ (σ j)) (sheetReflect 0 p) = sheetReflect 0 (moveField ρ (τ j) (c j) (Δ j) (μ j) p) := by
      rw [hτ, hΔ, hμ]
      exact moveField_reflect hρ hπ (hc j) _ _ _
    rw [Finset.sum_congr rfl fun j _ => t j]
    refine Prod.ext ?_ ?_
    · simp only [Prod.fst_sum, sheetReflect_fst]
    · simp only [Prod.snd_sum, sheetReflect_snd, zero_sub, Finset.sum_neg_distrib]
  unfold moveMap
  rw [s]
  exact Prod.ext rfl (by simp only [Prod.snd_add, sheetReflect_snd]; ring)

theorem SmallMove.inv_reflect (h : SmallMove ρ τ c Δ μ) (e : ∀ p, moveMap ρ τ c Δ μ (sheetReflect 0 p) = sheetReflect 0 (moveMap ρ τ c Δ μ p)) (p : Pl) :
    moveInv ρ τ c Δ μ (sheetReflect 0 p) = sheetReflect 0 (moveInv ρ τ c Δ μ p) := h.inv_eq ((e _).trans (congrArg _ (h.map_inv p)))
end

/-- A map of the plane that commutes with the reflection defines a map of the cylinder that commutes with it. -/
theorem SheetMap.cylinderMap_reflect {ι : Type*} {α : ℝ≥0} {C a S r : ℝ} {τ c τ' c' m : ι → ℝ} {Φ : Pl → Pl} (h : SheetMap α C a S r τ c τ' c' m Φ) (e : ∀ p, Φ (sheetReflect 0 p) = sheetReflect 0 (Φ p)) (p : FilledCylinder a) :
    cylinderMap a Φ (cylReflect 0 p) = cylReflect 0 (cylinderMap a Φ p) := by
  have hx : a ≤ ((p.1.val, Real.Angle.toReal p.2) : Pl).1 := p.1.2
  have hp : p = sheetJetPoint a (p.1.val, Real.Angle.toReal p.2) := Prod.ext (Subtype.ext (sheetJetPoint_fst hx).symm) (Real.Angle.coe_toReal p.2).symm
  conv_lhs => rw [hp]
  rw [← sheetJetPoint_reflect, h.cylinderMap_apply (x := sheetReflect 0 (p.1.val, Real.Angle.toReal p.2)) hx, e, sheetJetPoint_reflect]
  rfl

section
variable {γ b : ℕ} [NeZero γ] [NeZero b]

/-- The reflection of the centres. -/
def centreReflect (γ b : ℕ) [NeZero γ] [NeZero b] : Fin γ ⊕ Fin b ≃ Fin γ ⊕ Fin b where
  toFun := Sum.map (negIndex γ) (negIndex b)
  invFun := Sum.map (negIndex γ) (negIndex b)
  left_inv := by rintro (i | j) <;> simp [negIndex_negIndex]
  right_inv := by rintro (i | j) <;> simp [negIndex_negIndex]

/-- Two small numbers that are opposite modulo `2 π` are opposite. -/
theorem eq_neg_of_coe {x y : ℝ} (h : (x : Circ) = -(y : Circ)) (hx : |x| < 1) (hy : |y| < 1) : x = -y := by
  rw [← AddCircle.coe_neg] at h
  obtain ⟨n, hn⟩ := (QuotientAddGroup.eq_iff_sub_mem.mp h : x - -y ∈ AddSubgroup.zmultiples (2 * Real.pi))
  have hn : (n : ℝ) * (2 * Real.pi) = x - -y := by simpa using hn
  have p3 := Real.pi_gt_three
  obtain ⟨x1, x2⟩ := abs_lt.mp hx
  obtain ⟨y1, y2⟩ := abs_lt.mp hy
  have n1 : (n : ℝ) < 1 := by by_contra k; nlinarith [not_lt.mp k]
  have n2 : (-1 : ℝ) < n := by by_contra k; nlinarith [not_lt.mp k]
  have n0 : n = 0 := by
    have a : n < 1 := by exact_mod_cast n1
    have b : -1 < n := by exact_mod_cast n2
    omega
  rw [n0, Int.cast_zero, zero_mul] at hn
  linarith

/-- **The shifts of the centres of the doublings are symmetric.** -/
theorem forceShift_reflected {d : ℝ} {F : IndependentDoublingForces γ b} {z₀ z : AdmissibleCriticalDoublingCoordinates γ b d} (hz₀ : z₀.val = input γ b (branchRadius γ b) d 0) (hz : z.val = input γ b (branchRadius γ b) d F)
    (small : ∀ e, ‖forceShift γ b d F e‖ < 1) (e : Fin γ ⊕ Fin b) : forceShift γ b d F (centreReflect γ b e) = ((forceShift γ b d F e).1, -(forceShift γ b d F e).2) := by
  obtain ⟨-, a2, a3, -, a5, -⟩ := z₀.property.2.1.2.2.1
  obtain ⟨-, b2, b3, -, b5, -⟩ := z.property.2.1.2.2.1
  rw [hz₀] at a2 a3 a5
  rw [hz] at b2 b3 b5
  have s2 (e) : |(forceShift γ b d F e).2| < 1 := (norm_snd_le (forceShift γ b d F e)).trans_lt (small e)
  match e with
  | .inl i =>
    refine Prod.ext ?_ (eq_neg_of_coe ?_ (s2 _) (s2 _))
    · change doublingOffset _ (residue γ (negIndex γ i)) - doublingOffset _ (residue γ (negIndex γ i)) = doublingOffset _ (residue γ i) - doublingOffset _ (residue γ i)
      rw [residue_negIndex, a2, b2]
    · change ((doublingAngle _ (residue γ (negIndex γ i)) - doublingAngle _ (residue γ (negIndex γ i)) : ℝ) : Circ) = -((doublingAngle _ (residue γ i) - doublingAngle _ (residue γ i) : ℝ) : Circ)
      rw [residue_negIndex, AddCircle.coe_sub, AddCircle.coe_sub, a3, b3]
      abel
  | .inr j =>
    refine Prod.ext rfl (eq_neg_of_coe ?_ (s2 _) (s2 _))
    change ((doublingBoundaryAngle _ (residue b (negIndex b j)) - doublingBoundaryAngle _ (residue b (negIndex b j)) : ℝ) : Circ) = -((doublingBoundaryAngle _ (residue b j) - doublingBoundaryAngle _ (residue b j) : ℝ) : Circ)
    rw [residue_negIndex, AddCircle.coe_sub, AddCircle.coe_sub, a5, b5]
    abel

/-- **The inverse of the identification of the sheets of the doublings commutes with the reflection.** -/
theorem doubling_moveInv_reflect (γ b : ℕ) [NeZero γ] [NeZero b] : ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ (hd : 0 < d) (hd1 : d ≤ 1 / 2) (F : IndependentDoublingForces γ b), ‖F‖ ≤ d ^ 2 →
    ∀ z₀ z : AdmissibleCriticalDoublingCoordinates γ b d, z₀.val = input γ b (branchRadius γ b) d 0 → z.val = input γ b (branchRadius γ b) d F →
      ∀ (κ : Fin γ ⊕ Fin b → ℝ) (G : (Fin γ ⊕ Fin b → ℝ) ≃L[ℝ] (Fin γ ⊕ Fin b → ℝ)) (p : Pl),
      let m := doublingSheetMarks z₀ κ G
      let Φ := moveInv (moveRadius γ b) (sheetTau m.tF) (mixAngle m.θF m.θH) (forceShift γ b d F) (heightDilation (sheetTau m.tF) (forceShift γ b d F))
      Φ (sheetReflect 0 p) = sheetReflect 0 (Φ p) := by
  obtain ⟨D, -, -, hD, shifts⟩ := (force_shifts_small γ b).choose_spec
  change ∀ᶠ d : ℝ in 𝓝[>] 0, _ at shifts
  have lim : Tendsto (fun d : ℝ => D * d ^ 2) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun d : ℝ => D * d ^ 2) (𝓝 0) (𝓝 (D * 0 ^ 2)) := Continuous.tendsto (by fun_prop) 0
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  filter_upwards [shifts, lim.eventually_lt_const one_pos] with d shifts small hd hd1 F hF z₀ z hz₀ hz κ G p
  intro m Φ
  obtain ⟨-, -, sm, bd⟩ := shifts F hF z₀ hz₀ _ _ (matched_marks (referenceData γ b d z₀))
  have sh (e) : ‖forceShift γ b d F e‖ < 1 := ((bd e).1.trans (mul_le_mul_of_nonneg_left hF hD.le)).trans_lt small
  have r := doubling_sheet_reflection hd hd1 1 0 z₀ κ G
  have hτ (j) : sheetTau m.tF (centreReflect γ b j) = sheetTau m.tF j := by
    match j with
    | .inl i => exact congrArg Subtype.val (r.height i)
    | .inr j => rfl
  have hc (j) : (mixAngle m.θF m.θH (centreReflect γ b j) : Circ) = ((0 - mixAngle m.θF m.θH j : ℝ) : Circ) := by
    match j with
    | .inl i => exact r.angleF i
    | .inr j => exact r.angleH j
  have hΔ := forceShift_reflected hz₀ hz sh
  have p3 := Real.pi_gt_three
  have r1 : moveRadius γ b ≤ 1 / 4 := moveRadius_le γ b
  have r2 : 2 * moveRadius γ b < Real.pi := by linarith
  refine SmallMove.inv_reflect sm (moveMap_reflect (moveRadius_pos γ b) r2 (centreReflect γ b) hτ hc hΔ fun j => ?_) p
  change Real.cosh (sheetTau m.tF (centreReflect γ b j)) / Real.cosh (sheetTau m.tF (centreReflect γ b j) + (forceShift γ b d F (centreReflect γ b j)).1) - 1 = Real.cosh (sheetTau m.tF j) / Real.cosh (sheetTau m.tF j + (forceShift γ b d F j).1) - 1
  rw [hτ, hΔ]
end


end Steklov.Realization.Analytic
