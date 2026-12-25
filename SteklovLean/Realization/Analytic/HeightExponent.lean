module

public import SteklovLean.Realization.Analytic.HeightRadii
public import SteklovLean.Realization.Analytic.NeckActualOperator
public import SteklovLean.Realization.Analytic.SheetHeightSpace

@[expose] public section

/-! **prop:projected, continuity in the force: the spaces of a larger exponent lie in those of a smaller one.** A source, a neck height or a sheet height of exponent `β` and weight `δ'` is one of every exponent `α ≤ β` and weight `δ ≤ δ'`, with the
same values; the norm grows by a constant and, on a sheet, by a power of the inverse radii of the annuli, which may be different for the two exponents. -/
noncomputable section
open scoped NNReal Topology
open Set Filter
namespace Steklov.Realization.Analytic
open Holder Neck Interface
set_option autoImplicit false
local instance localInstance_d21146a5_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

theorem holder_lower {x M D α β : ℝ} (hD : 0 ≤ D) (hα : 0 ≤ α) (hαβ : α ≤ β) (hM : 0 ≤ M) (h : |x| ≤ M * D ^ β) (h' : |x| ≤ 2 * M) : |x| ≤ 2 * M * D ^ α := by
  rcases le_total D 1 with d | d
  · refine h.trans ?_
    have h1 : D ^ β ≤ D ^ α := by
      rcases hD.eq_or_lt with rfl | hD
      · rcases hα.eq_or_lt with rfl | hα
        · rw [Real.rpow_zero]; exact Real.rpow_le_one le_rfl zero_le_one hαβ
        · rw [Real.zero_rpow hα.ne', Real.zero_rpow (hα.trans_le hαβ).ne']
      · exact Real.rpow_le_rpow_of_exponent_ge hD d hαβ
    have h2 : 0 ≤ D ^ α := by positivity
    nlinarith
  · exact h'.trans (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow d hα))

section source
variable {X : Type*} [MetricSpace X] {α β : ℝ≥0}

/-- A source of exponent `β` as a source of exponent `α ≤ β`. -/
def lowerSource (h : α ≤ β) (f : Source X β) : Source X α := ofBounded (values f) (2 * ‖f‖) fun x y =>
  holder_lower dist_nonneg α.coe_nonneg (NNReal.coe_le_coe.mpr h) (norm_nonneg f) (values_holder_bound f x y) ((abs_sub _ _).trans (by linarith [abs_values_le_norm f x, abs_values_le_norm f y]))

theorem values_lowerSource (h : α ≤ β) (f : Source X β) : values (lowerSource h f) = values f := rfl

theorem norm_lowerSource_le (h : α ≤ β) (f : Source X β) : ‖lowerSource h f‖ ≤ 2 * ‖f‖ := by
  have n := norm_nonneg f
  rw [norm_source_eq]
  refine max_le ((BoundedContinuousFunction.norm_le (by positivity)).mpr fun x => (abs_values_le_norm f x).trans (by linarith)) ((BoundedContinuousFunction.norm_le (by positivity)).mpr fun p => ?_)
  have hd : 0 < dist p.1.1 p.1.2 ^ (α : ℝ) := Real.rpow_pos_of_pos (dist_pos.mpr p.property) _
  rw [quotient_eq, Real.norm_eq_abs, abs_div, abs_of_pos hd, div_le_iff₀ hd]
  exact holder_lower dist_nonneg α.coe_nonneg (NNReal.coe_le_coe.mpr h) n (values_holder_bound f _ _) ((abs_sub _ _).trans (by have a := abs_values_le_norm f p.1.1; have b := abs_values_le_norm f p.1.2; rw [values_lowerSource]; linarith))
end source

section neck
variable {S : ℝ} {α β : ℝ≥0}

/-- A neck height of exponent `β` as one of exponent `α ≤ β`. -/
def lowerJet (hS : 0 ≤ S) (h : α ≤ β) (U : NeckC2HolderJet hS β) : NeckC2HolderJet hS α :=
  ⟨(lowerSource h U.val.1, lowerSource h U.val.2.1, lowerSource h U.val.2.2.1, lowerSource h U.val.2.2.2.1, lowerSource h U.val.2.2.2.2.1, lowerSource h U.val.2.2.2.2.2), by
    have r (a b : Source (AngularCylinder S) β) (k : (a, b) ∈ neckRadialCompatibleSubmodule hS β) : (lowerSource h a, lowerSource h b) ∈ neckRadialCompatibleSubmodule hS α :=
      (mem_neckRadialCompatibleSubmodule_iff hS _).mpr fun θ x y => (mem_neckRadialCompatibleSubmodule_iff hS _).mp k θ x y
    have t (a b : Source (AngularCylinder S) β) (k : (a, b) ∈ neckAngularCompatibleSubmodule S β) : (lowerSource h a, lowerSource h b) ∈ neckAngularCompatibleSubmodule S α :=
      (mem_neckAngularCompatibleSubmodule_iff S _).mpr fun x θ => (mem_neckAngularCompatibleSubmodule_iff S _).mp k x θ
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := (mem_neckC2JetSubmodule_iff hS U.val).mp U.property
    exact (mem_neckC2JetSubmodule_iff hS _).mpr ⟨r _ _ h1, r _ _ h2, r _ _ h3, t _ _ h4, t _ _ h5, t _ _ h6⟩⟩

theorem heightJet_lowerJet (hS : 0 ≤ S) (h : α ≤ β) (U : NeckC2HolderJet hS β) : Jets.heightJet hS (lowerJet hS h U) = Jets.heightJet hS U := by
  funext m q
  fin_cases m <;> rfl

theorem norm_lowerJet_le (hS : 0 ≤ S) (h : α ≤ β) (U : NeckC2HolderJet hS β) : ‖lowerJet hS h U‖ ≤ 2 * ‖U‖ := by
  have k (m : Fin 6) : 2 * ‖neckC2CoordinateLinear S β m U.val‖ ≤ 2 * ‖U‖ := mul_le_mul_of_nonneg_left (norm_neckC2CoordinateLinear_le S β m U.val) (by norm_num)
  have l (f : Source (AngularCylinder S) β) := norm_lowerSource_le h f
  exact norm_prod_le_iff.mpr ⟨(l _).trans (k 0), norm_prod_le_iff.mpr ⟨(l _).trans (k 1), norm_prod_le_iff.mpr ⟨(l _).trans (k 2), norm_prod_le_iff.mpr ⟨(l _).trans (k 3), norm_prod_le_iff.mpr ⟨(l _).trans (k 4), (l _).trans (k 5)⟩⟩⟩⟩⟩

/-- The same for a half neck. -/
def lowerHalfJet (hS : 0 < S) (h : α ≤ β) (U : neckAngularInvariantJetSubmodule hS.le β) : neckAngularInvariantJetSubmodule hS.le α :=
  ⟨lowerJet hS.le h U.val, (mem_neckAngularInvariantJetSubmodule_iff hS.le α _).mpr (neckC2HolderJet_ext_value hS _ _ fun p => by
    have := (mem_neckAngularInvariantJetSubmodule_iff hS.le β _).mp U.property
    exact congrArg (fun V : NeckC2HolderJet hS.le β => values V.val.1 p) this)⟩
end neck

section patch
variable {α β : ℝ≥0} {D : Set (ℝ × ℝ)} {g : ℝ × ℝ → ℝ} {M : ℝ}

theorem PatchC2Bound.exponent (hαβ : α ≤ β) (hM : 0 ≤ M) (h : PatchC2Bound β D g M) : PatchC2Bound α D g (2 * M) := by
  obtain ⟨G, hG, h1, h2⟩ := h
  exact ⟨G, hG, fun z hz i => (h1 z hz i).trans (by linarith), fun i hi z hz w hw => holder_lower dist_nonneg α.coe_nonneg (NNReal.coe_le_coe.mpr hαβ) hM (h2 i hi z hz w hw)
    ((abs_sub _ _).trans (by linarith [h1 z hz i, h1 w hw i]))⟩

/-- The factor `e^{-κ t}`, `0 ≤ κ ≤ 1`, on a convex set where `t ≥ 0`. -/
theorem PatchC2Bound.exp_mul (hα1 : (α : ℝ) ≤ 1) (hM : 0 ≤ M) (hD : Convex ℝ D) (hD0 : ∀ z ∈ D, 0 ≤ z.1) {κ : ℝ} (h0 : 0 ≤ κ) (h1 : κ ≤ 1) (h : PatchC2Bound α D g M) :
    PatchC2Bound α D (fun z => Real.exp (-κ * z.1) * g z) (24 * M) := by
  obtain ⟨G, ⟨g0, g1, g2, g3⟩, b, c⟩ := h.full hα1 hD hM
  let e : ℝ × ℝ → ℝ := fun z => Real.exp (-κ * z.1)
  have e0 (z) : 0 < e z := Real.exp_pos _
  have e1 (z) (hz : z ∈ D) : e z ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [mul_nonneg h0 (hD0 z hz)])
  have de (z : ℝ × ℝ) : HasFDerivAt e (realCoordinateDifferential (-κ * e z) 0) z := by
    have q : HasDerivAt (fun t : ℝ => Real.exp (-κ * t)) (Real.exp (-κ * z.1) * (-κ * 1)) z.1 := ((hasDerivAt_id z.1).const_mul (-κ)).exp
    refine (q.comp_hasFDerivAt z hasFDerivAt_fst).congr_fderiv ?_
    ext <;> simp [realCoordinateDifferential, e, mul_comm]
  have el (z) (hz : z ∈ D) (w) (hw : w ∈ D) : |e z - e w| ≤ 2 * dist z w ^ (α : ℝ) := by
    have a1 : |e z - e w| ≤ 1 := abs_le.mpr ⟨by linarith [e0 z, e1 w hw], by linarith [e0 w, e1 z hz]⟩
    have a2 : |e z - e w| ≤ 2 * 1 * dist z w :=
      abs_sub_le_of_partials hD (fun z _ => (de z).hasFDerivWithinAt) (fun z hz => by rw [abs_mul, abs_neg, abs_of_nonneg h0, abs_of_pos (e0 z)]; nlinarith [e0 z, e1 z hz]) (fun z _ => by simp) hz hw
    rcases le_total (dist z w) 1 with d | d
    · have := Real.rpow_le_rpow_of_exponent_ge' dist_nonneg d α.coe_nonneg hα1
      rw [Real.rpow_one] at this
      linarith
    · linarith [Real.one_le_rpow d α.coe_nonneg]
  have pr {k : ℝ × ℝ → ℝ} {p q : ℝ} {z} (hk : HasFDerivWithinAt k (realCoordinateDifferential p q) D z) : HasFDerivWithinAt (fun z => e z * k z) (realCoordinateDifferential (e z * (p - κ * k z)) (e z * q)) D z :=
    ((de z).hasFDerivWithinAt.mul hk).congr_fderiv (by ext <;> simp [realCoordinateDifferential]; ring)
  have ad {k k' : ℝ × ℝ → ℝ} {p q p' q' : ℝ} {z} (hk : HasFDerivWithinAt k (realCoordinateDifferential p q) D z) (hk' : HasFDerivWithinAt k' (realCoordinateDifferential p' q') D z) :
      HasFDerivWithinAt (fun z => k z - κ * k' z) (realCoordinateDifferential (p - κ * p') (q - κ * q')) D z :=
    (hk.sub (hk'.const_mul κ)).congr_fderiv (by ext <;> simp [realCoordinateDifferential])
  let H : Fin 6 → ℝ × ℝ → ℝ := ![G 0, fun z => G 1 z - κ * G 0 z, G 2, fun z => (G 3 z - κ * G 1 z) - κ * (G 1 z - κ * G 0 z), fun z => G 4 z - κ * G 2 z, G 5]
  have co {x y A B : ℝ} (hx : |x| ≤ A) (hy : |y| ≤ B) : |x - κ * y| ≤ A + B := by
    refine (abs_sub _ _).trans (add_le_add hx ?_)
    rw [abs_mul, abs_of_nonneg h0]
    nlinarith [abs_nonneg y]
  have Hb (i) (z) (hz : z ∈ D) : |H i z| ≤ 8 * M := by
    have q (i) := b z hz i
    fin_cases i
    · exact (q 0).trans (by linarith)
    · exact (co (q 1) (q 0)).trans (by linarith)
    · exact (q 2).trans (by linarith)
    · exact (co (co (q 3) (q 1)) (co (q 1) (q 0))).trans (by linarith)
    · exact (co (q 4) (q 2)).trans (by linarith)
    · exact (q 5).trans (by linarith)
  have Hc (i) (z) (hz : z ∈ D) (w) (hw : w ∈ D) : |H i z - H i w| ≤ 8 * M * dist z w ^ (α : ℝ) := by
    have q (i) := c i z hz w hw
    have n : 0 ≤ M * dist z w ^ (α : ℝ) := by positivity
    have co' {x y x' y' A B : ℝ} (hx : |x - x'| ≤ A) (hy : |y - y'| ≤ B) : |(x - κ * y) - (x' - κ * y')| ≤ A + B := by
      rw [show (x - κ * y) - (x' - κ * y') = (x - x') - κ * (y - y') by ring]; exact co hx hy
    fin_cases i
    · exact (q 0).trans (by linarith)
    · exact (co' (q 1) (q 0)).trans (by linarith)
    · exact (q 2).trans (by linarith)
    · exact (co' (co' (q 3) (q 1)) (co' (q 1) (q 0))).trans (by linarith)
    · exact (co' (q 4) (q 2)).trans (by linarith)
    · exact (q 5).trans (by linarith)
  refine ⟨fun i z => e z * H i z, ⟨fun z hz => congrArg (e z * ·) (g0 z hz), fun z hz => pr (g1 z hz), fun z hz => pr (ad (g2 z hz) (g1 z hz)), fun z hz => pr (g3 z hz)⟩, fun z hz i => ?_, fun i _ z hz w hw => ?_⟩
  · change |e z * H i z| ≤ _
    rw [abs_mul, abs_of_pos (e0 z)]
    nlinarith [Hb i z hz, e1 z hz, abs_nonneg (H i z), e0 z]
  · change |e z * H i z - e w * H i w| ≤ _
    rw [show e z * H i z - e w * H i w = (e z - e w) * H i z + e w * (H i z - H i w) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos (e0 w)]
    have n : 0 ≤ dist z w ^ (α : ℝ) := by positivity
    have a1 := mul_le_mul (el z hz w hw) (Hb i z hz) (abs_nonneg _) (by positivity)
    have a2 := mul_le_mul (e1 w hw) (Hc i z hz w hw) (abs_nonneg _) zero_le_one
    linarith

variable {ι : Type*} {δ δ' a S : ℝ} {τ c Sh κ : ι → ℝ} {u : ℝ × ℝ → ℝ}

theorem SheetHeightBound.exponent (hαβ : α ≤ β) (hα1 : (α : ℝ) ≤ 1) (hM : 0 ≤ M) (hS : 0 ≤ S) (hδ : 0 ≤ δ) (hδδ : δ ≤ δ') (hδ1 : δ' ≤ 1) (h : SheetHeightBound β δ' a τ c Sh κ S u M) : SheetHeightBound α δ a τ c Sh κ S u (48 * M) := by
  obtain ⟨h1, h2, l, w, h3, h4, h5⟩ := h
  refine ⟨fun j => ((h1 j).exponent hαβ hM).mono (by linarith), (h2.exponent hαβ hM).mono (by linarith), l, fun z => Real.exp (-(δ' - δ) * z.1) * w z, by linarith, fun p hp => ?_, ?_⟩
  · rw [h4 p hp, ← mul_assoc, ← Real.exp_add]
    congr 3
    ring
  · exact ((h5.exponent hαβ hM).exp_mul hα1 (by positivity) (convex_halfSpace_ge (f := fun z : ℝ × ℝ => z.1) ⟨fun _ _ => rfl, fun _ _ => rfl⟩ S) (fun z hz => hS.trans hz) (by linarith) (by linarith)).mono (by linarith)
end patch

namespace SheetHeightData
/-- **A sheet height of exponent `β` and weight `δ'` as one of exponent `α` and weight `δ`**, the norm taken with other radii; the values are the same. -/
theorem exists_lower {T : ReferenceSheet} (κ' : Fin T.γ ⊕ Fin T.β → ℝ) (G' : (Fin T.γ ⊕ Fin T.β → ℝ) ≃L[ℝ] (Fin T.γ ⊕ Fin T.β → ℝ)) {R : ℝ} (hR : 0 < R) {α β : ℝ≥0} {δ δ' K : ℝ} (hα : 0 < (α : ℝ)) (hαβ : α ≤ β) (hβ : (β : ℝ) ≤ 1) (hδ : 0 ≤ δ) (hδδ : δ ≤ δ') (hδ1 : δ' ≤ 1) (hK : 1 ≤ K)
    (hP : SheetPieces (filledDoublingA T.d) (filledDoublingT T.d + 12) (sheetTau T.tF) (mixAngle T.θF T.θH) (sheetHole R T.tF) T.κ)
    (hP' : SheetPieces (filledDoublingA T.d) (filledDoublingT T.d + 12) (sheetTau T.tF) (mixAngle T.θF T.θH) (sheetHole R T.tF) κ') (hκ : ∀ j, 1 / K ≤ T.κ j) (hκ' : ∀ j, 1 / K ≤ κ' j) (hS : 0 ≤ filledDoublingT T.d + 12)
    (u : (SheetHeightData.mk T R hR β δ').Space) :
    ∃ v : (SheetHeightData.mk { T with κ := κ', G := G' } R hR α δ).Space, (SheetHeightData.mk { T with κ := κ', G := G' } R hR α δ).toFun v = (SheetHeightData.mk T R hR β δ').toFun u ∧ ‖v‖ ≤ 26738688000 * K ^ 4 * (48 * (2 * ‖u‖)) := by
  have hα1 : (α : ℝ) ≤ 1 := (NNReal.coe_le_coe.mpr hαβ).trans hβ
  let H := SheetHeightData.mk T R hR β δ'
  let H' := SheetHeightData.mk { T with κ := κ', G := G' } R hR α δ
  have iu : H.IsHeight (H.toFun u) := H.isHeight u
  have iu' : H'.IsHeight (H.toFun u) := ⟨iu.off, iu.periodic, iu.regular, iu.neumann⟩
  have key {M : ℝ} (hM : 0 ≤ M) (hb : H.Bound (H.toFun u) M) : H'.Bound (H.toFun u) (26738688000 * K ^ 4 * (48 * M)) :=
    IsSheetHeight.change_radii hα hα1 (by positivity) hK hP hP' hκ hκ' ⟨fun p hp => (iu.regular p ⟨hp.1.le, hp.2⟩).interior hp.1, iu.periodic, SheetHeightBound.exponent hαβ hα1 hM hS hδ hδδ hδ1 hb⟩
      (fun p hp hj => (iu.regular p ⟨hp, hj⟩).value) hS hδ (hδδ.trans hδ1)
  rcases (norm_nonneg u).eq_or_lt with n | n
  · have : u = 0 := norm_eq_zero.mp n.symm
    subst this
    refine ⟨0, by rw [map_zero, map_zero], ?_⟩
    rw [norm_zero]; positivity
  · have hb := key (by positivity) (H.bound_of_lt (show ‖u‖ < 2 * ‖u‖ by linarith))
    exact ⟨H'.ofFun _ (by positivity) iu' hb, rfl, H'.norm_le (by positivity) hb⟩
end SheetHeightData


end Steklov.Realization.Analytic
