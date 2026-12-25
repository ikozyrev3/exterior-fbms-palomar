module

public import SteklovLean.Realization.Finite.ShiftAllOrders
public import SteklovLean.Realization.Finite.ShiftCompositionTermGeneral
public import SteklovLean.Realization.Finite.ShiftNormStep
public import SteklovLean.Realization.Finite.ShiftZeroNorm

@[expose] public section

/-! Induction on the full scaled order of a variable-shift increment. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
open Set
open scoped NNReal
namespace SteklovLean.Realization.Finite

/-- Norm reduction on a bounded convex open patch. -/
theorem scaledHolder_open_lower
    {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {S : Set E} (hc : Convex ℝ S) (ho : IsOpen S)
    {k j : ℕ} {a r : ℝ} {u : E → F}
    (hu : ScaledHolder.MemScaledHolder S k a r u) (hj : j ≤ k)
    (hd : ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ 2*r) :
    ScaledHolder.MemScaledHolder S j a r u ∧
    ScaledHolder.scaledHolderNorm S j a r u ≤ 3 * ScaledHolder.scaledHolderNorm S k a r u := by
  by_cases he : j = k
  · subst j
    exact ⟨hu, by have h := ScaledHolder.scaledHolderNorm_nonneg S k a r u; linarith⟩
  have hlt : j < k := lt_of_le_of_ne hj he
  exact ⟨hu.of_order_le hj hc ho.uniqueDiffOn (by linarith [hu.2.2.1]) hd,
    hu.norm_lower_order_le_three hlt hc ho.uniqueDiffOn hd⟩

/-- Uniform full-order bound for a variable shift. The hypotheses on the
inner map and displacement derivative are original scaled norms on the
source. They can be supplied by geometric chart estimates. -/
theorem scaled_field_shift_all_orders
    (k : ℕ) (a M : ℝ) (K : ℝ≥0) (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [NormedAddCommGroup F] [NormedSpace ℝ F]
      {S T : Set E} (u : E → F) (d : E → E) {r ε η : ℝ},
      Convex ℝ S → IsOpen S → Convex ℝ T → IsOpen T →
      ScaledHolder.MemScaledHolder T (k+1) a r u →
      ScaledHolder.scaledHolderNorm T (k+1) a r u ≤ ε →
      0 ≤ ε → 0 ≤ η → η ≤ 1 →
      DifferentiableOn ℝ d S →
      (∀ x ∈ S, ‖d x‖ ≤ η*r) →
      (∀ x ∈ S, ∀ y ∈ S, ‖d x-d y‖ ≤ η*‖x-y‖) →
      (∀ j ≤ k, ScaledHolder.MemScaledHolder S j a r (fun x => x+d x) ∧
        ScaledHolder.scaledHolderNorm S j a r (fun x => x+d x) ≤ M*r) →
      LipschitzOnWith K (fun x => x+d x) S →
      (∀ j ≤ k, ScaledHolder.MemScaledHolder S j a r (fderiv ℝ d) ∧
        ScaledHolder.scaledHolderNorm S j a r (fderiv ℝ d) ≤ η) →
      S ⊆ T → (∀ x ∈ S, ∀ y ∈ S, x+d y ∈ T) →
      (∀ x ∈ S, ∀ y ∈ S, dist x y ≤ 2*r) →
      (∀ x ∈ T, ∀ y ∈ T, dist x y ≤ 2*r) →
      ScaledHolder.MemScaledHolder S k a r (fun x => u (x+d x)-u x) ∧
        ScaledHolder.scaledHolderNorm S k a r (fun x => u (x+d x)-u x) ≤ C*ε*η := by
  induction k with
  | zero =>
    refine ⟨2+(2:ℝ)^(1-a), by positivity, ?_⟩
    intro E F _ _ _ _ S T u d r ε η hS hSo hT ho hu hn he hη hη1 hd hds hdl
      hg hgL hdd hb hs hdiam hdiamT
    exact scaled_field_shift_zero_norm hT ho d hu hn he hη hd.continuousOn hds hdl hb hs
      (fun x hx y hy => by simpa only [dist_eq_norm] using hdiam x hx y hy)
  | succ k ih =>
    obtain ⟨C,hC,hind⟩ := ih
    let P := ScaledHolder.compositionConstant a k M (K:ℝ)
    have hP : 0 ≤ P := zero_le_one.trans (ScaledHolder.compositionConstant_ge_one a k hM K.coe_nonneg)
    let Q := (ScaledHolder.productConstant k : ℝ)
    have hQ : 0 ≤ Q := Nat.cast_nonneg _
    refine ⟨1+C+3*Q*P, by positivity, ?_⟩
    intro E F _ _ _ _ S T u d r ε η hS hSo hT ho hu hn he hη hη1 hd hds hdl
      hg hgL hdd hb hs hdiam hdiamT
    have hr := hu.2.2.1
    have hdiam' : ∀ x ∈ S, ∀ y ∈ S, ‖x-y‖ ≤ 2*r := by
      simpa only [dist_eq_norm] using hdiam
    obtain ⟨hU,hUN⟩ := scaled_field_derivative_norm ho
      (show ScaledHolder.MemScaledHolder T ((k+1)+1) a r u from hu) hn
    have hmap : MapsTo (fun x => x+d x) S T := fun x hx => hs x hx x hx
    have hP' : ScaledHolder.compositionConstant a k (M*r/r) (r*(K:ℝ)/r) = P := by
      dsimp [P]
      rw [mul_div_cancel_right₀ _ hr.ne', mul_div_cancel_left₀ _ hr.ne']
    have hΔ := hind (fderiv ℝ u) d hS hSo hT ho hU hUN (div_nonneg he hr.le)
      hη hη1 hd hds hdl
      (fun j hj => hg j (by omega)) hgL (fun j hj => hdd j (by omega)) hb hs hdiam hdiamT
    obtain ⟨hUk,hUkN⟩ := scaledHolder_open_lower hT ho hU (Nat.le_succ k) hdiamT
    have hUkN' : ScaledHolder.scaledHolderNorm T k a r (fderiv ℝ u) ≤ (3*ε)/r := by
      calc
        _ ≤ 3 * ScaledHolder.scaledHolderNorm T (k+1) a r (fderiv ℝ u) := hUkN
        _ ≤ 3*(ε/r) := mul_le_mul_of_nonneg_left hUN (by norm_num)
        _ = _ := by ring
    have hW := scaled_shift_chain_product_general (k := k) (r := r) (ε := 3*ε)
      (U := fderiv ℝ u) hS hSo ho hUk hUkN'
      (hg k (by omega)).1 (hg k (by omega)).2 hgL (by positivity : 0 ≤ M*r) hmap
      (hdd k (by omega)).1 (hdd k (by omega)).2 hdiam
    rw [hP'] at hW
    have hv (x) (hx : x ∈ S) : ‖u (x+d x)-u x‖ ≤ ε*η := by
      have hm := scaled_field_fderiv_bound ho
        (show ScaledHolder.MemScaledHolder T ((k+1)+1) a r u from hu) hn
      have hh := hT.norm_image_sub_le_of_norm_fderiv_le
        (fun z hz => ((hu.2.2.2.1.differentiableOn (by exact_mod_cast (show k+2 ≠ 0 by omega)) z hz)).differentiableAt
          (ho.mem_nhds hz)) hm (hb hx) (hs x hx x hx)
      calc
        _ ≤ (ε/r)*‖(x+d x)-x‖ := hh
        _ ≤ (ε/r)*(η*r) := by
          rw [add_sub_cancel_left]
          exact mul_le_mul_of_nonneg_left (hds x hx) (div_nonneg he hr.le)
        _ = _ := by field_simp
    have h := scaled_field_shift_succ_product_bound hS hSo ho u d hu.1 hu.2.1 hr
      (hu.2.2.2.1.differentiableOn (by exact_mod_cast (show k+2 ≠ 0 by omega))) hd
      hb (fun x hx => hs x hx x hx) (mul_nonneg he hη)
      (show 0 ≤ C*(ε/r)*η by positivity)
      (show 0 ≤ Q*(P*((3*ε)/r))*η by positivity) hv hΔ.1 hΔ.2 hW.1 hW.2 hdiam
    refine ⟨h.1,h.2.trans ?_⟩
    change ε*η + r*(C*(ε/r)*η + Q*(P*((3*ε)/r))*η) ≤ (1+C+3*Q*P)*ε*η
    rw [show ε*η + r*(C*(ε/r)*η + Q*(P*((3*ε)/r))*η) = (1+C+3*Q*P)*ε*η by
      field_simp; ring]

end SteklovLean.Realization.Finite


