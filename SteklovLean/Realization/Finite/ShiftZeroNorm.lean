module

public import SteklovLean.Realization.Finite.ScaledFieldDerivativeBounds
public import SteklovLean.Realization.Finite.ScaledTopJetIncrement
public import SteklovLean.Realization.Finite.ShiftMixedIncrement

@[expose] public section

/-! The zero-order scaled norm of a variable shifted increment. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set
open scoped ENNReal
namespace SteklovLean.Realization.Finite
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Assemble a zero-order scaled norm from actual pointwise estimates. -/
theorem scaledHolder_zero_bound
    {S : Set E} {f : E → F} {a r A B : ℝ}
    (ha : 0 < a) (ha1 : a < 1) (hr : 0 < r)
    (hf : ContinuousOn f S) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hv : ∀ x ∈ S, ‖f x‖ ≤ A)
    (hh : ∀ x ∈ S, ∀ y ∈ S, ‖f x-f y‖ ≤ B * (‖x-y‖/r)^a) :
    ScaledHolder.MemScaledHolder S 0 a r f ∧
      ScaledHolder.scaledHolderNorm S 0 a r f ≤ A+B := by
  have hsup : ScaledHolder.eSupNormOn S f ≤ ENNReal.ofReal A := by
    apply iSup_le
    intro x
    exact ENNReal.ofReal_le_ofReal (hv x x.property)
  have hholder : ScaledHolder.eHolderSeminormOn S a f ≤ ENNReal.ofReal (B / r^a) := by
    apply iSup_le
    intro x
    apply iSup_le
    intro y
    apply ENNReal.ofReal_le_ofReal
    by_cases he : (x:E) = y
    · have he' : x = y := Subtype.ext he
      subst y
      simp only [sub_self, norm_zero, zero_div]
      positivity
    have hp : 0 < dist (x:E) y ^ a := Real.rpow_pos_of_pos (dist_pos.mpr he) _
    apply (div_le_iff₀ hp).2
    calc
      _ ≤ B * (‖(x:E)-y‖/r)^a := hh x x.property y y.property
      _ = _ := by rw [Real.div_rpow (norm_nonneg _) hr.le, dist_eq_norm]; ring
  have heq : ENNReal.ofReal (r^a) * ENNReal.ofReal (B/r^a) = ENNReal.ofReal B := by
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _)]
    congr 1
    field_simp
  have hb : ScaledHolder.eScaledHolderNorm S 0 a r f ≤ ENNReal.ofReal (A+B) := by
    rw [ScaledHolder.eScaledHolderNorm_zero_order, ENNReal.ofReal_add hA hB, ← heq]
    exact add_le_add hsup (mul_le_mul' le_rfl hholder)
  have hm : ScaledHolder.MemScaledHolder S 0 a r f := by
    refine ⟨ha,ha1,hr,?_,lt_of_le_of_lt hb ENNReal.ofReal_lt_top⟩
    simpa only [Nat.cast_zero, contDiffOn_zero] using hf
  exact ⟨hm, by simpa only [ScaledHolder.scaledHolderNorm, ENNReal.toReal_ofReal (add_nonneg hA hB)]
    using ENNReal.toReal_mono ENNReal.ofReal_ne_top hb⟩

/-- The original order-one field norm controls the full zero-order
scaled norm of its actual variable-shift increment. -/
theorem scaled_field_shift_zero_norm
    {S T : Set E} (hc : Convex ℝ T) (ho : IsOpen T)
    {u : E → F} (d : E → E) {a r ε η : ℝ}
    (hu : ScaledHolder.MemScaledHolder T 1 a r u)
    (hn : ScaledHolder.scaledHolderNorm T 1 a r u ≤ ε)
    (he : 0 ≤ ε) (hη : 0 ≤ η)
    (hdc : ContinuousOn d S)
    (hd : ∀ x ∈ S, ‖d x‖ ≤ η*r)
    (hl : ∀ x ∈ S, ∀ y ∈ S, ‖d x-d y‖ ≤ η*‖x-y‖)
    (hb : S ⊆ T) (hs : ∀ x ∈ S, ∀ y ∈ S, x+d y ∈ T)
    (hdiam : ∀ x ∈ S, ∀ y ∈ S, ‖x-y‖ ≤ 2*r) :
    ScaledHolder.MemScaledHolder S 0 a r (fun x => u (x+d x)-u x) ∧
      ScaledHolder.scaledHolderNorm S 0 a r (fun x => u (x+d x)-u x) ≤
        (2+(2:ℝ)^(1-a))*ε*η := by
  have hr := hu.2.2.1
  have hdif : DifferentiableOn ℝ u T := hu.2.2.2.1.differentiableOn (by norm_num)
  have hdiff (z : E) (hz : z ∈ T) : DifferentiableAt ℝ u z :=
    (hdif z hz).differentiableAt (ho.mem_nhds hz)
  have hm := scaled_field_fderiv_bound ho
    (show ScaledHolder.MemScaledHolder T (0+1) a r u from hu) hn
  have hv (x) (hx : x ∈ S) : ‖u (x+d x)-u x‖ ≤ ε*η := by
    have h := hc.norm_image_sub_le_of_norm_fderiv_le hdiff hm (hb hx) (hs x hx x hx)
    calc
      _ ≤ (ε/r)*‖(x+d x)-x‖ := h
      _ ≤ (ε/r)*(η*r) := by rw [add_sub_cancel_left]; gcongr; exact hd x hx
      _ = _ := by field_simp
  have hpow (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 2*r) :
      t/r ≤ (2:ℝ)^(1-a)*(t/r)^a := by
    by_cases hz : t = 0
    · subst t
      simp [Real.zero_rpow hu.1.ne']
    have hp : 0 < t/r := div_pos (lt_of_le_of_ne ht (Ne.symm hz)) hr
    calc
      t/r = (t/r)^(1-a)*(t/r)^a := by rw [← Real.rpow_add hp]; simp
      _ ≤ (2:ℝ)^(1-a)*(t/r)^a := by
        exact mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow (div_nonneg ht hr.le) ((div_le_iff₀ hr).2 ht') (by linarith [hu.2.1]))
          (Real.rpow_nonneg (div_nonneg ht hr.le) _)
  have hh (x) (hx : x ∈ S) (y) (hy : y ∈ S) :
      ‖(u (x+d x)-u x)-(u (y+d y)-u y)‖ ≤
        ((1+(2:ℝ)^(1-a))*ε*η)*(‖x-y‖/r)^a := by
    have h := norm_variable_translation_increment_sub_le hc ho u hdif d hm
      (by
        intro z hz w hw
        have hh := scaled_field_top_jet_increment ho hu hn hz hw
        have heq : ‖iteratedFDeriv ℝ 1 u z - iteratedFDeriv ℝ 1 u w‖ =
            ‖fderiv ℝ u z - fderiv ℝ u w‖ := by
          have he' (t : E) : (continuousMultilinearCurryFin1 ℝ E F)
              (iteratedFDeriv ℝ 1 u t) = fderiv ℝ u t := by
            ext v
            simp only [continuousMultilinearCurryFin1_apply, iteratedFDeriv_one_apply,
              Fin.snoc_zero]
          rw [← (continuousMultilinearCurryFin1 ℝ E F).norm_map
            (iteratedFDeriv ℝ 1 u z - iteratedFDeriv ℝ 1 u w),
            (continuousMultilinearCurryFin1 ℝ E F).map_sub, he', he']
        rw [heq] at hh
        simpa only [Nat.cast_one] using hh) hb hs x y hx hy
    calc
      _ ≤ (ε/r)*‖d x-d y‖ + (ε/r^((1:ℝ)+a))*‖x-y‖^a*‖d y‖ := by
        simpa only [Nat.cast_one] using h
      _ ≤ (ε/r)*(η*‖x-y‖) + (ε/r^((1:ℝ)+a))*‖x-y‖^a*(η*r) := by
        gcongr
        · exact hl x hx y hy
        · exact hd y hy
      _ = (ε*η)*(‖x-y‖/r) + (ε*η)*(‖x-y‖/r)^a := by
        rw [Real.rpow_add hr, Real.rpow_one, Real.div_rpow (norm_nonneg _) hr.le]
        field_simp
      _ ≤ _ := by
        have h := mul_le_mul_of_nonneg_left (hpow _ (norm_nonneg _) (hdiam x hx y hy))
          (mul_nonneg he hη)
        nlinarith only [h]
  have hcont : ContinuousOn (fun x => u (x+d x)-u x) S := by
    exact (hu.2.2.2.1.continuousOn.comp (continuousOn_id.add hdc)
      (fun x hx => hs x hx x hx)).sub (hu.2.2.2.1.continuousOn.mono hb)
  obtain ⟨hm',hn'⟩ := scaledHolder_zero_bound hu.1 hu.2.1 hr hcont
    (mul_nonneg he hη) (show 0 ≤ (1+(2:ℝ)^(1-a))*ε*η by positivity) hv hh
  exact ⟨hm', hn'.trans_eq (by ring)⟩

end SteklovLean.Realization.Finite


