module

public import SteklovLean.Realization.Finite.ScaledFieldShiftHolder
public import SteklovLean.Realization.Finite.ShiftNormApplication
public import SteklovLean.Realization.Finite.TaylorNormBase
public import SteklovLean.Realization.Finite.TaylorNormStep

@[expose] public section

/-! All-order Taylor norm estimates for actual variable displacements. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2800000
open Set
namespace SteklovLean.Realization.Finite

/-- The quadratic Taylor value bound in terms of original scaled norms. -/
theorem graphTaylorRemainder_scaled_value
    {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {S T : Set E} (hT : Convex ℝ T) (ht : IsOpen T)
    (f : E → F) (d : E → E) {k : ℕ} {a r ε η : ℝ}
    (hf : ScaledHolder.MemScaledHolder T (k+2) a r f)
    (hn : ScaledHolder.scaledHolderNorm T (k+2) a r f ≤ ε)
    (hη : 0 ≤ η) (hd : ∀ x ∈ S, ‖d x‖ ≤ η*r)
    (hb : S ⊆ T) (hs : ∀ x ∈ S, x+d x ∈ T) :
    ∀ x ∈ S, ‖graphTaylorRemainder f x (d x)‖ ≤ ε*η^2 := by
  have hr := hf.2.2.1
  have he : 0 ≤ ε := (ScaledHolder.scaledHolderNorm_nonneg _ _ _ _ _).trans hn
  have hk := scaled_field_fderiv_increment ht hT hf hn
  have hdif (z : E) (hz : z ∈ T) :=
    (hf.2.2.2.1.differentiableOn (by exact_mod_cast (show k+2 ≠ 0 by omega)) z hz).differentiableAt
      (ht.mem_nhds hz)
  intro x hx
  have h := convex_taylor_remainder_bound hT f hdif (by positivity : 0 ≤ ε/r^2) hk
    (hb hx) (hs x hx)
  have h' : ‖graphTaylorRemainder f x (d x)‖ ≤ (ε/r^2)*‖d x‖^2 := by
    simpa only [graphTaylorRemainder,add_sub_cancel_left] using h
  calc
    _ ≤ _ := h'
    _ ≤ (ε/r^2)*(η*r)^2 := by gcongr; exact hd x hx
    _ = _ := by field_simp

/-- Uniform quadratic Taylor bounds in all scaled orders. The supplied
lower-order displacement and identity bounds are on the same source patch. -/
theorem graphTaylorRemainder_all_norm (k : ℕ) (a I : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hI : 0 ≤ I) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [NormedAddCommGroup F] [NormedSpace ℝ F] {S T : Set E}
      (f : E → F) (d : E → E) {r ε η : ℝ},
      Convex ℝ S → IsOpen S → Convex ℝ T → IsOpen T →
      ScaledHolder.MemScaledHolder T (k+3) a r f →
      ScaledHolder.scaledHolderNorm T (k+3) a r f ≤ ε →
      (∀ j ≤ k+2, ScaledHolder.MemScaledHolder S j a r d ∧
        ScaledHolder.scaledHolderNorm S j a r d ≤ η*r) →
      (∀ j ≤ k+2, ScaledHolder.MemScaledHolder S j a r (id : E → E) ∧
        ScaledHolder.scaledHolderNorm S j a r (id : E → E) ≤ I*r) →
      0 ≤ ε → 0 ≤ η → η ≤ 1/3 →
      S ⊆ T → (∀ x ∈ S, ∀ y ∈ S, x+d y ∈ T) →
      (∀ x ∈ S, ∀ y ∈ S, dist x y ≤ 2*r) →
      (∀ x ∈ T, ∀ y ∈ T, dist x y ≤ 2*r) →
      ScaledHolder.MemScaledHolder S k a r (fun x => graphTaylorRemainder f x (d x)) ∧
        ScaledHolder.scaledHolderNorm S k a r
          (fun x => graphTaylorRemainder f x (d x)) ≤ C*ε*η^2 := by
  induction k with
  | zero =>
    refine ⟨1+2*(2:ℝ)^(1-a), by positivity, ?_⟩
    intro E F _ _ _ _ S T f d r ε η hS ho hT ht hf hn hd hi he hη hη1 hb hs hds hdt
    have hr := hf.2.2.1
    have hdiff := (hd 1 (by omega)).1.2.2.2.1.differentiableOn (by norm_num)
    have hval (x) (hx : x ∈ S) : ‖d x‖ ≤ η*r := by
      have hm := (hd 1 (by omega)).1
      have hh := ENNReal.toReal_mono hm.2.2.2.2.ne
        ((ScaledHolder.ofReal_norm_le_eSupNormOn S d x hx).trans
          (ScaledHolder.eSupNormOn_le_eScaledHolderNorm S 1 a r d))
      exact (by simpa only [ENNReal.toReal_ofReal (norm_nonneg _), ScaledHolder.scaledHolderNorm]
        using hh : ‖d x‖ ≤ ScaledHolder.scaledHolderNorm S 1 a r d) |>.trans (hd 1 (by omega)).2
    have hder (x) (hx : x ∈ S) : ‖fderiv ℝ d x‖ ≤ η :=
      (scaled_field_fderiv_bound ho (hd 1 (by omega)).1 (hd 1 (by omega)).2 x hx).trans_eq
        (by field_simp)
    have hk := scaled_field_fderiv_increment ht hT
      (show ScaledHolder.MemScaledHolder T (1+2) a r f from hf) hn
    have hh := scaled_field_hessian_increment ht hT
      (show ScaledHolder.MemScaledHolder T (0+3) a r f from hf) hn
    obtain ⟨hm,hN⟩ := graphTaylorRemainder_zero_bound hS ho hT ht f d ha ha1 hr
      (show 0 ≤ ε/r^2 by positivity) (show 0 ≤ ε/r^3 by positivity) hη
      (hf.2.2.2.1.of_le (by norm_num)) (fun x hx => hdiff x hx) hk
      (by
        intro x hx y hy
        simpa only [show (ε/r^2)/r = ε/r^3 by ring] using hh.2.2.2.2 x hx y hy)
      hval hder hb (fun x hx => hs x hx x hx)
    refine ⟨hm,hN.trans_eq ?_⟩
    field_simp
    <;> ring
  | succ k ih =>
    obtain ⟨C,hC,hind⟩ := ih
    obtain ⟨D,hD,hshift⟩ := scaled_field_shift_norm k a I hI
    let P := (ScaledHolder.productConstant k : ℝ)
    have hP : 0 ≤ P := Nat.cast_nonneg _
    refine ⟨3+C+3*P*D, by positivity, ?_⟩
    intro E F _ _ _ _ S T f d r ε η hS ho hT ht hf hn hd hi he hη hη1 hb hs hds hdt
    have hr := hf.2.2.1
    obtain ⟨hf0,hf0N⟩ := scaledHolder_open_lower hT ht hf (by omega : k+3 ≤ k+1+3) hdt
    obtain ⟨hf',hfN⟩ := scaled_field_derivative_norm ht
      (show ScaledHolder.MemScaledHolder T ((k+3)+1) a r f from hf) hn
    have hR := hind (fderiv ℝ f) d hS ho hT ht hf' hfN
      (fun j hj => hd j (by omega)) (fun j hj => hi j (by omega))
      (div_nonneg he hr.le) hη hη1 hb hs hds hdt
    have hU := hshift (fderiv ℝ f) d hS ho hT ht
      (show ScaledHolder.MemScaledHolder T (k+1) a r (fderiv ℝ f) from
        (scaledHolder_open_lower hT ht hf' (by omega : k+1 ≤ k+3) hdt).1)
      (show ScaledHolder.scaledHolderNorm T (k+1) a r (fderiv ℝ f) ≤ 3*(ε/r) from
        (scaledHolder_open_lower hT ht hf' (by omega : k+1 ≤ k+3) hdt).2.trans
          (mul_le_mul_of_nonneg_left hfN (by norm_num)))
      (hd (k+1) (by omega)).1 (hd (k+1) (by omega)).2
      (hi (k+1) (by omega)).1 (hi (k+1) (by omega)).2
      (by positivity : 0 ≤ 3*(ε/r)) hη hη1 hb hs hds hdt
    have hv (x) (hx : x ∈ S) : ‖graphTaylorRemainder f x (d x)‖ ≤ 3*ε*η^2 :=
      (graphTaylorRemainder_scaled_value (ε := 3*ε) hT ht f d hf0 (hf0N.trans (mul_le_mul_of_nonneg_left hn (by norm_num))) hη (by
          intro y hy
          have hm := (hd (k+1) (by omega)).1
          have hh := ENNReal.toReal_mono hm.2.2.2.2.ne
            ((ScaledHolder.ofReal_norm_le_eSupNormOn S d y hy).trans
              (ScaledHolder.eSupNormOn_le_eScaledHolderNorm S (k+1) a r d))
          exact (by simpa only [ENNReal.toReal_ofReal (norm_nonneg _), ScaledHolder.scaledHolderNorm]
            using hh : ‖d y‖ ≤ ScaledHolder.scaledHolderNorm S (k+1) a r d) |>.trans
              (hd (k+1) (by omega)).2) hb (fun x hx => hs x hx x hx) x hx)
    have hV := scaled_field_derivative_norm ho (hd (k+1) (by omega)).1 (hd (k+1) (by omega)).2
    have h := graphTaylorRemainder_norm_succ hS ho ht f d ha ha1 hr
      (hf.2.2.2.1.of_le (by exact_mod_cast (show 2 ≤ k+1+3 by omega)))
      ((hd 1 (by omega)).1.2.2.2.1.differentiableOn (by norm_num)) hb
      (fun x hx => hs x hx x hx)
      (by positivity : 0 ≤ 3*ε*η^2) (by positivity : 0 ≤ C*(ε/r)*η^2)
      (by positivity : 0 ≤ D*(3*(ε/r))*η) hη hv
      hR.1 hR.2 hU.1 hU.2 hV.1 (by
        simpa only [mul_div_cancel_right₀ _ hr.ne'] using hV.2) hds
    refine ⟨h.1,h.2.trans ?_⟩
    dsimp only [P]
    field_simp
    <;> ring_nf
    <;> nlinarith [mul_nonneg (mul_nonneg (mul_nonneg hP hD) he) (sq_nonneg η)]

end SteklovLean.Realization.Finite


