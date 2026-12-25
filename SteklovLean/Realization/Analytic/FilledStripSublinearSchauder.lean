module

public import SteklovLean.Realization.Analytic.FilledFlatStripSchauder
public import SteklovLean.Realization.Analytic.Holder.ClosedCylinderDerivativeLift

@[expose] public section

/-! For lem:lift: the unit `C^{2,α}` size on a half-cylinder when the flat Laplacian contains a drift
term. The Hölder norm of the gradient is interpolated between its supremum and the second derivatives,
so the estimate on one strip is sublinear in the sizes on the neighbouring strips. After `k` steps of
length `5` a crude bound `K` enters only through `(K/T)^(α^k)`. -/

noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set
local instance localInstance_f96158de_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

variable {a : ℝ} {α : ℝ≥0}

/-- The unit size bounds the second derivatives. -/
theorem abs_second_le_filledUnitC2Size (U : FilledC2HolderJet a α) (t : Ici a) (φ : ℝ) :
    |values (U.val 3) (t, (φ : AddCircle (2 * Real.pi)))| ≤ filledUnitC2Size U t φ ∧
    |values (U.val 4) (t, (φ : AddCircle (2 * Real.pi)))| ≤ filledUnitC2Size U t φ ∧
    |values (U.val 5) (t, (φ : AddCircle (2 * Real.pi)))| ≤ filledUnitC2Size U t φ := by
  set J := filledUnitJet U t φ with hJ
  have hsize : ‖coordinateHessianField (values (J 3)) (values (J 4)) (values (J 5))‖ ≤
      filledUnitC2Size U t φ := by
    unfold filledUnitC2Size coordinateTensorC2Size
    rw [← hJ, one_pow, Real.one_rpow, one_mul, one_mul, one_mul]
    linarith [norm_nonneg (values (J 0)),
      norm_nonneg (coordinateDifferentialField (values (J 1)) (values (J 2))),
      norm_nonneg (coordinateHessianField (quotient (J 3)) (quotient (J 4)) (quotient (J 5)))]
  let o : FilledUnitPatch t.val := (⟨t.val, by constructor <;> linarith⟩, ⟨0, by constructor <;> norm_num⟩)
  have ho (i : Fin 6) : values (J i) o = values (U.val i) (t, (φ : AddCircle (2 * Real.pi))) := by
    change values (U.val i) (filledUnitPatchMap t φ o) = _
    congr 1
    refine Prod.ext (Subtype.ext rfl) ?_
    change ((φ + 0 : ℝ) : AddCircle (2 * Real.pi)) = _
    rw [add_zero]
  have hv (i : Fin 6) (h : ‖values (J i)‖ ≤
      ‖coordinateHessianField (values (J 3)) (values (J 4)) (values (J 5))‖) :
      |values (U.val i) (t, (φ : AddCircle (2 * Real.pi)))| ≤ filledUnitC2Size U t φ := by
    rw [← ho i]
    exact ((values (J i)).norm_coe_le_norm o).trans (h.trans hsize)
  exact ⟨hv 3 (norm_radial_le_coordinateHessianField _ _ _),
    hv 4 (norm_mixed_le_coordinateHessianField _ _ _),
    hv 5 (norm_angular_le_coordinateHessianField _ _ _)⟩

/-- Derivative bounds on a strip give a Lipschitz bound on the strip. -/
theorem filledStrip_lipschitz (U : FilledC2HolderJet a α) (i : Fin 3) {L R H : ℝ} (hH : 0 ≤ H)
    (hr : ∀ p ∈ filledRadialStrip a L R,
      |values (U.val (filledC2EdgeIndices i.castSucc.castSucc.castSucc).2) p| ≤ H)
    (ha : ∀ p ∈ filledRadialStrip a L R,
      |values (U.val (filledC2EdgeIndices ⟨i.val + 3, by omega⟩).2) p| ≤ H)
    (h01 : (filledC2EdgeIndices ⟨i.val + 3, by omega⟩).1 =
      (filledC2EdgeIndices i.castSucc.castSucc.castSucc).1)
    {p q : FilledCylinder a} (hp : p ∈ filledRadialStrip a L R) (hq : q ∈ filledRadialStrip a L R) :
    |values (U.val (filledC2EdgeIndices i.castSucc.castSucc.castSucc).1) p -
      values (U.val (filledC2EdgeIndices i.castSucc.castSucc.castSucc).1) q| ≤ 2 * H * dist p q := by
  set F := values (U.val (filledC2EdgeIndices i.castSucc.castSucc.castSucc).1) with hF
  have hrad := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun s => F (halfLineRetraction a s, p.2))
    (f' := fun s => values (U.val (filledC2EdgeIndices i.castSucc.castSucc.castSucc).2)
      (halfLineRetraction a s, p.2)) (C := H) (s := Ici a ∩ Icc L R)
    (fun t ht => by
      have he : halfLineRetraction a t = (⟨t, ht.1⟩ : Ici a) :=
        Subtype.ext (halfLineRetraction_eq ht.1)
      rw [he]
      exact (filledC2HolderJet_radial_derivative U i ⟨t, ht.1⟩ p.2).mono inter_subset_left)
    (fun t ht => by
      rw [Real.norm_eq_abs]
      refine hr _ ?_
      change (halfLineRetraction a t).val ∈ Icc L R
      rw [halfLineRetraction_eq ht.1]
      exact ht.2)
    ((convex_Ici a).inter (convex_Icc L R)) ⟨q.1.property, hq⟩ ⟨p.1.property, hp⟩
  have hp' : halfLineRetraction a p.1.val = p.1 := Subtype.ext (halfLineRetraction_eq p.1.property)
  have hq' : halfLineRetraction a q.1.val = q.1 := Subtype.ext (halfLineRetraction_eq q.1.property)
  simp only [hp', hq', Real.norm_eq_abs] at hrad
  have hang := circle_lipschitz_of_derivative_bound (fun θ => F (q.1, θ))
    (fun θ => values (U.val (filledC2EdgeIndices ⟨i.val + 3, by omega⟩).2) (q.1, θ)) (L := H)
    (fun x => by
      have h := filledC2HolderJet_angular_derivative U i q.1 x
      rw [h01] at h
      exact h)
    (fun θ => ha (q.1, θ) hq) p.2 q.2
  have hd1 : |p.1.val - q.1.val| ≤ dist p q := by
    rw [Prod.dist_eq, Subtype.dist_eq, Real.dist_eq]; exact le_max_left _ _
  have hd2 : dist p.2 q.2 ≤ dist p q := by rw [Prod.dist_eq]; exact le_max_right _ _
  have h1 := hrad.trans (mul_le_mul_of_nonneg_left hd1 hH)
  have h2 := hang.trans (mul_le_mul_of_nonneg_left hd2 hH)
  have h3 := abs_sub_le (F p) (F (q.1, p.2)) (F q)
  have h1' : |F p - F (q.1, p.2)| ≤ H * dist p q := h1
  have h2' : |F (q.1, p.2) - F q| ≤ H * dist p q := h2
  linarith

/-- Interpolation: supremum `P` and Lipschitz constant `2H` give a Hölder norm sublinear in `H`. -/
theorem norm_source_le_interpolation {X : Type*} [MetricSpace X] (hα1 : (α : ℝ) ≤ 1)
    (f : Source X α) {P H : ℝ} (hP : 0 ≤ P) (hH : 0 ≤ H) (hs : ∀ x, |values f x| ≤ P)
    (hl : ∀ x y, |values f x - values f y| ≤ 2 * H * dist x y) :
    ‖f‖ ≤ P + 2 * (P ^ (1 - (α : ℝ)) * H ^ (α : ℝ)) := by
  have hc : 0 ≤ 2 * (P ^ (1 - (α : ℝ)) * H ^ (α : ℝ)) := by positivity
  have hh : HolderWith ⟨_, hc⟩ α (values f) := by
    apply holderWith_of_real_bound
    intro x y
    have hd : 0 ≤ dist x y := dist_nonneg
    have h0 : |values f x - values f y| ≤ 2 * P := by
      have := abs_sub (values f x) (values f y)
      linarith [hs x, hs y]
    have h1 := hl x y
    set u := |values f x - values f y| with hu
    have hu0 : 0 ≤ u := abs_nonneg _
    calc u = u ^ (1 - (α : ℝ)) * u ^ (α : ℝ) := by
          rw [← Real.rpow_add' hu0 (by norm_num)]; norm_num
      _ ≤ (2 * P) ^ (1 - (α : ℝ)) * (2 * H * dist x y) ^ (α : ℝ) :=
          mul_le_mul (Real.rpow_le_rpow hu0 h0 (by linarith)) (Real.rpow_le_rpow hu0 h1 α.coe_nonneg)
            (by positivity) (by positivity)
      _ = (2 ^ (1 - (α : ℝ)) * 2 ^ (α : ℝ)) * (P ^ (1 - (α : ℝ)) * H ^ (α : ℝ)) *
            dist x y ^ (α : ℝ) := by
          rw [Real.mul_rpow (by norm_num) hP, Real.mul_rpow (by positivity) hd,
            Real.mul_rpow (by norm_num) hH]
          ring
      _ = _ := by
          rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), sub_add_cancel, Real.rpow_one]
          rfl
  rw [norm_source_eq_max_nnHolderNorm]
  have hq : (nnHolderNorm α (values f) : ℝ) ≤ 2 * (P ^ (1 - (α : ℝ)) * H ^ (α : ℝ)) := by
    exact_mod_cast hh.nnholderNorm_le
  refine max_le ?_ (hq.trans (by linarith))
  refine ((BoundedContinuousFunction.norm_le hP).mpr hs).trans (by linarith)

/-- One step: the size at `x` is sublinear in a bound `K` for the sizes at heights `≥ x - 5`. -/
theorem filledDrift_strip_step (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) {B : ℝ} (hB : 0 ≤ B) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ {a : ℝ} (U : FilledC2HolderJet a α) {T : ℝ}, 0 < T →
      (∀ p, |values (U.val 0) p| ≤ T) → (∀ p, |values (U.val 1) p| ≤ T) →
      (∀ p, |values (U.val 2) p| ≤ T) →
      ∀ x : Ici a, a + 2 ≤ x.val →
      ‖sourceRestriction (filledRadialStrip a (x.val - 5) (x.val + 6)) (filledJetFlatSource U)‖ ≤
        T + B * (‖sourceRestriction (filledRadialStrip a (x.val - 5) (x.val + 6)) (U.val 1)‖ +
          ‖sourceRestriction (filledRadialStrip a (x.val - 5) (x.val + 6)) (U.val 2)‖) →
      ∀ K : ℝ, 0 ≤ K → (∀ y : Ici a, x.val - 5 ≤ y.val → ∀ φ : ℝ, filledUnitC2Size U y φ ≤ K) →
      ∀ φ : ℝ, filledUnitC2Size U x φ ≤ D * T * (1 + (K / T) ^ (α : ℝ)) := by
  obtain ⟨C, hC, h⟩ := filledInterior_flat_strip_schauder hα hα1
  refine ⟨max 1 (C * (6 + 4 * B)), le_max_left _ _, ?_⟩
  intro a U T hT h0 h1 h2 x hx hflat K hK hsize φ
  set S := filledRadialStrip a (x.val - 5) (x.val + 6) with hS
  have hsec : ∀ p ∈ S, |values (U.val 3) p| ≤ K ∧ |values (U.val 4) p| ≤ K ∧
      |values (U.val 5) p| ≤ K := by
    rintro ⟨y, θ⟩ hp
    obtain ⟨ψ, rfl⟩ := QuotientAddGroup.mk_surjective θ
    have hb := hsize y hp.1 ψ
    have hj := abs_second_le_filledUnitC2Size U y ψ
    exact ⟨hj.1.trans hb, hj.2.1.trans hb, hj.2.2.trans hb⟩
  have e0 : ‖sourceRestriction S (U.val 0)‖ ≤ T + 2 * (T ^ (1 - (α : ℝ)) * T ^ (α : ℝ)) :=
    norm_source_le_interpolation hα1.le _ hT.le hT.le (fun p => h0 p.val) fun p q =>
      filledStrip_lipschitz U 0 hT.le (fun p _ => h1 p) (fun p _ => h2 p) rfl p.property q.property
  have e1 : ‖sourceRestriction S (U.val 1)‖ ≤ T + 2 * (T ^ (1 - (α : ℝ)) * K ^ (α : ℝ)) :=
    norm_source_le_interpolation hα1.le _ hT.le hK (fun p => h1 p.val) fun p q =>
      filledStrip_lipschitz U 1 hK (fun p hp => (hsec p hp).1) (fun p hp => (hsec p hp).2.1) rfl
        p.property q.property
  have e2 : ‖sourceRestriction S (U.val 2)‖ ≤ T + 2 * (T ^ (1 - (α : ℝ)) * K ^ (α : ℝ)) :=
    norm_source_le_interpolation hα1.le _ hT.le hK (fun p => h2 p.val) fun p q =>
      filledStrip_lipschitz U 2 hK (fun p hp => (hsec p hp).2.1) (fun p hp => (hsec p hp).2.2) rfl
        p.property q.property
  have hTT : T ^ (1 - (α : ℝ)) * T ^ (α : ℝ) = T := by
    rw [← Real.rpow_add hT, sub_add_cancel, Real.rpow_one]
  have hTK : T ^ (1 - (α : ℝ)) * K ^ (α : ℝ) = T * (K / T) ^ (α : ℝ) := by
    rw [Real.div_rpow hK hT.le, Real.rpow_sub hT, Real.rpow_one]
    ring
  rw [hTT] at e0
  rw [hTK] at e1 e2
  set κ := (K / T) ^ (α : ℝ) with hκ
  have hκ0 : 0 ≤ κ := by positivity
  have hsum : ‖sourceRestriction S (filledJetFlatSource U)‖ + ‖sourceRestriction S (U.val 0)‖ ≤
      (6 + 4 * B) * (T * (1 + κ)) := by
    have hb := mul_le_mul_of_nonneg_left (add_le_add e1 e2) hB
    nlinarith [mul_nonneg hT.le hκ0, mul_nonneg hB (mul_nonneg hT.le hκ0), mul_nonneg hB hT.le]
  calc filledUnitC2Size U x φ ≤ _ := h x hx U φ
    _ ≤ C * ((6 + 4 * B) * (T * (1 + κ))) := mul_le_mul_of_nonneg_left hsum hC.le
    _ = C * (6 + 4 * B) * (T * (1 + κ)) := by ring
    _ ≤ max 1 (C * (6 + 4 * B)) * (T * (1 + κ)) :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
    _ = _ := by ring

/-- **Iterated estimate.** At distance `5k` from the end of the half-cylinder the unit `C^{2,α}` size
is at most `Λ T (K/T)^(α^k)`: `T` bounds the function, its gradient and the source without the drift,
`K` is a crude bound for all sizes, and `Λ` depends only on `α` and the size `B` of the drift. -/
theorem filledDrift_iterated_schauder (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) {B : ℝ} (hB : 0 ≤ B) :
    ∃ Λ : ℝ, 1 ≤ Λ ∧ ∀ {a : ℝ} (U : FilledC2HolderJet a α) {T K : ℝ}, 0 < T → T ≤ K →
      (∀ p, |values (U.val 0) p| ≤ T) → (∀ p, |values (U.val 1) p| ≤ T) →
      (∀ p, |values (U.val 2) p| ≤ T) →
      (∀ x : Ici a, a + 2 ≤ x.val →
        ‖sourceRestriction (filledRadialStrip a (x.val - 5) (x.val + 6)) (filledJetFlatSource U)‖ ≤
          T + B * (‖sourceRestriction (filledRadialStrip a (x.val - 5) (x.val + 6)) (U.val 1)‖ +
            ‖sourceRestriction (filledRadialStrip a (x.val - 5) (x.val + 6)) (U.val 2)‖)) →
      (∀ (y : Ici a) (φ : ℝ), filledUnitC2Size U y φ ≤ K) →
      ∀ (k : ℕ) (x : Ici a), a + 5 * k ≤ x.val → ∀ φ : ℝ,
        filledUnitC2Size U x φ ≤ Λ * T * (K / T) ^ ((α : ℝ) ^ k) := by
  obtain ⟨D, hD, hstep⟩ := filledDrift_strip_step hα hα1 hB
  have hβ : 0 < 1 - (α : ℝ) := by linarith
  have h2D : (1 : ℝ) ≤ 2 * D := by linarith
  set Λ := (2 * D) ^ (1 / (1 - (α : ℝ))) with hΛ
  have hΛ1 : 1 ≤ Λ := Real.one_le_rpow h2D (by positivity)
  have hΛ0 : 0 < Λ := by linarith
  have hΛD : 2 * D * Λ ^ (α : ℝ) = Λ := by
    have h : Λ ^ (1 - (α : ℝ)) = 2 * D := by
      rw [hΛ, ← Real.rpow_mul (by linarith), one_div_mul_cancel hβ.ne', Real.rpow_one]
    rw [← h, ← Real.rpow_add hΛ0, sub_add_cancel, Real.rpow_one]
  refine ⟨Λ, hΛ1, ?_⟩
  intro a U T K hT hTK h0 h1 h2 hflat hK k
  have hκ : 1 ≤ K / T := (one_le_div hT).mpr hTK
  have hκ0 : 0 < K / T := by linarith
  induction k with
  | zero =>
    intro x _ φ
    rw [pow_zero, Real.rpow_one, mul_assoc, mul_div_cancel₀ _ hT.ne']
    exact (hK x φ).trans (le_mul_of_one_le_left (hT.le.trans hTK) hΛ1)
  | succ k ih =>
    intro x hx φ
    push_cast at hx
    have hkn : (0 : ℝ) ≤ k := k.cast_nonneg
    set E := (K / T) ^ ((α : ℝ) ^ k) with hE
    have hE1 : 1 ≤ E := Real.one_le_rpow hκ (by positivity)
    have hx2 : a + 2 ≤ x.val := by linarith
    have h := hstep U hT h0 h1 h2 x hx2 (hflat x hx2) (Λ * T * E) (by positivity)
      (fun y hy ψ => ih y (by linarith) ψ) φ
    have hq : Λ * T * E / T = Λ * E := by field_simp
    have hEα : E ^ (α : ℝ) = (K / T) ^ ((α : ℝ) ^ (k + 1)) := by
      rw [hE, ← Real.rpow_mul hκ0.le, pow_succ]
    rw [hq, Real.mul_rpow hΛ0.le (by linarith)] at h
    have hp : 1 ≤ Λ ^ (α : ℝ) * E ^ (α : ℝ) :=
      one_le_mul_of_one_le_of_one_le (Real.one_le_rpow hΛ1 hα.le) (Real.one_le_rpow hE1 hα.le)
    rw [← hEα]
    calc _ ≤ D * T * (1 + Λ ^ (α : ℝ) * E ^ (α : ℝ)) := h
      _ ≤ D * T * (2 * (Λ ^ (α : ℝ) * E ^ (α : ℝ))) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = 2 * D * Λ ^ (α : ℝ) * T * E ^ (α : ℝ) := by ring
      _ = _ := by rw [hΛD]

/-- If `α^k log (K/T) ≤ 1` the crude bound disappears. -/
theorem filledDrift_schauder (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) {B : ℝ} (hB : 0 ≤ B) :
    ∃ Λ : ℝ, 1 ≤ Λ ∧ ∀ {a : ℝ} (U : FilledC2HolderJet a α) {T K : ℝ}, 0 < T → T ≤ K →
      (∀ p, |values (U.val 0) p| ≤ T) → (∀ p, |values (U.val 1) p| ≤ T) →
      (∀ p, |values (U.val 2) p| ≤ T) →
      (∀ x : Ici a, a + 2 ≤ x.val →
        ‖sourceRestriction (filledRadialStrip a (x.val - 5) (x.val + 6)) (filledJetFlatSource U)‖ ≤
          T + B * (‖sourceRestriction (filledRadialStrip a (x.val - 5) (x.val + 6)) (U.val 1)‖ +
            ‖sourceRestriction (filledRadialStrip a (x.val - 5) (x.val + 6)) (U.val 2)‖)) →
      (∀ (y : Ici a) (φ : ℝ), filledUnitC2Size U y φ ≤ K) →
      ∀ k : ℕ, (α : ℝ) ^ k * Real.log (K / T) ≤ 1 → ∀ x : Ici a, a + 5 * k ≤ x.val → ∀ φ : ℝ,
        filledUnitC2Size U x φ ≤ Λ * T := by
  obtain ⟨Λ, hΛ, h⟩ := filledDrift_iterated_schauder hα hα1 hB
  refine ⟨Λ * Real.exp 1, one_le_mul_of_one_le_of_one_le hΛ (Real.one_le_exp zero_le_one), ?_⟩
  intro a U T K hT hTK h0 h1 h2 hflat hK k hk x hx φ
  have hκ0 : 0 < K / T := div_pos (hT.trans_le hTK) hT
  have he : (K / T) ^ ((α : ℝ) ^ k) ≤ Real.exp 1 := by
    rw [Real.rpow_def_of_pos hκ0, Real.exp_le_exp, mul_comm]
    exact hk
  calc _ ≤ Λ * T * (K / T) ^ ((α : ℝ) ^ k) := h U hT hTK h0 h1 h2 hflat hK k x hx φ
    _ ≤ Λ * T * Real.exp 1 := mul_le_mul_of_nonneg_left he (by positivity)
    _ = _ := by ring


end Steklov.Realization.Analytic
