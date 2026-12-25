module

public import SteklovLean.Realization.Analytic.RingOperator
public import SteklovLean.Realization.Analytic.SheetOperator

@[expose] public section

/-! **prop:operator, one coordinate on a neck.** The bridge and the graphs over the matching ring have slightly different neck coordinates. If the horizontal part of a
chart over the neck is `a cosh σ e^{iφ} + d` with `d/(a cosh σ₀)` of size `ε`, then it is `a cosh σ' e^{iφ'}` at a point `(σ',φ') = (σ,φ) + η` with `η = O(ε)`. The
bound is uniform in the waist and along the neck, away from the waist circle. -/
noncomputable section
open Set Metric
open scoped ContDiff
namespace Steklov.Realization.Analytic.Jets

/-- A smooth family that vanishes at `τ = 0`, along a chart with bounded derivatives. -/
theorem vanishing_comp {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G] {Ψ : ℝ × E → G} {W : Set (ℝ × E)}
    (hW : IsOpen W) (hΨ : ContDiffOn ℝ ∞ Ψ W) (h0 : ∀ x, Ψ (0, x) = 0) {K : Set E} (hK : IsCompact K) (hKW : Icc (0 : ℝ) 1 ×ˢ K ⊆ W) {B : ℝ} (hB : 1 ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (τ : ℝ) (D : Set (ℝ × ℝ)) (g : ℝ × ℝ → E), τ ∈ Icc (0 : ℝ) 1 → IsOpen D → MapsTo g D K → ContDiffOn ℝ 3 g D →
      (∀ i, 1 ≤ i → i ≤ 3 → ∀ v ∈ D, ‖iteratedFDeriv ℝ i g v‖ ≤ B) → C3Bound D (C * τ) fun v => Ψ (τ, g v) := by
  obtain ⟨C, hC, fam⟩ := vanishing_family hW hΨ h0 hK hKW 3
  refine ⟨6 * C * B ^ 3, by positivity, fun τ D g hτ hD hg sg bg => ?_⟩
  let U : Set E := (fun x => (τ, x)) ⁻¹' W
  have sι : ContDiff ℝ ∞ fun x : E => (τ, x) := by fun_prop
  have oU : IsOpen U := hW.preimage sι.continuous
  have mU : MapsTo g D U := fun v hv => hKW ⟨hτ, hg hv⟩
  have sU : ContDiffOn ℝ ∞ (fun x => Ψ (τ, x)) U := hΨ.comp sι.contDiffOn fun _ h => h
  refine ⟨(sU.of_le (by simp)).comp sg mU, fun j hj v hv => ?_⟩
  have := norm_iteratedFDerivWithin_comp_le (n := j) (sU.of_le (by exact_mod_cast le_top)) (sg.of_le (by exact_mod_cast hj)) le_rfl oU.uniqueDiffOn hD.uniqueDiffOn mU hv
    (C := C * τ) (D := B) (fun i hi => by rw [iteratedFDerivWithin_of_isOpen i oU (mU hv)]; exact (fam τ hτ _ (hg hv)).2 i (hi.trans hj))
    fun i h1 hi => by rw [iteratedFDerivWithin_of_isOpen i hD hv]; exact (bg i h1 (hi.trans hj) v hv).trans (le_self_pow₀ hB (by omega))
  rw [iteratedFDerivWithin_of_isOpen j hD hv] at this
  refine this.trans ?_
  have f1 : (j.factorial : ℝ) ≤ 6 := by exact_mod_cast Nat.factorial_le hj
  have f2 : B ^ j ≤ B ^ 3 := pow_le_pow_right₀ hB hj
  have := hτ.1
  calc (j.factorial : ℝ) * (C * τ) * B ^ j ≤ 6 * (C * τ) * B ^ 3 := by gcongr
    _ = _ := by ring

/-- `e^{σ'-σ}`, where `cosh σ' = m cosh σ` and `p = e^{-σ}`. -/
def stretch (p m : ℝ) : ℝ := m * (1 + p ^ 2) / 2 + Real.sqrt ((m * (1 + p ^ 2) / 2) ^ 2 - p ^ 2)

theorem cosh_stretch {s m : ℝ} (hm : 0 < m) (h : Real.exp (-s) ≤ m * (1 + Real.exp (-s) ^ 2) / 2) :
    0 < stretch (Real.exp (-s)) m ∧ Real.cosh (s + Real.log (stretch (Real.exp (-s)) m)) = m * Real.cosh s := by
  set p := Real.exp (-s) with hp
  have p0 : 0 < p := Real.exp_pos _
  let b := m * (1 + p ^ 2) / 2
  have hb : p ≤ b := h
  have r0 : 0 ≤ b ^ 2 - p ^ 2 := by nlinarith
  have X0 : 0 < stretch p m := add_pos_of_pos_of_nonneg (p0.trans_le hb) (Real.sqrt_nonneg _)
  refine ⟨X0, ?_⟩
  have q : stretch p m ^ 2 + p ^ 2 = m * (1 + p ^ 2) * stretch p m := by
    have := Real.sq_sqrt r0
    change (b + Real.sqrt (b ^ 2 - p ^ 2)) ^ 2 + p ^ 2 = m * (1 + p ^ 2) * (b + Real.sqrt (b ^ 2 - p ^ 2))
    have e : m * (1 + p ^ 2) = 2 * b := by simp only [b]; ring
    rw [e]
    linear_combination this
  have es : Real.exp s * p = 1 := by rw [hp, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rw [Real.cosh_eq, Real.cosh_eq, neg_add, Real.exp_add, Real.exp_add, Real.exp_neg (Real.log _), Real.exp_log X0, ← hp]
  have X1 := X0.ne'
  field_simp
  linear_combination Real.exp s * q + (m * p * stretch p m - p) * es

/-- The parameters: position in the patch, `e^{-σ₀}` and the normalized displacement. -/
abbrev Par := (ℝ × ℝ) × (ℝ × ℂ)

/-- The displacement divided by `a cosh σ e^{iφ}`. -/
def rel (z : ℝ × Par) : ℂ :=
  ((z.1 / 60 * (Real.exp (-z.2.1.1) * (1 + z.2.2.1 ^ 2) / (1 + (z.2.2.1 * Real.exp (-z.2.1.1)) ^ 2)) : ℝ) : ℂ) *
    (z.2.2.2 * ((Real.cos z.2.1.2 : ℂ) - Real.sin z.2.1.2 * Complex.I))

/-- The change of the neck coordinates. -/
def shiftPar (z : ℝ × Par) : ℝ × ℝ :=
  (Real.log (stretch (z.2.2.1 * Real.exp (-z.2.1.1)) ‖1 + rel z‖), (1 + rel z).arg)

def parBox : Set Par := (Icc (-1) 1 ×ˢ Icc (-5) 5) ×ˢ (Icc 0 (Real.exp (-2)) ×ˢ closedBall 0 1)

theorem parBox_compact : IsCompact parBox := (isCompact_Icc.prod isCompact_Icc).prod (isCompact_Icc.prod (isCompact_closedBall 0 1))

/-- On the box the relative displacement is at most `1/10`. -/
theorem rel_small {z : ℝ × Par} (hz : z ∈ Icc (0 : ℝ) 1 ×ˢ parBox) : ‖rel z‖ ≤ 1 / 10 ∧ z.2.2.1 * Real.exp (-z.2.1.1) ≤ 2 / 5 ∧ 0 ≤ z.2.2.1 * Real.exp (-z.2.1.1) := by
  obtain ⟨⟨t0, t1⟩, ⟨⟨s0, s1⟩, -⟩, ⟨P0, P1⟩, hν⟩ := hz
  rw [mem_closedBall_zero_iff] at hν
  have e1 : Real.exp (-z.2.1.1) ≤ 3 := (Real.exp_le_exp.mpr (by linarith : -z.2.1.1 ≤ 1)).trans (by linarith [Real.exp_one_lt_d9])
  have e0 := Real.exp_pos (-z.2.1.1)
  have P2 : z.2.2.1 ≤ 1 := P1.trans (Real.exp_le_one_iff.mpr (by norm_num))
  have pe : z.2.2.1 * Real.exp (-z.2.1.1) ≤ 2 / 5 := by
    calc z.2.2.1 * Real.exp (-z.2.1.1) ≤ Real.exp (-2) * Real.exp 1 := mul_le_mul P1 (Real.exp_le_exp.mpr (by linarith)) e0.le (Real.exp_pos _).le
      _ = Real.exp (-1) := by rw [← Real.exp_add]; norm_num
      _ ≤ 2 / 5 := by
        rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]
        linarith [Real.exp_one_gt_d9]
  refine ⟨?_, pe, by positivity⟩
  have n1 : ‖(Real.cos z.2.1.2 : ℂ) - Real.sin z.2.1.2 * Complex.I‖ = 1 := by
    have : (Real.cos z.2.1.2 : ℂ) - Real.sin z.2.1.2 * Complex.I = Complex.cos ((-z.2.1.2 : ℝ) : ℂ) + Complex.sin ((-z.2.1.2 : ℝ) : ℂ) * Complex.I := by
      push_cast; rw [Complex.cos_neg, Complex.sin_neg]; ring
    rw [this, Complex.norm_cos_add_sin_mul_I]
  have f1 : Real.exp (-z.2.1.1) * (1 + z.2.2.1 ^ 2) / (1 + (z.2.2.1 * Real.exp (-z.2.1.1)) ^ 2) ≤ 6 := by
    rw [div_le_iff₀ (by positivity)]
    have : 1 + z.2.2.1 ^ 2 ≤ 2 := by nlinarith
    calc Real.exp (-z.2.1.1) * (1 + z.2.2.1 ^ 2) ≤ 3 * 2 := mul_le_mul e1 this (by positivity) (by norm_num)
      _ ≤ _ := by nlinarith [sq_nonneg (z.2.2.1 * Real.exp (-z.2.1.1))]
  rw [rel, norm_mul, norm_mul, n1, mul_one, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have a1 : z.1 / 60 ≤ 1 / 60 := by linarith
  exact (mul_le_mul (mul_le_mul a1 f1 (by positivity) (by norm_num)) hν (norm_nonneg _) (by norm_num)).trans (by norm_num)

/-- The smooth region. -/
def parDomain : Set (ℝ × Par) :=
  {z | 1 + rel z ∈ Complex.slitPlane ∧ z.2.2.1 * Real.exp (-z.2.1.1) < ‖1 + rel z‖ * (1 + (z.2.2.1 * Real.exp (-z.2.1.1)) ^ 2) / 2 ∧
    0 < ‖1 + rel z‖ * (1 + (z.2.2.1 * Real.exp (-z.2.1.1)) ^ 2) / 2 + z.2.2.1 * Real.exp (-z.2.1.1)}

theorem rel_smooth : ContDiff ℝ ∞ rel := by
  have h1 : ContDiff ℝ ∞ fun z : ℝ × Par => z.1 / 60 * (Real.exp (-z.2.1.1) * (1 + z.2.2.1 ^ 2) / (1 + (z.2.2.1 * Real.exp (-z.2.1.1)) ^ 2)) := by
    refine ContDiff.mul (by fun_prop) (ContDiff.div (by fun_prop) (by fun_prop) fun z => by positivity)
  have h2 : ContDiff ℝ ∞ fun z : ℝ × Par => (Real.cos z.2.1.2 : ℂ) :=
    Complex.ofRealCLM.contDiff.comp (Real.contDiff_cos.comp (by fun_prop : ContDiff ℝ ∞ fun z : ℝ × Par => z.2.1.2))
  have h3 : ContDiff ℝ ∞ fun z : ℝ × Par => (Real.sin z.2.1.2 : ℂ) :=
    Complex.ofRealCLM.contDiff.comp (Real.contDiff_sin.comp (by fun_prop : ContDiff ℝ ∞ fun z : ℝ × Par => z.2.1.2))
  exact (Complex.ofRealCLM.contDiff.comp h1).mul ((by fun_prop : ContDiff ℝ ∞ fun z : ℝ × Par => z.2.2.2).mul (h2.sub (h3.mul contDiff_const)))

theorem parDomain_open : IsOpen parDomain := by
  have c1 : Continuous fun z => 1 + rel z := continuous_const.add rel_smooth.continuous
  have c2 : Continuous fun z : ℝ × Par => z.2.2.1 * Real.exp (-z.2.1.1) := by fun_prop
  have c3 : Continuous fun z : ℝ × Par => ‖1 + rel z‖ * (1 + (z.2.2.1 * Real.exp (-z.2.1.1)) ^ 2) / 2 := (c1.norm.mul (continuous_const.add (c2.pow 2))).div_const 2
  exact (Complex.isOpen_slitPlane.preimage c1).inter ((isOpen_lt c2 c3).inter (isOpen_lt continuous_const (c3.add c2)))

theorem box_domain : Icc (0 : ℝ) 1 ×ˢ parBox ⊆ parDomain := by
  intro z hz
  obtain ⟨h1, h2, h3⟩ := rel_small hz
  have h4 : 9 / 10 ≤ ‖1 + rel z‖ := by
    have := norm_sub_norm_le (1 : ℂ) (-rel z)
    rw [norm_neg, norm_one, sub_neg_eq_add] at this
    linarith
  have h5 : z.2.2.1 * Real.exp (-z.2.1.1) < ‖1 + rel z‖ * (1 + (z.2.2.1 * Real.exp (-z.2.1.1)) ^ 2) / 2 := by
    have := mul_le_mul h4 (by nlinarith [sq_nonneg (z.2.2.1 * Real.exp (-z.2.1.1))] : (1 : ℝ) ≤ 1 + (z.2.2.1 * Real.exp (-z.2.1.1)) ^ 2) zero_le_one (norm_nonneg _)
    linarith
  refine ⟨Or.inl ?_, h5, by linarith⟩
  have := (abs_le.mp ((Complex.abs_re_le_norm (rel z)).trans h1)).1
  rw [Complex.add_re, Complex.one_re]
  linarith

theorem shiftPar_smooth : ContDiffOn ℝ ∞ shiftPar parDomain := by
  intro z hz
  obtain ⟨h1, h2, h3⟩ := hz
  have c1 : ContDiffAt ℝ ∞ (fun z => 1 + rel z) z := (contDiff_const.add rel_smooth).contDiffAt
  have hn : 1 + rel z ≠ 0 := Complex.slitPlane_ne_zero h1
  have c2 : ContDiffAt ℝ ∞ (fun z => ‖1 + rel z‖) z := c1.norm ℝ hn
  have c3 : ContDiffAt ℝ ∞ (fun z : ℝ × Par => z.2.2.1 * Real.exp (-z.2.1.1)) z := by fun_prop
  have c4 : ContDiffAt ℝ ∞ (fun z : ℝ × Par => ‖1 + rel z‖ * (1 + (z.2.2.1 * Real.exp (-z.2.1.1)) ^ 2) / 2) z := (c2.mul (contDiffAt_const.add (c3.pow 2))).div_const 2
  have p1 : 0 < (‖1 + rel z‖ * (1 + (z.2.2.1 * Real.exp (-z.2.1.1)) ^ 2) / 2) ^ 2 - (z.2.2.1 * Real.exp (-z.2.1.1)) ^ 2 := by nlinarith
  have p2 : 0 < ‖1 + rel z‖ * (1 + (z.2.2.1 * Real.exp (-z.2.1.1)) ^ 2) / 2 := by have := norm_pos_iff.mpr hn; positivity
  have c5 := ((c4.pow 2).sub (c3.pow 2)).sqrt p1.ne'
  have c6 : ContDiffAt ℝ ∞ (fun z => Real.log (stretch (z.2.2.1 * Real.exp (-z.2.1.1)) ‖1 + rel z‖)) z :=
    (c4.add c5).log (add_pos_of_pos_of_nonneg p2 (Real.sqrt_nonneg _)).ne'
  have c7 : ContDiffAt ℝ ∞ (fun z => (1 + rel z).arg) z := by
    have := (Complex.contDiffAt_log (n := ∞) h1).restrict_scalars ℝ
    exact (Complex.imCLM.contDiff.contDiffAt.comp z (this.comp z c1)).congr_of_eventuallyEq (.of_forall fun z => (Complex.log_im _).symm)
  exact (c6.prodMk c7).contDiffWithinAt

theorem shiftPar_zero {x : Par} (hx : x ∈ parBox) : shiftPar (0, x) = 0 := by
  obtain ⟨-, h2, h3⟩ := rel_small (z := ((0 : ℝ), x)) ⟨⟨le_rfl, zero_le_one⟩, hx⟩
  have r0 : rel ((0 : ℝ), x) = 0 := by simp [rel]
  have st {p : ℝ} (p0 : 0 ≤ p) (p1 : p ≤ 2 / 5) : stretch p 1 = 1 := by
    have e : (1 * (1 + p ^ 2) / 2) ^ 2 - p ^ 2 = ((1 - p ^ 2) / 2) ^ 2 := by ring
    rw [stretch, e, Real.sqrt_sq (by nlinarith)]
    ring
  simp only [shiftPar, r0, add_zero, norm_one, Complex.arg_one]
  rw [st h3 h2, Real.log_one]
  rfl

/-- The parameters of a point `v` of the patch at `x₀` with normalized displacement `ν`. -/
def par (x₀ : ℝ × ℝ) (ν : ℝ × ℝ → ℂ) (v : ℝ × ℝ) : Par := ((v.1 - x₀.1, v.2), (Real.exp (-x₀.1), ν v))

theorem par_mem {D : Set (ℝ × ℝ)} {x₀ : ℝ × ℝ} {ν : ℝ × ℝ → ℂ} (hσ : 2 ≤ x₀.1) (hφ : |x₀.2| ≤ 4) (hDb : D ⊆ ball x₀ 1) (hν : C3Bound D 1 ν) :
    MapsTo (par x₀ ν) D parBox := by
  have near (v) (hv : v ∈ D) : |v.1 - x₀.1| < 1 ∧ |v.2 - x₀.2| < 1 := by
    have := mem_ball.mp (hDb hv)
    rwa [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq] at this
  intro v hv
  obtain ⟨h1, h2⟩ := near v hv
  have h1 := abs_lt.mp h1
  have h2 := abs_lt.mp h2
  have h3 := abs_le.mp hφ
  have h4 := hν.bound 0 (by norm_num) v hv
  rw [norm_iteratedFDeriv_zero] at h4
  exact ⟨⟨⟨h1.1.le, h1.2.le⟩, ⟨by change -5 ≤ v.2; linarith, by change v.2 ≤ 5; linarith⟩⟩, ⟨(Real.exp_pos _).le, Real.exp_le_exp.mpr (by linarith)⟩, mem_closedBall_zero_iff.mpr h4⟩

theorem affine_add_bound {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G] {D : Set (ℝ × ℝ)} (hD : IsOpen D)
    (k : G) (c : ℝ × ℝ) (L₁ : ℝ × ℝ →L[ℝ] G) (hL₁ : ‖L₁‖ ≤ 1) (L₂ : E →L[ℝ] G) (hL₂ : ‖L₂‖ ≤ 1) {ν : ℝ × ℝ → E} (hν : C3Bound D 1 ν) :
    ContDiffOn ℝ 3 (fun v => (k + L₁ (c + (1 : ℝ) • v)) + L₂ (ν v)) D ∧
      ∀ i, 1 ≤ i → i ≤ 3 → ∀ v ∈ D, ‖iteratedFDeriv ℝ i (fun v => (k + L₁ (c + (1 : ℝ) • v)) + L₂ (ν v)) v‖ ≤ 2 := by
  have hν2 := hν.clm hD L₂ hL₂
  have sA : ContDiff ℝ 3 fun v : ℝ × ℝ => c + (1 : ℝ) • v := by fun_prop
  have sL : ContDiff ℝ 3 fun v : ℝ × ℝ => L₁ (c + (1 : ℝ) • v) := L₁.contDiff.comp sA
  have s₁ : ContDiff ℝ 3 fun v : ℝ × ℝ => k + L₁ (c + (1 : ℝ) • v) := contDiff_const.add sL
  refine ⟨s₁.contDiffOn.add hν2.smooth, fun i h1 hi v hv => ?_⟩
  have hi' : (i : WithTop ℕ∞) ≤ 3 := by exact_mod_cast hi
  have e1 : iteratedFDeriv ℝ i (fun v => (k + L₁ (c + (1 : ℝ) • v)) + L₂ (ν v)) v =
      iteratedFDeriv ℝ i (fun v => k + L₁ (c + (1 : ℝ) • v)) v + iteratedFDeriv ℝ i (fun v => L₂ (ν v)) v :=
    iteratedFDeriv_add_apply (s₁.of_le hi').contDiffAt (hν2.at hD hi hv)
  have e2 : iteratedFDeriv ℝ i (fun v => k + L₁ (c + (1 : ℝ) • v)) v = iteratedFDeriv ℝ i (fun v => L₁ (c + (1 : ℝ) • v)) v := by
    refine (iteratedFDeriv_add_apply (f := fun _ => k) contDiffAt_const (sL.of_le hi').contDiffAt).trans ?_
    rw [iteratedFDeriv_const_of_ne (by omega), Pi.zero_apply, zero_add]
  have b1 : ‖iteratedFDeriv ℝ i (fun v => L₁ (c + (1 : ℝ) • v)) v‖ ≤ 1 := by
    have h := L₁.norm_iteratedFDeriv_comp_left (n := i) (sA.contDiffAt (x := v)) hi'
    have h' := affine_jets c zero_le_one v i h1
    rw [one_pow] at h'
    exact h.trans ((mul_le_mul hL₁ h' (norm_nonneg _) zero_le_one).trans (by norm_num))
  rw [e1, e2]
  exact (norm_add_le _ _).trans (by linarith [hν2.bound i hi v hv])

theorem par_bound {D : Set (ℝ × ℝ)} (hD : IsOpen D) {x₀ : ℝ × ℝ} {ν : ℝ × ℝ → ℂ} (hν : C3Bound D 1 ν) :
    ContDiffOn ℝ 3 (par x₀ ν) D ∧ ∀ i, 1 ≤ i → i ≤ 3 → ∀ v ∈ D, ‖iteratedFDeriv ℝ i (par x₀ ν) v‖ ≤ 2 := by
  have h := affine_add_bound hD (((0, 0), (Real.exp (-x₀.1), 0)) : Par) (-x₀.1, 0) (ContinuousLinearMap.inl ℝ (ℝ × ℝ) (ℝ × ℂ))
    (ContinuousLinearMap.norm_inl_le_one ℝ _ _) (ContinuousLinearMap.inr ℝ (ℝ × ℝ) (ℝ × ℂ)) (ContinuousLinearMap.norm_inr_le_one ℝ _ _)
    (hν.clm hD (ContinuousLinearMap.inr ℝ ℝ ℂ) (ContinuousLinearMap.norm_inr_le_one ℝ _ _))
  have ge : par x₀ ν = fun v => (((0, 0), (Real.exp (-x₀.1), 0)) : Par) + ContinuousLinearMap.inl ℝ (ℝ × ℝ) (ℝ × ℂ) ((-x₀.1, 0) + (1 : ℝ) • v) +
      ContinuousLinearMap.inr ℝ (ℝ × ℝ) (ℝ × ℂ) (ContinuousLinearMap.inr ℝ ℝ ℂ (ν v)) := by
    funext v
    refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_) <;> simp [par]
    ring
  rw [ge]
  exact h

theorem shift_equation {a ε : ℝ} (ha : 0 < a) (ε0 : 0 < ε) (hε1 : ε ≤ 1 / 60) {x₀ v : ℝ × ℝ} {d ν : ℝ × ℝ → ℂ}
    (nv : ν v = ((ε⁻¹ * (a * Real.cosh x₀.1)⁻¹ : ℝ) : ℂ) * d v) (hg : par x₀ ν v ∈ parBox) :
    ringC a (v + shiftPar (60 * ε, par x₀ ν v)) = ringC a v + d v := by
  have L0 : 0 < a * Real.cosh x₀.1 := mul_pos ha (Real.cosh_pos _)
  have hτ : 60 * ε ∈ Icc (0 : ℝ) 1 := ⟨by positivity, by linarith⟩
  have mem : ((60 * ε, par x₀ ν v) : ℝ × Par) ∈ Icc (0 : ℝ) 1 ×ˢ parBox := ⟨hτ, hg⟩
  let P := Real.exp (-x₀.1)
  have pe : P * Real.exp (-(v.1 - x₀.1)) = Real.exp (-v.1) := by simp only [P]; rw [← Real.exp_add]; congr 1; ring
  have ce (t : ℝ) : Real.cosh t = Real.exp t * (1 + Real.exp (-t) ^ 2) / 2 := by
    have : Real.exp t * Real.exp (-t) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    rw [Real.cosh_eq]; linear_combination -(Real.exp (-t) / 2) * this
  let ρ := Real.exp (-(v.1 - x₀.1)) * (1 + P ^ 2) / (1 + Real.exp (-v.1) ^ 2)
  have hρ : Real.cosh v.1 * ρ = Real.cosh x₀.1 := by
    have e : Real.exp v.1 * Real.exp (-(v.1 - x₀.1)) = Real.exp x₀.1 := by rw [← Real.exp_add]; congr 1; ring
    have q : (1 + Real.exp (-v.1) ^ 2) ≠ 0 := by positivity
    rw [ce v.1, ce x₀.1, ← e]
    simp only [ρ, P]
    field_simp
  have re : rel (60 * ε, par x₀ ν v) = ((ε * ρ : ℝ) : ℂ) * (ν v * ((Real.cos v.2 : ℂ) - Real.sin v.2 * Complex.I)) := by
    have h := pe
    simp only [P] at h
    simp only [rel, par, h, ρ, P]
    congr 3
    ring
  have dv : ringC a v * rel (60 * ε, par x₀ ν v) = d v := by
    have r1 : a * Real.cosh v.1 * (ε * ρ) * (ε⁻¹ * (a * Real.cosh x₀.1)⁻¹) = 1 := by
      have : a * Real.cosh v.1 * (ε * ρ) = ε * (a * Real.cosh x₀.1) := by rw [← hρ]; ring
      rw [this, ← mul_inv, mul_inv_cancel₀ (mul_pos ε0 L0).ne']
    have r2 : (Real.cos v.2 : ℂ) ^ 2 + (Real.sin v.2 : ℂ) ^ 2 = 1 := by exact_mod_cast Real.cos_sq_add_sin_sq v.2
    have r1' : ((a * Real.cosh v.1 : ℝ) : ℂ) * ((ε * ρ : ℝ) : ℂ) * ((ε⁻¹ * (a * Real.cosh x₀.1)⁻¹ : ℝ) : ℂ) = 1 := by exact_mod_cast r1
    rw [re, ringC_eq, nv]
    generalize ((a * Real.cosh v.1 : ℝ) : ℂ) = X at *
    generalize ((ε * ρ : ℝ) : ℂ) = Y at *
    generalize ((ε⁻¹ * (a * Real.cosh x₀.1)⁻¹ : ℝ) : ℂ) = Z at *
    generalize (Real.cos v.2 : ℂ) = c at *
    generalize (Real.sin v.2 : ℂ) = s at *
    linear_combination (c ^ 2 + s ^ 2) * d v * r1' + d v * r2 - X * Y * Z * d v * s ^ 2 * Complex.I_sq
  have dom := (box_domain mem).2.1
  have m0 : 0 < ‖1 + rel (60 * ε, par x₀ ν v)‖ := norm_pos_iff.mpr (Complex.slitPlane_ne_zero (box_domain mem).1)
  have pg : (par x₀ ν v).2.1 * Real.exp (-(par x₀ ν v).1.1) = Real.exp (-v.1) := pe
  have sh : shiftPar (60 * ε, par x₀ ν v) = (Real.log (stretch (Real.exp (-v.1)) ‖1 + rel (60 * ε, par x₀ ν v)‖), (1 + rel (60 * ε, par x₀ ν v)).arg) := by
    simp only [shiftPar, pg]
  simp only [pg] at dom
  have hc := (cosh_stretch m0 dom.le).2
  have pol := Complex.norm_mul_cos_add_sin_mul_I (1 + rel (60 * ε, par x₀ ν v))
  have goal' : ringC a v + d v = ringC a v * (1 + rel (60 * ε, par x₀ ν v)) := by rw [mul_add, mul_one, dv]
  rw [goal', sh, ringC_eq, ringC_eq]
  simp only [Prod.fst_add, Prod.snd_add]
  rw [hc]
  generalize 1 + rel (60 * ε, par x₀ ν v) = w at *
  push_cast
  rw [Complex.cos_add, Complex.sin_add]
  linear_combination (a : ℂ) * Complex.cosh v.1 * (Complex.cos v.2 + Complex.sin v.2 * Complex.I) * pol -
    (a : ℂ) * Complex.cosh v.1 * ‖w‖ * Complex.sin v.2 * Complex.sin w.arg * Complex.I_sq

/-- **One coordinate on a neck.** Let the horizontal part of a chart over the patch `D` at `x₀ = (σ₀,φ₀)`, `σ₀ ≥ 2`, be `a cosh σ e^{iφ} + d` with
`d/(a cosh σ₀)` bounded by `ε ≤ 1/60` with three derivatives. Then it is `a cosh σ' e^{iφ'}` at `(σ',φ') = (σ,φ) + η`, where `η` is bounded by `C ε` with three
derivatives. `C` does not depend on the waist `a`, on the patch or on `d`. -/
theorem neck_coordinate : ∃ C : ℝ, 0 ≤ C ∧ ∀ (a ε : ℝ) (D : Set (ℝ × ℝ)) (x₀ : ℝ × ℝ) (d : ℝ × ℝ → ℂ), 0 < a → 2 ≤ x₀.1 → |x₀.2| ≤ 4 → IsOpen D →
    D ⊆ ball x₀ 1 → 0 ≤ ε → ε ≤ 1 / 60 → C3Bound D ε (fun v => (a * Real.cosh x₀.1)⁻¹ • d v) →
    ∃ η : ℝ × ℝ → ℝ × ℝ, C3Bound D (C * ε) η ∧ ∀ v ∈ D, ringC a (v + η v) = ringC a v + d v := by
  have sι : ContDiff ℝ ∞ fun z : ℝ × Par => ((0 : ℝ), z.2) := by fun_prop
  obtain ⟨C, hC, fam⟩ := vanishing_comp (Ψ := fun z : ℝ × Par => shiftPar z - shiftPar (0, z.2)) (W := parDomain ∩ (fun z : ℝ × Par => ((0 : ℝ), z.2)) ⁻¹' parDomain)
    (parDomain_open.inter (parDomain_open.preimage sι.continuous))
    ((shiftPar_smooth.mono inter_subset_left).sub (shiftPar_smooth.comp sι.contDiffOn fun _ h => h.2)) (fun x => sub_self _) parBox_compact
    (fun z hz => ⟨box_domain hz, box_domain ⟨⟨le_rfl, zero_le_one⟩, hz.2⟩⟩) (B := 2) (by norm_num)
  refine ⟨C * 60, by positivity, fun a ε D x₀ d ha hσ hφ hD hDb hε hε1 hd => ?_⟩
  have L0 : 0 < a * Real.cosh x₀.1 := mul_pos ha (Real.cosh_pos _)
  rcases hε.eq_or_lt with rfl | ε0
  · refine ⟨fun _ => 0, ⟨contDiffOn_const, fun j _ v _ => ?_⟩, fun v hv => ?_⟩
    · have : iteratedFDeriv ℝ j (fun _ : ℝ × ℝ => (0 : ℝ × ℝ)) v = 0 := by
        have := iteratedFDeriv_fun_zero (𝕜 := ℝ) (E := ℝ × ℝ) (F := ℝ × ℝ) (n := j)
        exact congrFun this v
      rw [this, norm_zero, mul_zero]
    · have := hd.bound 0 (by norm_num) v hv
      rw [norm_iteratedFDeriv_zero, norm_le_zero_iff, smul_eq_zero] at this
      rw [this.resolve_left (inv_ne_zero L0.ne'), add_zero, add_zero]
  let ν : ℝ × ℝ → ℂ := fun v => ε⁻¹ • (a * Real.cosh x₀.1)⁻¹ • d v
  have hν : C3Bound D 1 ν := (hd.smul hD (inv_nonneg.mpr hε)).mono (inv_mul_cancel₀ ε0.ne').le
  have hg := par_mem hσ hφ hDb hν
  obtain ⟨sg, bg⟩ := par_bound (x₀ := x₀) hD hν
  have hτ : 60 * ε ∈ Icc (0 : ℝ) 1 := ⟨by positivity, by linarith⟩
  refine ⟨fun v => shiftPar (60 * ε, par x₀ ν v) - shiftPar (0, par x₀ ν v), (fam (60 * ε) D _ hτ hD hg sg bg).mono (le_of_eq (by ring)), fun v hv => ?_⟩
  beta_reduce
  rw [shiftPar_zero (hg hv), sub_zero]
  exact shift_equation ha ε0 hε1 (by simp only [ν, Complex.real_smul]; push_cast; ring) (hg hv)

/-- The reflection `σ ↦ -σ`. -/
def flip : ℝ × ℝ →L[ℝ] ℝ × ℝ := (-ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)

theorem flip_apply (v : ℝ × ℝ) : flip v = (-v.1, v.2) := rfl

theorem flip_flip (v : ℝ × ℝ) : flip (flip v) = v := by simp [flip_apply]

theorem norm_flip_le : ‖flip‖ ≤ 1 :=
  flip.opNorm_le_bound zero_le_one fun v => by simp [flip_apply, Prod.norm_def]

theorem ringC_flip (a : ℝ) (v : ℝ × ℝ) : ringC a (flip v) = ringC a v := by simp [ringC, flip_apply, Real.cosh_neg]

theorem C3Bound.flip {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] {D : Set (ℝ × ℝ)} (hD : IsOpen D) {M : ℝ} {f : ℝ × ℝ → G}
    (hf : C3Bound D M f) : C3Bound (Jets.flip ⁻¹' D) M fun v => f (Jets.flip v) := by
  have oD : IsOpen (Jets.flip ⁻¹' D) := hD.preimage Jets.flip.continuous
  refine ⟨hf.smooth.comp Jets.flip.contDiff.contDiffOn fun _ h => h, fun j hj v hv => ?_⟩
  have h := Jets.flip.iteratedFDerivWithin_comp_right (hf.smooth.of_le (by exact_mod_cast hj : (j : WithTop ℕ∞) ≤ 3)) hD.uniqueDiffOn oD.uniqueDiffOn hv (i := j) le_rfl
  rw [iteratedFDerivWithin_of_isOpen j oD hv, iteratedFDerivWithin_of_isOpen j hD hv] at h
  change iteratedFDeriv ℝ j (fun v => f (Jets.flip v)) v = _ at h
  rw [h]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  have p1 : ∏ _i : Fin j, ‖Jets.flip‖ ≤ 1 := by
    rw [Finset.prod_const]; exact pow_le_one₀ (norm_nonneg _) norm_flip_le
  exact (mul_le_of_le_one_right (norm_nonneg _) p1).trans (hf.bound j hj _ hv)

/-- **One coordinate on a neck, both sides**: `neck_coordinate` for `|σ₀| ≥ 2`. -/
theorem neck_coordinate_sides : ∃ C : ℝ, 0 ≤ C ∧ ∀ (a ε : ℝ) (D : Set (ℝ × ℝ)) (x₀ : ℝ × ℝ) (d : ℝ × ℝ → ℂ), 0 < a → 2 ≤ |x₀.1| → |x₀.2| ≤ 4 → IsOpen D →
    D ⊆ ball x₀ 1 → 0 ≤ ε → ε ≤ 1 / 60 → C3Bound D ε (fun v => (a * Real.cosh x₀.1)⁻¹ • d v) →
    ∃ η : ℝ × ℝ → ℝ × ℝ, C3Bound D (C * ε) η ∧ ∀ v ∈ D, ringC a (v + η v) = ringC a v + d v := by
  obtain ⟨C, hC, h⟩ := neck_coordinate
  refine ⟨C, hC, fun a ε D x₀ d ha hσ hφ hD hDb hε hε1 hd => ?_⟩
  rcases le_abs.mp hσ with h1 | h1
  · exact h a ε D x₀ d ha h1 hφ hD hDb hε hε1 hd
  have oD : IsOpen (flip ⁻¹' D) := hD.preimage flip.continuous
  have sub : flip ⁻¹' D ⊆ ball (flip x₀) 1 := fun v hv => by
    have := mem_ball.mp (hDb hv)
    rw [mem_ball]
    refine lt_of_le_of_lt ?_ this
    rw [dist_eq_norm, dist_eq_norm, ← flip_flip v, ← map_sub, flip_flip]
    exact (flip.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) norm_flip_le)
  have ch : Real.cosh (flip x₀).1 = Real.cosh x₀.1 := Real.cosh_neg _
  obtain ⟨η, b, e⟩ := h a ε (flip ⁻¹' D) (flip x₀) (fun v => d (flip v)) ha h1 hφ oD sub hε hε1 (by rw [ch]; exact hd.flip hD)
  have back : flip ⁻¹' (flip ⁻¹' D) = D := by ext v; simp only [mem_preimage, flip_flip]
  have b2 := (b.flip oD).clm (oD.preimage flip.continuous) flip norm_flip_le
  rw [back] at b2
  refine ⟨fun v => flip (η (flip v)), b2, fun v hv => ?_⟩
  have := e (flip v) (by rw [mem_preimage, flip_flip]; exact hv)
  rw [flip_flip, ringC_flip] at this
  rw [← this, ← ringC_flip a (v + _), map_add, flip_flip]


end Steklov.Realization.Analytic.Jets
