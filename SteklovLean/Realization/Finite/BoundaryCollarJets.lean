module

public import Mathlib.Topology.ContinuousMap.Units
public import SteklovLean.Realization.Finite.BoundaryCollarKernel
public import SteklovLean.Realization.Finite.FiniteInverseJetBounds
public import SteklovLean.Realization.Finite.NonreflectedJointJets
public import SteklovLean.Realization.Finite.PoleAwayBound

@[expose] public section

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite.BoundaryCollar
set_option backward.isDefEq.respectTransparency false
abbrev R := C(Icc (0 : ℝ) 1, ℝ)

def average (a : ℝ) (f : R) : ℝ :=
  ∫ r : ℝ in 0..1, -(r^a) * f (projIcc 0 1 zero_le_one r)

theorem average_bound {a : ℝ} (ha : -1 < a) (f : R) :
    ‖average a f‖ ≤ 1/(a+1)*‖f‖ := by
  have hi := boundaryKernel_radial_moment ha
  rw [← hi.2, ← intervalIntegral.integral_mul_const]
  apply intervalIntegral.norm_integral_le_of_norm_le zero_le_one _ (hi.1.mul_const _)
  apply ae_of_all
  intro r hr
  have hp := Real.rpow_nonneg hr.1.le a
  rw [norm_mul,norm_neg,Real.norm_eq_abs,abs_of_nonneg hp]
  exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm _) hp

def integrate {a : ℝ} (ha : -1 < a) : R →L[ℝ] ℝ := by
  have hi (f : R) : IntervalIntegrable
      (fun r => -(r^a)*f (projIcc 0 1 zero_le_one r)) volume 0 1 := by
    exact (boundaryKernel_radial_moment ha).1.neg.mul_continuousOn
      (show Continuous (fun r => f (projIcc 0 1 zero_le_one r)) by fun_prop).continuousOn
  let L : R →ₗ[ℝ] ℝ :=
    { toFun := average a
      map_add' := by
        intro f g
        simp only [average, ContinuousMap.add_apply, mul_add]
        exact intervalIntegral.integral_add (hi f) (hi g)
      map_smul' := by
        intro k f
        simp only [average, ContinuousMap.smul_apply, smul_eq_mul, RingHom.id_apply]
        rw [← intervalIntegral.integral_const_mul]
        apply intervalIntegral.integral_congr
        intro r _
        ring }
  exact L.mkContinuous (1/(a+1)) (average_bound ha)

theorem integrate_norm {a : ℝ} (ha : -1 < a) : ‖integrate ha‖ ≤ 1/(a+1) :=
  (integrate ha).opNorm_le_bound (by have : 0 < a+1 := (by linarith); positivity) (average_bound ha)

def radius : R := ⟨fun r => r, continuous_subtype_val⟩

def denominator (z : ℝ × ℝ) : R :=
  1 - (2*z.1*Real.cos z.2) • radius + z.1^2 • (radius*radius)

def numerator (z : ℝ × ℝ) : R :=
  z.1 • (Real.cos z.2 • (1 : R) - z.1 • radius)

def resolvent (z : ℝ × ℝ) : R := numerator z * Ring.inverse (denominator z)

theorem denom_apply (z : ℝ × ℝ) (r : Icc (0:ℝ) 1) :
    denominator z r = boundaryRadialLogDenominator (z.1*r) z.2 := by
  simp [denominator, radius,boundaryRadialLogDenominator]
  ring

theorem denom_smooth : ContDiff ℝ ∞ denominator := by unfold denominator; fun_prop
theorem num_smooth : ContDiff ℝ ∞ numerator := by unfold numerator; fun_prop

theorem smooth {z : ℝ × ℝ} (hu : IsUnit (denominator z)) :
    ContDiffAt ℝ ∞ resolvent z := by
  have hi : ContDiffAt ℝ ∞ Ring.inverse (denominator z) := by
    obtain ⟨u,he⟩ := hu
    rw [← he]
    exact contDiffAt_ringInverse ℝ u
  exact num_smooth.contDiffAt.mul (hi.comp z denom_smooth.contDiffAt)

theorem resolvent_apply {z : ℝ × ℝ} (hu : IsUnit (denominator z)) (r : Icc (0:ℝ) 1) :
    resolvent z r = z.1 * boundaryRadialResolvent (z.1*r) z.2 := by
  have h := congrArg (fun f : R => f r) (Ring.inverse_mul_cancel _ hu)
  change Ring.inverse (denominator z) r * denominator z r = 1 at h
  have he := eq_inv_of_mul_eq_one_left h
  rw [resolvent, ContinuousMap.mul_apply,he,denom_apply]
  simp [numerator,radius,boundaryRadialResolvent,div_eq_mul_inv,mul_assoc]

theorem kernel_germ {a : ℝ} (ha : -1 < a) {z : ℝ × ℝ} (hu : IsUnit (denominator z)) :
    (fun p : ℝ × ℝ => kernel a p.1 p.2) =ᶠ[𝓝 z] integrate ha ∘ resolvent := by
  filter_upwards [(Units.isOpen.preimage denom_smooth.continuous).mem_nhds hu] with p hp
  change kernel a p.1 p.2 = average a (resolvent p)
  apply intervalIntegral.integral_congr
  intro r hr
  rw [uIcc_of_le zero_le_one] at hr
  dsimp only
  change IsUnit (denominator p) at hp
  rw [projIcc_of_mem zero_le_one hr,resolvent_apply hp]

theorem kernel_smooth {a : ℝ} (ha : -1 < a) {z : ℝ × ℝ} (hu : IsUnit (denominator z)) :
    ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => kernel a p.1 p.2) z :=
  ((integrate ha).contDiff.contDiffAt.comp z (smooth hu)).congr_of_eventuallyEq (kernel_germ ha hu)

theorem kernel_bound {a : ℝ} (ha : -1 < a) {z : ℝ × ℝ} (hu : IsUnit (denominator z)) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (fun p : ℝ × ℝ => kernel a p.1 p.2) z‖ ≤
      1/(a+1) * ‖iteratedFDeriv ℝ n resolvent z‖ := by
  rw [((kernel_germ ha hu).iteratedFDeriv ℝ n).eq_of_nhds]
  exact ((integrate ha).norm_iteratedFDeriv_comp_left (smooth hu)
    (show (n : ℕ∞ω) ≤ ∞ by simp)).trans (mul_le_mul_of_nonneg_right (integrate_norm ha) (norm_nonneg _))


theorem jet_transfer {z : ℝ × ℝ} (hu : IsUnit (denominator z)) (n : ℕ)
    {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ r : Icc (0:ℝ) 1, ‖iteratedFDeriv ℝ n
      (fun p : ℝ × ℝ => p.1 * boundaryRadialResolvent (p.1*r) p.2) z‖ ≤ B) :
    ‖iteratedFDeriv ℝ n resolvent z‖ ≤ B := by
  apply ContinuousMultilinearMap.opNorm_le_bound hB
  intro v
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro r
  let L : R →L[ℝ] ℝ := ContinuousMap.evalCLM ℝ r
  have he : L ∘ resolvent =ᶠ[𝓝 z]
      (fun p : ℝ × ℝ => p.1 * boundaryRadialResolvent (p.1*r) p.2) := by
    filter_upwards [(Units.isOpen.preimage denom_smooth.continuous).mem_nhds hu] with p hp
    exact resolvent_apply (z := p) hp r
  have hh := h r
  rw [← (he.iteratedFDeriv ℝ n).eq_of_nhds,
    L.iteratedFDeriv_comp_left (smooth hu) (by simp)] at hh
  exact (ContinuousMultilinearMap.le_opNorm _ v).trans
    (mul_le_mul_of_nonneg_right hh (by positivity))

theorem unit_of_gap {z : ℝ × ℝ} {ε : ℝ} (hε : 0 < ε)
    (hg : ∀ r : Icc (0:ℝ) 1, ε ≤ boundaryRadialLogDenominator (z.1*r) z.2) :
    IsUnit (denominator z) := by
  apply (ContinuousMap.isUnit_iff_forall_ne_zero _).mpr
  intro r
  rw [denom_apply]
  exact (hε.trans_le (hg r)).ne'

theorem field_smooth {c t θ : ℝ} (hc : 0 < c) (hc1 : c < 1)
    (hu : IsUnit (denominator (Real.exp (-(t-Real.artanh c)),θ))) :
    ContDiffAt ℝ ∞ (fun z : ℝ × ℝ => field c z.1 z.2) (t,θ) := by
  have h (a : ℝ) (ha : -1 < a) : ContDiffAt ℝ ∞ (fun z : ℝ × ℝ =>
      kernel a (Real.exp (-(z.1-Real.artanh c))) z.2) (t,θ) :=
    (kernel_smooth ha hu).comp (t,θ)
      (f := fun z : ℝ × ℝ => (Real.exp (-(z.1-Real.artanh c)),z.2)) (by fun_prop)
  have hi := boundaryShiftKernel_indices hc hc1
  have hm := h _ hi.1
  have hp := h _ hi.2
  unfold field weight
  dsimp only
  fun_prop

/-- Smooth extension at every point of the closed cylinder in the punctured chart. -/
theorem smooth_extension {c t θ : ℝ} (hc : 0 < c) (hc1 : c < 1) (ht : Real.artanh c ≤ t)
    (hθ : t = Real.artanh c → θ ∈ Ioo (0:ℝ) (2*Real.pi))
    (v : AddCircle (2*Real.pi)) :
    ContDiffAt ℝ ∞ (fun z : ℝ × ℝ => field c z.1 z.2) (t,θ) ∧
    field c t θ = boundaryCylinderPolePullback c v t θ := by
  refine ⟨field_smooth hc hc1 ?_, closed_eq hc hc1 ht hθ v⟩
  apply (ContinuousMap.isUnit_iff_forall_ne_zero _).mpr
  intro r
  rw [denom_apply]
  dsimp only
  rcases ht.eq_or_lt with he | he
  · subst t
    simp only [sub_self,neg_zero,Real.exp_zero,one_mul]
    exact (boundaryRadialLogDenominator_closed_pos r.property (hθ rfl).1 (hθ rfl).2).ne'
  · exact (boundaryRadialLogDenominator_pos (mul_nonneg (Real.exp_pos _).le r.property.1)
      ((mul_le_of_le_one_right (Real.exp_pos _).le r.property.2).trans_lt
        (Real.exp_lt_one_iff.mpr (by linarith))) θ).ne'

theorem compact_bounds {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {K : Set E} (hK : IsCompact K)
    {f : E → F} (hf : ∀ x ∈ K, ContDiffAt ℝ ∞ f x) (n : ℕ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ x ∈ K, ∀ i ≤ n, ‖iteratedFDeriv ℝ i f x‖ ≤ B := by
  induction n with
  | zero =>
    obtain ⟨B,hB⟩ := hK.bddAbove_image (show ContinuousOn (fun x => ‖f x‖) K from
      fun x hx => (hf x hx).continuousAt.norm.continuousWithinAt)
    refine ⟨max 1 B, le_max_left _ _, ?_⟩
    intro x hx i hi
    obtain rfl := Nat.eq_zero_of_le_zero hi
    rw [norm_iteratedFDeriv_zero]
    exact (hB (mem_image_of_mem _ hx)).trans (le_max_right _ _)
  | succ n ih =>
    obtain ⟨A,hA,h⟩ := ih
    obtain ⟨B,hB⟩ := hK.bddAbove_image
      (show ContinuousOn (fun x => ‖iteratedFDeriv ℝ (n+1) f x‖) K from
        fun x hx => ((hf x hx).continuousAt_iteratedFDeriv (by simp)).norm.continuousWithinAt)
    refine ⟨max A B,hA.trans (le_max_left _ _),?_⟩
    intro x hx i hi
    rcases Nat.eq_or_lt_of_le hi with rfl | hi
    · exact (hB (mem_image_of_mem _ hx)).trans (le_max_right _ _)
    · exact (h x hx i (by omega)).trans (le_max_left _ _)

theorem quotient_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} (hK : IsCompact K) {f g : E → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ K, ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ε ≤ g x →
      ‖iteratedFDeriv ℝ n (fun y => f y / g y) x‖ ≤ C / ε^(n+1) := by
  obtain ⟨A,hA,hfA⟩ := compact_bounds hK (fun x _ => hf.contDiffAt (x := x)) n
  obtain ⟨D,hD,hgD⟩ := compact_bounds hK (fun x _ => hg.contDiffAt (x := x)) n
  let Q := fun p : ℝ × ℝ => p.1 / p.2
  have hQ (p : ℝ × ℝ) (hp : p ∈ (Icc (-A) A ×ˢ ({1} : Set ℝ))) :
      ContDiffAt ℝ ∞ Q p := contDiffAt_fst.div contDiffAt_snd (by rw [show p.2 = 1 from hp.2]; simp)
  obtain ⟨B,hB,hQB⟩ := compact_bounds (isCompact_Icc.prod isCompact_singleton) hQ n
  let M := max A D
  have hM := hA.trans (le_max_left A D)
  have hm : 0 < M := lt_of_lt_of_le zero_lt_one hM
  have hb : 0 < B := by linarith
  refine ⟨n.factorial * B * M^n, by positivity, ?_⟩
  intro x hx ε hε hε1 hxg
  have hx0 := hε.trans_le hxg
  let F := fun y => (f y, (g x)⁻¹ • g y)
  have hF : ContDiff ℝ ∞ F := by unfold F; fun_prop
  have hmem : F x ∈ Icc (-A) A ×ˢ ({1} : Set ℝ) := by
    have h := hfA x hx 0 (Nat.zero_le _)
    rw [norm_iteratedFDeriv_zero,Real.norm_eq_abs] at h
    exact ⟨abs_le.mp h,show (g x)⁻¹ * g x = 1 from inv_mul_cancel₀ hx0.ne'⟩
  have hjet : ∀ i, 1 ≤ i → i ≤ n → ‖iteratedFDeriv ℝ i F x‖ ≤ (M/ε)^i := by
    intro i hi hin
    apply le_trans _ (le_self_pow₀ ((one_le_div hε).mpr (hε1.trans hM)) (by omega : i ≠ 0))
    unfold F
    have hs : ContDiffAt ℝ ∞ (fun y => (g x)⁻¹ • g y) x := by fun_prop
    rw [iteratedFDeriv_prodMk hf.contDiffAt hs (by simp),ContinuousMultilinearMap.opNorm_prod,
      iteratedFDeriv_const_smul_apply' (hg.contDiffAt.of_le (by simp)),norm_smul,
      Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hx0)]
    apply max_le
    · exact (hfA x hx i hin).trans ((le_max_left A D).trans (le_div_self hm.le hε hε1))
    · rw [div_eq_inv_mul]
      exact mul_le_mul (by simpa only [one_div] using one_div_le_one_div_of_le hε hxg)
        ((hgD x hx i hin).trans (le_max_right A D)) (norm_nonneg _) (by positivity)
  have hcomp := norm_iteratedFDeriv_comp_finite_germs n
    (hF.contDiffAt.of_le (by simp)) ((hQ _ hmem).of_le (by simp)) B (M/ε) (hQB _ hmem) hjet
  have he : (fun y => f y / g y) = fun y => (g x)⁻¹ • (Q ∘ F) y := by
    funext y
    simp only [Q,F,Function.comp_apply,smul_eq_mul,div_eq_mul_inv,mul_inv_rev,inv_inv]
    field_simp
  rw [he,iteratedFDeriv_const_smul_apply' (((hQ _ hmem).comp x hF.contDiffAt).of_le (by simp)),
    norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hx0)]
  apply (mul_le_mul_of_nonneg_left hcomp (inv_pos.mpr hx0).le).trans
  rw [pow_succ,div_pow]
  have hpos : 0 < ε^n := by positivity
  field_simp
  exact hxg

/-- Uniform joint jets of the integrated kernel with explicit loss in the
minimum denominator, including at radius one. -/
theorem polynomial_bound (K : Set (ℝ × ℝ)) (hK : IsCompact K) (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ a : ℝ, -1 < a → ∀ z ∈ K, ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      (∀ r : Icc (0:ℝ) 1, ε ≤ boundaryRadialLogDenominator (z.1*r) z.2) →
      ‖iteratedFDeriv ℝ n (fun p : ℝ × ℝ => kernel a p.1 p.2) z‖ ≤
        1/(a+1) * (C/ε^(n+1)) := by
  let f := fun p : ℝ × ℝ × ℝ => p.2.1 * (Real.cos p.2.2 - p.2.1*p.1)
  let g := fun p : ℝ × ℝ × ℝ => boundaryRadialLogDenominator (p.2.1*p.1) p.2.2
  have hf : ContDiff ℝ ∞ f := by unfold f; fun_prop
  have hg : ContDiff ℝ ∞ g := by unfold g boundaryRadialLogDenominator; fun_prop
  obtain ⟨C,hC,h⟩ := quotient_bound ((isCompact_Icc (a := (0:ℝ)) (b := 1)).prod hK) hf hg n
  refine ⟨C,hC,?_⟩
  intro a ha z hz ε hε hε1 hgap
  have hu := unit_of_gap (z := z) hε hgap
  have ha' : 0 < a+1 := by linarith
  apply (kernel_bound ha hu n).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply jet_transfer hu n (by positivity)
  intro r
  have hs : ContDiffAt ℝ ∞ (fun y => f y / g y) (r.val,z) :=
    hf.contDiffAt.div hg.contDiffAt (hε.trans_le (hgap r)).ne'
  have hh := (parameterSlice_iteratedFDeriv_norm_le r.val z n hs).trans
    (h (r.val,z) ⟨r.property,hz⟩ ε hε hε1 (hgap r))
  simpa only [f,g,boundaryRadialResolvent,mul_div_assoc] using hh

theorem chord_gap {x θ δ : ℝ} (hx : 0 ≤ x) (hd : 0 < δ) (hd1 : δ ≤ 1)
    (hsep : δ ≤ x + angleChord (θ : Real.Angle)) (r : Icc (0:ℝ) 1) :
    δ^2/16 ≤ boundaryRadialLogDenominator (Real.exp (-x)*r) θ := by
  have hp := mul_nonneg (Real.exp_pos (-x)).le r.property.1
  rcases le_total (δ/2) x with h | h
  · have h1 : Real.exp (-x) ≤ 1-δ/4 := by
      rw [Real.exp_neg,inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
      nlinarith [mul_le_mul_of_nonneg_left (Real.add_one_le_exp x)
        (by linarith : 0 ≤ 1-δ/4), mul_le_mul_of_nonneg_left h
        (by linarith : 0 ≤ 1-δ/4)]
    have hh := (mul_le_of_le_one_right (Real.exp_pos (-x)).le r.property.2).trans h1
    have hl := pow_le_pow_left₀ (by positivity : 0 ≤ δ/4)
      (show δ/4 ≤ 1-Real.exp (-x)*r by linarith) 2
    unfold boundaryRadialLogDenominator
    nlinarith [mul_le_mul_of_nonneg_left (Real.cos_le_one θ) hp]
  · have hh := pow_le_pow_left₀ (by positivity : 0 ≤ δ/2)
      (show δ/2 ≤ angleChord (θ : Real.Angle) by linarith) 2
    rw [angleChord_coe] at hh
    have he := boundaryRadialLog_norm_sq 1 θ
    simp only [Complex.ofReal_one,one_mul,boundaryRadialLogDenominator] at he
    nlinarith [boundaryRadialLogDenominator_lower hp θ]

theorem chord_bound (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ a : ℝ, -1/2 ≤ a → ∀ x θ δ : ℝ, 0 ≤ x →
      θ ∈ Icc 0 (2*Real.pi) → 0 < δ → δ ≤ 1 →
      δ ≤ x + angleChord (θ : Real.Angle) →
      ‖iteratedFDeriv ℝ n (fun p : ℝ × ℝ => kernel a p.1 p.2) (Real.exp (-x),θ)‖ ≤
        C / δ^(2*(n+1)) := by
  obtain ⟨C,hC,h⟩ := polynomial_bound (Icc 0 1 ×ˢ Icc 0 (2*Real.pi))
    (isCompact_Icc.prod isCompact_Icc) n
  refine ⟨2*C*16^(n+1),by positivity,?_⟩
  intro a ha x θ δ hx hθ hd hd1 hsep
  have he : Real.exp (-x) ∈ Icc (0:ℝ) 1 :=
    ⟨(Real.exp_pos _).le,Real.exp_le_one_iff.mpr (by linarith)⟩
  apply (h a (by linarith) (Real.exp (-x),θ) ⟨he,hθ⟩ (δ^2/16) (by positivity)
    (by nlinarith) (chord_gap hx hd hd1 hsep)).trans
  have hle : 1/(a+1) ≤ 2 := (div_le_iff₀ (by linarith : 0 < a+1)).mpr (by linarith)
  apply (mul_le_mul_of_nonneg_right hle (by positivity : 0 ≤ C/(δ^2/16)^(n+1))).trans
  rw [pow_mul,div_pow,div_div_eq_mul_div]
  exact le_of_eq (by ring)


