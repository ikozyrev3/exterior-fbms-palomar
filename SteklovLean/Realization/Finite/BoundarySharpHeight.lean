module

public import SteklovLean.Realization.Finite.BoundaryHeightTransfer
public import SteklovLean.Realization.Finite.BoundarySharpIntegral

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite.BoundaryCollar
set_option backward.isDefEq.respectTransparency false

theorem sharp_height (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ a : ℝ, -1/2 ≤ a → ∀ b t θ δ : ℝ, b ≤ t →
      θ ∈ Icc 0 (2*Real.pi) → 0 < δ → δ ≤ 1 →
      δ ≤ t-b + angleChord (θ : Real.Angle) →
      ContDiffAt ℝ ∞ (heightKernel a b) (t,θ) ∧
      ‖iteratedFDeriv ℝ n (heightKernel a b) (t,θ)‖ ≤ C * (3+|Real.log δ|) / δ^n := by
  choose C hC h using sharp_kernel
  let B := ∑ i ∈ Finset.range (n+1), C i
  have hB : 0 < B := Finset.sum_pos (fun i _ => hC i) (Finset.nonempty_range_iff.mpr (by omega))
  have hf : ContDiff ℝ ∞ coordinates := by unfold coordinates; fun_prop
  let K := (Icc (0:ℝ) 1 ×ˢ Icc 0 (2*Real.pi)) ×ˢ ({0} : Set (ℝ × ℝ))
  have hK : IsCompact K := (isCompact_Icc.prod isCompact_Icc).prod isCompact_singleton
  obtain ⟨D,hD,hj⟩ := compact_bounds hK (fun p _ => hf.contDiffAt (x := p)) n
  have hD0 : 0 < D := by linarith
  refine ⟨n.factorial*B*D^n, by positivity, ?_⟩
  intro a ha b t θ δ ht hθ hd hd1 hsep
  let p := (Real.exp (-(t-b)),θ)
  let G := fun y : ℝ × ℝ => kernel a y.1 y.2
  have hp : (p,0) ∈ K := ⟨⟨⟨(Real.exp_pos _).le,Real.exp_le_one_iff.mpr (by linarith)⟩,hθ⟩,rfl⟩
  have hu : IsUnit (denominator p) := unit_of_gap
    (by positivity : 0 < δ^2/16) (chord_gap (sub_nonneg.mpr ht) hd hd1 hsep)
  have hg : ContDiffAt ℝ ∞ G p := kernel_smooth (by linarith : -1 < a) hu
  refine ⟨hg.comp (t,θ) (f := fun z : ℝ × ℝ => (Real.exp (-(z.1-b)),z.2)) (by fun_prop),?_⟩
  have he : coordinates (p,0) = p := by simp [coordinates]
  have hg' : ContDiffAt ℝ ∞ G (coordinates (p,0)) := he.symm ▸ hg
  have hbound : ∀ i, i ≤ n → ‖iteratedFDeriv ℝ i G (coordinates (p,0))‖ ≤ B * (3+|Real.log δ|) / δ^n := by
    intro i hi
    rw [he]
    apply (h i a ha (t-b) θ δ (sub_nonneg.mpr ht) hθ hd hd1 hsep).trans
    have hiB : C i ≤ B := Finset.single_le_sum (f := C) (fun j _ => (hC j).le)
      (Finset.mem_range.mpr (by omega : i < n+1))
    rw [mul_comm (3+|Real.log δ|)]
    exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right hiB (by positivity)) (by positivity)
      (pow_le_pow_of_le_one hd.le hd1 (by omega))
  have hh := norm_iteratedFDeriv_comp_finite_germs n (hf.contDiffAt.of_le (by simp))
    (hg'.of_le (by simp)) _ D hbound (fun i hi hin =>
      (hj _ hp i hin).trans (le_self_pow₀ hD (by omega)))
  have hs := parameterSlice_iteratedFDeriv_norm_le p 0 n (hg'.comp (p,0) hf.contDiffAt)
  have eq : (fun y => (G ∘ coordinates) (p,y)) =
      (fun y => heightKernel a b ((t,θ)+y)) := by
    funext y
    simp only [G,coordinates,p,Function.comp_apply,heightKernel,Prod.fst_add,Prod.snd_add,← Real.exp_add]
    rw [show -(t-b) + -y.1 = -(t+y.1-b) by ring]
  rw [eq,iteratedFDeriv_comp_add_left,add_zero] at hs
  exact (hs.trans hh).trans_eq (by ring)

theorem sharp_centered (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ c ∈ Icc (1/2 : ℝ) (3/4), ∀ t θ δ : ℝ,
      Real.artanh c ≤ t → θ ∈ Icc 0 (2*Real.pi) → 0 < δ → δ ≤ 1 →
      δ ≤ t-Real.artanh c + angleChord (θ : Real.Angle) →
      ContDiffAt ℝ ∞ (centered c) (t,θ) ∧
      ‖iteratedFDeriv ℝ n (centered c) (t,θ)‖ ≤ C * (3+|Real.log δ|) / δ^n := by
  choose C hC h using sharp_height
  obtain ⟨B,hB,hcoeff⟩ := coefficient_bound n
  have hB0 : 0 < B := by linarith
  let D := ∑ i ∈ Finset.range (n+1), (n.choose i : ℝ) * B * C (n-i)
  have hD : 0 ≤ D := Finset.sum_nonneg (fun i _ =>
    mul_nonneg (by positivity) (hC _).le)
  refine ⟨2*D+1,by positivity,?_⟩
  intro c hc t θ δ ht hθ hd hd1 hsep
  have ht0 := (Real.artanh_nonneg (show 0 ≤ c by linarith [hc.1])).trans ht
  have ha : -1/2 ≤ c-Real.sqrt (1-c^2) := by
    linarith [hc.1,Real.sqrt_le_one.mpr (show 1-c^2 ≤ 1 by nlinarith)]
  have hb : -1/2 ≤ c+Real.sqrt (1-c^2) := by linarith [hc.1,Real.sqrt_nonneg (1-c^2)]
  have prod (a : ℝ) (ha : -1/2 ≤ a) (f : ℝ × ℝ → ℝ)
      (hf : ContDiffAt ℝ ∞ f (t,θ))
      (hj : ∀ i ≤ n, ‖iteratedFDeriv ℝ i f (t,θ)‖ ≤ B) :
      ContDiffAt ℝ ∞ (fun z => f z * heightKernel a (Real.artanh c) z) (t,θ) ∧
      ‖iteratedFDeriv ℝ n (fun z => f z * heightKernel a (Real.artanh c) z) (t,θ)‖ ≤
        D * (3+|Real.log δ|) / δ^n := by
    have hg := (h n a ha _ _ _ _ ht hθ hd hd1 hsep).1
    refine ⟨hf.mul hg,(iteratedFDeriv_mul_norm_bound_at _ _ _ n hf hg).trans ?_⟩
    unfold D
    rw [Finset.sum_mul,Finset.sum_div]
    apply Finset.sum_le_sum
    intro i hi
    have hg' := (h (n-i) a ha _ _ _ _ ht hθ hd hd1 hsep).2
    rw [mul_assoc _ (C (n-i)),mul_div_assoc]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hj i (by simp at hi; omega)) (by positivity))
      (hg'.trans (div_le_div₀ (mul_nonneg (hC _).le (by positivity)) le_rfl (by positivity)
        (pow_le_pow_of_le_one hd.le hd1 (by omega)))) (norm_nonneg _) (by positivity)
  have hw : ContDiffAt ℝ ∞ (fun z : ℝ × ℝ => weight c z.1) (t,θ) := by unfold weight; fun_prop
  have hm := prod _ ha _ hw (fun i hi => (hcoeff c hc t θ ht0 i hi).2.1)
  have hp := prod _ hb (fun z => 1-weight c z.1) (contDiffAt_const.sub hw)
    (fun i hi => (hcoeff c hc t θ ht0 i hi).2.2)
  refine ⟨hm.1.add hp.1, ?_⟩
  unfold centered
  rw [fun_iteratedFDeriv_add_apply (hm.1.of_le (by simp)) (hp.1.of_le (by simp))]
  apply ((norm_add_le _ _).trans (add_le_add hm.2 hp.2)).trans
  rw [← add_div,← add_mul]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) (by positivity)

theorem sharp_critical (n : ℕ) :
    ∃ B C : ℝ, 0 < B ∧ 0 < C ∧ ∀ d : ℝ, 0 < d → d ≤ 1/2 →
      let c := realizationCriticalParameter d
      ∀ t θ δ : ℝ, Real.artanh c ≤ t → 0 < δ → δ ≤ 1 →
      δ ≤ t-Real.artanh c + angleChord (θ : Real.Angle) →
      (∀ v, field c t θ = boundaryCylinderPolePullback c v t θ) ∧
      ContDiffAt ℝ ∞ (fun z : ℝ × ℝ => field c z.1 z.2) (t,θ) ∧
      ‖iteratedFDeriv ℝ n (fun z : ℝ × ℝ => field c z.1 z.2) (t,θ)‖ ≤
        B/(2*d) + C*(3+|Real.log δ|)/δ^n := by
  obtain ⟨C,hC,h⟩ := sharp_centered n
  obtain ⟨B,hB,hcoeff⟩ := coefficient_bound n
  refine ⟨B,C,by linarith,hC,?_⟩
  intro d hd hd1 c t θ δ ht hδ hδ1 hsep
  have hc : c ∈ Icc (1/2 : ℝ) (3/4) := by
    refine ⟨realizationCriticalParameter_ge_half hd1,?_⟩
    have hs : c^2 = (1-d)/2 := Real.sq_sqrt (by linarith)
    nlinarith
  have hc0 : 0 < c := by linarith [hc.1]
  have hc1 : c < 1 := by linarith [hc.2]
  have hcrit : criticality c = d := realizationCriticalParameter_criticality (by linarith)
  obtain ⟨φ,hφ,he,htrace⟩ := wrap hδ hsep
  have hs : δ ≤ t-Real.artanh c + angleChord (φ : Real.Angle) := by rwa [he]
  refine ⟨native_eq hc0 hc1 ht hδ hsep, ?_, ?_⟩
  · have hu := unit_of_gap (z := (Real.exp (-(t-Real.artanh c)),θ))
      (by positivity : 0 < δ^2/16) (chord_gap (sub_nonneg.mpr ht) hδ hδ1 hsep)
    exact field_smooth hc0 hc1 hu
  let F := fun z : ℝ × ℝ => field c z.1 z.2
  have heq : (fun z => F ((t,θ)+z)) = (fun z => F ((t,φ)+z)) := by
    funext z
    apply field_period
    simp only [Prod.snd_add,Real.Angle.coe_add,he]
  have hj := congrArg (fun f => iteratedFDeriv ℝ n f (0 : ℝ × ℝ)) heq
  rw [iteratedFDeriv_comp_add_left,iteratedFDeriv_comp_add_left,add_zero,add_zero] at hj
  let W := fun z : ℝ × ℝ => radialW z.1
  have hW : ContDiffAt ℝ ∞ W (t,φ) := by unfold W; fun_prop
  have hsplit : F = fun z => (1/(2*d)) • W z + centered c z := by
    funext z
    simp only [F,W,field,centered,heightKernel,hcrit,smul_eq_mul,mul_one,div_eq_inv_mul]
  obtain ⟨hg,hj'⟩ := h c hc t φ δ ht hφ hδ hδ1 hs
  change ‖iteratedFDeriv ℝ n F (t,θ)‖ ≤ _
  have hw : ContDiffAt ℝ ∞ (fun z => (1/(2*d)) • W z) (t,φ) := by fun_prop
  rw [hj,hsplit,fun_iteratedFDeriv_add_apply (hw.of_le (by simp)) (hg.of_le (by simp))]
  apply (norm_add_le _ _).trans
  apply add_le_add _ hj'
  rw [iteratedFDeriv_const_smul_apply' (hW.of_le (by simp)), norm_smul,Real.norm_eq_abs,
    abs_of_pos (by positivity : 0 < 1/(2*d))]
  have ht0 := (Real.artanh_nonneg hc0.le).trans ht
  exact (mul_le_mul_of_nonneg_left (hcoeff c hc t φ ht0 n le_rfl).1
    (by positivity : 0 ≤ 1/(2*d))).trans_eq (by ring)


