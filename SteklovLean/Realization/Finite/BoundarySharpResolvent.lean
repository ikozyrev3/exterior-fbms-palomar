module

public import SteklovLean.Realization.Finite.BoundaryCollarJets

@[expose] public section

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite.BoundaryCollar
set_option backward.isDefEq.respectTransparency false

theorem complex_quotient_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} (hK : IsCompact K) {f g : E → ℂ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ K, ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ε ≤ ‖g x‖ →
      ‖iteratedFDeriv ℝ n (fun y => f y / g y) x‖ ≤ C / ε^(n+1) := by
  obtain ⟨A,hA,hfA⟩ := compact_bounds hK (fun x _ => hf.contDiffAt (x := x)) n
  obtain ⟨D,hD,hgD⟩ := compact_bounds hK (fun x _ => hg.contDiffAt (x := x)) n
  let Q := fun p : ℂ × ℂ => p.1 / p.2
  have hQ (p : ℂ × ℂ) (hp : p ∈ (Metric.closedBall 0 A ×ˢ ({1} : Set ℂ))) :
      ContDiffAt ℝ ∞ Q p := by
        have hn : p.2 ≠ 0 := by rw [show p.2 = 1 from hp.2]; simp
        exact (show ContDiffAt ℂ ∞ Q p from contDiffAt_fst.div contDiffAt_snd hn).restrict_scalars ℝ
  obtain ⟨B,hB,hQB⟩ := compact_bounds ((isCompact_closedBall _ _).prod isCompact_singleton) hQ n
  let M := max A D
  have hM := hA.trans (le_max_left A D)
  have hm : 0 < M := lt_of_lt_of_le zero_lt_one hM
  have hb : 0 < B := by linarith
  refine ⟨n.factorial * B * M^n, by positivity, ?_⟩
  intro x hx ε hε hε1 hxg
  have hx0 := hε.trans_le hxg
  let F := fun y => (f y, (g x)⁻¹ • g y)
  have hF : ContDiff ℝ ∞ F := by unfold F; fun_prop
  have hmem : F x ∈ Metric.closedBall 0 A ×ˢ ({1} : Set ℂ) := by
    have h := hfA x hx 0 (Nat.zero_le _)
    rw [norm_iteratedFDeriv_zero] at h
    exact ⟨by simpa [Metric.mem_closedBall] using h,show (g x)⁻¹ * g x = 1 from inv_mul_cancel₀ (norm_pos_iff.mp hx0)⟩
  have hjet : ∀ i, 1 ≤ i → i ≤ n → ‖iteratedFDeriv ℝ i F x‖ ≤ (M/ε)^i := by
    intro i hi hin
    apply le_trans _ (le_self_pow₀ ((one_le_div hε).mpr (hε1.trans hM)) (by omega : i ≠ 0))
    unfold F
    have hs : ContDiffAt ℝ ∞ (fun y => (g x)⁻¹ • g y) x := by fun_prop
    rw [iteratedFDeriv_prodMk hf.contDiffAt hs (by simp),ContinuousMultilinearMap.opNorm_prod,
      iteratedFDeriv_const_smul_apply' (hg.contDiffAt.of_le (by simp)),norm_smul,
      norm_inv]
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
    field_simp [norm_pos_iff.mp hx0]
  rw [he,iteratedFDeriv_const_smul_apply' (((hQ _ hmem).comp x hF.contDiffAt).of_le (by simp)),
    norm_smul,norm_inv]
  apply (mul_le_mul_of_nonneg_left hcomp (inv_pos.mpr hx0).le).trans
  rw [pow_succ,div_pow]
  have hpos : 0 < ε^n := by positivity
  field_simp
  exact hxg

theorem cast_smooth {n : WithTop ℕ∞} : ContDiff ℝ n (fun x : ℝ => (x : ℂ)) :=
  Complex.ofRealCLM.contDiff
attribute [local fun_prop] cast_smooth

def complexDen (p : ℝ × ℝ × ℝ) : ℂ :=
  1 - ((p.2.1*p.1 : ℝ) : ℂ) * Complex.exp (p.2.2 * Complex.I)

theorem radial_jet (K : Set (ℝ × ℝ)) (hK : IsCompact K) (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ z ∈ K, ∀ r : Icc (0:ℝ) 1, ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ε ≤ ‖complexDen (r.val,z)‖ →
      ‖iteratedFDeriv ℝ n (fun p : ℝ × ℝ => p.1 * boundaryRadialResolvent (p.1*r) p.2) z‖ ≤
        C/ε^(n+1) := by
  let f := fun p : ℝ × ℝ × ℝ => (p.2.1 : ℂ) * Complex.exp (p.2.2 * Complex.I)
  have hf : ContDiff ℝ ∞ f := by unfold f; fun_prop
  have hg : ContDiff ℝ ∞ complexDen := by unfold complexDen; fun_prop
  obtain ⟨C,hC,h⟩ := complex_quotient_bound ((isCompact_Icc (a := (0:ℝ)) (b := 1)).prod hK) hf hg n
  refine ⟨C,hC,?_⟩
  intro z hz r ε hε hε1 hgap
  have hs : ContDiffAt ℝ ∞ (fun y => f y / complexDen y) (r.val,z) :=
    by
      have hn := norm_pos_iff.mp (hε.trans_le hgap)
      have hq : ContDiffAt ℂ ∞ (fun q : ℂ × ℂ => q.1 / q.2) (f (r.val,z),complexDen (r.val,z)) :=
        contDiffAt_fst.div contDiffAt_snd hn
      exact (hq.restrict_scalars ℝ).comp (r.val,z) (f := fun y => (f y,complexDen y)) (hf.contDiffAt.prodMk hg.contDiffAt)
  have hh := (parameterSlice_iteratedFDeriv_norm_le r.val z n hs).trans
    (h (r.val,z) ⟨r.property,hz⟩ ε hε hε1 hgap)
  have he : (fun p : ℝ × ℝ => p.1 * boundaryRadialResolvent (p.1*r) p.2) =
      Complex.reCLM ∘ (fun p => f (r.val,p) / complexDen (r.val,p)) := by
    funext p
    simp only [Function.comp_apply,f,complexDen,Complex.reCLM_apply,mul_div_assoc,
      Complex.re_ofReal_mul,boundaryRadialResolvent_eq_complex]
  rw [he]
  have hd := hs.comp z (f := fun p => (r.val,p)) (by fun_prop)
  apply (Complex.reCLM.norm_iteratedFDeriv_comp_left hd (show (n : ℕ∞ω) ≤ ∞ by simp)).trans
  have hn : ‖Complex.reCLM‖ ≤ 1 := Complex.reCLM.opNorm_le_bound zero_le_one (fun z => by simpa using Complex.abs_re_le_norm z)
  apply le_trans (mul_le_of_le_one_left (norm_nonneg _) hn)
  exact hh

theorem radial_gap {x θ δ : ℝ} (hx : 0 ≤ x) (hd : 0 < δ) (hd1 : δ ≤ 1)
    (hsep : δ ≤ x + angleChord (θ : Real.Angle)) (r : Icc (0:ℝ) 1) :
    (δ+1-r.val)/8 ≤ ‖complexDen (r.val,Real.exp (-x),θ)‖ := by
  have h1 : δ/4 ≤ ‖complexDen (r.val,Real.exp (-x),θ)‖ := by
    have hh := chord_gap hx hd hd1 hsep r
    rw [← boundaryRadialLog_norm_sq] at hh
    unfold complexDen
    dsimp only
    nlinarith [norm_nonneg (1 - ((Real.exp (-x)*r.val : ℝ) : ℂ) * Complex.exp (θ * Complex.I))]
  have h2 : 1-r.val ≤ ‖complexDen (r.val,Real.exp (-x),θ)‖ := by
    have hh := norm_sub_norm_le (1:ℂ)
      (((Real.exp (-x)*r.val : ℝ) : ℂ) * Complex.exp (θ * Complex.I))
    rw [norm_one,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (Real.exp_pos _).le r.property.1),
      Complex.norm_exp] at hh
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.I_re,Complex.ofReal_im,Complex.I_im,
      mul_zero,sub_zero,Real.exp_zero,mul_one] at hh
    exact le_trans (sub_le_sub_left (mul_le_of_le_one_left r.property.1
      (Real.exp_le_one_iff.mpr (by linarith))) _) hh
  linarith [r.property.2]

theorem scaled_radial_jet (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x θ δ : ℝ, 0 ≤ x → θ ∈ Icc 0 (2*Real.pi) →
      0 < δ → δ ≤ 1 → δ ≤ x + angleChord (θ : Real.Angle) →
      ∀ r : Icc (0:ℝ) 1,
      δ^n * ‖iteratedFDeriv ℝ n (fun p : ℝ × ℝ =>
        p.1 * boundaryRadialResolvent (p.1*r) p.2) (Real.exp (-x),θ)‖ ≤
        C/(δ+1-r.val) := by
  obtain ⟨C,hC,h⟩ := radial_jet (Icc 0 1 ×ˢ Icc 0 (2*Real.pi))
    (isCompact_Icc.prod isCompact_Icc) n
  refine ⟨C*8^(n+1),by positivity,?_⟩
  intro x θ δ hx hθ hd hd1 hsep r
  have hp : 0 < δ+1-r.val := by linarith [r.property.2]
  have hh := h (Real.exp (-x),θ) ⟨⟨(Real.exp_pos _).le,
    Real.exp_le_one_iff.mpr (by linarith)⟩,hθ⟩ r _ (by linarith : 0 < (δ+1-r.val)/8)
    (by linarith [r.property.1]) (radial_gap hx hd hd1 hsep r)
  refine (mul_le_mul_of_nonneg_left hh (pow_nonneg hd.le n)).trans ?_
  apply le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hd.le
    (show δ ≤ δ+1-r.val by linarith [r.property.2]) n) (by positivity))
  rw [div_pow]
  field_simp
  rw [pow_succ']


