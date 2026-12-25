module

public import SteklovLean.Realization.Finite.BridgeForceExpansion
public import SteklovLean.Realization.Finite.BridgeForceInverse
public import SteklovLean.Realization.Finite.BridgeForceTilt

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite.BridgeScale
open ScaledHolder
set_option maxHeartbeats 1800000

theorem physical_tilt_error {χ : ℝ → ℝ} {C α : ℝ}
    (hcχ : ContDiff ℝ ∞ χ) (he : ∀ x, χ (-x) = χ x)
    (hsχ : tsupport χ ⊆ Ioo (-1) 1) (hmχ : 0 < forceMass χ)
    (hC : ∀ s : ℝ, 1 ≤ s →
      forceW χ s = (Real.sinh s + s / Real.cosh s)/(4*Real.pi) + C / Real.cosh s)
    (half : Bool) (ha : 0 < α) (ha1 : α < 1) :
    ∃ K δ L : ℝ, 0 < δ ∧ 0 < L ∧ ∀ (a k b c R sign : ℝ), 0 < a → 0 < R →
      |sign| = 1 →
      let p := ringForceParams a (sign*k) b c (4*Real.pi*C) R
      let P := (p,a/R*(K-Real.log (a/R)))
      ‖P‖ ≤ δ → ‖(b,c)‖ ≤ 1 → ∃ E : ℂ → ℝ,
        MemScaledHolder (matchingRing half R) 4 α R E ∧
        scaledHolderNorm (matchingRing half R) 4 α R E ≤ a*(L*‖(b,c)‖*‖P‖) ∧
        ∀ x ∈ matchingRing half R, ∃ s : ℝ, 1 < s ∧
          forcedRadius half χ a k b c x.arg (sign*s) = ‖x‖ ∧
          forceVector χ a b c (sign*s) x.arg 2 - sign*(b*x.re+c*x.im) = E x := by
  obtain ⟨K,hK⟩ := force_vertical_eq hcχ he hsχ hmχ
  obtain ⟨Y,ε,hε,hu,hY⟩ := force_inverse_order 6
  obtain ⟨d,hd,h⟩ := ring_args_small half hε
  obtain ⟨δ,L,hδ,hL,hl⟩ := tilt_error_bound (Y := Y) half hε hu ha ha1
    (fun p hp => ⟨(hY p hp).1,(hY p hp).2.1⟩)
  have hc := Real.cosh_pos 1
  refine ⟨K,min d (min δ (1/(2*Real.cosh 1))),L,by positivity,hL,?_⟩
  intro a k b c R sign hp hr hs p P hm hb₀
  obtain ⟨hd',hδ',hq⟩ := (show ‖P‖ ≤ d ∧ ‖P‖ ≤ δ ∧ ‖P‖ ≤ 1/(2*Real.cosh 1) by
    simpa only [le_min_iff] using hm)
  have hpp : ‖p‖ ≤ ‖P‖ := by rw [Prod.norm_def P]; exact le_max_left _ _
  let f := tiltError half Y P (b,c)
  let E := fun x : ℂ => (sign*a) * f (R⁻¹ • x)
  obtain ⟨hf,hn⟩ := hl P hδ' (b,c) hb₀
  have hS := matching_unique half hr
  have ht := matching_unique half one_pos
  have hdil : (fun x : ℂ => E (R • x)) = (sign*a) • f := by
    funext x
    change (sign*a) * f (R⁻¹ • R • x) = (sign*a) * f x
    rw [inv_smul_smul₀ hr.ne']
  have hm' := memScaledHolder_dilation_iff _ hS E hr 4 α
  rw [matching_dilate half hr,hdil] at hm'
  have hmem := hm'.mp (hf.const_smul ht (sign*a))
  refine ⟨E,hmem,?_,?_⟩
  · have hb := scaledHolderNorm_dilation _ hS E hr 4 α hmem
    rw [matching_dilate half hr,hdil,scaledHolderNorm_smul _ ht hf (sign*a),
      Real.norm_eq_abs,abs_mul,hs,one_mul,abs_of_pos hp] at hb
    rw [← hb]
    exact mul_le_mul_of_nonneg_left hn hp.le
  intro x hx
  let z := R⁻¹ • x
  have hz : R • z = x := smul_inv_smul₀ hr.ne' _
  have hz' : z ∈ matchingRing half 1 := by
    rw [← matching_dilate half hr,mem_preimage,hz]
    exact hx
  have hxR : R ≤ ‖x‖ := by
    rw [← hz,norm_smul,Real.norm_eq_abs,abs_of_pos hr]
    exact le_mul_of_one_le_right hr.le (matching_norm hz').1
  have hx0 := hr.trans_le hxR
  have hq' : a/‖x‖ ≤ 1/(2*Real.cosh 1) := by
    apply (div_le_div_of_nonneg_left hp.le hr hxR).trans
    apply le_trans _ (hpp.trans hq)
    simp only [p,ringForceParams,Prod.norm_def,Real.norm_eq_abs]
    exact (le_abs_self _).trans ((le_max_left _ _).trans (le_max_left _ _))
  let w := ringForceArgs half (p,z)
  have hw : w = forceInputs half a (sign*k) b c (4*Real.pi*C) (a/‖x‖) x.arg := by
    unfold w p
    rw [ring_args_eq _ _ _ _ _ _ _ hp hr hz',hz]
  obtain ⟨_,hy,hy',_⟩ := hY w (h p (by simpa using hpp.trans hd') z hz')
  obtain ⟨hlt,_,hs'⟩ := force_tail_parameter hp hx0 rfl hq' hy
  refine ⟨_,hs',?_,?_⟩
  · rw [forced_reflect he _ _ _ _ _ _ _ _ hs,force_restore hC _ _ _ _ hp hx0 hlt hs'.le,
      ← hw,hy',mul_one]
  · have hdq := force_correction_eq hy'
    rw [show w.1.1 = a/‖x‖ by rw [hw]; rfl] at hdq
    have hdiv : Y w/(a/‖x‖) = Y w*‖x‖/a := by field_simp
    have hv := hK a b c x.arg sign ‖x‖ (Y w) (forceCorrection Y w) hp hx0 hs hlt
      (by rw [hdiv]; exact hs'.le) hdq
    dsimp only at hv
    rw [hdiv] at hv
    have hβ : (b*Real.cos x.arg+c*Real.sin x.arg)*‖x‖ = b*x.re+c*x.im := by
      rw [Complex.cos_arg (norm_pos_iff.mp hx0),Complex.sin_arg]
      field_simp
    have ht' : tilt (b,c) z = b*Real.cos x.arg+c*Real.sin x.arg := by
      have hn := one_pos.trans_le (matching_norm hz').1
      rw [← hz,Complex.real_smul,Complex.arg_real_mul _ hr,
        Complex.cos_arg (norm_pos_iff.mp hn),Complex.sin_arg]
      simp only [tilt]
      ring
    have hv' := vertical_args_eq half Y a (sign*k) b c K R hp hr hz'
    dsimp only at hv'
    rw [hz] at hv'
    rw [mul_assoc sign _ ‖x‖,hβ] at hv
    unfold E f tiltError
    change _ = sign*a*(tilt (b,c) z * (forceCorrection Y w +
      tailVertical (verticalArgs half Y (P,z))))
    rw [hv,ht']
    have hvK : verticalArgs half Y (P,z) =
        (a/‖x‖,Y w,a/‖x‖*(K-Real.log (a/‖x‖))) := by
      unfold verticalArgs
      refine Prod.ext ?_ (Prod.ext rfl ?_)
      · exact congrArg (fun v : ForceParams => v.1.1) hw
      · change (a/R*(K-Real.log (a/R))+a/R*Real.log ‖z‖)/‖z‖ = _
        exact congrArg (fun v : ℝ × ℝ × ℝ => v.2.2) hv'
    rw [hvK,mul_assoc (sign*a)]


