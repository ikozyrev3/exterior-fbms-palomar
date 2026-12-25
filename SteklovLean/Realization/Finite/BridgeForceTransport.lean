module

public import SteklovLean.Realization.Finite.BridgeBackground
public import SteklovLean.Realization.Finite.BridgeForceExpansion
public import SteklovLean.Realization.Finite.BridgeForceInverse
public import SteklovLean.Realization.Finite.BridgeForceShift

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite.BridgeScale
open ScaledHolder
set_option maxHeartbeats 1800000

theorem force_transport {χ : ℝ → ℝ} {C α M : ℝ} (hM : 0 < M)
    (he : ∀ x, χ (-x) = χ x)
    (hC : ∀ s : ℝ, 1 ≤ s →
      forceW χ s = (Real.sinh s + s / Real.cosh s)/(4*Real.pi) + C / Real.cosh s)
    (half : Bool) (ha : 0 < α) (ha1 : α < 1) :
    ∃ δ L : ℝ, 0 < δ ∧ 0 < L ∧ ∀ (a k b c R sign : ℝ), 0 < a → 0 < R →
      |sign| = 1 →
      let p := ringForceParams a (sign*k) b c (4*Real.pi*C) R
      ‖p‖ ≤ δ →
      ∀ B : ℝ × ℝ → ℝ, MemScaledHolder (Metric.ball 0 (16*R)) 6 α (16*R) B →
      scaledHolderNorm (Metric.ball 0 (16*R)) 6 α (16*R) B ≤ M*(16*R)^2 →
      ∃ E : ℂ → ℝ,
        MemScaledHolder (matchingRing half R) 4 α R E ∧
        scaledHolderNorm (matchingRing half R) 4 α R E ≤ L*a*R*‖p-passive p‖ ∧
        ∀ x ∈ matchingRing half R, ∃ s : ℝ, 1 < s ∧
          forcedRadius half χ a k b c x.arg (sign*s) = ‖x‖ ∧
          B (a*Real.cosh s*Real.cos x.arg,a*Real.cosh s*Real.sin x.arg) =
            B (x.re,x.im) + E x := by
  obtain ⟨Y,ε,hε,hu,hY⟩ := force_inverse_order 6
  obtain ⟨d,hd,h⟩ := ring_args_small half hε
  obtain ⟨d',δ,D,hd',hδ,hD,hf⟩ := force_shift_bounds (Y := Y) half hε hu
    (fun p hp => ⟨(hY p hp).1,(hY p hp).2.1⟩)
  let A := 5+(1+Real.pi)*(2*4:ℝ)^(1-α)
  have hD' : 0 < D := by linarith
  have hc := Real.cosh_pos 1
  refine ⟨min d (min d' (min (1/(2*Real.cosh 1)) (min 1 (δ/2)))),
    A*720*M*16^2*D^6,by positivity,by unfold A; positivity,?_⟩
  intro a k b c R sign hp hr hs p hm B hB hn
  simp only [le_min_iff] at hm
  obtain ⟨hd₁,hd₂,hq,h1,h2⟩ := hm
  have hpr : a/R ≤ ‖p‖ := by
    simp only [p,ringForceParams,Prod.norm_def,Real.norm_eq_abs]
    exact (le_abs_self _).trans ((le_max_left _ _).trans (le_max_left _ _))
  obtain ⟨dir,hv,hv'⟩ := force_profile_scale half Y p
  let t := a/R*‖p-passive p‖
  have ht : 0 ≤ t := by unfold t; positivity
  have ht' : |t| ≤ δ := by
    rw [abs_of_nonneg ht]
    apply (mul_le_of_le_one_left (norm_nonneg _) (hpr.trans h1)).trans
    apply (norm_sub_le _ _).trans
    linarith [(passive_bounds p).1]
  let f := fun z => forceShift half Y ((p,dir),z)
  have hseg (x : ℂ) (hx : x ∈ matchingRing half 1) (z : ℝ × ℂ)
      (hz : z ∈ segment ℝ ((0:ℝ),x) (t,x)) :
      ‖f z‖ < 1 ∧ ContDiffAt ℝ 6 f z ∧ ∀ i : ℕ, 1 ≤ i → i ≤ 6 →
        ‖iteratedFDeriv ℝ i f z‖ ≤ D := by
    have hl := ((convex_Icc (-δ) δ).prod (convex_singleton x)).segment_subset
      (show ((0:ℝ),x) ∈ Icc (-δ) δ ×ˢ {x} from ⟨⟨neg_nonpos.mpr hδ.le,hδ.le⟩,rfl⟩)
      (show (t,x) ∈ Icc (-δ) δ ×ˢ {x} from ⟨abs_le.mp ht',rfl⟩) hz
    rcases z with ⟨v,w⟩
    have hw : w = x := hl.2
    subst w
    exact hf (p,dir) ⟨by simpa using hd₂,by simpa using hv⟩ v hl.1 x hx
  obtain ⟨hm',hn'⟩ := background_difference_on (by positivity : 0 < 16*R) ha ha1 hM hD hB hn (by cases half <;> simp [matchingRing]) hseg
  let u := fun x : ℂ => B ((16*R) • f (t,x)) - B ((16*R) • f (0,x))
  let E := fun x : ℂ => u (R⁻¹ • x)
  have hU := matching_unique half hr
  have heq : (fun x : ℂ => E (R • x)) = u := by
    funext x
    unfold E
    rw [inv_smul_smul₀ hr.ne']
  have hh := memScaledHolder_dilation_iff _ hU E hr 4 α
  rw [matching_dilate half hr,heq] at hh
  have hmem := hh.mp hm'
  refine ⟨E,hmem,?_,?_⟩
  · have hdil := scaledHolderNorm_dilation _ hU E hr 4 α hmem
    rw [matching_dilate half hr,heq] at hdil
    rw [← hdil]
    apply hn'.trans_eq
    rw [sub_zero,Real.norm_eq_abs,abs_of_nonneg ht]
    unfold A t
    field_simp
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
    exact hpr.trans hq
  let w := ringForceArgs half (p,z)
  have hw : w = forceInputs half a (sign*k) b c (4*Real.pi*C) (a/‖x‖) x.arg := by
    unfold w p
    rw [ring_args_eq _ _ _ _ _ _ _ hp hr hz',hz]
  obtain ⟨_,hy,hy',_⟩ := hY w (h p (by simpa using hd₁) z hz')
  obtain ⟨hlt,harg,hs'⟩ := force_tail_parameter hp hx0 rfl hq' hy
  refine ⟨_,hs',?_,?_⟩
  · rw [forced_reflect he _ _ _ _ _ _ _ _ hs,force_restore hC _ _ _ _ hp hx0 hlt hs'.le,
      ← hw,hy',mul_one]
  · have harr : a*Real.cosh (Real.arcosh (Y w*‖x‖/a)) = ‖x‖ + a*forceCorrection Y w := by
      rw [Real.cosh_arcosh harg]
      have ht' := force_correction_eq hy'
      rw [show w.1.1 = a/‖x‖ by rw [hw]; rfl] at ht'
      field_simp at ht' ⊢
      linarith
    rw [harr]
    have hang : z.arg = x.arg := by
      unfold z
      rw [Complex.real_smul,Complex.arg_real_mul _ (inv_pos.mpr hr)]
    have hzN : R * ‖z‖ = ‖x‖ := by
      simpa [norm_smul,abs_of_pos hr] using congrArg norm hz
    have hrad : R*(‖z‖ + t*forceProfile half Y ((p,dir),z)) = ‖x‖ + a*forceCorrection Y w := by
      unfold t
      rw [mul_add,hzN,mul_assoc (a/R),hv',← mul_assoc,mul_div_cancel₀ _ hr.ne']
    have heval (v : ℝ) :
        (16*R) • f (v,z) =
        (R*(‖z‖+v*forceProfile half Y ((p,dir),z))*Real.cos x.arg,
         R*(‖z‖+v*forceProfile half Y ((p,dir),z))*Real.sin x.arg) := by
      unfold f forceShift
      simp only [Prod.smul_mk,smul_eq_mul,← Complex.cos_arg (norm_pos_iff.mp (lt_of_lt_of_le one_pos (matching_norm hz').1)),← Complex.sin_arg,hang]
      congr 1 <;> ring
    change _ = _ + (B ((16*R) • f (t,z)) - B ((16*R) • f (0,z)))
    rw [heval,heval,hrad,zero_mul,add_zero,hzN,Complex.cos_arg (norm_pos_iff.mp hx0),
      Complex.sin_arg,mul_div_cancel₀ _ hx0.ne',mul_div_cancel₀ _ hx0.ne']
    ring


