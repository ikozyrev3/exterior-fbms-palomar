module

public import SteklovLean.Realization.Finite.BridgeForceCorrection
public import SteklovLean.Realization.Finite.BridgeForceExpansion
public import SteklovLean.Realization.Finite.BridgeForceInverse
public import SteklovLean.Realization.Finite.BridgeRingProduct

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite.BridgeScale
open ScaledHolder
set_option maxHeartbeats 1800000

theorem matching_ring_norm {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (half : Bool) {K : Set P} (hK : IsCompact K) (f : P × ℂ → ℝ)
    {α : ℝ} (ha : 0 < α) (ha1 : α < 1)
    (hf : ∀ p ∈ K, ∀ z ∈ matchingRing half 1, ContDiffAt ℝ 5 f (p,z)) :
    ∃ C : ℝ, 0 < C ∧ ∀ p ∈ K,
      MemScaledHolder (matchingRing half 1) 4 α 1 (fun z => f (p,z)) ∧
      scaledHolderNorm (matchingRing half 1) 4 α 1 (fun z => f (p,z)) ≤ C := by
  cases half <;> simp [matchingRing] at hf ⊢
  · exact ring_norm hK f ha ha1 hf
  · exact half_ring_norm hK f ha ha1 hf

def forceCatFactor (half : Bool) (Y : ForceParams → ℝ) (z : ForceParams × ℂ) :=
  let w := ringForceArgs half z
  catFactor (Y w) w.1.1 / ‖z.2‖

theorem force_cat_bound {Y : ForceParams → ℝ} {ε α : ℝ} (half : Bool)
    (he : 0 < ε) (hu : ε ≤ 1/4) (ha : 0 < α) (ha1 : α < 1)
    (hY : ∀ p : ForceParams, ‖p‖ < ε → ContDiffAt ℝ 6 Y p ∧ 1/2 < Y p) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ p : ForceParams, ‖p‖ ≤ δ → 0 ≤ p.1.1 →
      let f := fun x => forceCorrection Y (ringForceArgs half (p,x)) * forceCatFactor half Y (p,x)
      MemScaledHolder (matchingRing half 1) 4 α 1 f ∧
      scaledHolderNorm (matchingRing half 1) 4 α 1 f ≤ C*‖p-passive p‖ := by
  obtain ⟨δ,L,hd,hL,hl⟩ := force_correction_bound half he hu ha ha1 hY
  obtain ⟨d,hd',h⟩ := ring_args_small half he
  let K := Metric.closedBall (0:ForceParams) d ∩ {p : ForceParams | p.1.1 ∈ Icc 0 (1/8)}
  have hk : IsCompact K := (isCompact_closedBall _ _).inter_right
    (isClosed_Icc.preimage continuous_fst.fst)
  have hf (p) (hp : p ∈ K) (x) (hx : x ∈ matchingRing half 1) :
      ContDiffAt ℝ 5 (forceCatFactor half Y) (p,x) := by
    have hn := one_pos.trans_le (matching_norm hx).1
    have hm : ContDiffAt ℝ 5 (fun z : ForceParams × ℂ => ‖z.2‖) (p,x) :=
      contDiffAt_snd.norm ℝ (norm_pos_iff.mp hn)
    obtain ⟨hy,hy'⟩ := hY _ (h p hp.1 x hx)
    have hw := (ring_args_smooth p hx).of_le (by simp : (5 : WithTop ℕ∞) ≤ ∞)
    have hq : p.1.1 ∈ Icc 0 (1/8) := hp.2
    exact ((cat_smooth hy' (div_nonneg hq.1 hn.le)
      ((div_le_self hq.1 (matching_norm hx).1).trans hq.2)).comp (p,x)
      (((hy.of_le (by norm_num)).comp (p,x) hw).prodMk hw.fst.fst)).div hm hn.ne'
  obtain ⟨M,hM,hm⟩ := matching_ring_norm half hk _ ha ha1 hf
  obtain ⟨B,hB,hb⟩ := matching_product
  refine ⟨min δ (min d (1/8)),B*L*M,by positivity,by positivity,?_⟩
  intro p hp hq
  simp only [le_min_iff] at hp
  have hq' : p.1.1 ≤ 1/8 := by
    apply le_trans _ hp.2.2
    simp only [Prod.norm_def,Real.norm_eq_abs]
    exact (le_abs_self _).trans ((le_max_left _ _).trans (le_max_left _ _))
  obtain ⟨hf',hl'⟩ := hl p (by simpa using hp.1)
  obtain ⟨hg,hg'⟩ := hm p ⟨by simpa using hp.2.1, hq,hq'⟩
  obtain ⟨hi,hi'⟩ := hb half 1 α one_pos _ _ hf' hg
  refine ⟨hi,hi'.trans ?_⟩
  apply (mul_le_mul (mul_le_mul_of_nonneg_left hl' hB.le) hg'
    (scaledHolderNorm_nonneg _ _ _ _ _) (by positivity)).trans_eq
  ring

theorem force_cat_shift {χ : ℝ → ℝ} {C α : ℝ}
    (he : ∀ x, χ (-x) = χ x)
    (hC : ∀ s : ℝ, 1 ≤ s →
      forceW χ s = (Real.sinh s + s / Real.cosh s)/(4*Real.pi) + C / Real.cosh s)
    (half : Bool) (ha : 0 < α) (ha1 : α < 1) :
    ∃ δ L : ℝ, 0 < δ ∧ 0 < L ∧ ∀ (a k b c R sign : ℝ), 0 < a → 0 < R →
      |sign| = 1 →
      let p := ringForceParams a (sign*k) b c (4*Real.pi*C) R
      ‖p‖ ≤ δ → ∃ E : ℂ → ℝ,
        MemScaledHolder (matchingRing half R) 4 α R E ∧
        scaledHolderNorm (matchingRing half R) 4 α R E ≤ a^2/R*(L*‖p-passive p‖) ∧
        ∀ x ∈ matchingRing half R, ∃ s : ℝ, 1 < s ∧
          forcedRadius half χ a k b c x.arg (sign*s) = ‖x‖ ∧
          a*s - a*Real.arcosh (‖x‖/a) = E x := by
  obtain ⟨Y,ε,hε,hu,hY⟩ := force_inverse_order 6
  obtain ⟨d,hd,h⟩ := ring_args_small half hε
  obtain ⟨δ,L,hδ,hL,hl⟩ := force_cat_bound (Y := Y) half hε hu ha ha1
    (fun p hp => ⟨(hY p hp).1,(hY p hp).2.1⟩)
  have hc := Real.cosh_pos 1
  refine ⟨min d (min δ (min (1/8) (1/(2*Real.cosh 1)))),L,by positivity,hL,?_⟩
  intro a k b c R sign hp hr hs p hm
  obtain ⟨hd',hδ',h8,hq⟩ := (show ‖p‖ ≤ d ∧ ‖p‖ ≤ δ ∧ ‖p‖ ≤ 1/8 ∧ ‖p‖ ≤ 1/(2*Real.cosh 1) by
    simpa only [le_min_iff] using hm)
  let f := fun x => forceCorrection Y (ringForceArgs half (p,x)) * forceCatFactor half Y (p,x)
  let E := fun x : ℂ => a^2/R * f (R⁻¹ • x)
  obtain ⟨hf,hn⟩ := hl p hδ' (div_pos hp hr).le
  have hS := matching_unique half hr
  have ht := matching_unique half one_pos
  have hdil : (fun x : ℂ => E (R • x)) = (a^2/R) • f := by
    funext x
    change a^2/R * f (R⁻¹ • R • x) = a^2/R * f x
    rw [inv_smul_smul₀ hr.ne']
  have hm' := memScaledHolder_dilation_iff _ hS E hr 4 α
  rw [matching_dilate half hr,hdil] at hm'
  have hmem := hm'.mp (hf.const_smul ht (a^2/R))
  refine ⟨E,hmem,?_,?_⟩
  · have hb := scaledHolderNorm_dilation _ hS E hr 4 α hmem
    rw [matching_dilate half hr,hdil,scaledHolderNorm_smul _ ht hf (a^2/R),
      Real.norm_eq_abs,abs_of_pos (by positivity : 0 < a^2/R)] at hb
    rw [← hb]
    exact mul_le_mul_of_nonneg_left hn (by positivity)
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
    apply le_trans _ hq
    simp only [p,ringForceParams,Prod.norm_def,Real.norm_eq_abs]
    exact (le_abs_self _).trans ((le_max_left _ _).trans (le_max_left _ _))
  let w := ringForceArgs half (p,z)
  have hw : w = forceInputs half a (sign*k) b c (4*Real.pi*C) (a/‖x‖) x.arg := by
    unfold w p
    rw [ring_args_eq _ _ _ _ _ _ _ hp hr hz',hz]
  obtain ⟨_,hy,hy',_⟩ := hY w (h p (by simpa using hd') z hz')
  obtain ⟨hlt,_,hs'⟩ := force_tail_parameter hp hx0 rfl hq' hy
  refine ⟨_,hs',?_,?_⟩
  · rw [forced_reflect he _ _ _ _ _ _ _ _ hs,force_restore hC _ _ _ _ hp hx0 hlt hs'.le,
      ← hw,hy',mul_one]
  · have hsmall : a/‖x‖ ≤ 1/8 := by
      apply (div_le_div_of_nonneg_left hp.le hr hxR).trans
      apply le_trans _ h8
      simp only [p,ringForceParams,Prod.norm_def,Real.norm_eq_abs]
      exact (le_abs_self _).trans ((le_max_left _ _).trans (le_max_left _ _))
    have hwq : w.1.1 = a/‖x‖ := by rw [hw]; rfl
    have ht' := force_correction_eq hy'
    rw [hwq] at ht'
    rw [← mul_sub,show Y w*‖x‖/a = Y w/(a/‖x‖) by field_simp,
      show ‖x‖/a = 1/(a/‖x‖) by field_simp,cat_identity hy (div_pos hp hx0) hsmall,ht']
    change _ = a^2/R*(forceCorrection Y w*(catFactor (Y w) w.1.1 / ‖z‖))
    have hn : ‖x‖ = R*‖z‖ := by rw [← hz,norm_smul,Real.norm_eq_abs,abs_of_pos hr]
    rw [hwq,hn]
    have hnz := one_pos.trans_le (matching_norm hz').1
    field_simp


