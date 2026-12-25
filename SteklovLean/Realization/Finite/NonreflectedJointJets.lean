module

public import SteklovLean.Realization.Finite.SelfForceCorrectionRate

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology BigOperators ContDiff
namespace SteklovLean.Realization.Finite
set_option backward.isDefEq.respectTransparency false

/-- A POINTWISE smooth germ suffices for the full iterated pullback norm.
Only a finite-order local open neighborhood is selected in the proof. -/
theorem linearPullback_iteratedFDeriv_norm_bound_at {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (L : E →L[ℝ] F)
    {f : F → G} (n : ℕ) (x : E) (hf : ContDiffAt ℝ ∞ f (L x)) :
    ‖iteratedFDeriv ℝ n (fun y => f (L y)) x‖ ≤ ‖iteratedFDeriv ℝ n f (L x)‖*‖L‖^n := by
  obtain ⟨V,hV,hfV⟩ := hf.contDiffOn (m := (n : ℕ∞ω)) (by simp) (by simp)
  obtain ⟨U,hUV,hU,hxU⟩ := mem_nhds_iff.mp hV
  have hp := hU.preimage L.continuous
  have he := L.iteratedFDerivWithin_comp_right (hfV.mono hUV) hU.uniqueDiffOn hp.uniqueDiffOn hxU
    (le_rfl : (n : ℕ∞ω) ≤ n)
  rw [iteratedFDerivWithin_of_isOpen n hp hxU,
    iteratedFDerivWithin_of_isOpen n hU hxU] at he
  change iteratedFDeriv ℝ n (fun y => f (L y)) x = _ at he
  rw [he]
  simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] using
    (iteratedFDeriv ℝ n f (L x)).norm_compContinuousLinearMap_le (fun _ => L)

/-- Constant affine shifts preserve the same full operator estimate on a
smooth germ; no global regularity across a singular set is assumed. -/
theorem affineLinearPullback_iteratedFDeriv_norm_bound_at {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (L : E →L[ℝ] F) (a : F)
    {f : F → G} (n : ℕ) (x : E) (hf : ContDiffAt ℝ ∞ f (a+L x)) :
    ‖iteratedFDeriv ℝ n (fun y => f (a+L y)) x‖ ≤ ‖iteratedFDeriv ℝ n f (a+L x)‖*‖L‖^n := by
  have hs : ContDiffAt ℝ ∞ (fun z : F => f (a+z)) (L x) :=
    hf.comp (L x) (contDiffAt_const.add contDiffAt_id)
  have hh := linearPullback_iteratedFDeriv_norm_bound_at L n x hs
  have he := iteratedFDeriv_comp_add_left (𝕜 := ℝ) (f := f) n a (L x)
  rwa [he] at hh

/-- Fixing a parameter can only decrease the iterated operator norm.
The genuine joint derivative in the larger parameter space controls the slice. -/
theorem parameterSlice_iteratedFDeriv_norm_le {P E F : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : P × E → F}
    (p : P) (x : E) (n : ℕ) (hf : ContDiffAt ℝ ∞ f (p,x)) :
    ‖iteratedFDeriv ℝ n (fun y => f (p,y)) x‖ ≤ ‖iteratedFDeriv ℝ n f (p,x)‖ := by
  let L := ContinuousLinearMap.inr ℝ P E
  have hL : ‖L‖ ≤ 1 := ContinuousLinearMap.norm_inr_le_one ℝ P E
  have hfp : ContDiffAt ℝ ∞ f ((p,0)+L x) := by simpa [L] using hf
  have hh := affineLinearPullback_iteratedFDeriv_norm_bound_at L (p,0) n x hfp
  have he : ‖iteratedFDeriv ℝ n (fun y => f (p,y)) x‖ ≤
      ‖iteratedFDeriv ℝ n f (p,x)‖*‖L‖^n := by simpa [L] using hh
  exact he.trans (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg L) hL))

/-- Compactness bounds EVERY genuine joint derivative of the exact normalized
nonreflected family, through q=0 and equal heights away from the native pole. -/
theorem nonreflectedNormalizedFamily_joint_compact_bound (n : ℕ)
    {K : Set ((ℝ × ℝ) × ℝ)} (hK : IsCompact K)
    (hsep : ∀ z ∈ K, Complex.exp ((z.1.1 : ℂ)+(z.2 : ℂ)*Complex.I) ≠ Complex.exp (z.1.2 : ℂ)) :
    ∃ B : ℝ, 0 < B ∧ ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, ∀ z ∈ K,
      ‖iteratedFDeriv ℝ n (fun q : (ℝ × ℝ) × ℝ => nonreflectedNormalizedFamily p q.1.1 q.1.2 q.2) z‖ ≤ B := by
  let H := fun y : (ℝ × ℝ) × ((ℝ × ℝ) × ℝ) =>
    nonreflectedNormalizedFamily y.1 y.2.1.1 y.2.1.2 y.2.2
  let S := (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ×ˢ K
  have hS : IsCompact S := (isCompact_Icc.prod isCompact_Icc).prod hK
  have hc : ContinuousOn (fun y => ‖iteratedFDeriv ℝ n H y‖) S := by
    intro y hy
    exact ((nonreflectedNormalizedFamily_contDiffAt y hy.1.1.1 (hsep y.2 hy.2)).continuousAt_iteratedFDeriv
      (by simp)).norm.continuousWithinAt
  obtain ⟨B,hB⟩ := hS.bddAbove_image hc
  refine ⟨max B 0+1,by positivity,?_⟩
  intro p hp z hz
  have hh := parameterSlice_iteratedFDeriv_norm_le p z n
    (nonreflectedNormalizedFamily_contDiffAt (p,z) hp.1.1 (hsep z hz))
  have hb := hB (mem_image_of_mem _ (show (p,z) ∈ S from ⟨hp,hz⟩))
  exact hh.trans (hb.trans (by linarith [le_max_left B 0]))

/-- The ORIGINAL nonreflected error has EVERY JOINT Frechet order at the
sharp extracted rate, on compact native off-diagonal relative-coordinate sets. -/
theorem interiorNonreflectedError_joint_critical_compact_bound (n : ℕ)
    {K : Set ((ℝ × ℝ) × ℝ)} (hK : IsCompact K)
    (hsep : ∀ z ∈ K, Complex.exp ((z.1.1 : ℂ)+(z.2 : ℂ)*Complex.I) ≠ Complex.exp (z.1.2 : ℂ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ z ∈ K,
      ‖iteratedFDeriv ℝ n (fun q : (ℝ × ℝ) × ℝ => interiorNonreflectedError (realizationCriticalParameter d)
        (realizationCriticalHeight d+q.1.1) (realizationCriticalHeight d+q.1.2) q.2) z‖ ≤
          C*(1+realizationCriticalHeight d)*d^(20 : ℕ) := by
  obtain ⟨B,hB,hbound⟩ := nonreflectedNormalizedFamily_joint_compact_bound n hK hsep
  refine ⟨3*B,by positivity,?_⟩
  filter_upwards [nonreflectedCriticalParameters_eventually,self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1/2)).filter_mono nhdsWithin_le_nhds]
    with d hparams hdpos hdhalf
  intro z hz
  have hc := realizationCriticalParameter_mem_Ioo
    (show d ∈ Ioo (0 : ℝ) 1 from ⟨hdpos,by linarith⟩)
  have hcrit : criticality (realizationCriticalParameter d) ≠ 0 := by
    rw [realizationCriticalParameter_criticality (show d ≤ 1 by linarith)]
    exact ne_of_gt hdpos
  dsimp only at hparams
  let A := realizationCriticalHeight d-Real.artanh (realizationCriticalParameter d)+(realizationCriticalParameter d)⁻¹
  let p := (Real.exp (-2*realizationCriticalHeight d),A/(1+A))
  let C0 := Real.exp (-2*realizationCriticalHeight d)*(1+A)
  have hs : ContDiffAt ℝ ∞ (fun q : (ℝ × ℝ) × ℝ => nonreflectedNormalizedFamily p q.1.1 q.1.2 q.2) z := by
    have hh := nonreflectedNormalizedFamily_contDiffAt (p,z) (by dsimp [p]; positivity) (hsep z hz)
    convert! hh.comp z (show ContDiffAt ℝ ∞ (fun q : (ℝ × ℝ) × ℝ => (p,q)) z by fun_prop) using 1
  have he : (fun q : (ℝ × ℝ) × ℝ => interiorNonreflectedError (realizationCriticalParameter d)
      (realizationCriticalHeight d+q.1.1) (realizationCriticalHeight d+q.1.2) q.2) =ᶠ[𝓝 z]
      (fun q => C0*nonreflectedNormalizedFamily p q.1.1 q.1.2 q.2) := by
    have hf : Continuous (fun q : (ℝ × ℝ) × ℝ => Complex.exp ((q.1.1 : ℂ)+(q.2 : ℂ)*Complex.I)) := by fun_prop
    have hg : Continuous (fun q : (ℝ × ℝ) × ℝ => Complex.exp (q.1.2 : ℂ)) := by fun_prop
    filter_upwards [(isOpen_ne_fun hf hg).mem_nhds (hsep z hz)] with q hq
    exact interiorNonreflectedError_eq_normalized hc.1 hc.2 hcrit _ _ _ _ hparams.2.1 hq
  rw [(he.iteratedFDeriv ℝ n).eq_of_nhds]
  change ‖iteratedFDeriv ℝ n (fun q : (ℝ × ℝ) × ℝ => C0 • nonreflectedNormalizedFamily p q.1.1 q.1.2 q.2) z‖ ≤ _
  rw [iteratedFDeriv_const_smul_apply' (hs.of_le (by simp)),norm_smul,Real.norm_eq_abs,
    abs_of_nonneg hparams.2.2.2.1]
  have hb := mul_le_mul_of_nonneg_left (hbound p hparams.2.2.1 z hz) hparams.2.2.2.1
  have hm := mul_le_mul_of_nonneg_right hparams.2.2.2.2 hB.le
  calc
    _ ≤ C0*B := hb
    _ ≤ (3*(1+realizationCriticalHeight d)*d^20)*B := hm
    _ = (3*B)*(1+realizationCriticalHeight d)*d^20 := by ring

/-- Every JOINT native nonreflected jet also has the required paper source
rate O(d*log(1/d)), including equal-height off-pole configurations. -/
theorem interiorNonreflectedError_joint_allOrders_source_rate (n : ℕ)
    {K : Set ((ℝ × ℝ) × ℝ)} (hK : IsCompact K)
    (hsep : ∀ z ∈ K, Complex.exp ((z.1.1 : ℂ)+(z.2 : ℂ)*Complex.I) ≠ Complex.exp (z.1.2 : ℂ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ z ∈ K,
      ‖iteratedFDeriv ℝ n (fun q : (ℝ × ℝ) × ℝ => interiorNonreflectedError (realizationCriticalParameter d)
        (realizationCriticalHeight d+q.1.1) (realizationCriticalHeight d+q.1.2) q.2) z‖ ≤ C*d*Real.log (1/d) := by
  obtain ⟨C,hC,hbound⟩ := interiorNonreflectedError_joint_critical_compact_bound n hK hsep
  obtain ⟨A,hA,hscale⟩ := realizationCriticalHeight_weighted_source_rate
  refine ⟨C*A,mul_pos hC hA,?_⟩
  filter_upwards [hbound,hscale] with d hd hs
  intro z hz
  calc
    _ ≤ C*((1+realizationCriticalHeight d)*d^20) := by simpa only [mul_assoc] using hd z hz
    _ ≤ C*(A*d*Real.log (1/d)) := mul_le_mul_of_nonneg_left hs hC.le
    _ = (C*A)*d*Real.log (1/d) := by ring


end SteklovLean.Realization.Finite


