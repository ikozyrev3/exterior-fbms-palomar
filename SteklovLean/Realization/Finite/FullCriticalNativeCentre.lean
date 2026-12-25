module

public import SteklovLean.Realization.Finite.CriticalNativeExternalCentre
public import SteklovLean.Realization.Finite.ShrinkingNativeTwoPointJets

@[expose] public section

/-! Smooth reflected contribution at a native pole centre. -/
noncomputable section
set_option maxHeartbeats 1600000
open Set Filter
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite

/-- The literal reflected term, in the independent moving native coordinates. -/
def criticalNativeReflected (d : ℝ) (q : ArticlePoleCoordinates) : ℝ :=
  greenReflectedSeries (realizationCriticalParameter d)
    (realizationCriticalHeight d + q.1.2)
    (realizationCriticalHeight d + q.1.1,q.2.1-q.2.2)

theorem nativeCriticalTwoPointError_eq (d : ℝ) :
    nativeCriticalTwoPointError d =
      nativeCriticalNonreflectedError d - (fun q => 2 * criticalNativeReflected d q) := rfl

/-- On a fixed compact native coordinate set the reflected term is smooth
for small parameters and every fixed jet has the exponential bound. -/
theorem criticalNativeReflected_eventually_smooth (n : ℕ)
    {K : Set ArticlePoleCoordinates} (hK : IsCompact K) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ q ∈ K,
      ContDiffAt ℝ ∞ (criticalNativeReflected d) q ∧
      ‖iteratedFDeriv ℝ n (criticalNativeReflected d) q‖ ≤ C*d^40 := by
  obtain ⟨C,hC,hb⟩ := exists_nativeCriticalReflected_jet_bound n hK
  refine ⟨C,hC,?_⟩
  filter_upwards [hb, twoPointCriticalCoordinates_eventually_far
    (hK.image articlePoleTwoPointRelativeMap.continuous), self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1)).filter_mono nhdsWithin_le_nhds]
    with d hd hf hd0 hd1
  intro q hq
  have hp := realizationCriticalParameter_mem_Ioo
    (show d ∈ Ioo (0 : ℝ) 1 from ⟨hd0,hd1⟩)
  let L := articlePoleTwoPointRelativeMap
  let z : (ℝ × ℝ) × ℝ := L q
  have hh : Real.artanh (realizationCriticalParameter d)+1 <
      realizationCriticalHeight d + z.1.1 ∧
      Real.artanh (realizationCriticalParameter d)+1 <
      realizationCriticalHeight d + z.1.2 := hf (L q) (mem_image_of_mem _ hq)
  have hg := greenReflectedSeries_joint_contDiffAt hp.1 hp.2
    ((realizationCriticalHeight d+z.1.1,realizationCriticalHeight d+z.1.2),z.2)
    hh.1 hh.2
  have hm : ContDiff ℝ ∞ (fun y : (ℝ × ℝ) × ℝ =>
      ((realizationCriticalHeight d+y.1.1,realizationCriticalHeight d+y.1.2),y.2)) := by fun_prop
  have hg' : ContDiffAt ℝ ∞ (fun w : (ℝ × ℝ) × ℝ =>
      greenReflectedSeries (realizationCriticalParameter d) w.1.2 (w.1.1,w.2))
      ((realizationCriticalHeight d+z.1.1,realizationCriticalHeight d+z.1.2),z.2) := hg
  have hs : ContDiffAt ℝ ∞ (fun y : (ℝ × ℝ) × ℝ =>
      greenReflectedSeries (realizationCriticalParameter d)
        (realizationCriticalHeight d+y.1.2) (realizationCriticalHeight d+y.1.1,y.2)) z :=
    by simpa only [Function.comp_def] using hg'.comp z hm.contDiffAt
  exact ⟨hs.comp q L.contDiff.contDiffAt, hd q hq⟩

/-- The actual smooth jet to subtract from the complete error. -/
def criticalNativeSmoothPart (d : ℝ) (q : ArticlePoleCoordinates) : ℝ :=
  criticalNativeErrorScale d * nativeScaledRemainder (criticalNativeErrorParameter d) q -
    2 * criticalNativeReflected d q

/-- The complete actual two-point error with its smooth part removed to
first order at the pole. -/
def criticalNativeErrorRemainder (d : ℝ) (z x : ArticlePoleCoordinates) : ℝ :=
  nativeCriticalTwoPointError d x -
    (criticalNativeSmoothPart d z + fderiv ℝ (criticalNativeSmoothPart d) z (x-z))

theorem criticalNativeErrorRemainder_eq {d : ℝ} {z : ArticlePoleCoordinates}
    (hp : 0 ≤ (criticalNativeErrorParameter d).1)
    (hg : ContDiffAt ℝ ∞ (criticalNativeReflected d) z) :
    criticalNativeErrorRemainder d z =
      (fun x => nativeCriticalNonreflectedError d x - criticalNativeErrorScale d *
        (nativeScaledRemainder (criticalNativeErrorParameter d) z +
          fderiv ℝ (nativeScaledRemainder (criticalNativeErrorParameter d)) z (x-z))) +
      (fun x => (-2 : ℝ) • affineRemainderAt (criticalNativeReflected d) z x) := by
  have hf := ((nativeScaledRemainder_contDiffAt (criticalNativeErrorParameter d) z hp).comp z
    (show ContDiffAt ℝ ∞ (fun x : ArticlePoleCoordinates =>
      (criticalNativeErrorParameter d,x)) z by fun_prop)).differentiableAt (by simp)
  have hg' := hg.differentiableAt (by simp)
  have hd : fderiv ℝ (criticalNativeSmoothPart d) z =
      criticalNativeErrorScale d • fderiv ℝ (nativeScaledRemainder (criticalNativeErrorParameter d)) z -
        (2 : ℝ) • fderiv ℝ (criticalNativeReflected d) z := by
    have hf' : DifferentiableAt ℝ (nativeScaledRemainder (criticalNativeErrorParameter d)) z := hf
    change fderiv ℝ ((criticalNativeErrorScale d • nativeScaledRemainder
      (criticalNativeErrorParameter d)) - ((2 : ℝ) • criticalNativeReflected d)) z = _
    rw [fderiv_sub (hf'.const_smul _) (hg'.const_smul _),
      fderiv_const_smul hf', fderiv_const_smul hg']
  funext x
  rw [criticalNativeErrorRemainder, hd, nativeCriticalTwoPointError_eq]
  simp only [Pi.sub_apply, Pi.add_apply, criticalNativeSmoothPart,
    affineRemainderAt, smul_eq_mul, smul_apply,
    sub_apply, smul_eq_mul]
  ring


/-- The full smooth reflected jet has the same quadratic remainder
estimate on a convex patch with an external centre. -/
theorem criticalNativeReflected_external_holder (k : ℕ)
    {K : Set ArticlePoleCoordinates} (hK : IsCompact K)
    {α : ℝ} (hα : 0 < α) (hα1 : α < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℝ in 𝓝[>] 0,
      ∀ r : ℝ, 0 < r → r ≤ 1 → ∀ s t : Set ArticlePoleCoordinates,
      IsOpen s → Convex ℝ s → s ⊆ t → Convex ℝ t → t ⊆ K →
      (∀ x ∈ s, ∀ y ∈ s, dist x y ≤ 2*r) →
      ∀ z ∈ t, (∀ x ∈ t, dist x z ≤ 2*r) →
      ScaledHolder.MemScaledHolder s k α r (affineRemainderAt (criticalNativeReflected d) z) ∧
      ScaledHolder.scaledHolderNorm s k α r (affineRemainderAt (criticalNativeReflected d) z) ≤
        C*d^40*r^2 := by
  classical
  let A : ℕ → ℝ := fun j => Classical.choose (criticalNativeReflected_eventually_smooth j hK)
  have hA (j : ℕ) : 0 < A j ∧ ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ q ∈ K,
      ContDiffAt ℝ ∞ (criticalNativeReflected d) q ∧
      ‖iteratedFDeriv ℝ j (criticalNativeReflected d) q‖ ≤ A j * d^40 :=
    Classical.choose_spec (criticalNativeReflected_eventually_smooth j hK)
  let H := 1 + ∑ j ∈ Finset.range (k+3), A j
  have hH : 0 < H := by
    have hh : 0 ≤ ∑ j ∈ Finset.range (k+3), A j :=
      Finset.sum_nonneg (fun j _ => (hA j).1.le)
    dsimp [H]
    linarith
  have hAH (j : ℕ) (hj : j ≤ k+2) : A j ≤ H := by
    have hh : A j ≤ ∑ i ∈ Finset.range (k+3), A i :=
      Finset.single_le_sum (fun i _ => (hA i).1.le) (Finset.mem_range.mpr (by omega))
    dsimp [H]
    linarith
  have he : ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ j ∈ Finset.range (k+3), ∀ q ∈ K,
      ContDiffAt ℝ ∞ (criticalNativeReflected d) q ∧
      ‖iteratedFDeriv ℝ j (criticalNativeReflected d) q‖ ≤ A j * d^40 :=
    Filter.eventually_all_finset _ |>.2 (fun j _ => (hA j).2)
  let D := (((k:ℝ)+1)+(2:ℝ)^(1-α))*4
  have hD : 0 < D := by dsimp [D]; positivity
  refine ⟨D*H, by positivity, ?_⟩
  filter_upwards [he, self_mem_nhdsWithin] with d hd hd0
  intro r hr hr1 s t hs hcs hst hct ht hdiam z hz hdist
  have hf (x : ArticlePoleCoordinates) (hx : x ∈ t) :
      ContDiffAt ℝ ∞ (criticalNativeReflected d) x :=
    (hd 0 (Finset.mem_range.mpr (by omega)) x (ht hx)).1
  have hb (j : ℕ) (hj : j ≤ k+2) (x : ArticlePoleCoordinates) (hx : x ∈ t) :
      ‖iteratedFDeriv ℝ j (criticalNativeReflected d) x‖ ≤ H*d^40 :=
    ((hd j (Finset.mem_range.mpr (by omega)) x (ht hx)).2).trans
      (mul_le_mul_of_nonneg_right (hAH j hj) (by positivity))
  obtain ⟨hm,hn⟩ := affineRemainderAt_scaled_holder_external hs hst hcs hct hz
    hr hr1 hα hα1 (by positivity : 0 ≤ H*d^40) hdiam hdist
    (criticalNativeReflected d) hf k hb
  exact ⟨hm, hn.trans_eq (by dsimp [D]; ring)⟩


/-- The complete critical two-point error, after removing its actual smooth
first jet, satisfies the scaled quadratic-logarithmic bound. The centre
can lie outside the open punctured patch. -/
theorem exists_nativeCriticalTwoPoint_externalCentre_holder_bound (k : ℕ)
    {K : Set ArticlePoleCoordinates} (hK : IsCompact K)
    {κ Λ α : ℝ} (hκ : 0 < κ) (hα : 0 < α) (hα1 : α < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℝ in 𝓝[>] 0,
      ∀ r : ℝ, 0 < r → r ≤ 1 → ∀ s t : Set ArticlePoleCoordinates,
      IsOpen s → Convex ℝ s → s ⊆ t → Convex ℝ t → t ⊆ K →
      (∀ x ∈ s, ∀ y ∈ s, dist x y ≤ 2*r) →
      ∀ z ∈ t, (∀ x ∈ t, dist x z ≤ 2*r) →
      (∀ q ∈ s, κ*r ≤ ‖articlePoleRelativePlaneCLM q‖ ∧
        ‖articlePoleRelativePlaneCLM q‖ ≤ 1 ∧
        ‖articlePoleRelativePlaneCLM q‖ ≤ Λ*r ∧
        Complex.exp ((q.1.1 : ℂ) + (q.2.1 : ℂ)*Complex.I) ≠
          Complex.exp ((q.1.2 : ℂ) + (q.2.2 : ℂ)*Complex.I)) →
      ScaledHolder.MemScaledHolder s k α r (criticalNativeErrorRemainder d z) ∧
      ScaledHolder.scaledHolderNorm s k α r (criticalNativeErrorRemainder d z) ≤
        C * (1+realizationCriticalHeight d) * d^20 *
          (1+|Real.log κ|+|Real.log r|)*r^2 := by
  obtain ⟨A,hA,ha⟩ := exists_nativeCriticalNonreflected_externalCentre_holder_bound k hK
    (Λ := Λ) hκ hα hα1
  obtain ⟨B,hB,hb⟩ := criticalNativeReflected_external_holder k hK hα hα1
  obtain ⟨E,hE,he⟩ := criticalNativeReflected_eventually_smooth 0 hK
  refine ⟨A+2*B, by positivity, ?_⟩
  filter_upwards [ha,hb,he,nonreflectedCriticalParameters_eventually,self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0:ℝ) < 1)).filter_mono nhdsWithin_le_nhds]
      with d hd hd' hd'' hp hd0 hd1
  have hdpos : 0 < d := hd0
  intro r hr hr1 s t hs hcs hst hct ht hdiam z hz hdist hsep
  have hp' : 0 ≤ (criticalNativeErrorParameter d).1 := hp.2.2.1.1.1
  have hg := (hd'' z (ht hz)).1
  rw [criticalNativeErrorRemainder_eq hp' hg]
  obtain ⟨hm,hn⟩ := hd r hr hr1 s t hs hcs hst hct ht hdiam z hz hdist hsep
  obtain ⟨hm',hn'⟩ := hd' r hr hr1 s t hs hcs hst hct ht hdiam z hz hdist
  have hm'' := hm'.const_smul hs.uniqueDiffOn (-2 : ℝ)
  have hn'' : ScaledHolder.scaledHolderNorm s k α r
      (fun x => (-2 : ℝ) • affineRemainderAt (criticalNativeReflected d) z x) ≤
        2*B*d^40*r^2 := by
    change ScaledHolder.scaledHolderNorm s k α r
      ((-2 : ℝ) • affineRemainderAt (criticalNativeReflected d) z) ≤ _
    rw [ScaledHolder.scaledHolderNorm_smul s hs.uniqueDiffOn hm', Real.norm_eq_abs]
    norm_num
    nlinarith only [hn']
  refine ⟨hm.add hm'' hs.uniqueDiffOn, ?_⟩
  have hh := ScaledHolder.scaledHolderNorm_add_le hs.uniqueDiffOn hm hm''
  have hT : 0 ≤ realizationCriticalHeight d := hp.1
  have hp40 : d^40 ≤ d^20 := pow_le_pow_of_le_one hdpos.le hd1.le (by norm_num)
  have hL : 1 ≤ 1+|Real.log κ|+|Real.log r| := by
    linarith [abs_nonneg (Real.log κ), abs_nonneg (Real.log r)]
  have hx : d^40 ≤ (1+realizationCriticalHeight d)*d^20*
      (1+|Real.log κ|+|Real.log r|) := by
    calc
      _ ≤ d^20 := hp40
      _ = 1*d^20*1 := by ring
      _ ≤ _ := by gcongr; linarith
  calc
    _ ≤ _ := hh
    _ ≤ A*(1+realizationCriticalHeight d)*d^20*
        (1+|Real.log κ|+|Real.log r|)*r^2 + 2*B*d^40*r^2 := add_le_add hn hn''
    _ ≤ _ := by
      have hh' := mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ 2*B*r^2)
      nlinarith only [hh']

end SteklovLean.Realization.Finite


