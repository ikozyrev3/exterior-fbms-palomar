module

public import SteklovLean.Realization.Finite.NativeCentreRemainder

@[expose] public section

/-! Transfer of native force-centred bounds to the fixed-source plane. -/
noncomputable section
set_option maxHeartbeats 1600000
open Set Filter
open scoped Topology ContDiff ENNReal
namespace SteklovLean.Realization.Finite

/-- Extract a pointwise scaled jet bound from the original norm. -/
theorem scaled_jet_le_scaledHolderNorm {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {s : Set E} (hs : IsOpen s) {k j : ℕ} {α r : ℝ} {f : E → F}
    (hf : ScaledHolder.MemScaledHolder s k α r f) (hj : j ≤ k)
    {x : E} (hx : x ∈ s) :
    r^j * ‖iteratedFDeriv ℝ j f x‖ ≤ ScaledHolder.scaledHolderNorm s k α r f := by
  have hh := (mul_le_mul' (le_refl (ENNReal.ofReal (r^j)))
    (ScaledHolder.ofReal_norm_le_eSupNormOn s (iteratedFDerivWithin ℝ j f s) x hx)).trans
      (ScaledHolder.weighted_jet_sup_le_eScaledHolderNorm s k j α r f hj)
  have he := ENNReal.toReal_mono hf.2.2.2.2.ne hh
  rw [iteratedFDerivWithin_of_isOpen j hs hx] at he
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hf.2.2.1.le _),
    ENNReal.toReal_ofReal (norm_nonneg _), ScaledHolder.scaledHolderNorm] using he

/-- The native four-coordinate estimate controls the actual fixed-source
radial-angular remainder on any convex open patch whose lift lies in the
estimated native patch. -/
theorem nativeForceCentredError_holder_of_native {d a r α B : ℝ} {k : ℕ}
    (hc : 0 < realizationCriticalParameter d) (hc1 : realizationCriticalParameter d < 1)
    (hd : criticality (realizationCriticalParameter d) ≠ 0)
    (hA : 0 ≤ realizationCriticalHeight d - Real.artanh (realizationCriticalParameter d) +
      (realizationCriticalParameter d)⁻¹)
    (hs : Real.artanh (realizationCriticalParameter d) < realizationCriticalHeight d+a)
    (hp : criticalNativeErrorParameter d ∈ Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1)
    (hg : ContDiffAt ℝ ∞ (criticalNativeReflected d) (nativeFixedSourceCoordinates a 0))
    {s : Set (ℝ × ℝ)} {t : Set ArticlePoleCoordinates}
    (ho : IsOpen s) (hcS : Convex ℝ s) (_ht : IsOpen t)
    (hmap : MapsTo (nativeFixedSourceCoordinates a) s t)
    (hdiam : ∀ x ∈ s, ∀ y ∈ s, dist x y ≤ 2*r)
    (hr : 0 < r) (hB : 0 ≤ B) (hα : 0 < α) (hα1 : α < 1)
    (hf : ∀ x ∈ t, ContDiffAt ℝ ∞
      (criticalNativeErrorRemainder d (nativeFixedSourceCoordinates a 0)) x)
    (hb : ∀ j ≤ k+1, ∀ x ∈ t, r^j * ‖iteratedFDeriv ℝ j
      (criticalNativeErrorRemainder d (nativeFixedSourceCoordinates a 0)) x‖ ≤ B) :
    ScaledHolder.MemScaledHolder s k α r (nativeForceCentredError d a) ∧
    ScaledHolder.scaledHolderNorm s k α r (nativeForceCentredError d a) ≤
      (((k:ℝ)+1)+(2:ℝ)^(1-α)) * (1+‖nativeFixedSourceLinear‖)^(k+1) * B := by
  have he := nativeForceCentredError_eq hc hc1 hd hA hs hp hg
  let f := criticalNativeErrorRemainder d (nativeFixedSourceCoordinates a 0)
  let q := nativeFixedSourceCoordinates a
  let L := nativeFixedSourceLinear
  have he' : nativeForceCentredError d a = (fun x => f (L x + q 0)) := by
    rw [he]
    funext x
    change f (q x) = f (L x + q 0)
    rw [← nativeFixedSourceCoordinates_sub a x, sub_add_cancel]
  have hsm (x) (hx : x ∈ s) : ContDiffAt ℝ ∞ (nativeForceCentredError d a) x := by
    have hh := (hf (q x) (hmap hx)).comp x
      (nativeFixedSourceCoordinates_contDiff a).contDiffAt
    rw [he]
    exact hh
  have hL : 0 ≤ ‖L‖ := norm_nonneg _
  let D := (1+‖L‖)^(k+1) * B
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hj (j : ℕ) (hj : j ≤ k+1) (x : ℝ × ℝ) (hx : x ∈ s) :
      r^j * ‖iteratedFDeriv ℝ j (nativeForceCentredError d a) x‖ ≤ D := by
    have hh := nativeForceCentredError_iterated_bound hc hc1 hd hA hs hp hg x
      (hf (q x) (hmap hx)) j
    calc
      _ ≤ r^j * (‖iteratedFDeriv ℝ j f (q x)‖ * ‖L‖^j) :=
        mul_le_mul_of_nonneg_left hh (by positivity)
      _ = (r^j * ‖iteratedFDeriv ℝ j f (q x)‖) * ‖L‖^j := by ring
      _ ≤ B * (1+‖L‖)^(k+1) := by
        apply mul_le_mul (hb j hj (q x) (hmap hx)) _ (by positivity) hB
        exact (pow_le_pow_left₀ hL (by linarith : ‖L‖ ≤ 1+‖L‖) j).trans
          (pow_le_pow_right₀ (by linarith : 1 ≤ 1+‖L‖) hj)
      _ = D := by dsimp [D]; ring
  have hdif : ContDiffOn ℝ (k+1) (nativeForceCentredError d a) s := fun x hx =>
    ((hsm x hx).of_le (by simp)).contDiffWithinAt
  obtain ⟨hm,hn⟩ := ScaledHolder.scaled_holder_from_jets_uniform hcS ho hα hα1 hr
    hD hdiam hdif (fun j hj' x hx => by
      rw [iteratedFDerivWithin_of_isOpen j ho hx]
      exact hj j hj' x hx)
  exact ⟨hm, hn.trans_eq (by dsimp [D, L]; ring)⟩


/-- Combine the full native annulus estimate with the fixed-source
pullback. The native patch is open so its original within-jets are the
ordinary coordinate jets at the image points. -/
theorem exists_nativeForceCentredError_holder_bound (k : ℕ)
    {K : Set ArticlePoleCoordinates} (hK : IsCompact K) {κ Λ α : ℝ}
    (hκ : 0 < κ) (hα : 0 < α) (hα1 : α < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℝ in 𝓝[>] 0,
      ∀ a r : ℝ, 0 < r → r ≤ 1 → ∀ s : Set (ℝ × ℝ), ∀ t u : Set ArticlePoleCoordinates,
      IsOpen s → Convex ℝ s → IsOpen t → Convex ℝ t → t ⊆ u →
      Convex ℝ u → u ⊆ K → nativeFixedSourceCoordinates a 0 ∈ u →
      (∀ x ∈ u, dist x (nativeFixedSourceCoordinates a 0) ≤ 2*r) →
      (∀ x ∈ t, ∀ y ∈ t, dist x y ≤ 2*r) →
      MapsTo (nativeFixedSourceCoordinates a) s t →
      (∀ x ∈ s, ∀ y ∈ s, dist x y ≤ 2*r) →
      (∀ q ∈ t, κ*r ≤ ‖articlePoleRelativePlaneCLM q‖ ∧
        ‖articlePoleRelativePlaneCLM q‖ ≤ 1 ∧
        ‖articlePoleRelativePlaneCLM q‖ ≤ Λ*r ∧
        Complex.exp ((q.1.1 : ℂ) + (q.2.1 : ℂ)*Complex.I) ≠
          Complex.exp ((q.1.2 : ℂ) + (q.2.2 : ℂ)*Complex.I)) →
      0 < realizationCriticalHeight d+a →
      Real.artanh (realizationCriticalParameter d) < realizationCriticalHeight d+a →
      ScaledHolder.MemScaledHolder s k α r (nativeForceCentredError d a) ∧
      ScaledHolder.scaledHolderNorm s k α r (nativeForceCentredError d a) ≤
        C*(1+realizationCriticalHeight d)*d^20*(1+|Real.log κ|+|Real.log r|)*r^2 := by
  obtain ⟨B,hB,hb⟩ := exists_nativeCriticalTwoPoint_externalCentre_holder_bound (k+1) hK
    (Λ := Λ) hκ hα hα1
  let D := (((k:ℝ)+1)+(2:ℝ)^(1-α)) * (1+‖nativeFixedSourceLinear‖)^(k+1)
  refine ⟨D*B, by dsimp [D]; positivity, ?_⟩
  filter_upwards [hb, nonreflectedCriticalParameters_eventually, self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0:ℝ)<1)).filter_mono nhdsWithin_le_nhds,
    (criticalNativeReflected_eventually_smooth 0 hK).choose_spec.2]
    with d hd hpar hd0 hd1 href
  have hc := realizationCriticalParameter_mem_Ioo (show d ∈ Ioo (0:ℝ) 1 from ⟨hd0,hd1⟩)
  have hcrit : criticality (realizationCriticalParameter d) ≠ 0 := by
    rw [realizationCriticalParameter_criticality hd1.le]
    exact ne_of_gt hd0
  intro a r hr hr1 s t u hs hcs ht hct htu hcu hu hz hdist htdiam hmap hdiam hsep _ hsrc
  obtain ⟨hm,hn⟩ := hd r hr hr1 t u ht hct htu hcu hu
    htdiam _ hz hdist hsep
  have hf (x) (hx : x ∈ t) : ContDiffAt ℝ ∞
      (criticalNativeErrorRemainder d (nativeFixedSourceCoordinates a 0)) x := by
    have hne := (hsep x hx).2.2.2
    have hng := interiorNonreflectedError_contDiffAt hc.1 hc.2 hcrit
      ((realizationCriticalHeight d+x.1.1,realizationCriticalHeight d+x.1.2),x.2.1-x.2.2)
      (by
        have hh := (twoAngleComplexPoints_ne_iff_relative _ _ _ _).mp hne
        exact relativeComplexPoints_translate_ne _ _ _ _ hh)
    have hm' : ContDiff ℝ ∞ (fun y : ArticlePoleCoordinates =>
        ((realizationCriticalHeight d+y.1.1,realizationCriticalHeight d+y.1.2),y.2.1-y.2.2)) := by fun_prop
    have hng'' : ContDiffAt ℝ ∞
        (fun y : (ℝ × ℝ) × ℝ => interiorNonreflectedError
          (realizationCriticalParameter d) y.1.1 y.1.2 y.2)
        ((realizationCriticalHeight d+x.1.1,realizationCriticalHeight d+x.1.2),x.2.1-x.2.2) := hng
    have hng' : ContDiffAt ℝ ∞ (nativeCriticalNonreflectedError d) x :=
      by
        change ContDiffAt ℝ ∞ (fun y : ArticlePoleCoordinates =>
          interiorNonreflectedError (realizationCriticalParameter d)
            (realizationCriticalHeight d+y.1.1) (realizationCriticalHeight d+y.1.2)
            (y.2.1-y.2.2)) x
        exact hng''.comp x (g := fun y : (ℝ × ℝ) × ℝ =>
          interiorNonreflectedError (realizationCriticalParameter d) y.1.1 y.1.2 y.2)
          (f := fun y : ArticlePoleCoordinates =>
            ((realizationCriticalHeight d+y.1.1,realizationCriticalHeight d+y.1.2),y.2.1-y.2.2))
          hm'.contDiffAt
    have hr' := (href x (hu (htu hx))).1
    have he : nativeCriticalTwoPointError d = nativeCriticalNonreflectedError d -
        (fun q => 2 * criticalNativeReflected d q) := rfl
    unfold criticalNativeErrorRemainder
    rw [he]
    exact (hng'.sub (contDiffAt_const.mul hr')).sub
      (contDiffAt_const.add ((fderiv ℝ (criticalNativeSmoothPart d)
        (nativeFixedSourceCoordinates a 0)).contDiff.contDiffAt.comp x
          (contDiffAt_id.sub contDiffAt_const)))
  let M := B*(1+realizationCriticalHeight d)*d^20*(1+|Real.log κ|+|Real.log r|)*r^2
  have hM : 0 ≤ M := by
    have hT : 0 ≤ realizationCriticalHeight d := hpar.1
    dsimp [M]
    positivity
  have hb' (j : ℕ) (hj : j ≤ k+1) (x : ArticlePoleCoordinates) (hx : x ∈ t) :
      r^j * ‖iteratedFDeriv ℝ j
        (criticalNativeErrorRemainder d (nativeFixedSourceCoordinates a 0)) x‖ ≤ M := by
    have hh := scaled_jet_le_scaledHolderNorm ht hm hj hx
    exact hh.trans (by simpa only [M, mul_assoc] using hn)
  obtain ⟨hm',hn'⟩ := nativeForceCentredError_holder_of_native hc.1 hc.2 hcrit hpar.2.1 hsrc
    hpar.2.2.1 (href _ (hu hz)).1 hs hcs ht hmap hdiam hr hM hα hα1 hf hb'
  exact ⟨hm', hn'.trans_eq (by dsimp [D, M]; ring)⟩

end SteklovLean.Realization.Finite


