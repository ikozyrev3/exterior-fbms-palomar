module

public import SteklovLean.Realization.Finite.NonreflectedCriticalJets
public import SteklovLean.Realization.Finite.ReflectedTwoHeightJets

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 400000
open Set Filter
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite

attribute [local irreducible] interiorNonreflectedError

/-- Actual iterated derivatives of a proved derivative tower on an open
interval. A tower of assigned values without HasDerivAt would not suffice. -/
theorem derivativeTower_iteratedDeriv_eq (a : ℝ) (F : ℕ → ℝ → ℝ)
    (hF : ∀ n : ℕ, ∀ t : ℝ, a < t → HasDerivAt (F n) (F (n + 1) t) t)
    (m n : ℕ) {t : ℝ} (ht : a < t) :
    iteratedDeriv n (F m) t = F (m + n) t := by
  induction n generalizing t with
  | zero => simp
  | succ n ih =>
    have he : iteratedDeriv n (F m) =ᶠ[𝓝 t] F (m + n) := by
      filter_upwards [Ioi_mem_nhds ht] with y hy
      exact ih hy
    rw [iteratedDeriv_succ, he.deriv_eq]
    simpa only [Nat.add_assoc] using (hF (m + n) t ht).deriv

/-- Every member of an actual derivative tower is genuinely smooth
on its original open interval, by the actual iterated derivatives. -/
theorem derivativeTower_contDiffOn_Ioi (a : ℝ) (F : ℕ → ℝ → ℝ)
    (hF : ∀ n : ℕ, ∀ t : ℝ, a < t → HasDerivAt (F n) (F (n + 1) t) t) (m : ℕ) :
    ContDiffOn ℝ ∞ (F m) (Ioi a) := by
  have hW (n : ℕ) (t : ℝ) (ht : t ∈ Ioi a) :
      HasDerivAt (iteratedDerivWithin n (F m) (Ioi a)) (F (m + n + 1) t) t := by
    apply (hF (m + n) t ht).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds ht] with y hy
    rw [iteratedDerivWithin_of_isOpen isOpen_Ioi hy]
    exact derivativeTower_iteratedDeriv_eq a F hF m n hy
  apply (contDiffOn_iff_continuousOn_differentiableOn_deriv (n := (⊤ : ℕ∞)) isOpen_Ioi.uniqueDiffOn).mpr
  exact ⟨fun n _ t ht => (hW n t ht).continuousAt.continuousWithinAt,
    fun n _ t ht => (hW n t ht).differentiableAt.differentiableWithinAt⟩

/-- Genuine smoothness of every reflected mixed jet in evaluation height. -/
theorem greenReflectedMixedJetSeries_contDiffOn_evaluation (m r l : ℕ) {c s : ℝ}
    (hc : 0 < c) (hc1 : c < 1) (hs : Real.artanh c + 1 ≤ s) (phi : ℝ) :
    ContDiffOn ℝ ∞ (fun t => greenReflectedMixedJetSeries m r l c t s phi) (Ioi (Real.artanh c + 1)) := by
  have hf (n : ℕ) (t : ℝ) (ht : Real.artanh c + 1 < t) : HasDerivAt
      (fun u => greenReflectedMixedJetSeries (m + n) r l c u s phi)
      (greenReflectedMixedJetSeries (m + (n + 1)) r l c t s phi) t := by
    simpa only [Nat.add_assoc] using greenReflectedMixedJetSeries_hasDerivAt_evaluation (m + n) r l hc hc1 ht hs phi
  simpa only [Nat.add_zero] using derivativeTower_contDiffOn_Ioi (Real.artanh c + 1)
    (fun n t => greenReflectedMixedJetSeries (m + n) r l c t s phi) hf 0

/-- Genuine smoothness of every reflected mixed jet in source height. -/
theorem greenReflectedMixedJetSeries_contDiffOn_source (m r l : ℕ) {c t : ℝ}
    (hc : 0 < c) (hc1 : c < 1) (ht : Real.artanh c + 1 ≤ t) (phi : ℝ) :
    ContDiffOn ℝ ∞ (fun s => greenReflectedMixedJetSeries m r l c t s phi) (Ioi (Real.artanh c + 1)) := by
  have hf (n : ℕ) (s : ℝ) (hs : Real.artanh c + 1 < s) : HasDerivAt
      (fun v => greenReflectedMixedJetSeries m (r + n) l c t v phi)
      (greenReflectedMixedJetSeries m (r + (n + 1)) l c t s phi) s := by
    simpa only [Nat.add_assoc] using greenReflectedMixedJetSeries_hasDerivAt_source m (r + n) l hc hc1 ht hs phi
  simpa only [Nat.add_zero] using derivativeTower_contDiffOn_Ioi (Real.artanh c + 1)
    (fun n s => greenReflectedMixedJetSeries m (r + n) l c t s phi) hf 0

/-- Genuine angular smoothness of every reflected mixed jet at EVERY
real angle, including phases on the equal-height line. -/
theorem greenReflectedMixedJetSeries_contDiffAt_angular (m r l : ℕ) {c t s : ℝ}
    (hc : 0 < c) (hc1 : c < 1) (ht : Real.artanh c + 1 ≤ t) (hs : Real.artanh c + 1 ≤ s) (phi : ℝ) :
    ContDiffAt ℝ ∞ (greenReflectedMixedJetSeries m r l c t s) phi := by
  have hf (n : ℕ) (theta : ℝ) (_ : phi - 1 < theta) : HasDerivAt
      (greenReflectedMixedJetSeries m r (l + n) c t s)
      (greenReflectedMixedJetSeries m r (l + (n + 1)) c t s theta) theta := by
    simpa only [Nat.add_assoc] using greenReflectedMixedJetSeries_hasDerivAt_angular m r (l + n) hc hc1 ht hs theta
  have hh := derivativeTower_contDiffOn_Ioi (phi - 1)
    (fun n theta => greenReflectedMixedJetSeries m r (l + n) c t s theta) hf 0
  simpa only [Nat.add_zero] using hh.contDiffAt (Ioi_mem_nhds (by linarith : phi - 1 < phi))

/-- Joint smoothness of every actual mixed derivative of the ORIGINAL
nonreflected contribution, with the parameter fixed, off its true diagonal. -/
theorem interiorNonreflectedError_mixed_contDiffAt (m r l : ℕ) {c : ℝ}
    (hc : 0 < c) (hc1 : c < 1) (hd : criticality c ≠ 0) (z : (ℝ × ℝ) × ℝ)
    (hne : Complex.exp ((z.1.1 : ℂ) + (z.2 : ℂ) * Complex.I) ≠ Complex.exp (z.1.2 : ℂ)) :
    ContDiffAt ℝ ∞ (fun y : (ℝ × ℝ) × ℝ => iteratedDeriv m
      (fun u => iteratedDeriv r (fun v => iteratedDeriv l (interiorNonreflectedError c u v) y.2) y.1.2) y.1.1) z := by
  have hj : ContDiffAt ℝ ∞ (fun y : ℝ × ((ℝ × ℝ) × ℝ) =>
      interiorNonreflectedError c y.2.1.1 y.2.1.2 y.2.2) ((0 : ℝ),z) :=
    (interiorNonreflectedError_contDiffAt hc hc1 hd z hne).comp
      (g := fun y : (ℝ × ℝ) × ℝ => interiorNonreflectedError c y.1.1 y.1.2 y.2) ((0 : ℝ),z) contDiffAt_snd
  have hm := parameterMixedDerivative_contDiffAt m r l (fun _ : ℝ => interiorNonreflectedError c) ((0 : ℝ),z) hj
  exact hm.comp z (contDiffAt_const.prodMk contDiffAt_id)


/-- Every genuine source derivative of any reflected jet is its next
proved jet; this is a local derivative identity on the original tail. -/
theorem greenReflectedMixedJetSeries_iteratedDeriv_source (k m r l : ℕ) {c t s : ℝ}
    (hc : 0 < c) (hc1 : c < 1) (ht : Real.artanh c + 1 ≤ t) (hs : Real.artanh c + 1 < s) (phi : ℝ) :
    iteratedDeriv k (fun v => greenReflectedMixedJetSeries m r l c t v phi) s =
      greenReflectedMixedJetSeries m (r + k) l c t s phi := by
  have hf (n : ℕ) (v : ℝ) (hv : Real.artanh c + 1 < v) : HasDerivAt
      (fun u => greenReflectedMixedJetSeries m (r + n) l c t u phi)
      (greenReflectedMixedJetSeries m (r + (n + 1)) l c t v phi) v := by
    simpa only [Nat.add_assoc] using greenReflectedMixedJetSeries_hasDerivAt_source m (r + n) l hc hc1 ht hv phi
  simpa only [Nat.add_zero, Nat.zero_add] using derivativeTower_iteratedDeriv_eq (Real.artanh c + 1)
    (fun n v => greenReflectedMixedJetSeries m (r + n) l c t v phi) hf 0 k hs

/-- Every genuine evaluation derivative of any reflected jet. -/
theorem greenReflectedMixedJetSeries_iteratedDeriv_evaluation (k m r l : ℕ) {c t s : ℝ}
    (hc : 0 < c) (hc1 : c < 1) (ht : Real.artanh c + 1 < t) (hs : Real.artanh c + 1 ≤ s) (phi : ℝ) :
    iteratedDeriv k (fun u => greenReflectedMixedJetSeries m r l c u s phi) t =
      greenReflectedMixedJetSeries (m + k) r l c t s phi := by
  have hf (n : ℕ) (u : ℝ) (hu : Real.artanh c + 1 < u) : HasDerivAt
      (fun v => greenReflectedMixedJetSeries (m + n) r l c v s phi)
      (greenReflectedMixedJetSeries (m + (n + 1)) r l c u s phi) u := by
    simpa only [Nat.add_assoc] using greenReflectedMixedJetSeries_hasDerivAt_evaluation (m + n) r l hc hc1 hu hs phi
  simpa only [Nat.add_zero, Nat.zero_add] using derivativeTower_iteratedDeriv_eq (Real.artanh c + 1)
    (fun n u => greenReflectedMixedJetSeries (m + n) r l c u s phi) hf 0 k ht

/-- Explicit linearity of an actual iterated derivative with a proved
value for the second term; the finite-order smoothness hypotheses are explicit. -/
theorem iteratedDeriv_sub_const_mul_of_eq (n : ℕ) (C : ℝ) (f g : ℝ → ℝ) (x J : ℝ)
    (hf : ContDiffAt ℝ n f x) (hg : ContDiffAt ℝ n g x) (hJ : iteratedDeriv n g x = J) :
    iteratedDeriv n (fun y => f y - C * g y) x = iteratedDeriv n f x - C * J := by
  change iteratedDeriv n (f - (fun y => C * g y)) x = _
  refine (iteratedDeriv_sub hf (contDiffAt_const.mul hg)).trans ?_
  rw [iteratedDeriv_const_mul_field, hJ]

/-- The complete original error contribution, with the original factor
TWO on the reflected series. Its native-field identity is proved separately. -/
def interiorTwoPointError (c t s phi : ℝ) : ℝ :=
  interiorNonreflectedError c t s phi - 2 * greenReflectedSeries c s (t,phi)

/-- Genuine angular differentiation of the COMPLETE original difference,
justified by the actual smoothness of both angular sections. -/
theorem interiorTwoPointError_iteratedDeriv_angular (l : ℕ) {c t s : ℝ}
    (hc : 0 < c) (hc1 : c < 1) (hd : criticality c ≠ 0)
    (ht : Real.artanh c + 1 < t) (hs : Real.artanh c + 1 < s) (phi : ℝ)
    (hne : Complex.exp ((t : ℂ) + (phi : ℂ) * Complex.I) ≠ Complex.exp (s : ℂ)) :
    iteratedDeriv l (interiorTwoPointError c t s) phi =
      iteratedDeriv l (interiorNonreflectedError c t s) phi - 2 * greenReflectedMixedJetSeries 0 0 l c t s phi := by
  have hE : ContDiffAt ℝ ∞ (interiorNonreflectedError c t s) phi :=
    (interiorNonreflectedError_contDiffAt hc hc1 hd ((t,s),phi) hne).comp phi
      (show ContDiff ℝ ∞ (fun theta : ℝ => ((t,s),theta)) by fun_prop).contDiffAt
  have hR : ContDiffAt ℝ ∞ (fun theta => greenReflectedSeries c s (t,theta)) phi := by
    have he : (fun theta => greenReflectedSeries c s (t,theta)) = greenReflectedMixedJetSeries 0 0 0 c t s :=
      funext (fun theta => (greenReflectedMixedJetSeries_zero c t s theta).symm)
    rw [he]
    exact greenReflectedMixedJetSeries_contDiffAt_angular 0 0 0 hc hc1 ht.le hs.le phi
  change iteratedDeriv l ((interiorNonreflectedError c t s) - (fun theta => 2 * greenReflectedSeries c s (t,theta))) phi = _
  rw [iteratedDeriv_sub (hE.of_le (by simp)) ((contDiffAt_const.mul hR).of_le (by simp)),
    iteratedDeriv_const_mul_field, greenReflectedSeries_iteratedDeriv_angular l hc hc1 ht.le hs.le phi]

/-- Genuine source-height differentiation after all angular orders. -/
theorem interiorTwoPointError_iteratedDeriv_source_angular (r l : ℕ) {c t s : ℝ}
    (hc : 0 < c) (hc1 : c < 1) (hd : criticality c ≠ 0)
    (ht : Real.artanh c + 1 < t) (hs : Real.artanh c + 1 < s) (phi : ℝ)
    (hne : Complex.exp ((t : ℂ) + (phi : ℂ) * Complex.I) ≠ Complex.exp (s : ℂ)) :
    iteratedDeriv r (fun v => iteratedDeriv l (interiorTwoPointError c t v) phi) s =
      iteratedDeriv r (fun v => iteratedDeriv l (interiorNonreflectedError c t v) phi) s -
        2 * greenReflectedMixedJetSeries 0 r l c t s phi := by
  have hF : Continuous (fun v : ℝ => Complex.exp (v : ℂ)) := by fun_prop
  have he : (fun v => iteratedDeriv l (interiorTwoPointError c t v) phi) =ᶠ[𝓝 s]
      (fun v => iteratedDeriv l (interiorNonreflectedError c t v) phi -
        2 * greenReflectedMixedJetSeries 0 0 l c t v phi) := by
    filter_upwards [Ioi_mem_nhds hs, (isOpen_ne_fun continuous_const hF).mem_nhds hne] with v hv hn
    exact interiorTwoPointError_iteratedDeriv_angular l hc hc1 hd ht hv phi hn
  have hJ := interiorNonreflectedError_mixed_contDiffAt 0 0 l hc hc1 hd ((t,s),phi) hne
  simp only [iteratedDeriv_zero] at hJ
  have hE : ContDiffAt ℝ ∞ (fun v => iteratedDeriv l (interiorNonreflectedError c t v) phi) s :=
    hJ.comp (g := fun y : (ℝ × ℝ) × ℝ => iteratedDeriv l (interiorNonreflectedError c y.1.1 y.1.2) y.2) s (show ContDiff ℝ ∞ (fun v : ℝ => ((t,v),phi)) by fun_prop).contDiffAt
  have hR := (greenReflectedMixedJetSeries_contDiffOn_source 0 0 l hc hc1 ht.le phi).contDiffAt (Ioi_mem_nhds hs)
  refine (he.iteratedDeriv_eq r).trans ?_
  exact iteratedDeriv_sub_const_mul_of_eq r 2
    (fun v => iteratedDeriv l (interiorNonreflectedError c t v) phi)
    (fun v => greenReflectedMixedJetSeries 0 0 l c t v phi) s _
    (hE.of_le (by simp)) (hR.of_le (by simp))
    (by simpa only [Nat.zero_add] using greenReflectedMixedJetSeries_iteratedDeriv_source r 0 0 l hc hc1 ht.le hs phi)

/-- EVERY genuine mixed derivative of the COMPLETE original error.
Linearity is justified at all three stages by actual section smoothness. -/
theorem interiorTwoPointError_mixed_iteratedDeriv (m r l : ℕ) {c t s : ℝ}
    (hc : 0 < c) (hc1 : c < 1) (hd : criticality c ≠ 0)
    (ht : Real.artanh c + 1 < t) (hs : Real.artanh c + 1 < s) (phi : ℝ)
    (hne : Complex.exp ((t : ℂ) + (phi : ℂ) * Complex.I) ≠ Complex.exp (s : ℂ)) :
    iteratedDeriv m (fun u => iteratedDeriv r (fun v => iteratedDeriv l
      (interiorTwoPointError c u v) phi) s) t =
      iteratedDeriv m (fun u => iteratedDeriv r (fun v => iteratedDeriv l
        (interiorNonreflectedError c u v) phi) s) t - 2 * greenReflectedMixedJetSeries m r l c t s phi := by
  have hF : Continuous (fun u : ℝ => Complex.exp ((u : ℂ) + (phi : ℂ) * Complex.I)) := by fun_prop
  have he : (fun u => iteratedDeriv r (fun v => iteratedDeriv l (interiorTwoPointError c u v) phi) s) =ᶠ[𝓝 t]
      (fun u => iteratedDeriv r (fun v => iteratedDeriv l (interiorNonreflectedError c u v) phi) s -
        2 * greenReflectedMixedJetSeries 0 r l c u s phi) := by
    filter_upwards [Ioi_mem_nhds ht, (isOpen_ne_fun hF continuous_const).mem_nhds hne] with u hu hn
    exact interiorTwoPointError_iteratedDeriv_source_angular r l hc hc1 hd hu hs phi hn
  have hJ := interiorNonreflectedError_mixed_contDiffAt 0 r l hc hc1 hd ((t,s),phi) hne
  simp only [iteratedDeriv_zero] at hJ
  have hE : ContDiffAt ℝ ∞ (fun u => iteratedDeriv r (fun v => iteratedDeriv l
      (interiorNonreflectedError c u v) phi) s) t :=
    hJ.comp (g := fun y : (ℝ × ℝ) × ℝ => iteratedDeriv r (fun v => iteratedDeriv l (interiorNonreflectedError c y.1.1 v) y.2) y.1.2) t (show ContDiff ℝ ∞ (fun u : ℝ => ((u,s),phi)) by fun_prop).contDiffAt
  have hR := (greenReflectedMixedJetSeries_contDiffOn_evaluation 0 r l hc hc1 hs.le phi).contDiffAt (Ioi_mem_nhds ht)
  refine (he.iteratedDeriv_eq m).trans ?_
  exact iteratedDeriv_sub_const_mul_of_eq m 2
    (fun u => iteratedDeriv r (fun v => iteratedDeriv l (interiorNonreflectedError c u v) phi) s)
    (fun u => greenReflectedMixedJetSeries 0 r l c u s phi) t _
    (hE.of_le (by simp)) (hR.of_le (by simp))
    (by simpa only [Nat.zero_add] using greenReflectedMixedJetSeries_iteratedDeriv_evaluation m 0 r l hc hc1 ht hs.le phi)


/-- All mixed derivatives of the COMPLETE original error in the literal
moving coordinates are the actual difference of its component derivatives. -/
theorem interiorTwoPointError_mixed_moving_eq (m r l : ℕ) {c : ℝ}
    (hc : 0 < c) (hc1 : c < 1) (hd : criticality c ≠ 0) (T x xp phi : ℝ)
    (ht : Real.artanh c + 1 < T + x) (hs : Real.artanh c + 1 < T + xp)
    (hne : Complex.exp ((x : ℂ) + (phi : ℂ) * Complex.I) ≠ Complex.exp (xp : ℂ)) :
    iteratedDeriv m (fun u => iteratedDeriv r (fun v => iteratedDeriv l
      (fun theta => interiorTwoPointError c (T + u) (T + v) theta) phi) xp) x =
      iteratedDeriv m (fun u => iteratedDeriv r (fun v => iteratedDeriv l
        (fun theta => interiorNonreflectedError c (T + u) (T + v) theta) phi) xp) x -
      2 * iteratedDeriv m (fun u => iteratedDeriv r (fun v => iteratedDeriv l
        (fun theta => greenReflectedSeries c (T + v) (T + u,theta)) phi) xp) x := by
  have hreg := (cylinderComplexPoint_ne_iff_native_separation x xp phi).mp hne
  have hregT : T + x ≠ T + xp ∨ (phi : Real.Angle) ≠ 0 := by
    exact hreg.imp_left (fun h he => h (by linarith))
  have hn := (cylinderComplexPoint_ne_iff_native_separation (T + x) (T + xp) phi).mpr hregT
  rw [twoHeightTranslation_mixed_iteratedDeriv m r l (interiorTwoPointError c),
    twoHeightTranslation_mixed_iteratedDeriv m r l (interiorNonreflectedError c),
    twoHeightTranslation_mixed_iteratedDeriv m r l (fun t s theta => greenReflectedSeries c s (t,theta)),
    interiorTwoPointError_mixed_iteratedDeriv m r l hc hc1 hd ht hs phi hn,
    greenReflectedSeries_mixed_iteratedDeriv m r l hc hc1 ht hs phi]

/-- EVERY genuine mixed derivative of the COMPLETE source error has its
stated O((1+T)*d^20) rate on compact off-diagonal relative coordinates. -/
theorem interiorTwoPointError_mixed_critical_compact_bound (m r l : ℕ) {K : Set ((ℝ × ℝ) × ℝ)}
    (hK : IsCompact K)
    (hsep : ∀ z ∈ K, Complex.exp ((z.1.1 : ℂ) + (z.2 : ℂ) * Complex.I) ≠ Complex.exp (z.1.2 : ℂ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℝ in 𝓝[>] (0 : ℝ), ∀ z ∈ K,
      |iteratedDeriv m (fun u => iteratedDeriv r (fun v => iteratedDeriv l
        (fun theta => interiorTwoPointError (realizationCriticalParameter d)
          (realizationCriticalHeight d + u) (realizationCriticalHeight d + v) theta) z.2) z.1.2) z.1.1| ≤
            C * (1 + realizationCriticalHeight d) * d ^ (20 : ℕ) := by
  obtain ⟨C,hC,hN⟩ := interiorNonreflectedError_mixed_critical_compact_bound m r l hK hsep
  have hKx : IsCompact ((fun z : (ℝ × ℝ) × ℝ => z.1.1) '' K) := hK.image (by fun_prop)
  have hKs : IsCompact ((fun z : (ℝ × ℝ) × ℝ => z.1.2) '' K) := hK.image (by fun_prop)
  obtain ⟨D,hD,hR⟩ := greenReflectedSeries_mixed_critical_compact_bound m r l hKx hKs
  obtain ⟨M,hM⟩ := hKx.bddAbove_image continuous_abs.continuousOn
  obtain ⟨N,hNs⟩ := hKs.bddAbove_image continuous_abs.continuousOn
  let B := max (max M N) 0
  have hB : 0 ≤ B := le_max_right _ _
  obtain ⟨A,hA,hgeometry⟩ := selfForceR1_allOrders_critical_eventually_uniform_bound 0
  refine ⟨C + 2 * D, by positivity, ?_⟩
  filter_upwards [hN,hR,hgeometry B hB,nonreflectedCriticalParameters_eventually,self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 2)).filter_mono nhdsWithin_le_nhds] with d hNon hRef hdom hparams hd0 hdhalf
  intro z hz
  have hzx : z.1.1 ∈ (fun z : (ℝ × ℝ) × ℝ => z.1.1) '' K := mem_image_of_mem _ hz
  have hzs : z.1.2 ∈ (fun z : (ℝ × ℝ) × ℝ => z.1.2) '' K := mem_image_of_mem _ hz
  have hxB : |z.1.1| ≤ B := (hM (mem_image_of_mem abs hzx)).trans ((le_max_left M N).trans (le_max_left (max M N) 0))
  have hsB : |z.1.2| ≤ B := (hNs (mem_image_of_mem abs hzs)).trans ((le_max_right M N).trans (le_max_left (max M N) 0))
  have hc := realizationCriticalParameter_mem_Ioo (show d ∈ Ioo (0 : ℝ) 1 from ⟨hd0,by linarith⟩)
  have hcrit : criticality (realizationCriticalParameter d) ≠ 0 := by
    rw [realizationCriticalParameter_criticality (by linarith : d ≤ 1)]
    exact ne_of_gt hd0
  dsimp only at hparams
  have hT := hparams.1
  have hp20 : d ^ (20 : ℕ) ≤ 1 := pow_le_one₀ (show (0 : ℝ) ≤ d from le_of_lt hd0) (by linarith)
  have hp40 : d ^ (40 : ℕ) ≤ d ^ (20 : ℕ) := by
    rw [show (40 : ℕ) = 20 + 20 by norm_num, pow_add]
    nlinarith [pow_nonneg (show (0 : ℝ) ≤ d from le_of_lt hd0) 20]
  have hRsmall := hRef z.1.1 hzx z.1.2 hzs z.2
  have hRfinal : |iteratedDeriv m (fun u => iteratedDeriv r (fun v => iteratedDeriv l
      (fun theta => greenReflectedSeries (realizationCriticalParameter d)
        (realizationCriticalHeight d + v) (realizationCriticalHeight d + u,theta)) z.2) z.1.2) z.1.1| ≤
        D * (1 + realizationCriticalHeight d) * d ^ (20 : ℕ) := by
    apply hRsmall.trans
    nlinarith [mul_nonneg (mul_nonneg hD.le hT) (pow_nonneg (show (0 : ℝ) ≤ d from le_of_lt hd0) 20)]
  rw [interiorTwoPointError_mixed_moving_eq m r l hc.1 hc.2 hcrit _ _ _ _
    (hdom z.1.1 hxB).1 (hdom z.1.2 hsB).1 (hsep z hz)]
  have hh := abs_sub (iteratedDeriv m (fun u => iteratedDeriv r (fun v => iteratedDeriv l
      (fun theta => interiorNonreflectedError (realizationCriticalParameter d)
        (realizationCriticalHeight d + u) (realizationCriticalHeight d + v) theta) z.2) z.1.2) z.1.1)
    (2 * iteratedDeriv m (fun u => iteratedDeriv r (fun v => iteratedDeriv l
      (fun theta => greenReflectedSeries (realizationCriticalParameter d)
        (realizationCriticalHeight d + v) (realizationCriticalHeight d + u,theta)) z.2) z.1.2) z.1.1)
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hh
  exact hh.trans (by nlinarith [hNon z hz,hRfinal])


/-- The complete error is the ORIGINAL native field minus its ACTUAL
source target, on the actual punctured carriers, with no model substitution. -/
theorem interiorCylinderPoleField_sub_target_eq_twoPointError {c : ℝ}
    (hc : 0 < c) (hc1 : c < 1) (p : InteriorCylinderPole c)
    (q : {q : FraserSargentProperEmbedding.HalfCylinder (Real.artanh c) // q ≠ p.1})
    (phi : ℝ) (hphase : (q.1.2 : Real.Angle) - (p.1.2 : Real.Angle) = (phi : Real.Angle)) :
    interiorCylinderPoleField c p q - interiorFlatLogTarget q.1.1 p.1.1 phi 0 =
      interiorTwoPointError c q.1.1 p.1.1 phi :=
  interiorCylinderPoleField_sub_target_eq_nonreflected hc hc1 p q phi hphase

end SteklovLean.Realization.Finite


