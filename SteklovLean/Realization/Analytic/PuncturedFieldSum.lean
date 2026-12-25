module

public import SteklovLean.Realization.Analytic.FullPoleField
public import SteklovLean.Realization.Analytic.SheetLiftTraces

@[expose] public section

/-! Finite superpositions of homogeneous fields on the sheet with holes around full and half centres. -/

noncomputable section
open scoped NNReal Topology
namespace Steklov.Realization.Analytic
open Holder Neck Set Filter

section
variable {ι : Type*} {d : ℝ} {hd0 : FilledRange d} {hd : d ≤ 1 / 2} {τ c Sh : ι → ℝ} {u v : ℝ × ℝ → ℝ}

/-- A field with one hole is a field with more and larger holes. -/
theorem IsPuncturedField.of_unit {t1 c1 S1 : ℝ} (i : ι)
    (h : IsPuncturedField hd0 hd (fun _ : Unit => t1) (fun _ => c1) (fun _ => S1) u (fun _ => 0)) (ht : τ i = t1) (hc : c i = c1)
    (hS : S1 ≤ Sh i) : IsPuncturedField hd0 hd τ c Sh u (fun _ => 0) := by
  subst ht hc
  have ho {p : ℝ × ℝ} (hp : ∀ j, Sh j < holeDist (τ j) (c j) p) : ∀ _ : Unit, S1 < holeDist (τ i) (c i) p :=
    fun _ => hS.trans_lt (hp i)
  exact ⟨fun p hp h' => h.regular p hp (ho h'), fun p hp h' => h.source p hp (ho h'), fun p hp h' => h.equation p hp (ho h'),
    fun θ h' => h.neumann θ (ho h'), h.periodic, h.bounded, h.decay⟩

theorem IsPuncturedField.jacobi_zero (h : IsPuncturedField hd0 hd τ c Sh u (fun _ => 0)) {p : ℝ × ℝ}
    (hp : filledDoublingA d < p.1) (hout : ∀ j, Sh j < holeDist (τ j) (c j) p) :
    filledDoublingNativeGlobalConjugatedJacobi hd0 hd u p = 0 :=
  (mul_eq_zero.mp (h.equation p hp hout)).resolve_left (pow_pos (filledDoublingScale_pos_all hd0 hd p.1) 2).ne'

/-- Far up the sheet there are no holes. -/
theorem eventually_outside_holes [Finite ι] (τ c Sh : ι → ℝ) :
    ∀ᶠ t in atTop, ∀ θ : ℝ, ∀ j, Sh j < holeDist (τ j) (c j) (t, θ) := by
  have h : ∀ᶠ t in atTop, ∀ j, τ j + Sh j < t := eventually_all.mpr fun j => eventually_gt_atTop _
  filter_upwards [h] with t ht θ j
  refine lt_of_lt_of_le ?_ ((le_abs_self _).trans (abs_height_le_holeDist (τ j) (c j) (t, θ)))
  change Sh j < t - τ j
  linarith [ht j]

theorem IsPuncturedField.combination [Finite ι] (b : ℝ) (hu : IsPuncturedField hd0 hd τ c Sh u (fun _ => 0))
    (hv : IsPuncturedField hd0 hd τ c Sh v (fun _ => 0)) :
    IsPuncturedField hd0 hd τ c Sh (fun q => b * u q + v q) (fun _ => 0) := by
  refine ⟨fun p hp h => (hu.regular p hp h).combination hp b (hv.regular p hp h),
    fun _ _ _ => continuousWithinAt_const, fun p hp h => ?_, fun θ h => ?_, fun t θ => ?_, ?_, fun ε hε => ?_⟩
  · have r1 := (hu.regular p hp.le h).interior hp
    have r2 := (hv.regular p hp.le h).interior hp
    have e := filledDoublingNativeGlobalConjugatedJacobi_add hd0 hd p (contDiffAt_const (c := b) |>.mul r1) r2
    rw [jacobi_const_mul hd0 hd p r1 (hu.jacobi_zero hp h), hv.jacobi_zero hp h, add_zero] at e
    exact mul_eq_zero_of_right _ e
  · have r1 := (hu.regular _ le_rfl h).lines.self_of_nhdsWithin (show filledDoublingA d ≤ filledDoublingA d from le_rfl)
    have r2 := (hv.regular _ le_rfl h).lines.self_of_nhdsWithin (show filledDoublingA d ≤ filledDoublingA d from le_rfl)
    rw [radialD_combination (q := (filledDoublingA d, θ)) le_rfl b r1.1 r2.1, hu.neumann θ h, hv.neumann θ h]
    simp
  · simp only [hu.periodic, hv.periodic]
  · exact BoundedAtEnd.add (BoundedAtEnd.const_mul b hu.bounded) hv.bounded
  · obtain ⟨T, hT⟩ := hu.decay (ε / (2 * (|b| + 1))) (by positivity)
    obtain ⟨T', hT'⟩ := hv.decay (ε / 2) (by positivity)
    obtain ⟨T'', hT''⟩ := eventually_atTop.mp (eventually_outside_holes τ c Sh)
    refine ⟨max (max T T') (max T'' (filledDoublingA d)), fun p hp => ?_⟩
    have h1 : T ≤ p.1 := (le_max_left _ _).trans ((le_max_left _ _).trans hp)
    have h2 : T' ≤ p.1 := (le_max_right _ _).trans ((le_max_left _ _).trans hp)
    have h3 : T'' ≤ p.1 := (le_max_left _ _).trans ((le_max_right _ _).trans hp)
    have h4 : filledDoublingA d ≤ p.1 := (le_max_right _ _).trans ((le_max_right _ _).trans hp)
    have hout := hT'' p.1 h3 p.2
    have r1 := (hu.regular p h4 hout).lines.self_of_nhdsWithin h4
    have r2 := (hv.regular p h4 hout).lines.self_of_nhdsWithin h4
    rw [radialD_combination h4 b r1.1 r2.1]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    have h5 := mul_le_mul_of_nonneg_left (hT p h1) (abs_nonneg b)
    have h6 : |b| * (ε / (2 * (|b| + 1))) ≤ ε / 2 := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [abs_nonneg b]
    linarith [hT' p h2]

theorem isPuncturedField_zero (hd0 : FilledRange d) (hd : d ≤ 1 / 2) (τ c Sh : ι → ℝ) :
    IsPuncturedField hd0 hd τ c Sh (fun _ => 0) (fun _ => 0) := by
  have h := (isSheetSolution_zero hd0 hd (fun i : Empty => i.elim) 0 0 0).field
  have hd' := (isSheetSolution_zero hd0 hd (fun i : Empty => i.elim) 0 0 0).decay
  exact ⟨fun p hp _ => h.regular p hp fun i => i.elim, fun _ _ _ => continuousWithinAt_const,
    fun p hp _ => h.equation p hp fun i => i.elim, fun θ _ => h.neumann θ fun i => i.elim, h.periodic,
    ⟨0, 0, fun p _ => by simp⟩, hd'⟩

/-- Superpositions of finitely many homogeneous fields. -/
theorem IsPuncturedField.superposition [Finite ι] {κ : Type*} [Fintype κ] (b : κ → ℝ) (p e : κ → ℝ × ℝ → ℝ)
    (hp : ∀ i, IsPuncturedField hd0 hd τ c Sh (p i) (fun _ => 0)) (he : ∀ i, IsPuncturedField hd0 hd τ c Sh (e i) (fun _ => 0)) :
    IsPuncturedField hd0 hd τ c Sh (fun q => ∑ i, b i * p i q + ∑ i, e i q) (fun _ => 0) := by
  classical
  have hs (s : Finset κ) (b : κ → ℝ) (w : κ → ℝ × ℝ → ℝ) (hw : ∀ i, IsPuncturedField hd0 hd τ c Sh (w i) (fun _ => 0))
      (r : ℝ × ℝ → ℝ) (hr : IsPuncturedField hd0 hd τ c Sh r (fun _ => 0)) :
      IsPuncturedField hd0 hd τ c Sh (fun q => ∑ i ∈ s, b i * w i q + r q) (fun _ => 0) := by
    induction s using Finset.induction_on with
    | empty => simpa using hr
    | insert i s hi ih =>
      have h := (hw i).combination (b i) ih
      simpa only [Finset.sum_insert hi, add_assoc] using h
  have h1 := hs Finset.univ (fun _ => 1) e he _ (isPuncturedField_zero hd0 hd τ c Sh)
  simp only [one_mul, add_zero] at h1
  exact hs Finset.univ b p hp _ h1

end

/-- The radius of a hole of scaled radius `R` around a centre at height `t`, in the coordinates `(t, θ)`. -/
theorem outsideHole_of_holeDist' {d R t0 θ0 : ℝ} (hk : 0 < filledDoublingScale d t0) {p : ℝ × ℝ}
    (h : R / filledDoublingScale d t0 < holeDist t0 θ0 p) : OutsideHole d t0 θ0 R p := fun n => by
  have h1 := (div_lt_iff₀ hk).mp h
  rw [mul_comm] at h1
  exact h1.trans_le (image_norm_ge hk p n)

/-- A homogeneous lift, regular, periodic, and converging exponentially at the end, is a homogeneous field with one hole. -/
theorem isPuncturedField_of_lift {α : ℝ≥0} {d δ t0 θ0 R S K M : ℝ} (hd0 : FilledPole d) (hd : d ≤ 1 / 2) (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) {u w : ℝ × ℝ → ℝ} (hh : IsHomogeneousLift hd0 hd t0 θ0 R u)
    (hreg : ∀ p : ℝ × ℝ, filledDoublingA d ≤ p.1 → OutsideHole d t0 θ0 R p → RegularAt (filledDoublingA d) u p)
    (hper : ∀ s θ, u (s, θ + 2 * Real.pi) = u (s, θ)) (hu : ∀ p : ℝ × ℝ, S ≤ p.1 → u p = K + Real.exp (-δ * p.1) * w p)
    (hw : PatchC2Bound α {p | S ≤ p.1} w M) :
    IsPuncturedField hd0.le hd (fun _ : Unit => t0) (fun _ => θ0) (fun _ => R / filledDoublingScale d t0) u (fun _ => 0) := by
  have hk := filledDoublingScale_pos_all hd0.le hd t0
  refine ⟨fun p hp h => hreg p hp (outsideHole_of_holeDist' hk (h ())), fun _ _ _ => continuousWithinAt_const,
    fun p hp h => mul_eq_zero_of_right _ (hh.1 p.1 p.2 hp (outsideHole_of_holeDist' hk (h ()))).2,
    fun θ h => (hh.2 θ (outsideHole_of_holeDist' hk (h ()))).derivWithin (uniqueDiffOn_Ici _ _ self_mem_Ici), hper,
    ⟨max S 0, |K| + M, fun p hp => ?_⟩, end_radialD_tendsto hδ hδ1 hu hw⟩
  have hp1 : S ≤ p.1 := (le_max_left _ _).trans hp
  have hp2 : 0 ≤ p.1 := (le_max_right _ _).trans hp
  obtain ⟨G, hG, hb, -⟩ := hw
  have hwb : |w p| ≤ M := by
    rw [← hG.1 p hp1]
    exact hb p hp1 0
  have he : Real.exp (-δ * p.1) ≤ 1 := by
    rw [Real.exp_le_one_iff, neg_mul]
    exact neg_nonpos.mpr (mul_nonneg hδ.le hp2)
  rw [hu p hp1]
  refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  exact (mul_le_of_le_one_left (abs_nonneg _) he).trans hwb


end Steklov.Realization.Analytic
