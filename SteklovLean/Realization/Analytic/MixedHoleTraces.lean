module

public import SteklovLean.Realization.Analytic.MixedHoleGreen
public import SteklovLean.Realization.Analytic.PuncturedFieldSum

@[expose] public section

/-! Green's formula with continuous traces on the cuts of full and half holes, and its two consequences for uniqueness. -/

noncomputable section
open scoped Topology
open Set Filter MeasureTheory
namespace Steklov.Realization.Analytic

/-- A homogeneous field on the sheet with holes, bounded at the end; no condition on `u_t` at the end. -/
structure IsBoundedPuncturedField {ι : Type*} {d : ℝ} (hd0 : FilledRange d) (hd : d ≤ 1 / 2) (τ c Sh : ι → ℝ) (u : ℝ × ℝ → ℝ) :
    Prop where
  regular : ∀ p : ℝ × ℝ, filledDoublingA d ≤ p.1 → (∀ j, Sh j < holeDist (τ j) (c j) p) → RegularAt (filledDoublingA d) u p
  equation : ∀ p : ℝ × ℝ, filledDoublingA d < p.1 → (∀ j, Sh j < holeDist (τ j) (c j) p) →
    filledDoublingNativeGlobalConjugatedJacobi hd0 hd u p = 0
  neumann : ∀ θ, (∀ j, Sh j < holeDist (τ j) (c j) (filledDoublingA d, θ)) →
    radialD (filledDoublingA d) u (filledDoublingA d, θ) = 0
  periodic : ∀ t θ, u (t, θ + 2 * Real.pi) = u (t, θ)
  bounded : ∃ T M : ℝ, ∀ p : ℝ × ℝ, T ≤ p.1 → |u p| ≤ M

theorem IsPuncturedField.toBounded {ι : Type*} {d : ℝ} {hd0 : FilledRange d} {hd : d ≤ 1 / 2} {τ c Sh : ι → ℝ} {u : ℝ × ℝ → ℝ}
    (h : IsPuncturedField hd0 hd τ c Sh u (fun _ => 0)) : IsBoundedPuncturedField hd0 hd τ c Sh u :=
  ⟨h.regular, fun _ hp ho => h.jacobi_zero hp ho, h.neumann, h.periodic, h.bounded⟩

theorem IsBoundedPuncturedField.combination {ι : Type*} {d : ℝ} {hd0 : FilledRange d} {hd : d ≤ 1 / 2} {τ c Sh : ι → ℝ}
    {u v : ℝ × ℝ → ℝ} (b : ℝ) (hu : IsBoundedPuncturedField hd0 hd τ c Sh u) (hv : IsBoundedPuncturedField hd0 hd τ c Sh v) :
    IsBoundedPuncturedField hd0 hd τ c Sh (fun q => b * u q + v q) := by
  refine ⟨fun p hp h => (hu.regular p hp h).combination hp b (hv.regular p hp h), fun p hp h => ?_, fun θ h => ?_, fun t θ => ?_,
    BoundedAtEnd.add (BoundedAtEnd.const_mul b hu.bounded) hv.bounded⟩
  · have r1 := (hu.regular p hp.le h).interior hp
    have r2 := (hv.regular p hp.le h).interior hp
    have e := filledDoublingNativeGlobalConjugatedJacobi_add hd0 hd p (contDiffAt_const (c := b) |>.mul r1) r2
    rwa [jacobi_const_mul hd0 hd p r1 (hu.equation p hp h), hv.equation p hp h, add_zero] at e
  · have r1 := (hu.regular _ le_rfl h).lines.self_of_nhdsWithin (show filledDoublingA d ≤ filledDoublingA d from le_rfl)
    have r2 := (hv.regular _ le_rfl h).lines.self_of_nhdsWithin (show filledDoublingA d ≤ filledDoublingA d from le_rfl)
    rw [radialD_combination (q := (filledDoublingA d, θ)) le_rfl b r1.1 r2.1, hu.neumann θ h, hv.neumann θ h]
    simp
  · simp only [hu.periodic, hv.periodic]

/-- The derivative in the distance from `(t₀, c)`, on the side `σ`. -/
def sideRadial (a t0 c σ : ℝ) (u : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  (σ * z.1 * radialD a u (sidePoint t0 c σ z) + z.2 * angularD u (sidePoint t0 c σ z)) / √(z.1 ^ 2 + z.2 ^ 2)

/-- `U` and `D` are the continuous extensions of `u` and of its radial derivative to the closed half annulus on the side `σ`. -/
structure HasSideTraces (a t0 c σ Sh S0 : ℝ) (u U D : ℝ × ℝ → ℝ) : Prop where
  value_cont : ContinuousOn U (halfAnnulus Sh S0)
  radial_cont : ContinuousOn D (halfAnnulus Sh S0)
  value_eq : ∀ z ∈ halfAnnulus Sh S0, Sh < √(z.1 ^ 2 + z.2 ^ 2) → U z = u (sidePoint t0 c σ z)
  radial_eq : ∀ z ∈ halfAnnulus Sh S0, Sh < √(z.1 ^ 2 + z.2 ^ 2) → D z = sideRadial a t0 c σ u z

theorem HasSideTraces.mono {a t0 c σ Sh S0 S1 : ℝ} {u U D : ℝ × ℝ → ℝ} (h : HasSideTraces a t0 c σ Sh S0 u U D) (hS : S1 ≤ S0) :
    HasSideTraces a t0 c σ Sh S1 u U D := by
  have hs : halfAnnulus Sh S1 ⊆ halfAnnulus Sh S0 := fun z hz => ⟨hz.1, hz.2.1, hz.2.2.trans hS⟩
  exact ⟨h.value_cont.mono hs, h.radial_cont.mono hs, fun z hz => h.value_eq z (hs hz), fun z hz => h.radial_eq z (hs hz)⟩

/-- A half cut has the traces of `HasCutTraces`. -/
theorem HasCutTraces.side {a c Sh S0 : ℝ} {u U D : ℝ × ℝ → ℝ} (h : HasCutTraces a c Sh S0 u U D) :
    HasSideTraces a a c 1 Sh S0 u U D :=
  ⟨h.value_cont, h.radial_cont, fun z hz hr => (h.value_eq z hz hr).trans (by simp only [sidePoint, one_mul]),
    fun z hz hr => (h.radial_eq z hz hr).trans (by simp only [flatRadial, sideRadial, sidePoint, one_mul])⟩

/-- A field that is regular up to the cut has its own values as traces. -/
theorem hasSideTraces_of_regular {a t0 c σ Sh S0 : ℝ} (hSh : 0 < Sh) {u : ℝ × ℝ → ℝ}
    (h : ∀ z ∈ halfAnnulus Sh S0, a ≤ (sidePoint t0 c σ z).1 ∧ RegularAt a u (sidePoint t0 c σ z)) :
    HasSideTraces a t0 c σ Sh S0 u (fun z => u (sidePoint t0 c σ z)) (sideRadial a t0 c σ u) := by
  have hr : Continuous fun z : ℝ × ℝ => √(z.1 ^ 2 + z.2 ^ 2) := by fun_prop
  have hm : Continuous (sidePoint t0 c σ) := by
    unfold sidePoint
    fun_prop
  have comp {f : ℝ × ℝ → ℝ} {z : ℝ × ℝ} (hf : ContinuousWithinAt f {q | a ≤ q.1} (sidePoint t0 c σ z)) :
      ContinuousWithinAt (fun z => f (sidePoint t0 c σ z)) (halfAnnulus Sh S0) z :=
    ContinuousWithinAt.comp (f := sidePoint t0 c σ) hf hm.continuousWithinAt fun w hw => (h w hw).1
  refine ⟨fun z hz => comp (h z hz).2.value, fun z hz => ?_, fun _ _ _ => rfl, fun _ _ _ => rfl⟩
  exact (((continuous_const.mul continuous_fst).continuousWithinAt.mul (comp (h z hz).2.radial)).add
    (continuous_snd.continuousWithinAt.mul (comp (h z hz).2.angular))).div hr.continuousWithinAt (hSh.trans_le hz.2.1).ne'

theorem sideFlux_eq (ρ : ℝ → ℝ) (a t0 c σ : ℝ) (u v : ℝ × ℝ → ℝ) (z : ℝ × ℝ) :
    sideFlux ρ (crossRadial a u v) (crossAngular u v) t0 c σ z = ρ (t0 + σ * z.1) *
      (u (sidePoint t0 c σ z) * sideRadial a t0 c σ v z - v (sidePoint t0 c σ z) * sideRadial a t0 c σ u z) := by
  unfold sideFlux crossRadial crossAngular sideRadial
  ring

/-- The boundary pairing on one side of a cut. -/
def sidePairing (ρ : ℝ → ℝ) (t0 σ Sh : ℝ) (U D V E : ℝ × ℝ → ℝ) : ℝ :=
  Sh * ∫ φ in (-(Real.pi / 2))..(Real.pi / 2), ρ (t0 + σ * (Sh * Real.cos φ)) *
    (U (Sh * Real.cos φ, Sh * Real.sin φ) * E (Sh * Real.cos φ, Sh * Real.sin φ) -
      V (Sh * Real.cos φ, Sh * Real.sin φ) * D (Sh * Real.cos φ, Sh * Real.sin φ))

theorem sideCircleFlux_tendsto {ρ : ℝ → ℝ} (hρ : Continuous ρ) {a t0 c σ Sh S0 : ℝ} (hSh : 0 < Sh) (hS : Sh < S0)
    {u v U D V E : ℝ × ℝ → ℝ} (hu : HasSideTraces a t0 c σ Sh S0 u U D) (hv : HasSideTraces a t0 c σ Sh S0 v V E) :
    Tendsto (fun S => sideCircleFlux ρ a t0 c σ S u v) (𝓝[>] Sh) (𝓝 (sidePairing ρ t0 σ Sh U D V E)) := by
  have hF : ContinuousOn (fun z : ℝ × ℝ => ρ (t0 + σ * z.1) * (U z * E z - V z * D z)) (halfAnnulus Sh S0) :=
    ((hρ.comp (continuous_const.add (continuous_const.mul continuous_fst))).continuousOn).mul
      ((hu.value_cont.mul hv.radial_cont).sub (hv.value_cont.mul hu.radial_cont))
  have h := (halfCircle_integral_continuousOn hSh.le hS.le hF) Sh ⟨le_rfl, hS.le⟩
  have h' := (h.mono (Ioo_subset_Icc_self : Ioo Sh S0 ⊆ _)).tendsto
  rw [nhdsWithin_Ioo_eq_nhdsGT hS] at h'
  refine h'.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hS] with S hSm
  refine congrArg (S * ·) (intervalIntegral.integral_congr fun φ hφ => ?_)
  rw [uIcc_of_le (by linarith [Real.pi_pos])] at hφ
  have hz := polar_mem_halfAnnulus (R := Sh) (R0 := S0) hSh.le ⟨hSm.1.le, hSm.2.le⟩ hφ
  have hr : Sh < √((S * Real.cos φ) ^ 2 + (S * Real.sin φ) ^ 2) := by
    rw [polar_radius (hSh.le.trans hSm.1.le)]
    exact hSm.1
  simp only [sideFlux_eq]
  rw [hu.value_eq _ hz hr, hv.value_eq _ hz hr, hu.radial_eq _ hz hr, hv.radial_eq _ hz hr]

section
variable {ι : Type*} [Fintype ι] {d T1 : ℝ} (hd0 : FilledRange d) (hd : d ≤ 1 / 2)
  (hT1 : filledDoublingA d + 12 < T1) {τ c Sh S0 : ι → ℝ} {σs : ι → Finset ℝ}
  (hσ : ∀ j, IsHoleSides (filledDoublingA d) (τ j) (S0 j) (σs j)) (hT : ∀ j, τ j + S0 j ≤ T1)
  (hSh : ∀ j, 0 < Sh j) (hSS : ∀ j, Sh j < S0 j) (hπ : ∀ j, S0 j < Real.pi)
  (hsep : ∀ i j, i ≠ j → ∀ p, holeDist (τ i) (c i) p ≤ S0 i → S0 j ≤ holeDist (τ j) (c j) p)
include hT1 hσ hT hSh hSS hπ hsep

/-- **Green's formula with traces.** `u` is homogeneous; `v` has the source `g`, which vanishes within `S₀ j` of the centres
and for `t ≥ T₁`. -/
theorem mixed_green_traces {u v g : ℝ × ℝ → ℝ} (hu : IsBoundedPuncturedField hd0 hd τ c Sh u)
    (hv : IsPuncturedField hd0 hd τ c Sh v g) {Mu Mv : ℝ} (hMu : ∀ p : ℝ × ℝ, T1 ≤ p.1 → |u p| ≤ Mu)
    (hMv : ∀ p : ℝ × ℝ, T1 ≤ p.1 → |v p| ≤ Mv) (hg : ∀ p : ℝ × ℝ, T1 ≤ p.1 → g p = 0)
    (hgh : ∀ p : ℝ × ℝ, (∃ j, holeDist (τ j) (c j) p ≤ S0 j) → g p = 0) {U D V E : ι → ℝ → ℝ × ℝ → ℝ}
    (hU : ∀ j, ∀ σ ∈ σs j, HasSideTraces (filledDoublingA d) (τ j) (c j) σ (Sh j) (S0 j) u (U j σ) (D j σ))
    (hV : ∀ j, ∀ σ ∈ σs j, HasSideTraces (filledDoublingA d) (τ j) (c j) σ (Sh j) (S0 j) v (V j σ) (E j σ)) :
    ∑ j, ∑ σ ∈ σs j, sidePairing (sheetWeight d) (τ j) σ (Sh j) (U j σ) (D j σ) (V j σ) (E j σ) +
      ∫ t in (filledDoublingA d)..T1, ∫ θ in 0..(2 * Real.pi), sheetWeight d t * (u (t, θ) * g (t, θ)) = 0 := by
  have hρc : Continuous (sheetWeight d) :=
    continuous_iff_continuousAt.mpr fun t => (sheetWeight_hasDerivAt hd0 hd t).continuousAt
  -- the radii `Sh j + s`
  have hshift (j : ι) : Tendsto (fun s : ℝ => Sh j + s) (𝓝[>] 0) (𝓝[>] (Sh j)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have h : Continuous fun s : ℝ => Sh j + s := by fun_prop
      have h' := (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      rwa [add_zero] at h'
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact lt_add_of_pos_right (Sh j) (show 0 < s from hs)
  refine tendsto_nhds_unique ((tendsto_finset_sum Finset.univ fun j _ => tendsto_finset_sum (σs j) fun σ hj =>
    (sideCircleFlux_tendsto hρc (hSh j) (hSS j) (hU j σ hj) (hV j σ hj)).comp (hshift j)).add_const _)
    (tendsto_const_nhds.congr' ?_)
  have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ j, s < S0 j - Sh j :=
    eventually_all.mpr fun j => nhdsWithin_le_nhds (gt_mem_nhds (sub_pos.mpr (hSS j)))
  filter_upwards [hev, self_mem_nhdsWithin] with s h1 h2
  have h2' : 0 < s := h2
  have up {p : ℝ × ℝ} (h : ∀ j, Sh j + s ≤ holeDist (τ j) (c j) p) (j : ι) : Sh j < holeDist (τ j) (c j) p :=
    (lt_add_of_pos_right _ h2').trans_le (h j)
  exact (mixed_green_cuts hd0 hd hT1 hσ hT (S := fun j => Sh j + s) (fun j => add_pos (hSh j) h2') (fun j => by linarith [h1 j])
    hπ hsep (fun p hp h => ⟨hu.regular p hp (up h), hv.regular p hp (up h), hv.source p hp (up h)⟩)
    (fun p hp h => ⟨hu.equation p hp (up h), hv.equation p hp (up h)⟩) (fun θ h => ⟨hu.neumann θ (up h), hv.neumann θ (up h)⟩)
    hu.periodic hv.periodic hMu hMv hv.decay hg hgh).symm

/-- If `u` has zero value and normal traces on all cuts, it is orthogonal to the source of every admissible `v`. -/
theorem mixed_orthogonal_of_zero_traces {u v g : ℝ × ℝ → ℝ} (hu : IsBoundedPuncturedField hd0 hd τ c Sh u)
    (hv : IsPuncturedField hd0 hd τ c Sh v g) {Mu Mv : ℝ} (hMu : ∀ p : ℝ × ℝ, T1 ≤ p.1 → |u p| ≤ Mu)
    (hMv : ∀ p : ℝ × ℝ, T1 ≤ p.1 → |v p| ≤ Mv) (hg : ∀ p : ℝ × ℝ, T1 ≤ p.1 → g p = 0)
    (hgh : ∀ p : ℝ × ℝ, (∃ j, holeDist (τ j) (c j) p ≤ S0 j) → g p = 0) {U D V E : ι → ℝ → ℝ × ℝ → ℝ}
    (hU : ∀ j, ∀ σ ∈ σs j, HasSideTraces (filledDoublingA d) (τ j) (c j) σ (Sh j) (S0 j) u (U j σ) (D j σ))
    (hV : ∀ j, ∀ σ ∈ σs j, HasSideTraces (filledDoublingA d) (τ j) (c j) σ (Sh j) (S0 j) v (V j σ) (E j σ))
    (hU0 : ∀ j, ∀ σ ∈ σs j, ∀ φ ∈ Icc (-(Real.pi / 2)) (Real.pi / 2), U j σ (Sh j * Real.cos φ, Sh j * Real.sin φ) = 0)
    (hD0 : ∀ j, ∀ σ ∈ σs j, ∀ φ ∈ Icc (-(Real.pi / 2)) (Real.pi / 2), D j σ (Sh j * Real.cos φ, Sh j * Real.sin φ) = 0) :
    ∫ t in (filledDoublingA d)..T1, ∫ θ in 0..(2 * Real.pi), sheetWeight d t * (u (t, θ) * g (t, θ)) = 0 := by
  have h := mixed_green_traces hd0 hd hT1 hσ hT hSh hSS hπ hsep hu hv hMu hMv hg hgh hU hV
  rw [Finset.sum_eq_zero, zero_add] at h
  · exact h
  intro j _
  refine Finset.sum_eq_zero fun σ hj => ?_
  unfold sidePairing
  rw [intervalIntegral.integral_congr (g := fun _ => 0), intervalIntegral.integral_zero, mul_zero]
  intro φ hφ
  rw [uIcc_of_le (by linarith [Real.pi_pos])] at hφ
  simp only [hU0 j σ hj φ hφ, hD0 j σ hj φ hφ]
  ring

/-- If `u` has zero value traces, its normal traces are orthogonal to the value traces of every homogeneous `v`. -/
theorem mixed_normal_trace_orthogonal {u v : ℝ × ℝ → ℝ} (hu : IsBoundedPuncturedField hd0 hd τ c Sh u)
    (hv : IsPuncturedField hd0 hd τ c Sh v (fun _ => 0)) {Mu Mv : ℝ} (hMu : ∀ p : ℝ × ℝ, T1 ≤ p.1 → |u p| ≤ Mu)
    (hMv : ∀ p : ℝ × ℝ, T1 ≤ p.1 → |v p| ≤ Mv) {U D V E : ι → ℝ → ℝ × ℝ → ℝ}
    (hU : ∀ j, ∀ σ ∈ σs j, HasSideTraces (filledDoublingA d) (τ j) (c j) σ (Sh j) (S0 j) u (U j σ) (D j σ))
    (hV : ∀ j, ∀ σ ∈ σs j, HasSideTraces (filledDoublingA d) (τ j) (c j) σ (Sh j) (S0 j) v (V j σ) (E j σ))
    (hU0 : ∀ j, ∀ σ ∈ σs j, ∀ φ ∈ Icc (-(Real.pi / 2)) (Real.pi / 2), U j σ (Sh j * Real.cos φ, Sh j * Real.sin φ) = 0) :
    ∑ j, ∑ σ ∈ σs j, Sh j * ∫ φ in (-(Real.pi / 2))..(Real.pi / 2), sheetWeight d (τ j + σ * (Sh j * Real.cos φ)) *
      (V j σ (Sh j * Real.cos φ, Sh j * Real.sin φ) * D j σ (Sh j * Real.cos φ, Sh j * Real.sin φ)) = 0 := by
  have h := mixed_green_traces hd0 hd hT1 hσ hT hSh hSS hπ hsep hu hv hMu hMv (fun _ _ => rfl) (fun _ _ => rfl) hU hV
  simp only [mul_zero, intervalIntegral.integral_zero, add_zero] at h
  rw [← neg_eq_zero, ← Finset.sum_neg_distrib, ← h]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun σ hj => ?_
  unfold sidePairing
  rw [← mul_neg, ← intervalIntegral.integral_neg]
  refine congrArg (Sh j * ·) (intervalIntegral.integral_congr fun φ hφ => ?_)
  rw [uIcc_of_le (by linarith [Real.pi_pos])] at hφ
  simp only [hU0 j σ hj φ hφ]
  ring

end


end Steklov.Realization.Analytic
