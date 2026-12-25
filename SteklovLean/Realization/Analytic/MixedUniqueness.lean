module

public import SteklovLean.Realization.Analytic.MixedZeroTraces
public import SteklovLean.Realization.Analytic.SheetUniqueness
public import SteklovLean.Realization.Analytic.SideTraceable

@[expose] public section

/-! Uniqueness for a sheet with full and half holes, provided that smooth data supported in one open half arc are attained. -/

noncomputable section
open scoped NNReal Topology ContDiff
open Set Filter MeasureTheory
namespace Steklov.Realization.Analytic

theorem mixed_unique_of_existence {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℝ} (hd0 : FilledPole d) (hd : d ≤ 1 / 2)
    {τ c Sh S0 : ι → ℝ} {σs : ι → Finset ℝ} (hσ : ∀ j, IsHoleSides (filledDoublingA d) (τ j) (S0 j) (σs j))
    (hSh : ∀ j, 0 < Sh j) (hSS : ∀ j, Sh j < S0 j) (hπ : ∀ j, S0 j < Real.pi)
    (hsep : ∀ i j, i ≠ j → ∀ p, holeDist (τ i) (c i) p ≤ S0 i → S0 j ≤ holeDist (τ j) (c j) p)
    (hex : ∀ j, ∀ σ ∈ σs j, ∀ g : ℝ → ℝ, ContDiff ℝ ∞ g → tsupport g ⊆ Ioo (-(Real.pi / 2)) (Real.pi / 2) →
      ∃ v, IsPuncturedField hd0.le hd τ c Sh v (fun _ => 0) ∧ ∀ i, ∀ σ' ∈ σs i,
        SideTraceable (filledDoublingA d) (τ i) (c i) σ' (Sh i) v ∧ ∀ φ ∈ Icc (-(Real.pi / 2)) (Real.pi / 2),
          v (sidePoint (τ i) (c i) σ' (Sh i * Real.cos φ, Sh i * Real.sin φ)) = if i = j ∧ σ' = σ then g φ else 0)
    {u : ℝ × ℝ → ℝ} (hu : IsBoundedPuncturedField hd0.le hd τ c Sh u)
    (hut : ∀ j, ∀ σ ∈ σs j, SideTraceable (filledDoublingA d) (τ j) (c j) σ (Sh j) u)
    (hu0 : ∀ j, ∀ σ ∈ σs j, ∀ φ ∈ Icc (-(Real.pi / 2)) (Real.pi / 2),
      u (sidePoint (τ j) (c j) σ (Sh j * Real.cos φ, Sh j * Real.sin φ)) = 0)
    (p : ℝ × ℝ) (hp : filledDoublingA d ≤ p.1) (hout : ∀ j, Sh j < holeDist (τ j) (c j) p) : u p = 0 := by
  classical
  have hpi := Real.pi_pos
  -- a common outer radius for the traces of one field at one hole
  have radius (w : ℝ × ℝ → ℝ) (hw : ∀ j, ∀ σ ∈ σs j, SideTraceable (filledDoublingA d) (τ j) (c j) σ (Sh j) w) (B : ι → ℝ)
      (hB : ∀ j, Sh j < B j) : ∃ (S1 : ι → ℝ) (E : ι → ℝ → ℝ × ℝ → ℝ), (∀ j, Sh j < S1 j) ∧ (∀ j, S1 j ≤ B j) ∧
      ∀ j, ∀ σ ∈ σs j, HasSideTraces (filledDoublingA d) (τ j) (c j) σ (Sh j) (S1 j) w
        (fun z => w (sidePoint (τ j) (c j) σ z)) (E j σ) := by
    have h1 (j : ι) : ∃ s, (Sh j < s ∧ s < B j) ∧ ∀ σ ∈ σs j, ∃ D, HasSideTraces (filledDoublingA d) (τ j) (c j) σ (Sh j) s w
        (fun z => w (sidePoint (τ j) (c j) σ z)) D :=
      (Filter.Eventually.and (Ioo_mem_nhdsGT (hB j)) ((σs j).eventually_all.mpr (hw j))).exists
    choose S1 h1 h2 using h1
    choose! E hE using h2
    exact ⟨S1, E, fun j => (h1 j).1, fun j => (h1 j).2.le, hE⟩
  obtain ⟨S1, D, hS1, hS10, hD⟩ := radius u hut S0 hSS
  have hsep1 {S : ι → ℝ} (hS : ∀ j, S j ≤ S0 j) (i j : ι) (hij : i ≠ j) (p : ℝ × ℝ) (hp : holeDist (τ i) (c i) p ≤ S i) :
      S j ≤ holeDist (τ j) (c j) p := (hS j).trans (hsep i j hij p (hp.trans (hS i)))
  refine mixed_zero_of_zero_traces hd0 hd (fun j => (hσ j).mono (hS10 j)) hSh hS1 (fun j => (hS10 j).trans_lt (hπ j))
    (hsep1 hS10) hu hD hu0 (fun j σ hj φ hφ => ?_) p hp hout
  have hw : Continuous fun φ : ℝ => sheetWeight d (τ j + σ * (Sh j * Real.cos φ)) := by
    have h : Continuous (sheetWeight d) :=
      continuous_iff_continuousAt.mpr fun t => (sheetWeight_hasDerivAt hd0.le hd t).continuousAt
    exact h.comp (by fun_prop)
  have hDc : ContinuousOn (fun φ : ℝ => D j σ (Sh j * Real.cos φ, Sh j * Real.sin φ)) (Icc (-(Real.pi / 2)) (Real.pi / 2)) :=
    (hD j σ hj).radial_cont.comp (by fun_prop) fun φ hφ => polar_mem_halfAnnulus (hSh j).le ⟨le_rfl, (hS1 j).le⟩ hφ
  have hz := eq_zero_of_orthogonal (hw.continuousOn.mul hDc) (fun g hg hs => ?_) φ hφ
  · exact (mul_eq_zero.mp hz).resolve_left (sheetWeight_pos _ _).ne'
  obtain ⟨v, hv, hvt⟩ := hex j σ hj g hg hs
  obtain ⟨S2, E, hS2, hS21, hE⟩ := radius v (fun i σ' hi => (hvt i σ' hi).1) S1 hS1
  have hS20 (i : ι) : S2 i ≤ S0 i := (hS21 i).trans (hS10 i)
  obtain ⟨Tu, Mu, hMu⟩ := hu.bounded
  obtain ⟨Tv, Mv, hMv⟩ := hv.bounded
  obtain ⟨T0, hT0⟩ : ∃ T0, ∀ i, τ i + S2 i ≤ T0 := by
    obtain ⟨T0, h⟩ := (Set.finite_range fun i => τ i + S2 i).bddAbove
    exact ⟨T0, fun i => h (mem_range_self i)⟩
  let T1 := max (max Tu Tv) (max T0 (filledDoublingA d + 13))
  have t1 : Tu ≤ T1 := (le_max_left _ _).trans (le_max_left _ _)
  have t2 : Tv ≤ T1 := (le_max_right _ _).trans (le_max_left _ _)
  have t3 : T0 ≤ T1 := (le_max_left _ _).trans (le_max_right _ _)
  have t4 : filledDoublingA d + 13 ≤ T1 := (le_max_right _ _).trans (le_max_right _ _)
  have h := mixed_normal_trace_orthogonal hd0.le hd (T1 := T1) (by linarith) (fun i => (hσ i).mono (hS20 i))
    (fun i => (hT0 i).trans t3) hSh hS2 (fun i => (hS20 i).trans_lt (hπ i)) (hsep1 hS20) hu hv
    (fun p hp => hMu p (t1.trans hp)) (fun p hp => hMv p (t2.trans hp)) (fun i σ' hi => (hD i σ' hi).mono (hS21 i)) hE hu0
  have hzero (i : ι) (σ' : ℝ) (hi : σ' ∈ σs i) (hne : ¬(i = j ∧ σ' = σ)) :
      Sh i * ∫ φ in (-(Real.pi / 2))..(Real.pi / 2), sheetWeight d (τ i + σ' * (Sh i * Real.cos φ)) *
        (v (sidePoint (τ i) (c i) σ' (Sh i * Real.cos φ, Sh i * Real.sin φ)) *
          D i σ' (Sh i * Real.cos φ, Sh i * Real.sin φ)) = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => 0), intervalIntegral.integral_zero, mul_zero]
    intro ψ hψ
    rw [uIcc_of_le (by linarith)] at hψ
    simp only [(hvt i σ' hi).2 ψ hψ, if_neg hne, zero_mul, mul_zero]
  rw [Finset.sum_eq_single j (fun i _ hij => Finset.sum_eq_zero fun σ' hi => hzero i σ' hi fun h => hij h.1)
    (fun hj => absurd (Finset.mem_univ j) hj),
    Finset.sum_eq_single σ (fun σ' hi hne => hzero j σ' hi fun h => hne h.2) (fun hn => absurd hj hn)] at h
  rw [← (mul_eq_zero.mp h).resolve_left (hSh j).ne']
  refine intervalIntegral.integral_congr fun ψ hψ => ?_
  rw [uIcc_of_le (by linarith)] at hψ
  simp only [(hvt j σ hj).2 ψ hψ, and_self, if_true, Pi.mul_apply]
  ring


end Steklov.Realization.Analytic
