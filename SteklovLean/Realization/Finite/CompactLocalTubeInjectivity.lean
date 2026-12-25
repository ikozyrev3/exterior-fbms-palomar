module

public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Analysis.Normed.Group.Continuity
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

/-! A compactness principle for turning pointwise local injectivity of a tube
into injectivity on one uniform interval. The base embedding and local
injectivity hypotheses are deliberately separate: in applications they carry
the geometric content of the tubular-neighborhood argument. -/

noncomputable section

namespace SteklovLean.Realization.Finite

open Filter
open scoped Topology

/-- Let `F(x,t)` be continuous at every point of the zero section over a
compact, first-countable base. If the zero section is injective and `F` is
locally injective at every point of that section, then one common positive
time radius makes the whole restricted tube injective. -/
theorem exists_uniform_radius_injOn_compact_zeroSlice
    {X Y : Type*} [TopologicalSpace X] [CompactSpace X]
    [FirstCountableTopology X] [TopologicalSpace Y] [T2Space Y]
    (F : X × ℝ → Y) (hF : ∀ x : X, ContinuousAt F (x, 0))
    (hzero : Function.Injective (fun x : X => F (x, 0)))
    (hloc : ∀ x : X, ∃ U ∈ 𝓝 (x, 0), Set.InjOn F U) :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ x t y s, |t| < ε → |s| < ε → F (x,t) = F (y,s) →
        x = y ∧ t = s := by
  classical
  by_contra hgoal
  have hfail : ∀ ε : ℝ, 0 < ε →
      ∃ w : (X × ℝ) × (X × ℝ),
        |w.1.2| < ε ∧ |w.2.2| < ε ∧ F w.1 = F w.2 ∧ w.1 ≠ w.2 := by
    intro ε hε
    by_contra h
    have hgood : ∀ x t y s, |t| < ε → |s| < ε → F (x,t) = F (y,s) →
        x = y ∧ t = s := by
      intro x t y s ht hs heq
      by_contra hxy
      apply h
      refine ⟨((x,t),(y,s)), ht, hs, heq, ?_⟩
      intro hab
      apply hxy
      exact ⟨congrArg Prod.fst hab, congrArg Prod.snd hab⟩
    exact hgoal ⟨ε, hε, hgood⟩
  let bad : ℕ → (X × ℝ) × (X × ℝ) := fun n =>
    Classical.choose (hfail (1 / ((n : ℝ) + 1)) (by positivity))
  have hbad (n : ℕ) :
      |(bad n).1.2| < 1 / ((n : ℝ) + 1) ∧
      |(bad n).2.2| < 1 / ((n : ℝ) + 1) ∧
      F (bad n).1 = F (bad n).2 ∧ (bad n).1 ≠ (bad n).2 :=
    Classical.choose_spec (hfail (1 / ((n : ℝ) + 1)) (by positivity))
  let base : ℕ → X × X := fun n => ((bad n).1.1, (bad n).2.1)
  obtain ⟨lim, φ, hφ, hbase⟩ := CompactSpace.tendsto_subseq base
  have hφtop : Tendsto φ atTop atTop := hφ.tendsto_atTop
  have hradius : Tendsto (fun n : ℕ => 1 / ((φ n : ℝ) + 1))
      atTop (𝓝 (0 : ℝ)) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hφtop
  have hfirstBase : Tendsto (fun n => (bad (φ n)).1.1)
      atTop (𝓝 lim.1) := by
    simpa [base, Function.comp_def] using hbase.fst_nhds
  have hsecondBase : Tendsto (fun n => (bad (φ n)).2.1)
      atTop (𝓝 lim.2) := by
    simpa [base, Function.comp_def] using hbase.snd_nhds
  have hfirstTimeNorm : Tendsto (fun n => |(bad (φ n)).1.2|)
      atTop (𝓝 (0 : ℝ)) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hradius
    · exact fun n => abs_nonneg _
    · exact fun n => (hbad (φ n)).1.le
  have hsecondTimeNorm : Tendsto (fun n => |(bad (φ n)).2.2|)
      atTop (𝓝 (0 : ℝ)) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hradius
    · exact fun n => abs_nonneg _
    · exact fun n => (hbad (φ n)).2.1.le
  have hfirstTime : Tendsto (fun n => (bad (φ n)).1.2)
      atTop (𝓝 (0 : ℝ)) := tendsto_zero_iff_norm_tendsto_zero.mpr hfirstTimeNorm
  have hsecondTime : Tendsto (fun n => (bad (φ n)).2.2)
      atTop (𝓝 (0 : ℝ)) := tendsto_zero_iff_norm_tendsto_zero.mpr hsecondTimeNorm
  have hfirst : Tendsto (fun n => (bad (φ n)).1)
      atTop (𝓝 (lim.1, 0)) := hfirstBase.prodMk_nhds hfirstTime
  have hsecond : Tendsto (fun n => (bad (φ n)).2)
      atTop (𝓝 (lim.2, 0)) := hsecondBase.prodMk_nhds hsecondTime
  have himagesEq : (fun n => F (bad (φ n)).1) =ᶠ[atTop]
      (fun n => F (bad (φ n)).2) := by
    filter_upwards with n
    exact (hbad (φ n)).2.2.1
  have hlimitEq : F (lim.1, 0) = F (lim.2, 0) :=
    tendsto_nhds_unique
      ((hF lim.1).tendsto.comp hfirst)
      (((hF lim.2).tendsto.comp hsecond).congr' himagesEq.symm)
  have hlim : lim.1 = lim.2 := hzero hlimitEq
  obtain ⟨U, hU, hUinj⟩ := hloc lim.1
  have hfirstEventually : ∀ᶠ n in atTop, (bad (φ n)).1 ∈ U :=
    hfirst.eventually hU
  have hsecondEventually : ∀ᶠ n in atTop, (bad (φ n)).2 ∈ U := by
    have hsecond' : Tendsto (fun n => (bad (φ n)).2)
        atTop (𝓝 (lim.1, 0)) := by simpa [hlim] using hsecond
    exact hsecond'.eventually hU
  have hboth := hfirstEventually.and hsecondEventually
  obtain ⟨n, ha, hb⟩ := hboth.exists
  exact (hbad (φ n)).2.2.2 (hUinj ha hb (hbad (φ n)).2.2.1)

end SteklovLean.Realization.Finite


