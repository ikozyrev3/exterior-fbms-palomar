module

public import SteklovLean.Realization.Analytic.Holder.CircleIntegral

@[expose] public section

/-! # Actual angular derivative compatibility extends through a closed parameter boundary -/
noncomputable section
open scoped Topology
namespace Steklov.Realization.Analytic.Holder
open Set Filter
local instance localInstance_b6e1398d_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

theorem hasDerivAt_circle_closed_family_boundary
    (F G : C(Ici (0 : ℝ), C(AddCircle (2 * Real.pi), ℝ)))
    (hd : ∀ (t : Ici (0 : ℝ)), 0 < t.val → ∀ θ : ℝ,
      HasDerivAt (fun x : ℝ => F t (x : AddCircle (2 * Real.pi)))
        (G t (θ : AddCircle (2 * Real.pi))) θ) (θ : ℝ) :
    HasDerivAt (fun x : ℝ => F ⟨0, by simp⟩ (x : AddCircle (2 * Real.pi)))
      (G ⟨0, by simp⟩ (θ : AddCircle (2 * Real.pi))) θ := by
  apply hasDerivAt_circle_of_integral
  intro u
  let R : ℝ → Ici (0 : ℝ) := fun t => ⟨max t 0, le_max_right t 0⟩
  have hR : Continuous R := (continuous_id.max continuous_const).subtype_mk _
  have hL : Continuous (fun t : ℝ => F (R t) (u : AddCircle (2 * Real.pi)) - F (R t) 0) :=
    ((continuous_eval_const _).comp (F.continuous.comp hR)).sub
      ((continuous_eval_const _).comp (F.continuous.comp hR))
  have hI : Continuous (fun t : ℝ => circleLiftIntegralCLM u (G (R t))) :=
    (circleLiftIntegralCLM u).continuous.comp (G.continuous.comp hR)
  have he : (fun t : ℝ => F (R t) (u : AddCircle (2 * Real.pi)) - F (R t) 0) =ᶠ[𝓝[>] (0 : ℝ)]
      (fun t : ℝ => circleLiftIntegralCLM u (G (R t))) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have htpos : 0 < t := ht
    have hRt : 0 < (R t).val := by change 0 < max t 0; exact lt_of_lt_of_le htpos (le_max_left _ _)
    exact circle_integral_of_hasDerivAt (F (R t)) (G (R t)) (hd (R t) hRt) u
  have hlimL := (hL.tendsto (0 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  have hlimI := (hI.tendsto (0 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  have heq := tendsto_nhds_unique (hlimL.congr' he) hlimI
  simpa only [R, max_self] using! heq

end Steklov.Realization.Analytic.Holder
