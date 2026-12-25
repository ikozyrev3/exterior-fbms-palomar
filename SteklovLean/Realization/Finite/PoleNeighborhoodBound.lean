module

public import SteklovLean.Realization.Finite.PoleAwayBound

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology
namespace SteklovLean.Realization.Finite
open FraserSargentProperEmbedding (HalfCylinder)
local instance localInstance_e2bad642_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- Outside ANY original open neighborhood of the pole the genuine native
chord separation has a positive lower bound, including at the noncompact end. -/
theorem cylinderPoleChordSeparation_lower_bound_outside {T : ℝ} (p : HalfCylinder T)
    {U : Set (HalfCylinder T)} (hU : IsOpen U) (hpU : p ∈ U) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ q : HalfCylinder T, q ∉ U → ε ≤ cylinderPoleChordSeparation p q := by
  have hpT : T ≤ (p.1 : ℝ) := Set.mem_Ici.mp p.1.2
  let R : Ici T := ⟨(p.1 : ℝ) + 1, Set.mem_Ici.mpr (by linarith)⟩
  let K : Set (HalfCylinder T) := Icc (⟨T, Set.mem_Ici.mpr le_rfl⟩ : Ici T) R ×ˢ univ
  have hKR : IsCompact (Icc (⟨T, Set.mem_Ici.mpr le_rfl⟩ : Ici T) R) := by
    apply Subtype.isCompact_iff.mpr
    have he : Subtype.val '' Icc (⟨T, Set.mem_Ici.mpr le_rfl⟩ : Ici T) R =
        Icc T ((p.1 : ℝ) + 1) := by
      ext x
      constructor
      · rintro ⟨q, hq, rfl⟩
        exact ⟨hq.1, hq.2⟩
      · intro hx
        exact ⟨⟨x, Set.mem_Ici.mpr hx.1⟩, ⟨hx.1, hx.2⟩, rfl⟩
    rw [he]
    exact isCompact_Icc
  have hK : IsCompact K := hKR.prod isCompact_univ
  have hout (q : HalfCylinder T) (hq : q ∉ K) : 1 ≤ cylinderPoleChordSeparation p q := by
    have hlarge : (p.1 : ℝ) + 1 < (q.1 : ℝ) := by
      by_contra hn
      apply hq
      exact ⟨⟨q.1.2, le_of_not_gt hn⟩, mem_univ _⟩
    have hn : 0 ≤ angleChord ((q.2 : Real.Angle) - (p.2 : Real.Angle)) := norm_nonneg _
    dsimp only [cylinderPoleChordSeparation]
    linarith [le_abs_self ((q.1 : ℝ) - (p.1 : ℝ))]
  have hS : IsCompact (K \ U) := hK.diff hU
  by_cases hne : (K \ U).Nonempty
  · obtain ⟨q, hq, hmin⟩ := hS.exists_isMinOn hne
      (cylinderPoleChordSeparation_continuous p).continuousOn
    have hqne : q ≠ p := fun he => hq.2 (he ▸ hpU)
    have hpos : 0 < cylinderPoleChordSeparation p q := by
      have hn : 0 ≤ cylinderPoleChordSeparation p q :=
        add_nonneg (abs_nonneg _) (norm_nonneg _)
      exact lt_of_le_of_ne hn (Ne.symm (fun he => hqne ((cylinderPoleChordSeparation_eq_zero_iff p q).mp he)))
    refine ⟨min 1 (cylinderPoleChordSeparation p q), lt_min (by norm_num) hpos, ?_⟩
    intro r hr
    by_cases hrK : r ∈ K
    · exact (min_le_right _ _).trans (hmin ⟨hrK, hr⟩)
    · exact (min_le_left _ _).trans (hout r hrK)
  · refine ⟨1, by norm_num, ?_⟩
    intro q hq
    exact hout q (fun hqK => hne ⟨q, hqK, hq⟩)

/-- The complete nonzero Fourier part is globally bounded outside EVERY
open neighborhood in the ORIGINAL native cylinder topology. -/
theorem interiorCylinderPoleField_nonzero_modes_bounded_outside_neighborhood {c : ℝ}
    (hc : 0 < c) (hc1 : c < 1) (p : InteriorCylinderPole c)
    {U : Set (HalfCylinder (Real.artanh c))} (hU : IsOpen U) (hpU : p.1 ∈ U) :
    ∃ C : ℝ, ∀ q : {q : HalfCylinder (Real.artanh c) // q ≠ p.1}, q.1 ∉ U →
      |interiorCylinderPoleField c p q -
        (robinGreenCoefficient c 0 q.1.1 p.1.1 - radialW p.1.1 * upsilon c q.1.1 / criticality c)| ≤ C := by
  obtain ⟨ε, hε, hsep⟩ := cylinderPoleChordSeparation_lower_bound_outside p.1 hU hpU
  obtain ⟨C, hC⟩ := interiorCylinderPoleField_nonzero_modes_away_bound hc hc1 p hε
  exact ⟨C, fun q hq => hC q (hsep q.1 hq)⟩

end SteklovLean.Realization.Finite


