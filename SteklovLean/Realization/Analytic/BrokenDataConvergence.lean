module

public import SteklovLean.Realization.Analytic.BrokenExponentJumps
public import SteklovLean.Realization.Analytic.SheetSourceConvergence

@[expose] public section

/-! **prop:projected, continuity in the force: convergence of the broken data.** One surface, exponents `α < β` and weights `δ < δ'`. Data that are bounded in the norm of `β`, `δ'` and tend to zero at the points of dense subsets of the
pieces, with gauges and jumps that tend to zero, tend to zero in the norm of `α`, `δ`. -/
noncomputable section
open scoped NNReal Topology
namespace Steklov.Realization.Analytic
open Holder Neck Set Interface Jets Filter
local instance localInstance_6b808dbd_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000

variable {EF EH I : Type} {SF : EF → ℝ} {SH : EH → ℝ}
  {T : I → ReferenceSheet} {κ' : ∀ i, Fin (T i).γ ⊕ Fin (T i).β → ℝ} {G' : ∀ i, (Fin (T i).γ ⊕ Fin (T i).β → ℝ) ≃L[ℝ] (Fin (T i).γ ⊕ Fin (T i).β → ℝ)}
  {R : ℝ} {hR : 0 < R} {α β : ℝ≥0} {δ δ' c0 : ℝ} {𝔯 : ∀ i, FilledCylinder (filledDoublingA (T i).d) → ℝ}
  {h𝔯 : ∀ i, ∀ p ∈ sheetClosedDomain (sheetTau (T i).tF) (mixAngle (T i).θF (T i).θH) (sheetHole R (T i).tF), 0 ≤ 𝔯 i p}

/-- `y` and `v` have the same sources on every piece. -/
structure SameSources (y : BrokenData (reradius T κ' G') hR α δ c0 𝔯 h𝔯 SF SH) (v : BrokenData T hR β δ' c0 𝔯 h𝔯 SF SH) : Prop where
  neckF : ∀ e p, values (y.1.1 e) p = values (v.1.1 e) p
  neckH : ∀ e p, values (y.1.2.2.1 e) p = values (v.1.2.2.1 e) p
  sheet : ∀ i, ∀ p ∈ sheetClosedDomain (sheetTau (T i).tF) (mixAngle (T i).θF (T i).θH) (sheetHole R (T i).tF),
    (sheetOperatorData (reradius T κ' G') hR α δ c0 𝔯 h𝔯 i).src.toFun (y.2.1 i) p = (sheetOperatorData T hR β δ' c0 𝔯 h𝔯 i).src.toFun (v.2.1 i) p

variable [Fintype EF] [Fintype EH] [Fintype I]

/-- **Convergence to zero of the broken data.** -/
theorem tendsto_data_zero {J : Type*} {l : Filter J} {B : ℝ} {m : I → ℝ} (hαβ : (α : ℝ) < β) (hδ : 0 ≤ δ) (hδδ : δ < δ') (hc0 : 0 < c0) (hB : 0 ≤ B) (hm : ∀ i, 0 < m i)
    (hρ : ∀ i, ∀ p ∈ sheetClosedDomain (sheetTau (T i).tF) (mixAngle (T i).θF (T i).θH) (sheetHole R (T i).tF), m i ≤ 𝔯 i p / filledDoublingScale (T i).d p.1.val)
    {y : J → BrokenData (reradius T κ' G') hR α δ c0 𝔯 h𝔯 SF SH} {v : J → BrokenData T hR β δ' c0 𝔯 h𝔯 SF SH} (same : ∀ᶠ j in l, SameSources (y j) (v j)) (bd : ∀ᶠ j in l, ‖v j‖ ≤ B)
    {DF : ∀ e, Set (Icc (-SF e) (SF e) × AddCircle (2 * Real.pi))} (dF : ∀ e, Dense (DF e)) (tF : ∀ e, ∀ p ∈ DF e, Tendsto (fun j => values ((y j).1.1 e) p) l (𝓝 0))
    {DH : ∀ e, Set (Icc (-SH e) (SH e) × HalfAngle)} (dH : ∀ e, Dense (DH e)) (tH : ∀ e, ∀ p ∈ DH e, Tendsto (fun j => values ((y j).1.2.2.1 e) p) l (𝓝 0))
    {DS : ∀ i, Set (FilledCylinder (filledDoublingA (T i).d))} (sS : ∀ i, DS i ⊆ sheetClosedDomain (sheetTau (T i).tF) (mixAngle (T i).θF (T i).θH) (sheetHole R (T i).tF))
    (dS : ∀ i, sheetClosedDomain (sheetTau (T i).tF) (mixAngle (T i).θF (T i).θH) (sheetHole R (T i).tF) ⊆ closure (DS i))
    (tS : ∀ i, ∀ p ∈ DS i, Tendsto (fun j => (sheetOperatorData (reradius T κ' G') hR α δ c0 𝔯 h𝔯 i).src.toFun ((y j).2.1 i) p) l (𝓝 0))
    (gF : Tendsto (fun j => (y j).1.2.1) l (𝓝 0)) (gH : Tendsto (fun j => (y j).1.2.2.2) l (𝓝 0)) (jp : Tendsto (fun j => (y j).2.2) l (𝓝 0)) : Tendsto y l (𝓝 0) := by
  have t1 : Tendsto (fun j => (y j).1.1) l (𝓝 0) := tendsto_pi_nhds.mpr fun e => by
    refine tendsto_source_zero isCompact_univ.totallyBounded (dF e) hαβ hB ?_ (tF e)
    filter_upwards [same, bd] with j s b p q
    rw [s.neckF, s.neckF]
    refine (values_holder_bound _ p q).trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg dist_nonneg _))
    exact ((norm_le_pi_norm (v j).1.1 e).trans ((norm_fst_le (v j).1).trans (norm_fst_le (v j)))).trans b
  have t2 : Tendsto (fun j => (y j).1.2.2.1) l (𝓝 0) := tendsto_pi_nhds.mpr fun e => by
    refine tendsto_source_zero isCompact_univ.totallyBounded (dH e) hαβ hB ?_ (tH e)
    filter_upwards [same, bd] with j s b p q
    rw [s.neckH, s.neckH]
    refine (values_holder_bound _ p q).trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg dist_nonneg _))
    exact ((norm_le_pi_norm (v j).1.2.2.1 e).trans ((norm_fst_le (v j).1.2.2).trans ((norm_snd_le (v j).1.2).trans ((norm_snd_le (v j).1).trans (norm_fst_le (v j)))))).trans b
  have t3 : Tendsto (fun j => (y j).2.1) l (𝓝 0) := tendsto_pi_nhds.mpr fun i => by
    refine (sheetOperatorData (reradius T κ' G') hR α δ c0 𝔯 h𝔯 i).src.tendsto_zero hαβ hδ hδδ hc0 hB (hm i) (fun p hp => hρ i p hp) (sS i) (dS i) ?_ (tS i)
    filter_upwards [same, bd] with j s b
    have n : ‖(v j).2.1 i‖ ≤ B := ((norm_le_pi_norm (v j).2.1 i).trans ((norm_fst_le (v j).2).trans (norm_snd_le (v j)))).trans b
    have h := IsMixNormalizedSource.mono ((sheetOperatorData T hR β δ' c0 𝔯 h𝔯 i).src.bound_norm ((v j).2.1 i)) (sheetOperatorData T hR β δ' c0 𝔯 h𝔯 i).src.ρ_nonneg n
    refine ⟨fun p hp => ?_, fun p p' hp hp' hd => ?_⟩
    · rw [s.sheet i p hp]; exact h.size p hp
    · rw [s.sheet i p hp, s.sheet i p' hp']; exact h.holder p p' hp hp' hd
  exact (t1.prodMk_nhds (gF.prodMk_nhds (t2.prodMk_nhds gH))).prodMk_nhds (t3.prodMk_nhds jp)

/-- **The scaled function `𝔯` is bounded below** on the closed sheet by a positive number (which depends on the sheet). -/
theorem SheetOperatorData.Admissible.exists_scale_lower {O : SheetOperatorData} {C Λ0 K r1 Kκ : ℝ} (h : O.Admissible C Λ0 K r1 Kκ) :
    ∃ m : ℝ, 0 < m ∧ ∀ p ∈ sheetClosedDomain (sheetTau O.T.tF) (mixAngle O.T.θF O.T.θH) (sheetHole O.R O.T.tF), m ≤ O.𝔯 p / filledDoublingScale O.T.d p.1.val := by
  obtain ⟨⟨T, R, hR, α, δ⟩, c0, 𝔯, h𝔯⟩ := O
  have hP := ReferenceSheet.sheetPieces hR h.small h.far h.top h.radii
  have hd0 := T.pole.le
  have hd := T.le_half
  have hY1 : 1 ≤ 1 / |T.d| := T.pole.one_le_inv hd
  set Lm := 3 * Real.exp 12 * (1 / |T.d|) ^ 10 with hLm
  have hLm1 : 1 ≤ Lm := one_le_mul_of_one_le_of_one_le (by linarith [Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 12)]) (one_le_pow₀ hY1)
  have hL (t : ℝ) (h1 : filledDoublingA T.d ≤ t) (h2 : t ≤ filledDoublingT T.d + 12) : filledDoublingScale T.d t ≤ Lm := (filledDoublingScale_truncated_bound T.pole hd h1 h2).2
  have hτ (j : Fin T.γ ⊕ Fin T.β) : filledDoublingA T.d ≤ sheetTau T.tF j := by rcases hP.side j with h | h <;> linarith
  have hmix := h.scale.isMixScale hd0 hd hτ (fun j => by linarith [hP.top j]) h.one_le_C h.one_le_K h.r1_le h.Λ0_nonneg hLm1 hL
  obtain ⟨s, s0, s1, sj⟩ : ∃ s : ℝ, 0 < s ∧ s ≤ 1 ∧ ∀ j, s ≤ sheetHole R T.tF j := by
    obtain ⟨s, hs, hs'⟩ := (((eventually_all (l := 𝓝[>] (0 : ℝ))).mpr fun j => (eventually_lt_nhds (hP.hole_pos j)).filter_mono nhdsWithin_le_nhds).and
      (((eventually_lt_nhds one_pos).filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin)).exists
    exact ⟨s, hs'.2, hs'.1.le, fun j => (hs j).le⟩
  have k : 0 < (2 * C + K) * Lm := mul_pos (by linarith [h.one_le_C, h.one_le_K]) (by linarith)
  exact ⟨s / ((2 * C + K) * Lm), div_pos s0 k, fun p hp => (div_le_iff₀' k).mpr (hmix.lower s p s0 s1 (fun j => (sj j).trans (hp j)) hp)⟩

/-- The points of the open sheet are dense in the closed sheet of the cylinder. -/
theorem sheetClosedDomain_subset_closure {ι : Type*} [Finite ι] {a S : ℝ} {τ c Sh κ : ι → ℝ} (hP : SheetPieces a S τ c Sh κ) :
    sheetJetPoint a '' openSheet a τ c Sh ⊆ sheetClosedDomain τ c Sh ∧ sheetClosedDomain τ c Sh ⊆ closure (sheetJetPoint a '' openSheet a τ c Sh) := by
  have cont : Continuous (sheetJetPoint a) := ((halfLineRetraction a).continuous.comp continuous_fst).prodMk ((AddCircle.continuous_mk' _).comp continuous_snd)
  refine ⟨?_, fun P hP' => ?_⟩
  · rintro _ ⟨p, hp, rfl⟩ j
    rw [centreDist_sheetJetPoint _ _ hp.1.le]
    exact (hp.2 j).le
  · obtain ⟨⟨t, ht⟩, θ⟩ := P
    obtain ⟨φ, rfl⟩ := QuotientAddGroup.mk_surjective θ
    have ht' : a ≤ t := ht
    have e : sheetJetPoint a (t, φ) = ((⟨t, ht⟩, (φ : AddCircle (2 * Real.pi))) : FilledCylinder a) := Prod.ext (Subtype.ext (halfLineRetraction_eq ht')) rfl
    change ((⟨t, ht⟩, (φ : AddCircle (2 * Real.pi))) : FilledCylinder a) ∈ _
    rw [← e]
    refine image_closure_subset_closure_image cont ⟨_, mem_closure_openSheet hP (p := (t, φ)) ht' fun j => ?_, rfl⟩
    have := hP' j
    change Sh j ≤ centreDist (τ j) (c j) ((⟨t, ht⟩, (φ : AddCircle (2 * Real.pi))) : FilledCylinder a) at this
    rwa [← e, centreDist_sheetJetPoint _ _ ht'] at this

omit [Fintype EF] in
theorem dense_full_points (hSF : ∀ e, 0 < SF e) (e : EF) : Dense {p : Icc (-SF e) (SF e) × AddCircle (2 * Real.pi) | |p.1.1| < SF e} := (dense_interior (hSF e)).preimage isOpenMap_fst
omit [Fintype EH] in
theorem dense_half_points (hSH : ∀ e, 0 < SH e) (e : EH) : Dense {p : HalfAngularCylinder (SH e) | |p.1.1| < SH e ∧ |p.2.1| < Real.pi / 2} := (dense_interior (hSH e)).prod (dense_interior (by positivity : (0 : ℝ) < Real.pi / 2))

/-- **Convergence to zero of the broken data of a surface**: it is enough to have it at the inner points of the necks and of the sheets. -/
theorem tendsto_data_zero_of_points {J : Type*} {l : Filter J} {B : ℝ} {C Λ0 : ℝ} {K r1 Kκ : I → ℝ} (hαβ : (α : ℝ) < β) (hδ : 0 ≤ δ) (hδδ : δ < δ') (hc0 : 0 < c0) (hB : 0 ≤ B) (hSF : ∀ e, 0 < SF e) (hSH : ∀ e, 0 < SH e)
    (adm : ∀ i, (sheetOperatorData (reradius T κ' G') hR α δ c0 𝔯 h𝔯 i).Admissible C Λ0 (K i) (r1 i) (Kκ i))
    {y : J → BrokenData (reradius T κ' G') hR α δ c0 𝔯 h𝔯 SF SH} {v : J → BrokenData T hR β δ' c0 𝔯 h𝔯 SF SH} (same : ∀ᶠ j in l, SameSources (y j) (v j)) (bd : ∀ᶠ j in l, ‖v j‖ ≤ B)
    (tF : ∀ e (p : Icc (-SF e) (SF e)), |p.1| < SF e → ∀ φ : ℝ, Tendsto (fun j => values ((y j).1.1 e) (p, (φ : AddCircle (2 * Real.pi)))) l (𝓝 0))
    (tH : ∀ e (p : HalfAngularCylinder (SH e)), |p.1.1| < SH e → |p.2.1| < Real.pi / 2 → Tendsto (fun j => values ((y j).1.2.2.1 e) p) l (𝓝 0))
    (tS : ∀ i p, filledDoublingA (T i).d < p.1 → (∀ j, sheetHole R (T i).tF j < holeDist (sheetTau (T i).tF j) (mixAngle (T i).θF (T i).θH j) p) →
      Tendsto (fun j => (sheetOperatorData (reradius T κ' G') hR α δ c0 𝔯 h𝔯 i).src.toFun ((y j).2.1 i) (sheetJetPoint (filledDoublingA (T i).d) p)) l (𝓝 0))
    (gF : Tendsto (fun j => (y j).1.2.1) l (𝓝 0)) (gH : Tendsto (fun j => (y j).1.2.2.2) l (𝓝 0)) (jp : Tendsto (fun j => (y j).2.2) l (𝓝 0)) : Tendsto y l (𝓝 0) := by
  choose m hm hρ using fun i => (adm i).exists_scale_lower
  have hP (i) := ReferenceSheet.sheetPieces hR (adm i).small (adm i).far (adm i).top (adm i).radii
  have dn (i) := sheetClosedDomain_subset_closure (hP i)
  refine tendsto_data_zero (T := T) (κ' := κ') (G' := G') (𝔯 := 𝔯) (h𝔯 := h𝔯) hαβ hδ hδδ hc0 hB hm (fun i p hp => hρ i p hp) same bd (dense_full_points hSF) ?_ (dense_half_points hSH) (fun e p hp => tH e p hp.1 hp.2) (fun i => (dn i).1) (fun i => (dn i).2) ?_ gF gH jp
  · rintro e ⟨p, φ⟩ hp
    obtain ⟨φ, rfl⟩ := QuotientAddGroup.mk_surjective φ
    exact tF e p hp φ
  · rintro i _ ⟨p, hp, rfl⟩
    exact tS i p hp.1 hp.2


end Steklov.Realization.Analytic
