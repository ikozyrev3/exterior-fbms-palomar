module

public import SteklovLean.Realization.Analytic.ReferenceGluing

@[expose] public section

/-! The sheets with sources: `𝔯² J u = q` outside the holes, with the traces of the article. Two solutions differ by a homogeneous field, and
the inhomogeneous part of lem:sheet gives one solution. -/
noncomputable section
open scoped NNReal Topology
namespace Steklov.Realization.Analytic
open Holder Neck Set Filter Interface
local instance localInstance_eab989fd_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- The scale function is positive outside the holes. -/
theorem IsPregluingSheetScale.pos {ι : Type*} {d S C K r1 Λ0 : ℝ} {τ c Sh : ι → ℝ} {𝔯 : FilledCylinder (filledDoublingA d) → ℝ}
    (h : IsPregluingSheetScale d τ c Sh S C K r1 Λ0 𝔯) (hd0 : FilledRange d) (hd : d ≤ 1 / 2) (hC : 0 < C) (hK : 0 < K)
    (hSh : ∀ j, 0 < Sh j) {p : FilledCylinder (filledDoublingA d)} (hp : ∀ j, Sh j ≤ centreDist (τ j) (c j) p) : 0 < 𝔯 p := by
  by_cases hn : ∃ j, centreDist (τ j) (c j) p ≤ r1
  · obtain ⟨j, hj⟩ := hn
    refine lt_of_lt_of_le ?_ (h.near j p hp hj).2.1
    exact mul_pos (inv_pos.mpr hC) (mul_pos (filledDoublingScale_pos_all hd0 hd _) ((hSh j).trans_le (hp j)))
  · push Not at hn
    rcases le_total p.1.val S with hS | hS
    · exact (inv_pos.mpr hK).trans_le (h.between p hS fun j => (hn j).le).1
    · rw [h.ends p hS]
      exact filledDoublingScale_pos_all hd0 hd _

namespace ReferenceSheet
variable (T : ReferenceSheet) (R : ℝ) {α : ℝ≥0}

/-- The bounded solutions of `J u = f` outside the holes, with the Neumann condition on the flat side. -/
structure IsSourceField (f u : ℝ × ℝ → ℝ) : Prop where
  regular : ∀ p, T.outside R p → RegularAt (filledDoublingA T.d) u p
  equation : ∀ p, filledDoublingA T.d < p.1 → T.outside R p → filledDoublingNativeGlobalConjugatedJacobi T.pole.le T.le_half u p = f p
  neumann : ∀ θ, T.outside R (filledDoublingA T.d, θ) → radialD (filledDoublingA T.d) u (filledDoublingA T.d, θ) = 0
  periodic : ∀ t θ, u (t, θ + 2 * Real.pi) = u (t, θ)
  bounded : BoundedAtEnd u

/-- The value traces `Y` and the derivative traces `-R ∂_r u = W` in `T¹`. -/
structure HasTraces (u : ℝ × ℝ → ℝ) (Y : ∀ j, MixV (Fin T.γ) (Fin T.β) α j) (W : ∀ j, MixT (Fin T.γ) (Fin T.β) α j) : Prop where
  traces : ∀ j, ∀ σ ∈ mixSides j, SideTraceable (filledDoublingA T.d) (sheetTau T.tF j) (mixAngle T.θF T.θH j) σ (sheetHole R T.tF j) u
  values : ∀ j x, u (T.cut R j x) = mixV α j (Y j) x
  differentiable : ∀ j x, RayDifferentiable T.d (sheetTau T.tF j) (mixAngle T.θF T.θH j) R (mixArg j x) u
  normal : ∀ j x, rayRadial T.d (sheetTau T.tF j) (mixAngle T.θF T.θH j) R (mixArg j x) u = mixW α j (mixTW α j (W j)) x

/-- The source `q/𝔯²` in the coordinates `(t, θ)`. -/
def sourceQuotient (𝔯 q : FilledCylinder (filledDoublingA T.d) → ℝ) (p : ℝ × ℝ) : ℝ :=
  q (sheetJetPoint (filledDoublingA T.d) p) / 𝔯 (sheetJetPoint (filledDoublingA T.d) p) ^ 2

variable {T R}

theorem IsHomogeneous.hasTraces {u : ℝ × ℝ → ℝ} {Y : ∀ j, MixV (Fin T.γ) (Fin T.β) α j} {W : ∀ j, MixT (Fin T.γ) (Fin T.β) α j}
    (h : T.IsHomogeneous R u Y W) : T.HasTraces R u Y W := ⟨h.traces, h.values, h.differentiable, h.normal⟩

theorem HasTraces.combination {κ : Fin T.γ ⊕ Fin T.β → ℝ} {K : ℝ} (hfar : ∀ j, filledDoublingA T.d + 1 ≤ (T.tF j).val)
    (hr : SheetHeightRadii (sheetTau T.tF) (mixAngle T.θF T.θH) (sheetHole R T.tF) κ K) (c : ℝ) {u u' : ℝ × ℝ → ℝ}
    {Y Y' : ∀ j, MixV (Fin T.γ) (Fin T.β) α j} {W W' : ∀ j, MixT (Fin T.γ) (Fin T.β) α j} (h : T.HasTraces R u Y W)
    (h' : T.HasTraces R u' Y' W') (hu : ∀ p, T.outside R p → RegularAt (filledDoublingA T.d) u p)
    (hu' : ∀ p, T.outside R p → RegularAt (filledDoublingA T.d) u' p) :
    T.HasTraces R (fun p => c * u p + u' p) (c • Y + Y') (c • W + W') := by
  refine ⟨fun j σ hσ => ?_, fun j x => ?_, fun j x => ((h.differentiable j x).const_mul c).add (h'.differentiable j x), fun j x => ?_⟩
  · refine (h.traces j σ hσ).combination c (h'.traces j σ hσ) (hr.above j) fun z hz hzr => ?_
    obtain ⟨h1, h2⟩ := (mix_isHoleSides hfar hr j).point (c := mixAngle T.θF T.θH j)
      ((hr.le_one j).trans_lt (by linarith [Real.pi_gt_three])) hσ hz
    have h3 : ∀ i, sheetHole R T.tF i < holeDist (sheetTau T.tF i) (mixAngle T.θF T.θH i)
        (sidePoint (sheetTau T.tF j) (mixAngle T.θF T.θH j) σ z) := by
      intro i
      by_cases hij : j = i
      · subst hij
        rw [h2]
        exact hzr
      · exact (hr.above i).trans (hr.disjoint j i hij _ (by rw [h2]; exact hz.2.2))
    exact ⟨h1, hu _ ⟨h1, h3⟩, hu' _ ⟨h1, h3⟩⟩
  · rw [Pi.add_apply, Pi.smul_apply, map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ← h.values, ← h'.values]
  · rw [rayRadial_eq_factor T.pole.le T.le_half, rayConormal_combination u u' _ (h.differentiable j x) (h'.differentiable j x)
      (Eventually.of_forall fun _ => rfl)]
    have h1 := h.normal j x
    have h2 := h'.normal j x
    rw [rayRadial_eq_factor T.pole.le T.le_half] at h1 h2
    have e : mixTW α j ((c • W + W') j) = c • mixTW α j (W j) + mixTW α j (W' j) := by
      rw [Pi.add_apply, Pi.smul_apply, map_add, map_smul]
    rw [e, map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ← h1, ← h2]
    ring

theorem IsSourceField.add {f u v : ℝ × ℝ → ℝ} (hu : T.IsSourceField R f u)
    (hv : IsBoundedPuncturedField T.pole.le T.le_half (sheetTau T.tF) (mixAngle T.θF T.θH) (sheetHole R T.tF) v) :
    T.IsSourceField R f (fun p => 1 * v p + u p) := by
  refine ⟨fun p hp => (hv.regular p hp.1 hp.2).combination hp.1 1 (hu.regular p hp), fun p hp ho => ?_, fun θ ho => ?_, fun t θ => ?_,
    BoundedAtEnd.add (BoundedAtEnd.const_mul 1 hv.bounded) hu.bounded⟩
  · have r1 := (hv.regular p hp.le ho.2).interior hp
    have r2 := (hu.regular p ho).interior hp
    have e := filledDoublingNativeGlobalConjugatedJacobi_add T.pole.le T.le_half p (contDiffAt_const (c := (1 : ℝ)) |>.mul r1) r2
    rwa [jacobi_const_mul T.pole.le T.le_half p r1 (hv.equation p hp ho.2), hu.equation p hp ho, zero_add] at e
  · have r1 := (hv.regular _ le_rfl ho.2).lines.self_of_nhdsWithin (show filledDoublingA T.d ≤ filledDoublingA T.d from le_rfl)
    have r2 := (hu.regular _ ho).lines.self_of_nhdsWithin (show filledDoublingA T.d ≤ filledDoublingA T.d from le_rfl)
    rw [radialD_combination (q := (filledDoublingA T.d, θ)) le_rfl 1 r1.1 r2.1, hv.neumann θ ho.2, hu.neumann θ ho]
    simp
  · simp only [hu.periodic, hv.periodic]

theorem IsSourceField.sub {f u v : ℝ × ℝ → ℝ} (hu : T.IsSourceField R f u) (hv : T.IsSourceField R f v) :
    IsBoundedPuncturedField T.pole.le T.le_half (sheetTau T.tF) (mixAngle T.θF T.θH) (sheetHole R T.tF) (fun p => -1 * v p + u p) := by
  refine ⟨fun p hp ho => (hv.regular p ⟨hp, ho⟩).combination hp (-1) (hu.regular p ⟨hp, ho⟩), fun p hp ho => ?_, fun θ ho => ?_,
    fun t θ => ?_, BoundedAtEnd.add (BoundedAtEnd.const_mul (-1) hv.bounded) hu.bounded⟩
  · have r1 := (hv.regular p ⟨hp.le, ho⟩).interior hp
    have r2 := (hu.regular p ⟨hp.le, ho⟩).interior hp
    have e := filledDoublingNativeGlobalConjugatedJacobi_add T.pole.le T.le_half p r1
      ((contDiffAt_const (c := (-1 : ℝ)) |>.mul r1).add r2)
    have e1 : (fun q => v q + (-1 * v q + u q)) = u := funext fun q => by ring
    have e2 : filledDoublingNativeGlobalConjugatedJacobi T.pole.le T.le_half (fun q => v q + (-1 * v q + u q)) p = f p := by
      rw [e1]
      exact hu.equation p hp ⟨hp.le, ho⟩
    have e3 := (e2.symm.trans e).trans (congrArg (· + _) (hv.equation p hp ⟨hp.le, ho⟩))
    exact left_eq_add.mp e3
  · have r1 := (hv.regular _ ⟨le_rfl, ho⟩).lines.self_of_nhdsWithin (show filledDoublingA T.d ≤ filledDoublingA T.d from le_rfl)
    have r2 := (hu.regular _ ⟨le_rfl, ho⟩).lines.self_of_nhdsWithin (show filledDoublingA T.d ≤ filledDoublingA T.d from le_rfl)
    rw [radialD_combination (q := (filledDoublingA T.d, θ)) le_rfl (-1) r1.1 r2.1, hv.neumann θ ⟨le_rfl, ho⟩, hu.neumann θ ⟨le_rfl, ho⟩]
    simp
  · simp only [hu.periodic, hv.periodic]

/-- The admissible sources of lem:sheet, with norm at most `M`. -/
def IsSource (T : ReferenceSheet) (R : ℝ) (α : ℝ≥0) (δ C Λ0 c0 Kmax M : ℝ) (𝔯 q : FilledCylinder (filledDoublingA T.d) → ℝ) : Prop :=
  ∃ r1 K : ℝ, r1 ≤ 1 ∧ 1 ≤ K ∧ K ≤ Kmax ∧
    IsPregluingSheetScale T.d (sheetTau T.tF) (mixAngle T.θF T.θH) (sheetHole R T.tF) (filledDoublingT T.d + 12) C K r1 Λ0 𝔯 ∧
    IsMixNormalizedSource α δ (sheetTau T.tF) (mixAngle T.θF T.θH) (sheetHole R T.tF) c0 M (fun p => 𝔯 p / filledDoublingScale T.d p.1.val) q

theorem IsSource.scale_pos {δ C Λ0 c0 Kmax M : ℝ} {𝔯 q : FilledCylinder (filledDoublingA T.d) → ℝ} (h : T.IsSource R α δ C Λ0 c0 Kmax M 𝔯 q)
    (hC : 0 < C) (hSh : ∀ j : Fin T.γ ⊕ Fin T.β, 0 < sheetHole R T.tF j) {p : ℝ × ℝ} (hp : T.outside R p) : 0 < 𝔯 (sheetJetPoint (filledDoublingA T.d) p) := by
  obtain ⟨r1, K, -, hK, -, h1, -⟩ := h
  refine h1.pos T.pole.le T.le_half hC (by linarith) hSh fun j => ?_
  rw [centreDist_sheetJetPoint _ _ hp.1]
  exact (hp.2 j).le

/-- For these sources `J u = q/𝔯²` is the equation `𝔯² J u = q`. -/
theorem IsSource.equation_iff {δ C Λ0 c0 Kmax M : ℝ} {𝔯 q : FilledCylinder (filledDoublingA T.d) → ℝ} (h : T.IsSource R α δ C Λ0 c0 Kmax M 𝔯 q)
    (hC : 0 < C) (hSh : ∀ j : Fin T.γ ⊕ Fin T.β, 0 < sheetHole R T.tF j) {p : ℝ × ℝ} (hp : T.outside R p) (x : ℝ) :
    x = T.sourceQuotient 𝔯 q p ↔ 𝔯 (sheetJetPoint (filledDoublingA T.d) p) ^ 2 * x = q (sheetJetPoint (filledDoublingA T.d) p) := by
  rw [sourceQuotient, eq_div_iff (pow_pos (h.scale_pos hC hSh hp) 2).ne', mul_comm]

/-- **One solution on a sheet with source** (lem:sheet, inhomogeneous part). -/
theorem exists_particular {δ C Λ0 c0 Kmax H M : ℝ} (hC : 0 < C) (hSh : ∀ j : Fin T.γ ⊕ Fin T.β, 0 < sheetHole R T.tF j) (hM : 0 ≤ M) (hH : 0 ≤ H)
    (h : SheetRadialParticularPart (α := α) δ T.pole T.le_half R T.tF T.θF T.θH T.κ C Λ0 c0 Kmax H)
    {𝔯 q : FilledCylinder (filledDoublingA T.d) → ℝ} (hq : T.IsSource R α δ C Λ0 c0 Kmax M 𝔯 q) :
    ∃ (u : ℝ × ℝ → ℝ) (Y : ∀ j, MixV (Fin T.γ) (Fin T.β) α j) (W : ∀ j, MixT (Fin T.γ) (Fin T.β) α j),
      T.IsSourceField R (T.sourceQuotient 𝔯 q) u ∧ T.HasTraces R u Y W ∧ ‖Y‖ ≤ H * M ∧ ‖W‖ ≤ H * M ∧
      SheetHeightBound α δ (filledDoublingA T.d) (sheetTau T.tF) (mixAngle T.θF T.θH) (sheetHole R T.tF) T.κ (filledDoublingT T.d + 12) u
        (H * M) := by
  have hq' := hq
  obtain ⟨r1, K, h1, h2, h3, h4, h5⟩ := hq
  obtain ⟨u, a1, a2, a3, a4, a5, a6⟩ := h h1 h2 h3 hM 𝔯 q h4 h5
  choose Y b1 b2 using fun j => (a5 j).1
  choose N c1 c2 c3 using fun j => (a5 j).2
  choose W hW using fun j => (mixNeumann_iff j (N j)).mp (c1 j)
  refine ⟨u, Y, W, ⟨fun p hp => a1.regular p hp.1 hp.2, fun p hp ho => (hq'.equation_iff hC hSh ho _).mpr (a2 p hp ho.2),
    fun θ ho => a1.neumann θ ho.2, a1.periodic, a1.bounded⟩, ⟨a3, b2, a4, fun j x => ?_⟩,
    (pi_norm_le_iff_of_nonneg (by positivity)).mpr b1, (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j => ?_, a6⟩
  · rw [hW]
    exact c3 j x
  · rw [← (mixTW α j).norm_map, hW]
    exact c2 j


end ReferenceSheet
end Steklov.Realization.Analytic
