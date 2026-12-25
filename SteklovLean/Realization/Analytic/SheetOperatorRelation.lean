module

public import SteklovLean.Realization.Analytic.ReferenceSheetForward
public import SteklovLean.Realization.Analytic.SheetHeightSpace

@[expose] public section

/-! **One sheet of the operator of def:broken as a linear relation** between the height space and the product of the source space and the
trace spaces: `𝔯² J u = q` outside the holes, value traces `Y`, derivative traces `-R ∂_r u = W`. Every height has exactly one `(q, Y, W)`,
bounded by the norm of the height, and a solution of the equation with finite height norm is a height after normalization by zero. -/
noncomputable section
open scoped NNReal Topology
namespace Steklov.Realization.Analytic
open Holder Neck Set Filter Interface
local instance localInstance_f17854d7_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

theorem jacobi_combination {d : ℝ} (hd0 : FilledRange d) (hd : d ≤ 1 / 2) (c : ℝ) {u v : ℝ × ℝ → ℝ} (q : ℝ × ℝ) (hu : ContDiffAt ℝ 2 u q)
    (hv : ContDiffAt ℝ 2 v q) : filledDoublingNativeGlobalConjugatedJacobi hd0 hd (fun p => c * u p + v p) q =
      c * filledDoublingNativeGlobalConjugatedJacobi hd0 hd u q + filledDoublingNativeGlobalConjugatedJacobi hd0 hd v q := by
  have hc := contDiffAt_const (c := c) |>.mul hu
  refine (filledDoublingNativeGlobalConjugatedJacobi_add hd0 hd q hc hv).trans (congrArg (· + _) ?_)
  have h1 := filledDoublingNativeGlobalConjugatedJacobi_formula hd0 hd q hc
  have h2 := filledDoublingNativeGlobalConjugatedJacobi_formula hd0 hd q hu
  have h := (sq_pos_of_pos (filledDoublingScale_pos_all hd0 hd q.1)).ne'
  simp only [deriv_const_mul_field] at h1
  refine mul_left_cancel₀ h (h1.trans ?_)
  linear_combination (-c) * h2

/-- `J u` at a point depends only on `u` near the point. -/
theorem jacobi_congr {d : ℝ} (hd0 : FilledRange d) (hd : d ≤ 1 / 2) {u v : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hu : ContDiffAt ℝ 2 u p) (h : v =ᶠ[𝓝 p] u) :
    filledDoublingNativeGlobalConjugatedJacobi hd0 hd v p = filledDoublingNativeGlobalConjugatedJacobi hd0 hd u p := by
  have h1 := filledDoublingNativeGlobalConjugatedJacobi_formula hd0 hd p (hu.congr_of_eventuallyEq h)
  have h2 := filledDoublingNativeGlobalConjugatedJacobi_formula hd0 hd p hu
  have c1 : Tendsto (fun s : ℝ => (s, p.2)) (𝓝 p.1) (𝓝 p) := (Continuous.prodMk continuous_id continuous_const).tendsto p.1
  have c2 : Tendsto (fun s : ℝ => (p.1, s)) (𝓝 p.2) (𝓝 p) := (Continuous.prodMk continuous_const continuous_id).tendsto p.2
  have e1 : (fun t => v (t, p.2)) =ᶠ[𝓝 p.1] fun t => u (t, p.2) := c1.eventually h
  have e2 : (fun θ => v (p.1, θ)) =ᶠ[𝓝 p.2] fun θ => u (p.1, θ) := c2.eventually h
  refine mul_left_cancel₀ (sq_pos_of_pos (filledDoublingScale_pos_all hd0 hd p.1)).ne' (h1.trans (Eq.trans ?_ h2.symm))
  rw [e1.deriv.deriv_eq, e2.deriv.deriv_eq, e1.deriv_eq, h.self_of_nhds]

/-- A reference sheet with its height norm, the scale function `𝔯` and the constant `c₀` of the source norm. -/
structure SheetOperatorData extends SheetHeightData where
  c0 : ℝ
  𝔯 : FilledCylinder (filledDoublingA T.d) → ℝ
  𝔯_nonneg : ∀ p ∈ sheetClosedDomain (sheetTau T.tF) (mixAngle T.θF T.θH) (sheetHole R T.tF), 0 ≤ 𝔯 p

namespace SheetOperatorData
variable (O : SheetOperatorData)

/-- The source space of the sheet. -/
abbrev src : SheetSourceData (Fin O.T.γ ⊕ Fin O.T.β) (filledDoublingA O.T.d) := O.T.sourceData O.R O.α O.δ O.c0 O.𝔯 O.𝔯_nonneg

/-- The hypotheses on the geometry and on `𝔯`: disjoint annuli of radii `κ`, small holes, full centres away from the flat side and from the
end, and the properties of `𝔯` from def:pregluing. -/
structure Admissible (C Λ0 K r1 Kκ : ℝ) : Prop where
  α_pos : 0 < (O.α : ℝ)
  α_lt : (O.α : ℝ) < 1
  δ_nonneg : 0 ≤ O.δ
  δ_le : O.δ ≤ 1
  c0_pos : 0 < O.c0
  one_le_C : 1 ≤ C
  Λ0_nonneg : 0 ≤ Λ0
  one_le_K : 1 ≤ K
  r1_pos : 0 < r1
  r1_le : r1 ≤ 1
  small : 4 * O.R * Kκ ≤ 1
  far : ∀ j, filledDoublingA O.T.d + 1 ≤ (O.T.tF j).val
  top : ∀ j, (O.T.tF j).val + 1 < filledDoublingT O.T.d + 12
  radii : SheetHeightRadii (sheetTau O.T.tF) (mixAngle O.T.θF O.T.θH) (sheetHole O.R O.T.tF) O.T.κ Kκ
  scale : IsPregluingSheetScale O.T.d (sheetTau O.T.tF) (mixAngle O.T.θF O.T.θH) (sheetHole O.R O.T.tF) (filledDoublingT O.T.d + 12) C K r1 Λ0 O.𝔯

/-- **The relation of def:broken on one sheet**: `𝔯² J u = q`, with value traces `Y` and derivative traces `W`. -/
structure IsImage (u : O.Space) (q : O.src.Space) (Y : ∀ j, MixV (Fin O.T.γ) (Fin O.T.β) O.α j)
    (W : ∀ j, MixT (Fin O.T.γ) (Fin O.T.β) O.α j) : Prop where
  equation : ∀ p, filledDoublingA O.T.d < p.1 → O.T.outside O.R p → O.src.toFun q (sheetJetPoint (filledDoublingA O.T.d) p) =
    O.𝔯 (sheetJetPoint (filledDoublingA O.T.d) p) ^ 2 * filledDoublingNativeGlobalConjugatedJacobi O.T.pole.le O.T.le_half (O.toFun u) p
  traces : O.T.HasTraces O.R (O.toFun u) Y W

variable {O} {C Λ0 K r1 Kκ : ℝ}

theorem Admissible.pieces (h : O.Admissible C Λ0 K r1 Kκ) : SheetPieces (filledDoublingA O.T.d) (filledDoublingT O.T.d + 12) (sheetTau O.T.tF)
    (mixAngle O.T.θF O.T.θH) (sheetHole O.R O.T.tF) O.T.κ := ReferenceSheet.sheetPieces O.pos h.small h.far h.top h.radii

theorem Admissible.scale_pos (h : O.Admissible C Λ0 K r1 Kκ) {P : FilledCylinder (filledDoublingA O.T.d)}
    (hP : P ∈ sheetClosedDomain (sheetTau O.T.tF) (mixAngle O.T.θF O.T.θH) (sheetHole O.R O.T.tF)) : 0 < O.𝔯 P :=
  h.scale.pos O.T.pole.le O.T.le_half (by linarith [h.one_le_C]) (by linarith [h.one_le_K]) h.pieces.hole_pos hP

theorem mem_domain {p : ℝ × ℝ} (hp : p ∈ O.closed) :
    sheetJetPoint (filledDoublingA O.T.d) p ∈ sheetClosedDomain (sheetTau O.T.tF) (mixAngle O.T.θF O.T.θH) (sheetHole O.R O.T.tF) := fun j => by
  rw [centreDist_sheetJetPoint _ _ hp.1]
  exact hp.2 j

theorem outside_closed {p : ℝ × ℝ} (hp : O.T.outside O.R p) : p ∈ O.closed := ⟨hp.1, fun j => (hp.2 j).le⟩

/-- The relation is linear. -/
theorem IsImage.combination (h : O.Admissible C Λ0 K r1 Kκ) (c : ℝ) {u u' : O.Space} {q q' : O.src.Space}
    {Y Y' : ∀ j, MixV (Fin O.T.γ) (Fin O.T.β) O.α j} {W W' : ∀ j, MixT (Fin O.T.γ) (Fin O.T.β) O.α j} (hu : O.IsImage u q Y W)
    (hu' : O.IsImage u' q' Y' W') : O.IsImage (c • u + u') (c • q + q') (c • Y + Y') (c • W + W') := by
  have e : O.toFun (c • u + u') = fun p => c * O.toFun u p + O.toFun u' p := by rw [map_add, map_smul]; rfl
  refine ⟨fun p hp ho => ?_, ?_⟩
  · have e' : O.src.toFun (c • q + q') = fun p => c * O.src.toFun q p + O.src.toFun q' p := by rw [map_add, map_smul]; rfl
    rw [e, e', jacobi_combination _ _ c p (((O.isHeight u).regular p ho).interior hp) (((O.isHeight u').regular p ho).interior hp)]
    beta_reduce
    rw [hu.equation p hp ho, hu'.equation p hp ho]
    ring
  · rw [e]
    exact hu.traces.combination h.far h.radii c hu'.traces (O.isHeight u).regular (O.isHeight u').regular

/-- A source that vanishes at the points of the open sheet is zero. -/
theorem source_eq_zero (h : O.Admissible C Λ0 K r1 Kκ) {q : O.src.Space}
    (hq : ∀ p, filledDoublingA O.T.d < p.1 → O.T.outside O.R p → O.src.toFun q (sheetJetPoint (filledDoublingA O.T.d) p) = 0) : q = 0 := by
  refine O.src.toFun_injective (funext fun P => ?_)
  rw [map_zero, Pi.zero_apply]
  by_cases hP : P ∈ sheetClosedDomain O.src.τ O.src.c O.src.Sh
  · obtain ⟨p, -, hp, -, rfl, -⟩ := exists_lifts P P
    have hp' (j) : sheetHole O.R O.T.tF j ≤ holeDist (sheetTau O.T.tF j) (mixAngle O.T.θF O.T.θH j) p := by
      rw [← centreDist_sheetJetPoint _ _ hp]
      exact hP j
    have hcl := mem_closure_openSheet h.pieces hp hp'
    have : (𝓝[openSheet (filledDoublingA O.T.d) (sheetTau O.T.tF) (mixAngle O.T.θF O.T.θH) (sheetHole O.R O.T.tF)] p).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.mp hcl
    have hρ : 0 < O.src.ρ (sheetJetPoint (filledDoublingA O.T.d) p) :=
      div_pos (h.scale_pos hP) (filledDoublingScale_pos_all O.T.pole.le O.T.le_half _)
    set P := sheetJetPoint (filledDoublingA O.T.d) p
    have hd : Tendsto (fun p' => dist P (sheetJetPoint (filledDoublingA O.T.d) p')) (𝓝 p) (𝓝 0) := by
      have := (continuous_const.dist (continuous_sheetJetPoint (filledDoublingA O.T.d)) (f := fun _ => P)).tendsto p
      rwa [dist_self] at this
    have hlim : Tendsto (fun p' => ‖q‖ * Real.exp (-O.src.δ * P.1.val) *
        (dist P (sheetJetPoint (filledDoublingA O.T.d) p') / O.src.ρ P) ^ (O.α : ℝ)) (𝓝 p) (𝓝 0) := by
      have h1 := ((hd.div_const (O.src.ρ P)).rpow_const (p := (O.α : ℝ)) (Or.inr h.α_pos.le)).const_mul (‖q‖ * Real.exp (-O.src.δ * P.1.val))
      rwa [zero_div, Real.zero_rpow h.α_pos.ne', mul_zero] at h1
    refine abs_nonpos_iff.mp (@ge_of_tendsto _ _ _ _ _ _ _ _ _ this (hlim.mono_left nhdsWithin_le_nhds) ?_)
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (hd.eventually (gt_mem_nhds (mul_pos h.c0_pos hρ)))] with p' h1 h2
    have h3 := (O.src.bound_norm q).holder P (sheetJetPoint (filledDoublingA O.T.d) p') hP (mem_domain (O := O) ⟨h1.1.le, fun j => (h1.2 j).le⟩) h2.le
    rwa [hq p' h1.1 ⟨h1.1.le, h1.2⟩, sub_zero] at h3
  · exact O.src.toFun_off q hP

theorem isClosed_ofPred_forall_holeDist {ι : Type*} (τ c Sh : ι → ℝ) : IsClosed {p : ℝ × ℝ | ∀ j, Sh j ≤ holeDist (τ j) (c j) p} := by
  have e : {p : ℝ × ℝ | ∀ j, Sh j ≤ holeDist (τ j) (c j) p} = ⋂ j, {p | Sh j ≤ holeDist (τ j) (c j) p} := by
    ext p
    simp
  rw [e]
  exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_holeDist _ _)

/-- The cuts lie on the closed sheet. -/
theorem cut_mem (h : O.Admissible C Λ0 K r1 Kκ) (j) (x) : O.T.cut O.R j x ∈ O.closed := by
  have hk : 0 < filledDoublingScale O.T.d (sheetTau O.T.tF j) := filledDoublingScale_pos_all O.T.pole.le O.T.le_half _
  have hlt : O.R < O.T.κ j * filledDoublingScale O.T.d (sheetTau O.T.tF j) := (div_lt_iff₀ hk).mp (h.radii.above j)
  have hcl : IsClosed O.closed := by
    refine IsClosed.inter (isClosed_le continuous_const continuous_fst) (isClosed_ofPred_forall_holeDist _ _ _)
  have hc : Continuous fun r => filledPhysicalRadialCurve (filledDoublingScale O.T.d (sheetTau O.T.tF j))
      (sheetTau O.T.tF j, mixAngle O.T.θF O.T.θH j) (mixArg j x) r := by
    change Continuous fun r : ℝ => (_ + (r * 1 * circleCosine (2 * Real.pi) 1 _) / _, _ + (r * 1 * circleSine (2 * Real.pi) 1 _) / _)
    fun_prop
  refine hcl.mem_of_tendsto ((hc.tendsto O.R).mono_left (nhdsWithin_le_nhds (s := Ioi O.R))) ?_
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hlt)] with r h1 h2
  exact outside_closed (ray_outside O.T.pole O.T.le_half O.pos h.far h.radii j x h1 h2)

theorem mixTraces_unique {T : ReferenceSheet} {R : ℝ} {α : ℝ≥0} {u : ℝ × ℝ → ℝ} {Y Y' : ∀ j, MixV (Fin T.γ) (Fin T.β) α j}
    {W W' : ∀ j, MixT (Fin T.γ) (Fin T.β) α j} (h : T.HasTraces R u Y W) (h' : T.HasTraces R u Y' W') : Y = Y' ∧ W = W' :=
  ⟨funext fun j => mixV_injective j (funext fun x => (h.values j x).symm.trans (h'.values j x)),
    funext fun j => (mixTW α j).injective (mixW_injective j (funext fun x => (h.normal j x).symm.trans (h'.normal j x)))⟩

/-- The image of the zero height is zero. -/
theorem IsImage.eq_zero (h : O.Admissible C Λ0 K r1 Kκ) {q : O.src.Space} {Y : ∀ j, MixV (Fin O.T.γ) (Fin O.T.β) O.α j}
    {W : ∀ j, MixT (Fin O.T.γ) (Fin O.T.β) O.α j} (hu : O.IsImage 0 q Y W) : q = 0 ∧ Y = 0 ∧ W = 0 := by
  have h0 := hu.combination h (-1) hu
  have e1 : O.IsImage 0 0 0 0 := by
    have e : (-1 : ℝ) • (0 : O.Space) + 0 = 0 := by rw [smul_zero, add_zero]
    rw [e, neg_one_smul, neg_one_smul, neg_one_smul, neg_add_cancel, neg_add_cancel, neg_add_cancel] at h0
    exact h0
  refine ⟨source_eq_zero h fun p hp ho => ?_, mixTraces_unique hu.traces e1.traces⟩
  rw [hu.equation p hp ho, ← e1.equation p hp ho, map_zero, Pi.zero_apply]

/-- **Every height has an image**, with the bound of `exists_source_of_height` for the source. -/
theorem exists_image {α : ℝ≥0} (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) {δ C Λ0 c0 K1 : ℝ} (N0 : ℕ) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) (hC : 1 ≤ C)
    (hΛ0 : 0 ≤ Λ0) (hc0 : 0 < c0) (hK1 : 1 ≤ K1) :
    ∃ (A : ℝ) (N : ℕ), 0 ≤ A ∧ ∀ (O : SheetOperatorData) {K r1 Kκ X : ℝ}, O.α = α → O.δ = δ → O.c0 = c0 → O.Admissible C Λ0 K r1 Kκ →
      1 / |O.T.d| ≤ X → r1⁻¹ ≤ K1 * X ^ N0 → K ≤ K1 * X ^ N0 → ∀ u : O.Space, ∃ q Y W, O.IsImage u q Y W ∧ ‖q‖ ≤ A * X ^ N * ‖u‖ ∧
        ‖Y‖ ≤ 2 * ‖u‖ ∧ ‖W‖ ≤ 6 * ‖u‖ := by
  obtain ⟨A, N, hA, hmain⟩ := ReferenceSheet.exists_source_of_height hα hα1.le N0 hδ hδ1 hC hΛ0 hc0 hK1
  refine ⟨2 * A, N, by positivity, fun O K r1 Kκ X e1 e2 e3 h hX hr hK u => ?_⟩
  subst e1 e2 e3
  by_cases hu : u = 0
  · subst hu
    have hz : O.toFun 0 = fun _ => 0 := map_zero _
    have hb : O.Bound (O.toFun 0) 0 := by rw [hz]; exact sheetHeightBound_zero
    obtain ⟨Y, W, t1, t2, t3⟩ := ReferenceSheet.exists_traces_of_height h.α_pos h.α_lt.le O.pos le_rfl h.far h.radii (O.isHeight 0).regular
      (O.isHeight 0).neumann hb
    obtain ⟨q, q1, q2⟩ := hmain O.T O.𝔯 O.𝔯_nonneg O.pos h.small h.far h.top h.radii hX h.r1_pos h.r1_le h.one_le_K hr hK h.scale le_rfl
      (O.isHeight 0).regular (O.isHeight 0).periodic hb
    refine ⟨q, Y, W, ⟨q2, t1⟩, ?_, ?_, ?_⟩ <;> rw [norm_zero, mul_zero]
    · rwa [mul_zero] at q1
    · exact t2
    · rwa [mul_zero] at t3
  · have hn : 0 < ‖u‖ := norm_pos_iff.mpr hu
    have hM : 0 ≤ 2 * ‖u‖ := by positivity
    have hb : O.Bound (O.toFun u) (2 * ‖u‖) := O.bound_of_lt (by linarith)
    obtain ⟨Y, W, t1, t2, t3⟩ := ReferenceSheet.exists_traces_of_height h.α_pos h.α_lt.le O.pos hM h.far h.radii (O.isHeight u).regular
      (O.isHeight u).neumann hb
    obtain ⟨q, q1, q2⟩ := hmain O.T O.𝔯 O.𝔯_nonneg O.pos h.small h.far h.top h.radii hX h.r1_pos h.r1_le h.one_le_K hr hK h.scale hM
      (O.isHeight u).regular (O.isHeight u).periodic hb
    exact ⟨q, Y, W, ⟨q2, t1⟩, q1.trans (le_of_eq (by ring)), t2, t3.trans (le_of_eq (by ring))⟩

/-- A height that vanishes on the open sheet is zero: it is continuous up to the circles. -/
theorem height_eq_zero (h : O.Admissible C Λ0 K r1 Kκ) {u : O.Space} (hu : ∀ p, O.T.outside O.R p → O.toFun u p = 0) : u = 0 := by
  obtain ⟨M, -, hM⟩ := u.2.2
  have hM : O.Bound (O.toFun u) M := hM
  refine O.toFun_injective (funext fun p => ?_)
  rw [map_zero, Pi.zero_apply]
  by_cases hp : p ∈ O.closed
  swap
  · exact (O.isHeight u).off p hp
  by_cases ho : O.T.outside O.R p
  · exact hu p ho
  have ho' : ∃ j, holeDist (sheetTau O.T.tF j) (mixAngle O.T.θF O.T.θH j) p ≤ sheetHole O.R O.T.tF j := by
    by_contra hne
    push Not at hne
    exact ho ⟨hp.1, hne⟩
  obtain ⟨j, hj⟩ := ho'
  have hj := le_antisymm hj (hp.2 j)
  have hS := h.pieces.hole_pos j
  have hSκ := h.radii.above j
  have hκ1 := h.radii.le_one j
  have hpi := Real.pi_gt_three
  set τ := sheetTau O.T.tF j with hτ
  set c := mixAngle O.T.θF O.T.θH j with hc
  set Sh := sheetHole O.R O.T.tF j with hSh
  obtain ⟨n, -, hn⟩ := exists_centre_image τ c p
  set w : ℝ × ℝ := (p.1 - τ, p.2 - (c + n * (2 * Real.pi))) with hw
  have hwS : √(w.1 ^ 2 + w.2 ^ 2) = Sh := hn.symm.trans hj
  have hpos : 0 < √(w.1 ^ 2 + w.2 ^ 2) := by rw [hwS]; exact hS
  have h1 := centrePolar_logPolar τ c hpos
  set z := logPolar w with hz
  have h2 : Real.exp (-z.1) = Sh := by rw [hz, exp_logPolar hpos, hwS]
  have hp1 : (centrePolar τ c z).1 = p.1 := by rw [h1]; simp [hw]
  have h3 : O.toFun u (centrePolar τ c z) = O.toFun u p := by
    have hq : Function.Periodic (fun θ => O.toFun u (p.1, θ)) (2 * Real.pi) := fun θ => (O.isHeight u).periodic p.1 θ
    have h4 := hq.int_mul n (c + w.2)
    rw [h1, show τ + w.1 = p.1 by simp [hw]]
    refine h4.symm.trans (congrArg (fun θ => O.toFun u (p.1, θ)) ?_)
    simp only [hw]
    ring
  rw [← h3]
  -- the points further from the centre on the same ray
  have hray {ε : ℝ} (hε : 0 ≤ ε) (hεκ : Real.exp (-(z.1 - ε)) ≤ O.T.κ j) :
      filledDoublingA O.T.d ≤ (centrePolar τ c (z.1 - ε, z.2)).1 ∧ Sh ≤ Real.exp (-(z.1 - ε)) ∧
        (0 < ε → O.T.outside O.R (centrePolar τ c (z.1 - ε, z.2))) := by
    have hE := Real.exp_pos (-(z.1 - ε))
    have hge : Sh ≤ Real.exp (-(z.1 - ε)) := by rw [← h2]; exact Real.exp_le_exp.mpr (by linarith)
    have ha : filledDoublingA O.T.d ≤ (centrePolar τ c (z.1 - ε, z.2)).1 := by
      change _ ≤ τ + Real.exp (-(z.1 - ε)) * Real.cos z.2
      rcases h.pieces.side j with hs | hs
      · have e1 : filledDoublingA O.T.d ≤ τ + Real.exp (-z.1) * Real.cos z.2 := hp.1.trans_eq hp1.symm
        have e2 : 0 ≤ Real.cos z.2 := by
          by_contra hneg
          push Not at hneg
          have := mul_neg_of_pos_of_neg (Real.exp_pos (-z.1)) hneg
          rw [← hτ] at hs
          linarith
        rw [← hτ] at hs
        rw [hs]
        exact le_add_of_nonneg_right (mul_nonneg hE.le e2)
      · rw [← hτ] at hs
        nlinarith [Real.neg_one_le_cos z.2]
    refine ⟨ha, hge, fun hε0 => ⟨ha, fun i => ?_⟩⟩
    have hd : holeDist τ c (centrePolar τ c (z.1 - ε, z.2)) = Real.exp (-(z.1 - ε)) := by
      have e1 : (centrePolar τ c (z.1 - ε, z.2)).1 - τ = Real.exp (-(z.1 - ε)) * Real.cos z.2 := by simp [centrePolar]
      have e2 : (centrePolar τ c (z.1 - ε, z.2)).2 - c = Real.exp (-(z.1 - ε)) * Real.sin z.2 := by simp [centrePolar]
      rw [holeDist_of_abs_lt, e1, e2, polar_radius hE.le]
      rw [e2, abs_mul, abs_of_pos hE]
      exact (mul_le_of_le_one_right hE.le (Real.abs_sin_le_one _)).trans_lt (by linarith)
    by_cases hij : j = i
    · subst hij
      rw [← hτ, ← hc, hd, ← hSh, ← h2]
      exact Real.exp_lt_exp.mpr (by linarith)
    · exact (h.radii.above i).trans (h.radii.disjoint j i hij _ (by rw [← hτ, ← hc, hd]; exact hεκ))
  obtain ⟨G, hG, -, -⟩ := hM.1 j
  have hlt : Real.exp (-z.1) < O.T.κ j := by rw [h2]; exact hSκ
  have hcε : Tendsto (fun ε : ℝ => (z.1 - ε, z.2)) (𝓝[>] 0) (𝓝 z) := by
    have : Continuous fun ε : ℝ => (z.1 - ε, z.2) := by fun_prop
    simpa using (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have hκε : ∀ᶠ ε : ℝ in 𝓝[>] 0, Real.exp (-(z.1 - ε)) ≤ O.T.κ j :=
    (hcε.eventually ((by fun_prop : Continuous fun y : ℝ × ℝ => Real.exp (-y.1)).continuousAt.eventually (gt_mem_nhds hlt))).mono fun _ => le_of_lt
  have hzD : z ∈ {z : ℝ × ℝ | filledDoublingA O.T.d ≤ (centrePolar τ c z).1 ∧ Sh ≤ Real.exp (-z.1) ∧ Real.exp (-z.1) ≤ O.T.κ j} :=
    ⟨hp.1.trans_eq hp1.symm, h2.ge, hlt.le⟩
  have hcont := (hG.2.1 z hzD).continuousWithinAt
  have hlim : Tendsto (fun ε : ℝ => G 0 (z.1 - ε, z.2)) (𝓝[>] 0) (𝓝 (G 0 z)) := by
    refine hcont.tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hcε, ?_⟩)
    filter_upwards [self_mem_nhdsWithin, hκε] with ε h1 h2
    have h1' : 0 < ε := h1
    exact ⟨(hray h1'.le h2).1, (hray h1'.le h2).2.1, h2⟩
  rw [show O.toFun u (centrePolar τ c z) = G 0 z from (hG.1 z hzD).symm]
  refine tendsto_nhds_unique hlim (tendsto_const_nhds.congr' ?_)
  filter_upwards [self_mem_nhdsWithin, hκε] with ε h1 h2
  have h1' : 0 < ε := h1
  have h5 := hray h1'.le h2
  exact ((hG.1 (z.1 - ε, z.2) ⟨h5.1, h5.2.1, h2⟩).trans (hu _ (h5.2.2 h1'))).symm

/-- **A height with image `(q, Y, W)` solves the equations of thm:reference** with the source `q/𝔯²`. -/
theorem IsImage.isSourceField (h : O.Admissible C Λ0 K r1 Kκ) {u : O.Space} {q : O.src.Space}
    {Y : ∀ j, MixV (Fin O.T.γ) (Fin O.T.β) O.α j} {W : ∀ j, MixT (Fin O.T.γ) (Fin O.T.β) O.α j} (hu : O.IsImage u q Y W) :
    O.T.IsSourceField O.R (O.T.sourceQuotient O.𝔯 (O.src.toFun q)) (O.toFun u) := by
  refine ⟨(O.isHeight u).regular, fun p hp ho => ?_, (O.isHeight u).neumann, (O.isHeight u).periodic, ?_⟩
  · unfold ReferenceSheet.sourceQuotient
    rw [hu.equation p hp ho, mul_div_cancel_left₀ _ (pow_pos (h.scale_pos (mem_domain (outside_closed ho))) 2).ne']
  · obtain ⟨M, hM0, hM⟩ := u.2.2
    refine ⟨0, 2 * M, fun p hp => ?_⟩
    by_cases hc : p ∈ O.closed
    · refine (SheetHeightBound.value_le hM (O.isHeight u).periodic O.hole_pos hc).trans (mul_le_mul_of_nonneg_right ?_ hM0)
      have : Real.exp (-O.δ * p.1) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [h.δ_nonneg])
      linarith
    · rw [(O.isHeight u).off p hc, abs_zero]
      positivity

/-- **A solution of the equations of thm:reference with finite height norm defines a height** with the given image. -/
theorem exists_height (h : O.Admissible C Λ0 K r1 Kκ) {u : ℝ × ℝ → ℝ} {q : O.src.Space} {Y : ∀ j, MixV (Fin O.T.γ) (Fin O.T.β) O.α j}
    {W : ∀ j, MixT (Fin O.T.γ) (Fin O.T.β) O.α j} (hu : O.T.IsSourceField O.R (O.T.sourceQuotient O.𝔯 (O.src.toFun q)) u)
    (ht : O.T.HasTraces O.R u Y W) {M : ℝ} (hM : 0 ≤ M) (hb : O.Bound u M) :
    ∃ v : O.Space, O.IsImage v q Y W ∧ ‖v‖ ≤ M ∧ ∀ p ∈ O.closed, O.toFun v p = u p := by
  have hv := O.isHeight_indicator hu.periodic hu.regular hu.neumann
  set v := O.closed.indicator u with hvdef
  have he (p) (hp : p ∈ O.closed) : v p = u p := indicator_of_mem hp u
  have hbv : O.Bound v M := SheetHeightBound.congr_closed hb h.radii.above (fun j => (h.radii.le_one j).trans_lt (by linarith [Real.pi_gt_three]))
    h.radii.disjoint (fun j => by linarith [h.pieces.top j, h.radii.le_one j]) h.pieces.left.le he
  have ho (p) (hp : O.T.outside O.R p) : v p = u p := he p (outside_closed hp)
  refine ⟨O.ofFun v hM hv hbv, ⟨fun p hp hpo => ?_, ?_⟩, O.norm_le hM hbv, he⟩
  · have hev : v =ᶠ[𝓝 p] u := by
      filter_upwards [O.eventually_closed hpo, continuousAt_fst.eventually (lt_mem_nhds hp)] with y h1 h2 using he y (h1 h2.le)
    have hr := (hu.regular p hpo).interior hp
    have e := jacobi_congr O.T.pole.le O.T.le_half hr hev
    rw [O.toFun_ofFun, e, hu.equation p hp hpo]
    unfold ReferenceSheet.sourceQuotient
    rw [mul_div_cancel₀ _ (pow_pos (h.scale_pos (mem_domain (outside_closed hpo))) 2).ne']
  · obtain ⟨_, _, t1, -, -⟩ := ReferenceSheet.exists_traces_of_height h.α_pos h.α_lt.le O.pos hM h.far h.radii hv.regular hv.neumann hbv
    have h0 (j) (x) : v (O.T.cut O.R j x) = u (O.T.cut O.R j x) := he _ (cut_mem h j x)
    refine ⟨t1.traces, fun j x => (h0 j x).trans (ht.values j x), t1.differentiable, fun j x => ?_⟩
    exact (ReferenceSheet.rayRadial_congr O.pos h.far h.radii j x (h0 j x) ho (ht.differentiable j x)).trans (ht.normal j x)
end SheetOperatorData


end Steklov.Realization.Analytic
