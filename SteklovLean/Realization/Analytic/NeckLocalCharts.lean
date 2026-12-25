module

public import SteklovLean.Realization.Analytic.EdgeExtension
public import SteklovLean.Realization.Analytic.MovedCharts
public import SteklovLean.Realization.Analytic.NeckImmersion
public import SteklovLean.Realization.Analytic.PlacementForce
public import SteklovLean.Realization.Analytic.RigidCharts

@[expose] public section

/-! **lem:continuity: the charts of the necks of the doubling after the identification of the lengths.** For every force of the ball the neck `e` has a length `S_F`; `neckStretch S₀ S_F` identifies it with the length `S₀` of the
force `0`. The placed charts composed with this map are represented near every force and every point of the closed neck of length `S₀`, the ends and for half necks the edges included, by one function that is three times
differentiable (`IsLocalChart`). -/
noncomputable section
open scoped Topology ContDiff
namespace Steklov.Realization.Analytic
open Set Filter Metric Function Jets
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.ForceBallField SteklovLean.Realization.Finite.InitialError
open SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.AnnulusGraph Collar
open SteklovLean.Realization.Finite.BridgeTail hiding jetOf
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

/-- A function that is `C³` on a strip `|φ| ≤ c` extends across the edges. -/
theorem strip_extension {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {c : ℝ} (hc : 0 < c) {f : V × ℝ × ℝ → ExteriorAmbient} {x₀ : V × ℝ × ℝ} (hx : |x₀.2.2| ≤ c) (h : ContDiffWithinAt ℝ 3 f {y | |y.2.2| ≤ c} x₀) :
    ∃ g : V × ℝ × ℝ → ExteriorAmbient, ContDiffAt ℝ 3 g x₀ ∧ ∀ y, |y.2.2| ≤ c → g y = f y := by
  let ℓ : V × ℝ × ℝ →L[ℝ] ℝ := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ V (ℝ × ℝ))
  have hx' := abs_le.mp hx
  have cφ : Continuous fun y : V × ℝ × ℝ => y.2.2 := by fun_prop
  rcases lt_or_ge (-c) x₀.2.2 with h1 | h1
  · have h' : ContDiffWithinAt ℝ 3 f {y | -c ≤ (-ℓ) y} x₀ := by
      refine h.mono_of_mem_nhdsWithin ?_
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (cφ.continuousAt.eventually (lt_mem_nhds h1))] with y hy hy2
      have : -c ≤ -y.2.2 := hy
      exact abs_le.mpr ⟨le_of_lt hy2, by linarith⟩
    obtain ⟨g, g1, g2⟩ := exists_edge_extension (ℓ := -ℓ) (e := (0, 0, -1)) (by simp [ℓ]) (by change -c ≤ -x₀.2.2; linarith) h'
    exact ⟨g, g1, fun y hy => g2 y (by change -c ≤ -y.2.2; linarith [(abs_le.mp hy).2])⟩
  · have h2 : x₀.2.2 < c := by linarith
    have h' : ContDiffWithinAt ℝ 3 f {y | -c ≤ ℓ y} x₀ := by
      refine h.mono_of_mem_nhdsWithin ?_
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (cφ.continuousAt.eventually (gt_mem_nhds h2))] with y hy hy2
      exact abs_le.mpr ⟨hy, le_of_lt hy2⟩
    obtain ⟨g, g1, g2⟩ := exists_edge_extension (ℓ := ℓ) (e := (0, 0, 1)) (by simp [ℓ]) (by exact hx'.1) h'
    exact ⟨g, g1, fun y hy => g2 y (abs_le.mp hy).1⟩

/-- **The identification of the lengths keeps local charts.** -/
theorem IsLocalChart.stretch {P V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {l : Filter P} {L : P → V} {len : P → ℝ} {p₀ : P} {T : Set ℝ} {Y : P → ℝ × ℝ → ExteriorAmbient} {q₀ : ℝ × ℝ} {𝒳 : V × ℝ × ℝ → ExteriorAmbient}
    {S₀ : ℝ} (h : IsLocalChart l L p₀ {q | q.2 ∈ T} Y (neckStretch S₀ (len p₀) q₀.1, q₀.2) 𝒳) (hN : Tendsto len l (𝓝 (len p₀)))
    (str : ∀ x y : ℝ, |neckStretch S₀ (len p₀) x - neckStretch S₀ (len p₀) y - (x - y)| ≤ 1 / 2 * |x - y|) :
    ∃ 𝒴, IsLocalChart l (fun p => (L p, len p)) p₀ {q | q.2 ∈ T} (fun p q => Y p (neckStretch S₀ (len p) q.1, q.2)) q₀ 𝒴 := by
  have cM : ContDiff ℝ 3 fun x : ℝ × ℝ × ℝ => ((neckStretch S₀ x.1 x.2.1, x.2.2) : ℝ × ℝ) := by
    refine ContDiff.prodMk ?_ (by fun_prop)
    exact ((neckStretch_contDiff S₀).of_le (WithTop.coe_le_coe.mpr le_top)).comp (g := fun x : ℝ × ℝ => neckStretch S₀ x.1 x.2) (f := fun x : ℝ × ℝ × ℝ => (x.1, x.2.1)) (by fun_prop)
  refine ⟨_, IsLocalChart.move (M := fun x : ℝ × ℝ × ℝ => (neckStretch S₀ x.1 x.2.1, x.2.2)) (N := len) h cM.contDiffAt hN (Eventually.of_forall fun p q hq => hq) (k := 1 / 2) (by norm_num) fun p q => ?_⟩
  change 1 / 2 * max |p.1 - q.1| |p.2 - q.2| ≤ max |neckStretch S₀ (len p₀) p.1 - neckStretch S₀ (len p₀) q.1| |p.2 - q.2|
  have a := str p.1 q.1
  have b : |p.1 - q.1| ≤ |neckStretch S₀ (len p₀) p.1 - neckStretch S₀ (len p₀) q.1| + 1 / 2 * |p.1 - q.1| := by
    have := abs_sub_abs_le_abs_sub (p.1 - q.1) (neckStretch S₀ (len p₀) p.1 - neckStretch S₀ (len p₀) q.1)
    rw [abs_sub_comm (p.1 - q.1)] at this
    linarith
  rcases max_cases |p.1 - q.1| |p.2 - q.2| with h | h
  · rw [h.1]; exact le_trans (by linarith) (le_max_left _ _)
  · rw [h.1]; exact le_trans (by linarith [abs_nonneg (p.2 - q.2)]) (le_max_right _ _)

theorem IsLocalChart.mono_set {P V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {l : Filter P} {L : P → V} {p₀ : P} {S S' : Set (ℝ × ℝ)} {Y : P → ℝ × ℝ → ExteriorAmbient} {q₀ : ℝ × ℝ} {𝒳 : V × ℝ × ℝ → ExteriorAmbient}
    (h : IsLocalChart l L p₀ S Y q₀ 𝒳) (hS : S' ⊆ S) : IsLocalChart l L p₀ S' Y q₀ 𝒳 :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.filter_mono (Filter.prod_mono le_rfl (nhdsWithin_mono _ hS))⟩

/-- A placed chart that is an immersion near the centre of a bridge in the exterior: the last two conditions of `IsLocalChart`. -/
theorem placed_conditions {half : Bool} (P : ExteriorAmbient) (Q : ExteriorAmbient ≃ₗᵢ[ℝ] ExteriorAmbient) (hP : 1 ≤ ‖P + Q (bridgeCentre half)‖) {𝒳 : ℝ × ℝ → ExteriorAmbient} {q₀ : ℝ × ℝ}
    (h : 0 < gdet (entries (jetOf fun q => Q.symm (𝒳 q - P)) 0 q₀) ∧ ‖Q.symm (𝒳 q₀ - P) - bridgeCentre half‖ ≤ 1 / 4) :
    0 < gdet (entries (jetOf 𝒳) 0 q₀) ∧ ContDiffAt ℝ 3 articleAuxiliaryRadialOmegaAmbient (𝒳 q₀) := by
  have e : (fun q => P + Q (Q.symm (𝒳 q - P))) = 𝒳 := by funext q; simp
  constructor
  · have := gdet_rigid P Q (fun q => Q.symm (𝒳 q - P)) 0 0 q₀
    rw [e] at this
    rw [this]; exact h.1
  · refine (articleAuxiliaryRadialOmegaAmbient_contDiffAt _ fun h0 => ?_).of_le (WithTop.coe_le_coe.mpr le_top)
    have h2 : P + Q (bridgeCentre half) = -Q (Q.symm (𝒳 q₀ - P) - bridgeCentre half) := by
      rw [map_sub, LinearIsometryEquiv.apply_symm_apply, h0]; abel
    rw [h2, norm_neg, LinearIsometryEquiv.norm_map] at hP
    linarith [h.2]

theorem tendsto_const_within {X Y : Type*} [TopologicalSpace X] {s : Set X} {x : X} (hx : x ∈ s) (l : Filter Y) : Tendsto (fun _ : Y => x) l (𝓝[s] x) :=
  tendsto_const_pure.mono_right (pure_le_nhdsWithin hx)

/-- The chart of the full neck `i` of the doubling with the force `F`, placed in space, for some choice of the data of the construction. -/
def IsFullNeckChart {γ b : ℕ} [NeZero γ] [NeZero b] (χ ψ : ℝ → ℝ) (α K d : ℝ) (i : ZMod γ) (F : IndependentDoublingForces γ b) (X : ℝ × ℝ → ExteriorAmbient) : Prop :=
  ∃ z : AdmissibleCriticalDoublingCoordinates γ b d, z.val = input γ b (branchRadius γ b) d F ∧
    let A := ForceBallField.referenceData γ b d z
    let τ := referenceWaist γ b d
    ∃ (h0 : 0 < realizationCriticalParameter d) (h1 : realizationCriticalParameter d < 1) (h : fullGraphs A τ d) (S : ℝ) (B gap : ℝ × ℝ → ℝ), fullMatchedData A τ d α K i B gap ∧ 0 < S ∧
      τ * A.fullWeight i * Real.cosh S = 5 / 2 * Real.sqrt τ ∧ X = fun q => fullPlace h0 h1 (A.fullPole i).val (doublingFullNeck h0 h1 h χ ψ S i B gap q)

/-- The same for the half neck `j`. -/
def IsHalfNeckChart {γ b : ℕ} [NeZero γ] [NeZero b] (χ ψ : ℝ → ℝ) (α K d : ℝ) (j : ZMod b) (F : IndependentDoublingForces γ b) (X : ℝ × ℝ → ExteriorAmbient) : Prop :=
  ∃ z : AdmissibleCriticalDoublingCoordinates γ b d, z.val = input γ b (branchRadius γ b) d F ∧
    let A := ForceBallField.referenceData γ b d z
    let τ := referenceWaist γ b d
    ∃ (r₃ : ℝ) (h : collarAtlas A τ d r₃) (S : ℝ) (B : ℝ → ℝ → ℝ) (v : ℂ → ℝ), forcedHalfData A τ d α K j B v ∧ 0 < S ∧
      τ * A.boundaryWeight j * Real.cosh S = 5 / 2 * Real.sqrt τ ∧ X = fun q => halfFrame (realizationCriticalParameter d) (A.boundaryAngle j) (doublingHalfNeck h χ ψ S j B v q)

/-- The lengths of the necks as functions of the force. -/
def fullLength (γ b : ℕ) [NeZero γ] [NeZero b] (d : ℝ) (i : ZMod γ) (F : IndependentDoublingForces γ b) : ℝ := cutLength (referenceWaist γ b d) (referenceWaist γ b d * (referenceLift γ b d F).2.2.1 i)
def halfLength (γ b : ℕ) [NeZero γ] [NeZero b] (d : ℝ) (j : ZMod b) (F : IndependentDoublingForces γ b) : ℝ := cutLength (referenceWaist γ b d) (referenceWaist γ b d * (referenceLift γ b d F).2.2.2.1 j)

/-- **The necks of the doubling after the identification of the lengths are given by local charts.** -/
theorem doubling_neck_local_charts (γ b : ℕ) [NeZero γ] [NeZero b] {χ : ℝ → ℝ} (hc : ContDiff ℝ ∞ χ) (he : ∀ x, χ (-x) = χ x) (hs : tsupport χ ⊆ Ioo (-1) 1) (hn : ∀ x, 0 ≤ χ x) (hm : 0 < forceMass χ)
    {ψ : ℝ → ℝ} (cψ : ContDiff ℝ ∞ ψ) (ψ0 : ∀ x ≤ -1, ψ x = 0) (ψ1 : ∀ x, -(1 / 2) ≤ x → ψ x = 1) {M : ℝ} (hM : ∀ j ≤ 3, ∀ x, ‖iteratedFDeriv ℝ j ψ x‖ ≤ M) {α : ℝ} (ha : 0 < α) (ha1 : α < 1) (K K' : ℝ) :
    ∃ δ r : ℝ, 0 < δ ∧ 0 < r ∧ ∀ᶠ d : ℝ in 𝓝[>] 0,
    let LF := fun i F => ((referenceLift γ b d F, fullNumbers γ b d δ i F, fullLength γ b d i F), fullLength γ b d i F)
    let LH := fun j F => ((referenceLift γ b d F, halfNumbers' γ b d r j F, halfLength γ b d j F), halfLength γ b d j F)
    (∀ i, ContinuousOn (LF i) (closedBall 0 (d ^ 2))) ∧ (∀ j, ContinuousOn (LH j) (closedBall 0 (d ^ 2))) ∧
    (∀ (i : ZMod γ) (S₀ : ℝ), 2 < S₀ → ∀ F₀ ∈ closedBall (0 : IndependentDoublingForces γ b) (d ^ 2),
      (∀ x y : ℝ, |neckStretch S₀ (fullLength γ b d i F₀) x - neckStretch S₀ (fullLength γ b d i F₀) y - (x - y)| ≤ 1 / 2 * |x - y|) →
      ∀ X : IndependentDoublingForces γ b → ℝ × ℝ → ExteriorAmbient, (∀ F ∈ closedBall 0 (d ^ 2), IsFullNeckChart χ ψ α K d i F (X F)) → ∀ q₀ : ℝ × ℝ, |q₀.1| ≤ S₀ → |q₀.2| ≤ 6 →
        ∃ 𝒳, IsLocalChart (𝓝[closedBall 0 (d ^ 2)] F₀) (LF i) F₀ univ (fun F q => X F (neckStretch S₀ (fullLength γ b d i F) q.1, q.2)) q₀ 𝒳) ∧
    ∀ (j : ZMod b) (S₀ : ℝ), 2 < S₀ → ∀ F₀ ∈ closedBall (0 : IndependentDoublingForces γ b) (d ^ 2),
      (∀ x y : ℝ, |neckStretch S₀ (halfLength γ b d j F₀) x - neckStretch S₀ (halfLength γ b d j F₀) y - (x - y)| ≤ 1 / 2 * |x - y|) →
      ∀ X : IndependentDoublingForces γ b → ℝ × ℝ → ExteriorAmbient, (∀ F ∈ closedBall 0 (d ^ 2), IsHalfNeckChart χ ψ α K' d j F (X F)) → ∀ q₀ : ℝ × ℝ, |q₀.1| ≤ S₀ → q₀.2 ∈ HalfAngle →
        ∃ 𝒳, IsLocalChart (𝓝[closedBall 0 (d ^ 2)] F₀) (LH j) F₀ {q | q.2 ∈ HalfAngle} (fun F q => X F (neckStretch S₀ (halfLength γ b d j F) q.1, q.2)) q₀ 𝒳 := by
  obtain ⟨δ, r, hδ, hr, placed⟩ := doubling_placed_necks_and_force γ b hc he hs hn hm cψ ψ0 ψ1
  obtain ⟨C, hC, pieces⟩ := doubling_neck_pieces γ b hc he hs hn hm cψ ψ0 ψ1 hM (K := K) (K' := K') ha ha1
  refine ⟨δ, r, hδ, hr, ?_⟩
  have pg := half_pos (doublingSourceGamma_pos γ b)
  obtain ⟨_, _, win⟩ := referenceData_window γ b
  filter_upwards [placed, pieces, win, waist_eventually_small pg (show 0 < 1 / (10 * (C + 1)) by positivity)] with d placed pieces win small
  intro LF LH
  obtain ⟨cL, cF, cH, placed⟩ := placed
  have sm : 5 / 2 * |C| * Real.sqrt (referenceWaist γ b d) ≤ 1 / 4 := by
    have h1 : Real.sqrt (referenceWaist γ b d) ≤ 1 / (10 * (C + 1)) := small _ win.1
    rw [le_div_iff₀ (by positivity)] at h1
    rw [abs_of_nonneg hC]
    nlinarith [Real.sqrt_nonneg (referenceWaist γ b d)]
  have pτ := referenceWaist_pos (γ := γ) (b := b) d
  -- end `S₀` goes to the end `S`
  have ends {S₀ S x : ℝ} (h0 : 2 < S₀) (str : ∀ x y : ℝ, |neckStretch S₀ S x - neckStretch S₀ S y - (x - y)| ≤ 1 / 2 * |x - y|) (hx : |x| ≤ S₀) : |neckStretch S₀ S x| ≤ S := by
    have mono {x y : ℝ} (h : x ≤ y) : neckStretch S₀ S x ≤ neckStretch S₀ S y := by
      have := (abs_le.mp (str y x)).1
      rw [abs_of_nonneg (sub_nonneg.mpr h)] at this
      linarith
    have r1 := neckStretch_right h0 S
    have r2 : neckStretch S₀ S (-S₀) = -S := by rw [neckStretch_neg, r1]
    have h := abs_le.mp hx
    exact abs_le.mpr ⟨r2.symm.le.trans (mono h.1), (mono h.2).trans r1.le⟩
  refine ⟨fun i => (cL.prodMk (cF i)).prodMk (continuous_snd.comp_continuousOn (cF i)), fun j => (cL.prodMk (cH j)).prodMk (continuous_snd.comp_continuousOn (cH j)), fun i S₀ hS₀ F₀ hF₀ str X hX q₀ h1 h2 => ?_,
    fun j S₀ hS₀ F₀ hF₀ str X hX q₀ h1 h2 => ?_⟩
  · set p : ℝ × ℝ := (neckStretch S₀ (fullLength γ b d i F₀) q₀.1, q₀.2) with hp
    have p1 : |p.1| ≤ fullLength γ b d i F₀ := ends hS₀ str h1
    obtain ⟨N, cN, ev⟩ := (placed F₀ hF₀ p).1 i (lt_of_le_of_lt p1 (lt_add_of_pos_right _ (by norm_num)))
    have ev' : ∀ᶠ y : IndependentDoublingForces γ b × ℝ × ℝ in 𝓝[closedBall 0 (d ^ 2)] F₀ ×ˢ 𝓝 p, X y.1 y.2 = N ((referenceLift γ b d y.1, fullNumbers γ b d δ i y.1, fullLength γ b d i y.1), y.2) := by
      rw [nhdsWithin_prod_eq, nhdsWithin_univ] at ev
      filter_upwards [ev, tendsto_fst.eventually (self_mem_nhdsWithin (s := closedBall (0 : IndependentDoublingForces γ b) (d ^ 2)) (a := F₀))] with y hy hyF
      obtain ⟨z, hz, h0, h1, h, S, B, gap, data, hS, hcut, eX⟩ := hX y.1 hyF
      rw [eX]
      exact hy z hz h0 h1 h α K S B gap data hS hcut
    obtain ⟨z, hz, h0, h1', h, S, B, gap, data, hS, hcut, eX⟩ := hX F₀ hF₀
    have eS : S = fullLength γ b d i F₀ := by
      unfold fullLength
      rw [← congrFun (referenceLift_isLift γ b hz).fullWeight i]
      exact cutLength_unique data.1 hS hcut
    have cmp := (pieces F₀ (mem_closedBall_zero_iff.mp hF₀) z hz).1 i B gap data (h.outer h0 h1' i) S hS hcut
    let P := annulusCylinderPosition (realizationCriticalParameter d) (ForceBallField.referenceData γ b d z |>.fullPole i).val
    let Q := fullFrame h0 h1' (ForceBallField.referenceData γ b d z |>.fullPole i).val.1 (Real.Angle.toReal (ForceBallField.referenceData γ b d z |>.fullPole i).val.2)
    have hP : 1 ≤ ‖P + Q (bridgeCentre false)‖ := by
      have : bridgeCentre false = 0 := rfl
      rw [this, map_zero, add_zero]
      exact annulusCylinderPosition_exterior h0 h1' _
    have cN3 : ContDiffAt ℝ 3 N ((referenceLift γ b d F₀, fullNumbers γ b d δ i F₀, fullLength γ b d i F₀), p) := cN.of_le (WithTop.coe_le_coe.mpr le_top)
    have sl : ContDiffAt ℝ 3 (fun q => N ((referenceLift γ b d F₀, fullNumbers γ b d δ i F₀, fullLength γ b d i F₀), q)) p := ContDiffAt.comp p (g := N) cN3 (contDiffAt_const.prodMk contDiffAt_id)
    have imm := neck_immersion_full cmp data.1 hS hcut sm (q₀ := p) (by rw [eS]; exact p1) h2 (𝒳 := fun q => Q.symm (N ((referenceLift γ b d F₀, fullNumbers γ b d δ i F₀, fullLength γ b d i F₀), q) - P))
      (Q.symm.contDiff.contDiffAt.comp p (sl.sub contDiffAt_const)) (by
        have t : Tendsto (fun q : ℝ × ℝ => (F₀, q)) (𝓝 p) (𝓝[closedBall 0 (d ^ 2)] F₀ ×ˢ 𝓝 p) := (tendsto_const_within hF₀ _).prodMk tendsto_id
        filter_upwards [t.eventually ev'] with q hq
        rw [← hq, eX]
        change Q.symm (P + Q _ - P) = _
        rw [add_sub_cancel_left, LinearIsometryEquiv.symm_apply_apply]
        rfl)
    obtain ⟨g1, g2⟩ := placed_conditions P Q hP imm
    have lc : IsLocalChart (𝓝[closedBall 0 (d ^ 2)] F₀) (fun F => (referenceLift γ b d F, fullNumbers γ b d δ i F, fullLength γ b d i F)) F₀ {q | q.2 ∈ (univ : Set ℝ)} X p N :=
      ⟨cN3, g1, g2, ev'.filter_mono (Filter.prod_mono le_rfl nhdsWithin_le_nhds)⟩
    obtain ⟨𝒴, h𝒴⟩ := lc.stretch (S₀ := S₀) (len := fullLength γ b d i) ((continuous_snd.comp_continuousOn (cF i)) F₀ hF₀) str
    exact ⟨𝒴, h𝒴.mono_set fun _ _ => mem_univ _⟩
  · set p : ℝ × ℝ := (neckStretch S₀ (halfLength γ b d j F₀) q₀.1, q₀.2) with hp
    have p1 : |p.1| ≤ halfLength γ b d j F₀ := ends hS₀ str h1
    have p2 : |p.2| ≤ Real.pi / 2 := abs_le.mpr h2
    obtain ⟨N₀, cN₀, ev⟩ := (placed F₀ hF₀ p).2 p2 j (lt_of_le_of_lt p1 (lt_add_of_pos_right _ (by norm_num)))
    obtain ⟨N, cN, eN⟩ := strip_extension (by positivity : 0 < Real.pi / 2) (x₀ := ((referenceLift γ b d F₀, halfNumbers' γ b d r j F₀, halfLength γ b d j F₀), p)) p2 (cN₀.of_le (by norm_num))
    have ev' : ∀ᶠ y : IndependentDoublingForces γ b × ℝ × ℝ in 𝓝[closedBall 0 (d ^ 2)] F₀ ×ˢ 𝓝[{q | q.2 ∈ HalfAngle}] p, X y.1 y.2 = N ((referenceLift γ b d y.1, halfNumbers' γ b d r j y.1, halfLength γ b d j y.1), y.2) := by
      rw [nhdsWithin_prod_eq] at ev
      have e : {v : ℝ × ℝ | |v.2| ≤ Real.pi / 2} = {q | q.2 ∈ HalfAngle} := Set.ext fun v => abs_le (a := v.2) (b := Real.pi / 2)
      rw [e] at ev
      filter_upwards [ev, tendsto_fst.eventually (self_mem_nhdsWithin (s := closedBall (0 : IndependentDoublingForces γ b) (d ^ 2)) (a := F₀)), tendsto_snd.eventually (self_mem_nhdsWithin (s := {q : ℝ × ℝ | q.2 ∈ HalfAngle}) (a := p))]
        with y hy hyF hyA
      obtain ⟨z, hz, r₃, h, S, B, v, data, hS, hcut, eX⟩ := hX y.1 hyF
      rw [eX, eN _ (show |y.2.2| ≤ Real.pi / 2 from abs_le.mpr hyA)]
      exact hy z hz r₃ h α K' S B v data hS hcut
    obtain ⟨z, hz, r₃, h, S, B, v, data, hS, hcut, eX⟩ := hX F₀ hF₀
    have eS : S = halfLength γ b d j F₀ := by
      unfold halfLength
      rw [← congrFun (referenceLift_isLift γ b hz).boundaryWeight j]
      exact cutLength_unique data.1 hS hcut
    have cmp := (pieces F₀ (mem_closedBall_zero_iff.mp hF₀) z hz).2 j B v data (h.outerData j) S hS hcut
    let Q := halfFrame (realizationCriticalParameter d) ((ForceBallField.referenceData γ b d z).boundaryAngle j)
    have sl : ContDiffAt ℝ 3 (fun q => N ((referenceLift γ b d F₀, halfNumbers' γ b d r j F₀, halfLength γ b d j F₀), q)) p := ContDiffAt.comp p (g := N) cN (contDiffAt_const.prodMk contDiffAt_id)
    have imm := neck_immersion cmp data.1 hS hcut sm (q₀ := p) (by rw [eS]; exact p1) (p2.trans (by linarith [Real.pi_lt_d2])) (fun _ => p2) (𝒳 := fun q => Q.symm (N ((referenceLift γ b d F₀, halfNumbers' γ b d r j F₀, halfLength γ b d j F₀), q) - 0))
      (Q.symm.contDiff.contDiffAt.comp p (sl.sub contDiffAt_const)) (by
        have t : Tendsto (fun q : ℝ × ℝ => (F₀, q)) (𝓝[openNeck true S] p) (𝓝[closedBall 0 (d ^ 2)] F₀ ×ˢ 𝓝[{q | q.2 ∈ HalfAngle}] p) :=
          (tendsto_const_within hF₀ _).prodMk (tendsto_id'.mpr (nhdsWithin_mono p fun q (hq : q ∈ openNeck true S) => (abs_le.mp (hq.2 rfl).le : q.2 ∈ Icc (-(Real.pi / 2)) (Real.pi / 2))))
        filter_upwards [t.eventually ev'] with q hq
        rw [← hq, eX]
        change Q.symm (Q _ - 0) = _
        rw [sub_zero, LinearIsometryEquiv.symm_apply_apply]
        rfl)
    obtain ⟨g1, g2⟩ := placed_conditions 0 Q (half_placement Q) imm
    have lc : IsLocalChart (𝓝[closedBall 0 (d ^ 2)] F₀) (fun F => (referenceLift γ b d F, halfNumbers' γ b d r j F, halfLength γ b d j F)) F₀ {q | q.2 ∈ HalfAngle} X p N := ⟨cN, g1, g2, ev'⟩
    exact lc.stretch (S₀ := S₀) (len := halfLength γ b d j) ((continuous_snd.comp_continuousOn (cH j)) F₀ hF₀) str


end Steklov.Realization.Analytic
