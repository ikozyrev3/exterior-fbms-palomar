module

public import SteklovLean.Realization.Analytic.DoublingInterpolants
public import SteklovLean.Realization.Analytic.NeckForce

@[expose] public section

/-! **lem:continuity: the charts of the necks of the doubling and the force.** -/
noncomputable section
open scoped Topology ContDiff
open Set Filter Metric Function
namespace Steklov.Realization.Analytic
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.BridgeTail Jets
open SteklovLean.Realization.Finite.ForceBallField SteklovLean.Realization.Finite.InitialError
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- The waists are small against `√τ`. -/
theorem doubling_waists_small (γ b : ℕ) [NeZero γ] [NeZero b] {ε : ℝ} (hε : 0 < ε) : ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ F : IndependentDoublingForces γ b, ‖F‖ ≤ d ^ 2 →
    ∀ z : AdmissibleCriticalDoublingCoordinates γ b d, z.val = input γ b (branchRadius γ b) d F →
      let A := ForceBallField.referenceData γ b d z
      let τ := referenceWaist γ b d
      (∀ i, τ * A.fullWeight i ≤ ε * Real.sqrt τ) ∧ ∀ j, τ * A.boundaryWeight j ≤ ε * Real.sqrt τ := by
  obtain ⟨L, hL, win⟩ := matched_normal_window γ b (δ := 1) (κ := 1) one_pos one_pos
  obtain ⟨_, _, win'⟩ := matched_normal_window γ b (δ := ε / L) (κ := 1) (by positivity) one_pos
  filter_upwards [win, win'] with d win win' F hF z hz A τ
  have ht : 0 < τ := referenceWaist_pos (γ := γ) (b := b) d
  have s := Real.sqrt_pos.mpr ht
  obtain ⟨-, -, hb, hf, -⟩ := win F hF z hz
  obtain ⟨-, -, -, -, -, -, sm, -⟩ := win' F hF z hz
  have key {w : ℝ} (hw : w ≤ L) : τ * w ≤ ε * Real.sqrt τ := by
    have h1 := (le_div_iff₀ hL).mp sm
    calc τ * w ≤ τ * L := mul_le_mul_of_nonneg_left hw ht.le
      _ = Real.sqrt τ * L * Real.sqrt τ := by rw [mul_right_comm, Real.mul_self_sqrt ht.le]
      _ ≤ ε * Real.sqrt τ := mul_le_mul_of_nonneg_right h1 s.le
  exact ⟨fun i => key ((le_abs_self _).trans ((Finset.single_le_sum (f := fun i => |A.fullWeight i|) (fun i _ => abs_nonneg _) (Finset.mem_univ i)).trans hf)),
    fun j => key ((le_abs_self _).trans ((Finset.single_le_sum (f := fun j => |A.boundaryWeight j|) (fun j _ => abs_nonneg _) (Finset.mem_univ j)).trans hb))⟩

/-- The length of the neck of waist `a` up to the cut. -/
def cutLength (τ a : ℝ) : ℝ := Real.arcosh (5 / 2 * Real.sqrt τ / a)

theorem cutLength_unique {τ a S : ℝ} (ha : 0 < a) (hS : 0 < S) (h : a * Real.cosh S = 5 / 2 * Real.sqrt τ) : S = cutLength τ a := by
  unfold cutLength
  rw [← h, mul_div_cancel_left₀ _ ha.ne', Real.arcosh_cosh hS.le]

/-- A cutoff that is `0` before `-1` and `1` after `-1/2` is bounded. -/
theorem exists_cutoff_bound {ψ : ℝ → ℝ} (cψ : ContDiff ℝ ∞ ψ) (h0 : ∀ x ≤ -1, ψ x = 0) (h1 : ∀ x, -(1 / 2) ≤ x → ψ x = 1) : ∃ L : ℝ, 1 ≤ L ∧ ∀ x, |1 - ψ x| ≤ L := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := -(1 / 2))).exists_bound_of_continuousOn (continuous_const.sub cψ.continuous : Continuous fun x => 1 - ψ x).continuousOn
  refine ⟨max 1 C, le_max_left _ _, fun x => ?_⟩
  rcases le_total x (-1) with h | h
  · rw [h0 x h, sub_zero, abs_one]; exact le_max_left _ _
  rcases le_total x (-(1 / 2)) with h' | h'
  · exact (hC x ⟨h, h'⟩).trans (le_max_right _ _)
  · rw [h1 x h', sub_self, abs_zero]; exact zero_le_one.trans (le_max_left _ _)

theorem goodNeck_of_small (half : Bool) {τ L : ℝ} {n : ℝ × ℝ × ℝ × ℝ} (hL : 1 ≤ L) (ht : 0 < τ) (h : SmallNumbers (Real.sqrt τ) n) (ha : n.1 ≤ 1 / (40 * L) * Real.sqrt τ) :
    GoodNeck half (Real.sqrt τ) L n (cutLength τ n.1) := by
  have s := Real.sqrt_pos.mpr ht
  have a0 := h.1
  have r1 : 1 < 5 / 2 * Real.sqrt τ / n.1 := by
    rw [lt_div_iff₀ a0]
    have : 1 / (40 * L) * Real.sqrt τ ≤ 1 * Real.sqrt τ := mul_le_mul_of_nonneg_right (by rw [div_le_one (by positivity)]; linarith) s.le
    linarith
  refine ⟨h, by rw [div_eq_inv_mul, ← one_div]; exact ha, ?_, Real.arcosh_pos r1⟩
  unfold cutLength
  rw [Real.cosh_arcosh r1.le]
  field_simp

theorem GoodNeck.cutLength_continuousAt {half : Bool} {τ L : ℝ} {n : ℝ × ℝ × ℝ × ℝ} (hL : 1 ≤ L) (h : GoodNeck half (Real.sqrt τ) L n (cutLength τ n.1)) : ContinuousAt (cutLength τ) n.1 := by
  have a0 := h.small.1
  have r1 : 1 < 5 / 2 * Real.sqrt τ / n.1 := by
    rw [← h.cut, mul_div_cancel_left₀ _ a0.ne']
    linarith [h.cosh_ge hL]
  exact ContinuousAt.comp (g := Real.arcosh) (f := fun a => 5 / 2 * Real.sqrt τ / a) (Real.contDiffAt_arcosh (n := 0) r1).continuousAt (continuousAt_const.div continuousAt_id a0.ne')

/-- **The neck charts of the doubling depend on the force through continuous data only.** For small `d`, every force `F₀` of the ball and every point `v₀` of the neck up to and slightly beyond the cut, the
chart `doublingFullNeck` or `doublingHalfNeck` of the construction is, for all forces of the ball near `F₀` and all points near `v₀`, one function `N` of the lifted data, the numbers of the bridge, the
length of the neck and the point. `N` is smooth for a full bridge. For a half bridge it has six derivatives up to the edges `φ = ±π/2`. -/
theorem doubling_necks_and_force (γ b : ℕ) [NeZero γ] [NeZero b] {χ : ℝ → ℝ} (hc : ContDiff ℝ ∞ χ) (he : ∀ x, χ (-x) = χ x) (hs : tsupport χ ⊆ Ioo (-1) 1) (hn : ∀ x, 0 ≤ χ x) (hm : 0 < forceMass χ)
    {ψ : ℝ → ℝ} (cψ : ContDiff ℝ ∞ ψ) (ψ0 : ∀ x ≤ -1, ψ x = 0) (ψ1 : ∀ x, -(1 / 2) ≤ x → ψ x = 1) : ∃ δ r : ℝ, 0 < δ ∧ 0 < r ∧ ∀ᶠ d : ℝ in 𝓝[>] 0,
    let τ := referenceWaist γ b d
    let u := realizationCriticalParameter d
    let nF := fun i F => (fullNumbers γ b d δ i F, cutLength τ (fullNumbers γ b d δ i F).1)
    let nH := fun j F => (halfNumbers' γ b d r j F, cutLength τ (halfNumbers' γ b d r j F).1)
    ContinuousOn (referenceLift γ b d) (closedBall 0 (d ^ 2)) ∧ (∀ i, ContinuousOn (nF i) (closedBall 0 (d ^ 2))) ∧ (∀ j, ContinuousOn (nH j) (closedBall 0 (d ^ 2))) ∧
    ∀ F₀ ∈ closedBall (0 : IndependentDoublingForces γ b) (d ^ 2), ∀ v₀ : ℝ × ℝ,
      (∀ i : ZMod γ, |v₀.1| < (nF i F₀).2 + 1 / 8 → ∃ N : (LiftedData (ZMod γ) (ZMod b) × (ℝ × ℝ × ℝ × ℝ) × ℝ) × ℝ × ℝ → ExteriorAmbient, ContDiffAt ℝ ∞ N ((referenceLift γ b d F₀, nF i F₀), v₀) ∧
        ∀ᶠ y : IndependentDoublingForces γ b × ℝ × ℝ in 𝓝[closedBall 0 (d ^ 2) ×ˢ univ] (F₀, v₀),
          ∀ z : AdmissibleCriticalDoublingCoordinates γ b d, z.val = input γ b (branchRadius γ b) d y.1 →
            let A := ForceBallField.referenceData γ b d z
            ∀ (h0 : 0 < u) (h1 : u < 1) (h : fullGraphs A τ d) (α K S : ℝ) (B gap : ℝ × ℝ → ℝ), fullMatchedData A τ d α K i B gap → 0 < S → τ * A.fullWeight i * Real.cosh S = 5 / 2 * Real.sqrt τ →
              doublingFullNeck h0 h1 h χ ψ S i B gap y.2 = N ((referenceLift γ b d y.1, nF i y.1), y.2)) ∧
      (|v₀.2| ≤ Real.pi / 2 → ∀ j : ZMod b, |v₀.1| < (nH j F₀).2 + 1 / 8 → ∃ N : (LiftedData (ZMod γ) (ZMod b) × (ℝ × ℝ × ℝ × ℝ) × ℝ) × ℝ × ℝ → ExteriorAmbient,
        ContDiffWithinAt ℝ 6 N {y | |y.2.2| ≤ Real.pi / 2} ((referenceLift γ b d F₀, nH j F₀), v₀) ∧
        ∀ᶠ y : IndependentDoublingForces γ b × ℝ × ℝ in 𝓝[closedBall 0 (d ^ 2) ×ˢ {v | |v.2| ≤ Real.pi / 2}] (F₀, v₀),
          ∀ z : AdmissibleCriticalDoublingCoordinates γ b d, z.val = input γ b (branchRadius γ b) d y.1 →
            let A := ForceBallField.referenceData γ b d z
            ∀ (r₃ : ℝ) (h : collarAtlas A τ d r₃) (α K S : ℝ) (B : ℝ → ℝ → ℝ) (v : ℂ → ℝ), forcedHalfData A τ d α K j B v → 0 < S → τ * A.boundaryWeight j * Real.cosh S = 5 / 2 * Real.sqrt τ →
              doublingHalfNeck h χ ψ S j B v y.2 = N ((referenceLift γ b d y.1, nH j y.1), y.2)) := by
  obtain ⟨L, hL, hψ⟩ := exists_cutoff_bound cψ ψ0 ψ1
  obtain ⟨δ, r, hδ, hr, numbers⟩ := doubling_bridge_numbers γ b
  obtain ⟨δ', -, full⟩ := doubling_full_bridges_and_force γ b
  obtain ⟨r', -, half⟩ := doubling_half_bridges_and_force γ b
  obtain ⟨_, _, _, e, he', hdata⟩ := Classical.choose_spec (estimates γ b)
  obtain ⟨_, _, win⟩ := matched_normal_window γ b (δ := 1 / 2) (κ := 1) (by norm_num) one_pos
  refine ⟨δ, r, hδ, hr, ?_⟩
  filter_upwards [numbers, full, half, hdata, doubling_numbers_small γ b, doubling_waists_small γ b (ε := 1 / (40 * L)) (by positivity), win] with d numbers full half hest small tiny win
  intro τ u nF nH
  have ht : 0 < τ := referenceWaist_pos (γ := γ) (b := b) d
  have s := Real.sqrt_pos.mpr ht
  obtain ⟨cf, ch, num⟩ := numbers
  obtain ⟨cont, full⟩ := full
  obtain ⟨cmid, half⟩ := half
  have s1 : Real.sqrt τ ≤ 1 / 2 := by
    obtain ⟨z, hz, -⟩ := (hest 0 (by rw [norm_zero]; positivity)).2.2
    exact (win 0 (by rw [norm_zero]; positivity) z hz).2.2.2.2.2.2.1
  have ch' (j : ZMod b) : ContinuousOn (halfNumbers' γ b d r j) (closedBall 0 (d ^ 2)) := by
    have h := ch j
    exact (continuous_fst.comp_continuousOn h).prodMk ((continuous_snd.fst.comp_continuousOn h).prodMk (continuousOn_const.prodMk (continuous_snd.snd.comp_continuousOn h)))
  have R4 : 2 * articleInitialErrorMatchingRadius τ = 5 * Real.sqrt τ := by unfold articleInitialErrorMatchingRadius articleInitialErrorRho; ring
  have goodF (F : IndependentDoublingForces γ b) (hF : ‖F‖ ≤ d ^ 2) (i : ZMod γ) : GoodNeck false (Real.sqrt τ) L (fullNumbers γ b d δ i F) (nF i F).2 := by
    obtain ⟨z, hz, -⟩ := (hest F hF).2.2
    obtain ⟨K, B, gap, data, h⟩ := (small F hF z hz).1 i
    have e := (num F hF z hz).1 i _ K B gap data
    have t := (tiny F hF z hz).1 i
    refine goodNeck_of_small false hL ht ?_ ?_ <;> rw [← e]
    exacts [h, t]
  have goodH (F : IndependentDoublingForces γ b) (hF : ‖F‖ ≤ d ^ 2) (j : ZMod b) : GoodNeck true (Real.sqrt τ) L (halfNumbers' γ b d r j F) (nH j F).2 := by
    obtain ⟨z, hz, -⟩ := (hest F hF).2.2
    obtain ⟨K, B, v, data, h⟩ := (small F hF z hz).2 j
    have e := (num F hF z hz).2 j _ K B v data
    have t := (tiny F hF z hz).2 j
    refine goodNeck_of_small true hL ht ?_ ?_ <;> (unfold halfNumbers'; rw [← e])
    exacts [h, t]
  have cF (i : ZMod γ) : ContinuousOn (nF i) (closedBall 0 (d ^ 2)) := (cf i).prodMk fun F hF =>
    ((goodF F (mem_closedBall_zero_iff.mp hF) i).cutLength_continuousAt hL).comp_continuousWithinAt (f := fun F => (fullNumbers γ b d δ i F).1) ((cf i F hF).fst)
  have cH (j : ZMod b) : ContinuousOn (nH j) (closedBall 0 (d ^ 2)) := (ch' j).prodMk fun F hF =>
    ((goodH F (mem_closedBall_zero_iff.mp hF) j).cutLength_continuousAt hL).comp_continuousWithinAt (f := fun F => (halfNumbers' γ b d r j F).1) ((ch' j F hF).fst)
  have esq (x : ℂ) : articlePregluingRadiusSq (x.re, x.im) = ‖x‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [articlePregluingRadiusSq, sq]
  have lim {D : Set (ℝ × ℝ)} {F₀ : IndependentDoublingForces γ b} {v₀ : ℝ × ℝ} (hF₀ : F₀ ∈ closedBall (0 : IndependentDoublingForces γ b) (d ^ 2)) {n : IndependentDoublingForces γ b → (ℝ × ℝ × ℝ × ℝ) × ℝ} (cn : ContinuousOn n (closedBall 0 (d ^ 2))) :
      Tendsto (fun y : IndependentDoublingForces γ b × ℝ × ℝ => ((referenceLift γ b d y.1, n y.1), y.2)) (𝓝[closedBall 0 (d ^ 2) ×ˢ D] (F₀, v₀)) (𝓝 ((referenceLift γ b d F₀, n F₀), v₀)) := by
    have t1 : Tendsto (fun y : IndependentDoublingForces γ b × ℝ × ℝ => y.1) (𝓝[closedBall 0 (d ^ 2) ×ˢ D] (F₀, v₀)) (𝓝[closedBall 0 (d ^ 2)] F₀) :=
      tendsto_nhdsWithin_iff.mpr ⟨continuousAt_fst.tendsto.mono_left nhdsWithin_le_nhds, eventually_mem_nhdsWithin.mono fun y hy => hy.1⟩
    exact (((cont F₀ hF₀).tendsto.comp t1).prodMk_nhds ((cn F₀ hF₀).tendsto.comp t1)).prodMk_nhds (continuousAt_snd.tendsto.mono_left nhdsWithin_le_nhds)
  refine ⟨cont, cF, cH, fun F₀ hF₀ v₀ => ⟨fun i hv => ?_, fun hφ j hv => ?_⟩⟩
  · have hF₀' := mem_closedBall_zero_iff.mp hF₀
    let 𝔅 : LiftedData (ZMod γ) (ZMod b) × ℝ × ℝ → ℝ := fun y => fullMiddle u δ' ((y.1.1 i).1, y.2)
    have c𝔅 (v : ℝ × ℝ) (hv : ‖v‖ ≤ 4 * Real.sqrt τ) : ContDiffAt ℝ ∞ 𝔅 (referenceLift γ b d F₀, v) := by
      have h := ((full F₀ hF₀' i).1 v (by rw [R4]; linarith)).1
      have c1 : ContDiffAt ℝ ∞ (fun y : LiftedData (ZMod γ) (ZMod b) × ℝ × ℝ => ((y.1.1 i).1, y.2)) (referenceLift γ b d F₀, v) := by
        have c0 : ContDiff ℝ ∞ (fun y : LiftedData (ZMod γ) (ZMod b) × ℝ × ℝ => (y.1.1 i).1) := by fun_prop
        exact c0.contDiffAt.prodMk contDiffAt_snd
      exact ContDiffAt.comp (referenceLift γ b d F₀, v) (g := fullMiddle u δ') h c1
    obtain ⟨N, cN, ev⟩ := exists_neck_function hc he hs hn hm cψ ψ0 hL hψ le_rfl false s s1 (goodF F₀ hF₀' i) hv (fun h => by cases h) c𝔅
      (𝔊 := fullGapLift u τ d δ' i) (fun v _ v0 hv => (((full F₀ hF₀' i).1 v (by rw [R4]; linarith)).2 v0).contDiffWithinAt)
    have eu : {y : (LiftedData (ZMod γ) (ZMod b) × (ℝ × ℝ × ℝ × ℝ) × ℝ) × ℝ × ℝ | false = true → |y.2.2| ≤ Real.pi / 2} = univ := eq_univ_of_forall fun y h => by cases h
    rw [eu] at cN
    refine ⟨N, contDiffWithinAt_univ.mp cN, ?_⟩
    filter_upwards [(lim hF₀ (cF i)).eventually ev, eventually_mem_nhdsWithin] with y h1 hy z hz A h0 h1' h α K S B gap data hS hcut
    have hF := mem_closedBall_zero_iff.mp hy.1
    have en := (num y.1 hF z hz).1 i α K B gap data
    have g := goodF y.1 hF i
    obtain ⟨g1, g2, g3, g4⟩ := g.small
    obtain ⟨eB, eG⟩ := (full y.1 hF i).2 z hz α K B gap data
    have eS : S = cutLength τ (fullNumbers γ b d δ i y.1).1 := by
      rw [← en]
      exact cutLength_unique data.1 hS hcut
    have k := h1 B gap (fun sign x => fullInterpolant χ (fullNumbers γ b d δ i y.1).1 (fullNumbers γ b d δ i y.1).2.1 (fullNumbers γ b d δ i y.1).2.2.1 (fullNumbers γ b d δ i y.1).2.2.2 (Real.sqrt τ) (curry B) gap
      (h.outer h0 h1' i) sign (x.re, x.im)) (fun h => by cases h) g (fun v hv => eB v (by rw [R4]; linarith))
      (fun x l1 l2 _ => eG _ (by unfold physicalRadiusFlatDisplacement; change _ ≤ Real.sqrt (articlePregluingRadiusSq (x.re, x.im)); rw [esq, Real.sqrt_sq (norm_nonneg _)]; exact l1)
        (by unfold physicalRadiusFlatDisplacement; change Real.sqrt (articlePregluingRadiusSq (x.re, x.im)) ≤ _; rw [esq, Real.sqrt_sq (norm_nonneg _)]; exact l2))
      (fun sg hsg => ⟨_, fullTailHeight_isBridgeTail hc he hs hn hm g1 g2 g3 (g4.trans (by linarith)) hsg B, fullTailHeight_isBridgeTail hc he hs hn hm g1 g2 g3 g4 hsg B,
        fun x _ l2 _ => threeStage_inner s _ _ _ l2⟩)
    rw [← k, eS]
    simp only [nF, ← en]
    rfl
  · have hF₀' := mem_closedBall_zero_iff.mp hF₀
    let 𝔅 : LiftedData (ZMod γ) (ZMod b) × ℝ × ℝ → ℝ := fun y => halfMiddle r' u y.2
    have c𝔅 (v : ℝ × ℝ) (hv : ‖v‖ ≤ 4 * Real.sqrt τ) : ContDiffAt ℝ 6 𝔅 (referenceLift γ b d F₀, v) :=
      ((cmid v hv).comp (referenceLift γ b d F₀, v) contDiffAt_snd).of_le (by simp)
    obtain ⟨N, cN, ev⟩ := exists_neck_function hc he hs hn hm cψ ψ0 hL hψ (by simp) true s s1 (goodH F₀ hF₀' j) hv (fun _ => hφ) c𝔅
      (𝔊 := halfGapLift r' u τ d j) (fun v v1 v0 hv => ((half F₀ hF₀' j).1 v (v1 rfl) v0 hv).mono fun y hy => hy rfl)
    refine ⟨N, cN.mono fun y hy _ => hy, ?_⟩
    filter_upwards [(lim hF₀ (cH j)).eventually ev, eventually_mem_nhdsWithin] with y h1 hy z hz A r₃ h α K S B v data hS hcut
    have hF := mem_closedBall_zero_iff.mp hy.1
    have en := (num y.1 hF z hz).2 j α K B v data
    have g := goodH y.1 hF j
    obtain ⟨g1, g2, g3, g4⟩ := g.small
    obtain ⟨eB, eG⟩ := (half y.1 hF j).2 z hz α K B v data
    have eS : S = cutLength τ (halfNumbers' γ b d r j y.1).1 := by
      unfold halfNumbers'
      rw [← en]
      exact cutLength_unique data.1 hS hcut
    have k := h1 (uncurry B) (gapPlane v) (fun sign x => interpolant χ (halfNumbers' γ b d r j y.1).1 (halfNumbers' γ b d r j y.1).2.1 (halfNumbers' γ b d r j y.1).2.2.2 (Real.sqrt τ) B (gapPlane v)
      (h.outerData j) sign (x.re, x.im)) (fun _ => hy.2) g (fun w hw => eB w hw)
      (fun x l1 l2 re => eG _ ⟨re rfl, by rw [esq]; exact pow_le_pow_left₀ s.le l1 2, by rw [esq]; exact pow_le_pow_left₀ (norm_nonneg _) l2 2⟩)
      (fun sg hsg => ⟨_, tailHeight_isBridgeTail hc he hs hn hm g1 g2 g3 (g4.trans (by linarith)) hsg (uncurry B), tailHeight_isBridgeTail hc he hs hn hm g1 g2 g3 g4 hsg (uncurry B),
        fun x _ l2 _ => threeStage_inner s _ _ _ l2⟩)
    rw [← k, eS]
    simp only [nH, halfNumbers', ← en]
    rfl


end Steklov.Realization.Analytic
