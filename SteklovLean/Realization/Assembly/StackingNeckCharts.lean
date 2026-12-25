module

public import SteklovLean.Realization.Analytic.DoublingNeckEnds
public import SteklovLean.Realization.Assembly.StackingNecks

@[expose] public section

/-! # The operators of the half necks of the stackings are continuous in the parameter

After the identification of the lengths by `neckStretch` the placed half necks are given by local charts. Hence their operators
and the conormals at their ends are continuous in the operator norm on the fixed spaces of one neck. The parameter space is any
preconnected set. -/
noncomputable section
open Set Metric Filter Topology Function
open scoped ContDiff NNReal
namespace SteklovLean.Realization.Assembly
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.StackOuter
open Steklov.Realization.Analytic Jets Collar Holder Neck Interface
open SteklovLean.Realization.Finite.BridgeTail hiding jetOf
open SteklovLean.Realization.Finite.ForceBallField SteklovLean.Realization.Finite.InitialError
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
local instance localInstance_446f1810_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
variable {n : ℕ → ℕ} {m : ℕ}

/-- The edge condition of the plateau graphs of a half bridge. -/
def plateauEdge (τ : ℝ) (B : ℝ → ℝ → ℝ) (g : ℂ → ℝ) : Prop :=
  ∀ sign y : ℝ, Real.sqrt τ < |y| → |y| < 4 * Real.sqrt τ → edgeNeumann (fun x => uncurry B x + sign * gapPlane g x) y

/-- The half neck with the waist `a`, the slope `c`, the middle graph `B`, the half gap `g` and the length `S`. -/
abbrev bridgeNeck (τ : ℝ) (χ ψ : ℝ → ℝ) (a c : ℝ) (B : ℝ → ℝ → ℝ) (g : ℂ → ℝ) (outer : ℝ → ℝ × ℝ → ℝ) (S : ℝ) : ℝ × ℝ → ExteriorAmbient := stackingHalfNeck τ χ ψ S a c B g outer

/-- **The edge condition at both ends of the half necks of the stackings.** -/
theorem stacking_neck_edges {χ ψ : ℝ → ℝ} (h1 : ∀ x, -(1 / 2) ≤ x → ψ x = 1) {A r β : ℝ} (hr : 0 < r) (hβ : 0 < β) (hβ1 : β < 1) :
    ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ (a c : ℝ) (B : ℝ → ℝ → ℝ) (v : ℂ → ℝ), halfInnerData A r τ a c β B v → plateauEdge τ B v → ∀ outer : ℝ → ℝ × ℝ → ℝ,
      ∀ (S : ℝ) (_ : 0 < S), a * Real.cosh S = 5 / 2 * Real.sqrt τ → ∀ t : Icc (-S) S, |t.1| = S → HasNeckEdges a (bridgeNeck τ χ ψ a c B v outer S) t.1 := by
  let K₁ := max 1 A
  have hK1 : 1 ≤ K₁ := le_max_left _ _
  have hK₁ : 0 < K₁ := lt_of_lt_of_le one_pos hK1
  filter_upwards [eventually_gap_size hK₁, root_log_small (lt_min (inv_pos.mpr hK₁) (lt_min (show 0 < r / 4 by positivity) (show 0 < 1 / (100 * K₁) by positivity))), self_mem_nhdsWithin]
    with τ size small ht a c B v hdata hN outer S hS hcut t htS
  change 0 < τ at ht
  have hρ : 0 < Real.sqrt τ := Real.sqrt_pos.mpr ht
  obtain ⟨sm1, sm2⟩ := le_min_iff.mp small.1
  obtain ⟨sm2, sm3⟩ := le_min_iff.mp sm2
  obtain ⟨⟨k, t', mid⟩, hp, _, h2, h3, hgap, _⟩ := hdata
  have haK : a ≤ K₁ * τ := h2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) ht.le)
  have haρ : a ≤ Real.sqrt τ := by
    have e : K₁ * τ = K₁ * Real.sqrt τ * Real.sqrt τ := by rw [mul_assoc, Real.mul_self_sqrt ht.le]
    have e2 : K₁ * Real.sqrt τ ≤ 1 := (mul_le_mul_of_nonneg_left sm1 hK₁.le).trans_eq (mul_inv_cancel₀ hK₁.ne')
    nlinarith
  have hsz := size a c β v hp haK (h3.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hp.le)) (halfGapEstimate_mono (le_max_right _ _) hp hgap)
  refine half_neck_edges h1 hp haρ hS hcut hN (L := 5 * K₁) (fun y hy => ⟨?_, ?_⟩) ?_ t htS
  · have ny : ‖((0 : ℝ), y)‖ = 5 / 2 * Real.sqrt τ := by simp [Prod.norm_def, hy, hρ.le]
    have b := middleGraph_small (mid β hβ hβ1) hr (x := (0, y)) (by rw [mem_ball_zero_iff, ny]; linarith)
    rw [ny] at b
    refine b.trans ?_
    have : A * (5 / 2 * Real.sqrt τ) ≤ K₁ * (5 / 2 * Real.sqrt τ) := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
    have := mul_pos hK₁ hρ
    linarith
  · have ny : ‖(⟨0, y⟩ : ℂ)‖ = 5 / 2 * Real.sqrt τ := by
      rw [← hy, Complex.norm_def, Complex.normSq_mk, zero_mul, zero_add, Real.sqrt_mul_self_eq_abs]
    obtain ⟨g1, g2⟩ := hsz ⟨0, y⟩ ⟨⟨by change Real.sqrt τ ≤ _; rw [ny]; linarith, by change _ ≤ 4 * Real.sqrt τ; rw [ny]; linarith⟩, le_refl (0 : ℝ)⟩
    rw [ny] at g2
    rw [abs_of_nonneg (hp.le.trans g1)]
    nlinarith
  · have s : K₁ * Real.sqrt τ ≤ 1 / 100 := by
      refine (mul_le_mul_of_nonneg_left sm3 hK₁.le).trans_eq ?_
      field_simp
    have s2 : Real.sqrt τ ≤ K₁ * Real.sqrt τ := le_mul_of_one_le_left hρ.le hK1
    clear hN
    have q1 : (5 / 2 * Real.sqrt τ) ^ 2 ≤ (5 / 2 * (1 / 100)) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
    have q2 : (2 * (5 * K₁) * Real.sqrt τ) ^ 2 ≤ (10 * (1 / 100)) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
    norm_num at q1 q2 ⊢
    linarith

/-- The placement of the necks, as a function of the numbers of the neck and the point. -/
def neckPlace {i : ℕ} (j : Fin (stackingHeightSourceCount n i)) (y : NeckVector n i × ExteriorAmbient) : ExteriorAmbient :=
  halfPlaceLift (4 / 5) (.inl j) (y.1.1.2, recentreFrame y.1.1.1.1 y.2)

theorem neckPlace_smooth {i : ℕ} (j : Fin (stackingHeightSourceCount n i)) : ContDiff ℝ ∞ (neckPlace j) := by
  have h1 : ContDiff ℝ ∞ fun y : NeckVector n i × ExteriorAmbient => recentreFrame y.1.1.1.1 y.2 :=
    ContDiff.comp (g := fun z : (ℝ × ℝ) × ExteriorAmbient => recentreFrame z.1 z.2) (f := fun y : NeckVector n i × ExteriorAmbient => (y.1.1.1.1, y.2)) recentreFrame_joint
      ((contDiff_fst.comp (contDiff_fst.comp (contDiff_fst.comp contDiff_fst))).prodMk contDiff_snd)
  exact ContDiff.comp (g := halfPlaceLift (4 / 5) (.inl j)) (f := fun y : NeckVector n i × ExteriorAmbient => (y.1.1.2, recentreFrame y.1.1.1.1 y.2)) (halfPlaceLift_smooth _ _)
    ((contDiff_snd.comp (contDiff_fst.comp contDiff_fst)).prodMk h1)

theorem neckPlace_eq (W : ℝ × ℝ → ℝ × ℝ) (κ : ℝ) (v : (i : ℕ) → Fin (n i + 1) → Real.Angle) (q τ : ℝ) (i : ℕ) (j : Fin (stackingHeightSourceCount n i)) (z : StackingNormalizedHeightInput n m) (Y : ExteriorAmbient) :
    stackFrame (stackingPhysicalAngle n m v z i j) (heightCentre v q τ z i j).1 (heightCentre v q τ z i j).2 Y = neckPlace j (neckVector W κ v q τ i j z, Y) := by
  rw [stackFrame_recentre]
  have ang : ((Real.Angle.toReal (stackingPhysicalAngle n m v z i j) : ℝ) : Real.Angle) = ((heightAngle v z i j : ℝ) : Real.Angle) := Real.Angle.coe_toReal _
  change articleAnnulusAzimuthRotation _ _ = articleAnnulusAzimuthRotation _ (articleAnnulusAzimuthRotation _ _)
  rw [ang]
  congr 1
  rw [Real.Angle.toReal_zero]
  ext i
  fin_cases i <;> simp [articleAnnulusAzimuthRotation] <;> rfl

/-- The length of the neck of the bridge `(i, j)`. -/
def heightLength (v : (i : ℕ) → Fin (n i + 1) → Real.Angle) (q τ : ℝ) (i : ℕ) (j : Fin (stackingHeightSourceCount n i)) (z : StackingNormalizedHeightInput n m) : ℝ := cutLength τ (stackingPhysicalWaist n m v q τ z i j)

/-- `Y` is the placed half neck of the bridge `(i, j)` for some choice of the middle graph and of the outer sheets. -/
def IsStackNeck (W : ℝ × ℝ → ℝ × ℝ) (χ ψ : ℝ → ℝ) (κ' d r₀ A β : ℝ) (v : (i : ℕ) → Fin (n i + 1) → Real.Angle) (q τ : ℝ) (z : StackingNormalizedHeightInput n m) (i : ℕ) (j : Fin (stackingHeightSourceCount n i)) (Y : ℝ × ℝ → ExteriorAmbient) : Prop :=
  ∃ (B : ℝ → ℝ → ℝ) (outer : ℝ → ℝ × ℝ → ℝ), bridgeGraph W κ' d r₀ A β v q τ z i j B ∧ plateauEdge τ B (heightGap W v q τ z i j) ∧
    Y = fun p => stackFrame (stackingPhysicalAngle n m v z i j) (heightCentre v q τ z i j).1 (heightCentre v q τ z i j).2 (heightNeck W χ ψ v q τ z i j B outer p)

/-- The estimates of the half necks at one `τ`: the comparison with the catenoid and the edge condition. -/
def NeckEstimates (χ ψ : ℝ → ℝ) (C A r₀ β τ : ℝ) : Prop :=
  5 / 2 * |C| * Real.sqrt τ ≤ 1 / 4 ∧ ∀ (a c : ℝ) (B : ℝ → ℝ → ℝ) (g : ℂ → ℝ), halfInnerData A r₀ τ a c β B g → ∀ (outer : ℝ → ℝ × ℝ → ℝ) (S : ℝ), 0 < S → a * Real.cosh S = 5 / 2 * Real.sqrt τ →
    NeckPieceComparison true χ ψ S a (articleBridgeMiddleGraphTraceFreeCoefficient B) 0 c β (Real.sqrt τ) C (uncurry B)
      (fun sign x => interpolant χ a (articleBridgeMiddleGraphTraceFreeCoefficient B) c (Real.sqrt τ) B (gapPlane g) outer sign (x.re, x.im)) ∧
    (plateauEdge τ B g → ∀ t : Icc (-S) S, |t.1| = S → HasNeckEdges a (bridgeNeck τ χ ψ a c B g outer S) t.1)

theorem exists_neckEstimates {χ : ℝ → ℝ} (hc : ContDiff ℝ ∞ χ) (he : ∀ x, χ (-x) = χ x) (hs : tsupport χ ⊆ Ioo (-1) 1) (hn : ∀ x, 0 ≤ χ x) (hm : 0 < forceMass χ)
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (h0 : ∀ x ≤ -1, ψ x = 0) (h1 : ∀ x, -(1 / 2) ≤ x → ψ x = 1) {M : ℝ} (hM : ∀ j ≤ 3, ∀ x, ‖iteratedFDeriv ℝ j ψ x‖ ≤ M)
    {A r₀ β : ℝ} (hr : 0 < r₀) (hβ : 0 < β) (hβ1 : β < 1) : ∃ C : ℝ, ∀ᶠ τ : ℝ in 𝓝[>] 0, NeckEstimates χ ψ C A r₀ β τ := by
  obtain ⟨C, hC, main⟩ := stacking_neck_pieces hc he hs hn hm hψ h0 h1 hM (A := A) hr hβ hβ1
  refine ⟨C, ?_⟩
  filter_upwards [main, stacking_neck_edges (χ := χ) h1 (A := A) hr hβ hβ1, root_log_small (show 0 < 1 / (10 * (C + 1)) by positivity)] with τ main edges small
  refine ⟨?_, fun a c B g data outer S hS hcut => ⟨main a c B g data outer S hS hcut, fun hN => edges a c B g data hN outer S hS hcut⟩⟩
  have h := small.1
  rw [le_div_iff₀ (by positivity)] at h
  rw [abs_of_nonneg hC]
  nlinarith [Real.sqrt_nonneg τ]

/-- The point `|x| ≤ S₀` goes to a point of the neck of length `S`. -/
theorem stretch_mem {S₀ S x : ℝ} (h0 : 2 < S₀) (str : ∀ x y : ℝ, |neckStretch S₀ S x - neckStretch S₀ S y - (x - y)| ≤ 1 / 2 * |x - y|) (hx : |x| ≤ S₀) : |neckStretch S₀ S x| ≤ S := by
  have mono {x y : ℝ} (h : x ≤ y) : neckStretch S₀ S x ≤ neckStretch S₀ S y := by
    have := (abs_le.mp (str y x)).1
    rw [abs_of_nonneg (sub_nonneg.mpr h)] at this
    linarith
  have r1 := neckStretch_right h0 S
  have r2 : neckStretch S₀ S (-S₀) = -S := by rw [neckStretch_neg, r1]
  have h := abs_le.mp hx
  exact abs_le.mpr ⟨r2.symm.le.trans (mono h.1), (mono h.2).trans r1.le⟩

section family
variable {W : ℝ × ℝ → ℝ × ℝ} {χ ψ : ℝ → ℝ} {κ κ' d r₀ A β q τ C : ℝ} {v : (i : ℕ) → Fin (n i + 1) → Real.Angle} {X : Type} [TopologicalSpace X] {s : Set X} {z : X → StackingNormalizedHeightInput n m}
  {i : ℕ} {j : Fin (stackingHeightSourceCount n i)}

theorem heightLength_continuousOn (nc : NecksContinuous W χ ψ κ κ' d r₀ A β v q τ s z i j) : ContinuousOn (fun x => heightLength v q τ i j (z x)) s :=
  continuous_snd.comp_continuousOn (continuous_snd.comp_continuousOn nc.1)

/-- **The placed half necks of the stackings, after the identification of the lengths, are given by local charts.** -/
theorem stacking_neck_local_chart (est : NeckEstimates χ ψ C A r₀ β τ) (nc : NecksContinuous W χ ψ κ κ' d r₀ A β v q τ s z i j) {S₀ : ℝ} (hS₀ : 2 < S₀) {x₀ : X} (hx₀ : x₀ ∈ s)
    (str : ∀ x y : ℝ, |neckStretch S₀ (heightLength v q τ i j (z x₀)) x - neckStretch S₀ (heightLength v q τ i j (z x₀)) y - (x - y)| ≤ 1 / 2 * |x - y|)
    {Y : X → ℝ × ℝ → ExteriorAmbient} (hY : ∀ x ∈ s, IsStackNeck W χ ψ κ' d r₀ A β v q τ (z x) i j (Y x)) {q₀ : ℝ × ℝ} (h1 : |q₀.1| ≤ S₀) (h2 : q₀.2 ∈ HalfAngle) :
    ∃ 𝒳, IsLocalChart (𝓝[s] x₀) (fun x => (neckVector W κ v q τ i j (z x), heightLength v q τ i j (z x))) x₀ {q | q.2 ∈ HalfAngle} (fun x p => Y x (neckStretch S₀ (heightLength v q τ i j (z x)) p.1, p.2)) q₀ 𝒳 := by
  set p : ℝ × ℝ := (neckStretch S₀ (heightLength v q τ i j (z x₀)) q₀.1, q₀.2) with hp
  have p1 : |p.1| ≤ heightLength v q τ i j (z x₀) := stretch_mem hS₀ str h1
  have p2 : |p.2| ≤ Real.pi / 2 := abs_le.mpr h2
  obtain ⟨-, num, loc⟩ := id nc
  obtain ⟨N₀, cN₀, ev⟩ := loc x₀ hx₀ p p2 (lt_of_le_of_lt p1 (lt_add_of_pos_right _ (by norm_num)))
  have cP : ContDiffWithinAt ℝ 3 (fun y : NeckVector n i × ℝ × ℝ => neckPlace j (y.1, N₀ y)) {y | |y.2.2| ≤ Real.pi / 2} (neckVector W κ v q τ i j (z x₀), p) :=
    ContDiffAt.comp_contDiffWithinAt (neckVector W κ v q τ i j (z x₀), p) (g := neckPlace j) (f := fun y : NeckVector n i × ℝ × ℝ => (y.1, N₀ y)) ((neckPlace_smooth j).contDiffAt.of_le (WithTop.coe_le_coe.mpr (le_top : (3 : ℕ∞) ≤ ⊤)))
      (contDiffWithinAt_fst.prodMk (cN₀.of_le (by norm_num)))
  obtain ⟨N, cN, eN⟩ := strip_extension (by positivity : 0 < Real.pi / 2) (x₀ := (neckVector W κ v q τ i j (z x₀), p)) p2 cP
  have ev' : ∀ᶠ y : X × ℝ × ℝ in 𝓝[s] x₀ ×ˢ 𝓝[{q | q.2 ∈ HalfAngle}] p, Y y.1 y.2 = N (neckVector W κ v q τ i j (z y.1), y.2) := by
    rw [nhdsWithin_prod_eq] at ev
    have e : {v : ℝ × ℝ | |v.2| ≤ Real.pi / 2} = {q | q.2 ∈ HalfAngle} := Set.ext fun v => abs_le (a := v.2) (b := Real.pi / 2)
    rw [e] at ev
    filter_upwards [ev, tendsto_fst.eventually (self_mem_nhdsWithin (s := s) (a := x₀)), tendsto_snd.eventually (self_mem_nhdsWithin (s := {q : ℝ × ℝ | q.2 ∈ HalfAngle}) (a := p))] with y hy hys hyA
    obtain ⟨B, outer, hB, -, eY⟩ := hY y.1 hys
    rw [eY, eN _ (show |y.2.2| ≤ Real.pi / 2 from abs_le.mpr hyA), ← hy B outer hB]
    exact neckPlace_eq W κ v q τ i j (z y.1) _
  obtain ⟨B, outer, hB, -, eY⟩ := hY x₀ hx₀
  obtain ⟨ha, hS, hcut⟩ := num x₀ hx₀
  have cmp := (est.2 _ _ B _ hB.2 outer _ hS hcut).1
  let Q := stackFrame (stackingPhysicalAngle n m v (z x₀) i j) (heightCentre v q τ (z x₀) i j).1 (heightCentre v q τ (z x₀) i j).2
  have sl : ContDiffAt ℝ 3 (fun q' => N (neckVector W κ v q τ i j (z x₀), q')) p := ContDiffAt.comp p (g := N) cN (contDiffAt_const.prodMk contDiffAt_id)
  have imm := neck_immersion cmp ha hS hcut est.1 (q₀ := p) p1 (p2.trans (by linarith [Real.pi_lt_d2])) (fun _ => p2) (𝒳 := fun q' => Q.symm (N (neckVector W κ v q τ i j (z x₀), q') - 0))
    (Q.symm.contDiff.contDiffAt.comp p (sl.sub contDiffAt_const)) (by
      have t : Tendsto (fun q' : ℝ × ℝ => (x₀, q')) (𝓝[openNeck true (heightLength v q τ i j (z x₀))] p) (𝓝[s] x₀ ×ˢ 𝓝[{q | q.2 ∈ HalfAngle}] p) :=
        (tendsto_const_within hx₀ _).prodMk (tendsto_id'.mpr (nhdsWithin_mono p fun q' (hq : q' ∈ openNeck true _) => (abs_le.mp (hq.2 rfl).le : q'.2 ∈ Icc (-(Real.pi / 2)) (Real.pi / 2))))
      filter_upwards [t.eventually ev'] with q' hq
      rw [← hq, eY]
      change Q.symm (Q _ - 0) = _
      rw [sub_zero, LinearIsometryEquiv.symm_apply_apply]
      rfl)
  obtain ⟨g1, g2⟩ := placed_conditions 0 Q (half_placement Q) imm
  have lc : IsLocalChart (𝓝[s] x₀) (fun x => neckVector W κ v q τ i j (z x)) x₀ {q | q.2 ∈ HalfAngle} Y p N := ⟨cN, g1, g2, ev'⟩
  exact lc.stretch (S₀ := S₀) (len := fun x => heightLength v q τ i j (z x)) (heightLength_continuousOn nc x₀ hx₀) str

/-- **The operators of the half necks of the stackings are continuous in the parameter.** -/
theorem stacking_half_neck_continuous {α : ℝ≥0} (ha : 0 < (α : ℝ)) (ha1 : (α : ℝ) ≤ 1) (pre : IsPreconnected s) {x₁ : X} (hx₁ : x₁ ∈ s) (est : NeckEstimates χ ψ C A r₀ β τ) (nc : NecksContinuous W χ ψ κ κ' d r₀ A β v q τ s z i j)
    {S₀ : ℝ} (h2 : 2 < S₀) (hS : 0 < S₀) (str : ∀ x ∈ s, ∀ a b : ℝ, |neckStretch S₀ (heightLength v q τ i j (z x)) a - neckStretch S₀ (heightLength v q τ i j (z x)) b - (a - b)| ≤ 1 / 2 * |a - b|)
    {Y : X → ℝ × ℝ → ExteriorAmbient} (hY : ∀ x ∈ s, IsStackNeck W χ ψ κ' d r₀ A β v q τ (z x) i j (Y x)) :
    let w := fun x (p : HalfAngularCylinder S₀) => neckWeight S₀ (stackingPhysicalWaist n m v q τ (z x) i j) (heightLength v q τ i j (z x)) p.1
    let Z := fun x (p : ℝ × ℝ) => Y x (neckStretch S₀ (heightLength v q τ i j (z x)) p.1, p.2)
    ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (r : E →L[ℝ] NeckC2HolderJet hS.le α), ‖r‖ ≤ 1 → ∀ T₀ : E →L[ℝ] HalfAngularSource S₀ α, IsHalfNeckOperator hS r (w x₁) (Z x₁) T₀ →
      ∃ T : X → E →L[ℝ] HalfAngularSource S₀ α, T x₁ = T₀ ∧ ContinuousOn T s ∧ ∀ x ∈ s, IsHalfNeckOperator hS r (w x) (Z x) (T x) := by
  have hα : 0 < α := by exact_mod_cast ha
  have hα1 : α ≤ 1 := by exact_mod_cast ha1
  intro w Z E _ _ r' hr T₀ hT₀
  obtain ⟨Wt, cW, W1, W2⟩ := neck_weights (α := α) (X := HalfAngularCylinder S₀) (S := S₀) (π := fun p => p.1.1) hα hα1 (fun p => p.1.2) (fun p q => le_max_left (dist p.1 q.1) (dist p.2 q.2)) S₀
  have cv : ContinuousOn (fun x => (stackingPhysicalWaist n m v q τ (z x) i j, heightLength v q τ i j (z x))) s :=
    (continuous_fst.comp_continuousOn (continuous_fst.comp_continuousOn (continuous_snd.comp_continuousOn nc.1))).prodMk (heightLength_continuousOn nc)
  have eW (x) : values (Wt (stackingPhysicalWaist n m v q τ (z x) i j, heightLength v q τ i j (z x))) = w x := funext fun p => W1 _ p
  obtain ⟨w', hw'⟩ := W2 (stackingPhysicalWaist n m v q τ (z x₁) i j, heightLength v q τ i j (z x₁)) (nc.2.1 x₁ hx₁).1
  obtain ⟨T, t0, t1, t2⟩ := exists_continuous_half_neck hS (r := r') hr ha ha1 pre (nc.1.prodMk (heightLength_continuousOn nc)) (X := Z)
    (fun x₀ hx₀ p hp => by
      obtain ⟨𝒳, h𝒳⟩ := stacking_neck_local_chart est nc h2 hx₀ (str x₀ hx₀) hY (abs_le.mpr hp.1) hp.2
      exact ⟨𝒳, h𝒳.mono_set fun _ (h : _ ∈ Icc (-S₀) S₀ ×ˢ HalfAngle) => h.2⟩) (cW.comp_continuousOn cv) hx₁ hw' (T₁ := T₀) (by
      change IsHalfNeckOperator hS r' (values (Wt _)) _ _
      rw [eW]; exact hT₀)
  refine ⟨T, t0, t1, fun x hx => ?_⟩
  have := t2 x hx
  change IsHalfNeckOperator hS r' (values (Wt _)) _ _ at this
  rwa [eW] at this

/-- **The half necks of the stackings satisfy the condition at the edges at both ends.** -/
theorem stacking_half_cutEnds (est : NeckEstimates χ ψ C A r₀ β τ) (nc : NecksContinuous W χ ψ κ κ' d r₀ A β v q τ s z i j) {x : X} (hx : x ∈ s) {Y : ℝ × ℝ → ExteriorAmbient} (hY : IsStackNeck W χ ψ κ' d r₀ A β v q τ (z x) i j Y)
    {S₀ : ℝ} (h2 : 2 < S₀) (hS₀ : 0 < S₀) (right : Bool) : CutEndsEdge (cutShift (cylinderEndpoint hS₀ right).1 fun p => Y (neckStretch S₀ (heightLength v q τ i j (z x)) p.1, p.2)) := by
  obtain ⟨B, outer, hB, hN, rfl⟩ := hY
  obtain ⟨ha, hS, hcut⟩ := nc.2.1 x hx
  have key := (est.2 _ _ B _ hB.2 outer _ hS hcut).2 hN (cylinderEndpoint hS right) (by cases right <;> simp [cylinderEndpoint, abs_of_pos hS])
  have et : (cylinderEndpoint hS right).1 = if right then cutLength τ (stackingPhysicalWaist n m v q τ (z x) i j) else -cutLength τ (stackingPhysicalWaist n m v q τ (z x) i j) := by cases right <;> rfl
  refine HasNeckEdges.cutEnds ha key (stackFrame (stackingPhysicalAngle n m v (z x) i j) (heightCentre v q τ (z x) i j).1 (heightCentre v q τ (z x) i j).2) fun φ => ?_
  filter_upwards [stretch_near_end (S := heightLength v q τ i j (z x)) h2 right hS₀ φ] with p hp
  rw [hp, et, zero_add]
  rfl

/-- **The conormals at the ends of the half necks of the stackings are continuous in the parameter.** -/
theorem stacking_half_end_continuous (hτ : 0 < τ) {α : ℝ≥0} (ha : 0 < (α : ℝ)) (ha1 : (α : ℝ) ≤ 1) (pre : IsPreconnected s) {x₁ : X} (hx₁ : x₁ ∈ s) (est : NeckEstimates χ ψ C A r₀ β τ) (nc : NecksContinuous W χ ψ κ κ' d r₀ A β v q τ s z i j)
    {S₀ : ℝ} (h2 : 2 < S₀) (hS : 0 < S₀) (right : Bool) (str : ∀ x ∈ s, ∀ a b : ℝ, |neckStretch S₀ (heightLength v q τ i j (z x)) a - neckStretch S₀ (heightLength v q τ i j (z x)) b - (a - b)| ≤ 1 / 2 * |a - b|)
    {Y : X → ℝ × ℝ → ExteriorAmbient} (hY : ∀ x ∈ s, IsStackNeck W χ ψ κ' d r₀ A β v q τ (z x) i j (Y x)) :
    let Z := fun x (p : ℝ × ℝ) => Y x (neckStretch S₀ (heightLength v q τ i j (z x)) p.1, p.2)
    let t := cylinderEndpoint hS right
    let c := 5 / 2 * Real.sqrt τ
    ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {r : E →L[ℝ] NeckC2HolderJet hS.le α} {PV : E →ₗ[ℝ] HalfNeumannC2Jet α} {QV : E →ₗ[ℝ] HalfNeumannC1Jet α}, HalfTraceMaps hS r t PV QV →
    ∀ T₀ : E →L[ℝ] HalfNeumannC1Jet α, IsHalfNeckTrace hS r t c (Z x₁) T₀ →
      ∃ T : X → E →L[ℝ] HalfNeumannC1Jet α, T x₁ = T₀ ∧ ContinuousOn T s ∧ ∀ x ∈ s, IsHalfNeckTrace hS r t c (Z x) (T x) := by
  intro Z t c E _ _ r' PV QV tr T₀ hT₀
  have ht : |t.1| ≤ S₀ := abs_le.mpr t.2
  have c0 : c ≠ 0 := by have := Real.sqrt_pos.mpr hτ; positivity
  exact exists_continuous_half_neck_trace hS ha ha1 t tr pre (nc.1.prodMk (heightLength_continuousOn nc)) (fun x hx => stacking_half_cutEnds est nc hx (hY x hx) h2 hS right)
    (fun x₀ hx₀ φ hφ => stacking_neck_local_chart est nc h2 hx₀ (str x₀ hx₀) hY (q₀ := (t.1, φ)) ht hφ) (c := fun _ => c) continuousOn_const hx₁ c0 hT₀
end family


end SteklovLean.Realization.Assembly
