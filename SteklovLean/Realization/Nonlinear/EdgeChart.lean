module

public import SteklovLean.Realization.Nonlinear.GraphTransfer
public import SteklovLean.Realization.Nonlinear.HalfNeckCharts

@[expose] public section

/-! **lem:nonlinear, first assertion: charts with edge.** `EdgeChart M D w r Y x`: near `x` the chart `Y` maps the convex set `D` into `M` and extends to a `C²` map with derivative at least `r`, and over a point of the sphere the derivative along `w` is a
nonzero multiple of the position vector. `EdgeChart.free_boundary`: the auxiliary graph of a height with `∂_w u = 0` there has the exact exterior free boundary. `half_neck_edgeChart`: the half necks, for all small scales. -/
noncomputable section
open Set Metric Filter
open scoped ContDiff Topology
namespace Steklov.Realization.Nonlinear
open Analytic Analytic.Jets Analytic.Neck
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.ScaledHolder SteklovLean.Realization.Finite.BridgeCurvature SteklovLean.Realization.Finite.StackOuter
open SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.BridgeTail SteklovLean.Realization.Finite.InitialError
open SteklovLean.Realization.Finite.AnnulusGraph SteklovLean.Realization.Finite.FreeBoundary
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option autoImplicit false
local notation "Phase" => ExteriorAmbient × ExteriorAmbient
local notation "Ω" => articleSectionTwoAuxiliaryAmbientOmega

/-- `E` is a `C²` extension of the chart `Y` near `x`, with derivative at least `r`, radial along `w` over the sphere. -/
structure IsEdgeExtension (D : Set (ℝ × ℝ)) (w : ℝ × ℝ) (r : ℝ) (Y : ℝ × ℝ → ExteriorAmbient) (x : ℝ × ℝ) (E : ℝ × ℝ → ExteriorAmbient) : Prop where
  smooth : ContDiffAt ℝ 2 E x
  eq : Y =ᶠ[𝓝[D] x] E
  lower : ∀ v, r * ‖v‖ ≤ ‖fderiv ℝ E x v‖
  radial : ‖E x‖ = 1 → ∃ l : ℝ, l ≠ 0 ∧ fderiv ℝ E x w = l • E x

/-- The chart `Y` near the point `x` of the domain `D`, with values in `M`. -/
structure EdgeChart (M : Set ExteriorAmbient) (D : Set (ℝ × ℝ)) (w : ℝ × ℝ) (r : ℝ) (Y : ℝ × ℝ → ExteriorAmbient) (x : ℝ × ℝ) : Prop where
  mem : x ∈ D
  into : ∀ᶠ y in 𝓝[D] x, Y y ∈ M
  extends_ : ∃ E, IsEdgeExtension D w r Y x E

theorem EdgeChart.mono {M M' : Set ExteriorAmbient} {D : Set (ℝ × ℝ)} {w : ℝ × ℝ} {r : ℝ} {Y : ℝ × ℝ → ExteriorAmbient} {x : ℝ × ℝ} (h : EdgeChart M D w r Y x) (s : M ⊆ M') : EdgeChart M' D w r Y x :=
  ⟨h.mem, h.into.mono fun _ h => s h, h.extends_⟩

/-- Charts are placed by linear isometries. -/
theorem EdgeChart.place {M : Set ExteriorAmbient} {D : Set (ℝ × ℝ)} {w : ℝ × ℝ} {r : ℝ} {Y : ℝ × ℝ → ExteriorAmbient} {x : ℝ × ℝ} (h : EdgeChart M D w r Y x) (Q : ExteriorAmbient ≃ₗᵢ[ℝ] ExteriorAmbient) :
    EdgeChart (Q '' M) D w r (fun y => Q (Y y)) x := by
  obtain ⟨E, a, b, c, d⟩ := h.extends_
  have e : fderiv ℝ (fun y => Q (E y)) x = Q.toContinuousLinearEquiv.toContinuousLinearMap.comp (fderiv ℝ E x) :=
    (Q.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp x (a.differentiableAt (by norm_num)).hasFDerivAt).fderiv
  refine ⟨h.mem, h.into.mono fun _ h => mem_image_of_mem _ h, fun y => Q (E y), Q.toContinuousLinearEquiv.contDiff.contDiffAt.comp x a, b.mono fun _ h => congrArg Q h, fun v => ?_, fun n => ?_⟩
  · rw [e]
    change _ ≤ ‖Q (fderiv ℝ E x v)‖
    rw [Q.norm_map]; exact c v
  · obtain ⟨l, l0, hl⟩ := d (by rwa [Q.norm_map] at n)
    refine ⟨l, l0, ?_⟩
    rw [e]
    change Q (fderiv ℝ E x w) = _
    rw [hl, Q.map_smul]

/-- **The exact exterior free boundary in a chart with edge.** For a height `u` with `|u| ≤ cτ`, `|du| ≤ c r`, the auxiliary graph is immersed, exterior over the exterior points, stays on the sphere over its points, and if `∂_w u = 0` there it is
orthogonal to the sphere: the derivative in the direction `ν` with `dE(ν) = -E` is a positive multiple of `-Γ`. -/
theorem EdgeChart.free_boundary {M : Set ExteriorAmbient} {τ c : ℝ} (aux : auxiliaryGraphs M τ c) (hc : 0 ≤ c) {η : ℝ} {V : Set Phase} {β : Phase × ℝ → Phase} (fl : auxiliaryFlow η V β) (hβ : ContDiffOn ℝ ∞ β (V ×ˢ ball (0 : ℝ) η))
    (hV : ∀ x n : ExteriorAmbient, 1 ≤ ‖x‖ → ‖n‖ = 1 → (x, (Ω x)⁻¹ • n) ∈ V) (ext : ∀ X ∈ M, 1 ≤ ‖X‖) {D : Set (ℝ × ℝ)} (cv : Convex ℝ D) (fat : (interior D).Nonempty) {w : ℝ × ℝ} {r : ℝ} (hr : 0 < r) {Y : ℝ × ℝ → ExteriorAmbient} {x : ℝ × ℝ}
    (h : EdgeChart M D w r Y x) {s : ℝ} (hs : |s| = 1) {u : ℝ × ℝ → ℝ} {u' : ℝ × ℝ →L[ℝ] ℝ} (du : HasFDerivWithinAt u u' D x) (sl : ∀ v, |u' v| ≤ c * r * ‖v‖) (h1 : |u x| < η) (h2 : |u x| ≤ c * τ) :
    ∃ E, IsEdgeExtension D w r Y x E ∧
      let Γ := auxiliaryChartGraph β E (fun z => s • unitCross (fderiv ℝ E z)) u
      ∃ G' : ℝ × ℝ →L[ℝ] ExteriorAmbient, HasFDerivWithinAt Γ G' D x ∧ Function.Injective G' ∧ (1 < ‖Y x‖ → 1 < ‖Γ x‖) ∧
        (‖Y x‖ = 1 → ‖Γ x‖ = 1 ∧ ∃ ν : ℝ × ℝ, fderiv ℝ E x ν = -E x ∧ (u' w = 0 → ∃ l : ℝ, |l| ≤ 1 / 2 ∧ G' ν = (1 - l) • -Γ x)) := by
  obtain ⟨E, hE⟩ := h.extends_
  have e0 : Y x = E x := hE.eq.self_of_nhdsWithin h.mem
  have inj : Function.Injective (fderiv ℝ E x) := by
    refine (injective_iff_map_eq_zero _).mpr fun v hv => ?_
    have := hE.lower v
    rw [hv, norm_zero] at this
    exact norm_le_zero_iff.mp (by by_contra q; push Not at q; linarith [mul_pos hr q])
  have into : ∀ᶠ y in 𝓝[D] x, E y ∈ M := by filter_upwards [h.into, hE.eq] with y a b; rwa [← b]
  have x1 : 1 ≤ ‖E x‖ := ext _ (into.self_of_nhdsWithin h.mem)
  have un : ‖s • unitCross (fderiv ℝ E x)‖ = 1 := by rw [norm_smul, Real.norm_eq_abs, hs, one_mul, unitCross_norm inj]
  obtain ⟨G', a1, a2, a3, a4⟩ := aux.transfer fl hβ hE.smooth inj cv fat h.mem into hs du (hV _ _ x1 un)
    (fun v => (sl v).trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hE.lower v) hc)) h1 h2
  refine ⟨E, hE, G', a1, a2, by rw [e0]; exact a3, fun n => ?_⟩
  rw [e0] at n
  obtain ⟨b1, ν, b2, b3⟩ := a4 n
  obtain ⟨l, l0, hl⟩ := hE.radial n
  exact ⟨b1, ν, b2, fun hu => b3 (neumann_direction inj l0 hl b2 hu)⟩

/-- The hypotheses on the data of one half neck, as they are provided by the constructions. -/
structure HalfNeckInput (χ : ℝ → ℝ) (α K r₀ t : ℝ) (D : StackHalfBridge) (s η S : ℝ) (B' : ℝ × ℝ → ℝ) (v : ℂ → ℝ) : Prop where
  cutoff : D.χ = χ
  valid : D.valid (Real.sqrt t)
  regular : heightsRegular D (Real.sqrt t)
  middleNeumann : ∀ y, |y| < 4 * Real.sqrt t → DifferentiableAt ℝ (Function.uncurry D.B) (0, y) ∧ fderiv ℝ (Function.uncurry D.B) (0, y) (1, 0) = 0
  collarNeumann : ∀ d y : ℝ, |d| = 1 → D.a * (Real.cosh 1 + 1) < |y| → |y| < 4 * Real.sqrt t → edgeNeumann (D.collar (Real.sqrt t) d) y
  waist : D.a ≤ K * t
  slope : |(0 : ℝ)| + |D.c| ≤ K * D.a
  middle : EqOn (Function.uncurry D.B) B' (closedBall 0 (4 * Real.sqrt t))
  graph : MiddleGraph true α K r₀ D.k s η B'
  gapMem : MemScaledHolder (matchingRing true (Real.sqrt t)) 4 α (Real.sqrt t)
    (fun x => v x - (articleCatenoidLogTail D.a ‖x‖ + sphericalTail true D.a x + ((0 : ℝ) * x.re + D.c * x.im)))
  gapNorm : scaledHolderNorm (matchingRing true (Real.sqrt t)) 4 α (Real.sqrt t)
    (fun x => v x - (articleCatenoidLogTail D.a ‖x‖ + sphericalTail true D.a x + ((0 : ℝ) * x.re + D.c * x.im))) ≤ K * (D.a * |Real.log t| ^ 2 * t)
  collar : ∀ sign : ℝ, |sign| = 1 → ∀ F : ℂ → ℝ, IsBridgeTail true χ (Real.sqrt t) D.a D.k (0 : ℝ) D.c sign B' F → IsBridgeTail true χ (Real.sqrt t / 2) D.a D.k (0 : ℝ) D.c sign B' F →
    ∀ x : ℂ, Real.sqrt t / 2 ≤ ‖x‖ → ‖x‖ ≤ 3 * Real.sqrt t → (true = true → 0 < x.re) →
      D.collar (Real.sqrt t) sign (x.re, x.im) = physicalPregluingBlend (Real.sqrt t) (2 * Real.sqrt t) F (fun x => pull B' x + sign * v x) x
  pos : 0 < S
  cut : D.a * Real.cosh S = 5 / 2 * Real.sqrt t

/-- Over the open strip the half neck is strictly outside the ball. -/
theorem half_neck_strict {D : StackHalfBridge} {ρ S : ℝ} (hv : D.valid ρ) (hρ1 : 4 * ρ < 1) (hS : 4 ≤ S) (hcut : D.a * Real.cosh S = 5 / 2 * ρ) (ψ : ℝ → ℝ) {x : ℝ × ℝ} (h2 : |x.2| < Real.pi / 2)
    (ring : S - 1 < |x.1| → ‖ringC D.a (x + endShift true D.χ ψ S D.a D.k 0 D.c x)‖ ≤ 3 * ρ) (I : ℝ → ℂ → ℝ) : 1 < ‖neckPiece true D.χ ψ S D.a D.k 0 D.c (Function.uncurry D.B) I x‖ := by
  obtain ⟨⟨c1, c2, c3, c4, c5⟩, ⟨d1, d2, d3, d4⟩, _, _⟩ := hv
  unfold neckPiece
  split_ifs with q
  · have hk : D.a * (10 + |D.k| / 4) ≤ 1 / 2 := by nlinarith [mul_nonneg d1.le (abs_nonneg D.k)]
    have := mul_le_mul_of_nonneg_left (cosh_before_cut hS q) d1.le
    have ch : D.a ≤ D.a * (Real.cosh 1 + 1) := le_mul_of_one_le_right d1.le (by linarith [Real.cosh_pos 1])
    exact forced_exterior c1 c2 c3 c4 c5 d1 hk (d3.trans (by norm_num)) D.B (by nlinarith) h2
  · have b := ring (not_le.mp q)
    set z := ringC D.a (x + endShift true D.χ ψ S D.a D.k 0 D.c x) with hz
    let Y := BridgeCurvature.vec z.re z.im (I (SignType.sign x.1) z)
    have Y0 : Y.ofLp 0 = z.re := by simp [Y, BridgeCurvature.vec]
    have e : (x + endShift true D.χ ψ S D.a D.k 0 D.c x).2 = x.2 := add_zero x.2
    have re0 : 0 < z.re := by
      change 0 < D.a * (Real.cosh _ * Real.cos (x + endShift true D.χ ψ S D.a D.k 0 D.c x).2)
      rw [e]
      exact mul_pos d1 (mul_pos (Real.cosh_pos _) (Real.cos_pos_of_mem_Ioo (abs_lt.mp h2)))
    have den : 0 < sphereChartDenom Y := by
      have := (Complex.re_le_norm z).trans b
      rw [sphereChartDenom, Y0]
      nlinarith [sq_nonneg ‖Y‖, norm_nonneg z]
    have n := sphereChart_norm_sq_sub_one Y den.ne'
    rw [Y0] at n
    have p : 0 < 2 * z.re / sphereChartDenom Y := by positivity
    change 1 < ‖sphereChart Y‖
    by_contra h
    nlinarith [norm_nonneg (sphereChart Y), not_lt.mp h]

/-- The closed half neck. -/
def halfBox (S : ℝ) : Set (ℝ × ℝ) := {x | |x.1| ≤ S ∧ |x.2| ≤ Real.pi / 2}

theorem halfBox_convex (S : ℝ) : Convex ℝ (halfBox S) := by
  have e : halfBox S = Icc (-S) S ×ˢ Icc (-(Real.pi / 2)) (Real.pi / 2) := by ext x; simp only [halfBox, mem_setOf_eq, abs_le, mem_prod, mem_Icc]
  rw [e]; exact (convex_Icc _ _).prod (convex_Icc _ _)

theorem halfBox_fat {S : ℝ} (hS : 0 < S) : (interior (halfBox S)).Nonempty := by
  refine ⟨(0, 0), mem_interior.mpr ⟨{x | |x.1| < S ∧ |x.2| < Real.pi / 2}, fun x hx => ⟨hx.1.le, hx.2.le⟩, ?_, by simp [hS, Real.pi_pos]⟩⟩
  exact (isOpen_lt (f := fun y : ℝ × ℝ => |y.1|) (by fun_prop) continuous_const).inter (isOpen_lt (f := fun y : ℝ × ℝ => |y.2|) (by fun_prop) continuous_const)

/-- **The half necks are charts with edge of every surface that contains the placed half bridge.** -/
theorem half_neck_edgeChart {χ : ℝ → ℝ} (hc : ContDiff ℝ ∞ χ) (he : ∀ x, χ (-x) = χ x) (hs : tsupport χ ⊆ Ioo (-1) 1) (hn : ∀ x, 0 ≤ χ x)
    (hm : 0 < forceMass χ) {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (h0 : ∀ x ≤ -1, ψ x = 0) (h1 : ∀ x, -(1 / 2) ≤ x → ψ x = 1) {M : ℝ} (hM : ∀ j ≤ 3, ∀ x, ‖iteratedFDeriv ℝ j ψ x‖ ≤ M)
    {α K r₀ : ℝ} (hK : 1 ≤ K) (hr₀ : 0 < r₀) (ha : 0 < α) (ha1 : α < 1) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ (D : StackHalfBridge) (s η S : ℝ) (B' : ℝ × ℝ → ℝ) (v : ℂ → ℝ), HalfNeckInput χ α K r₀ t D s η S B' v →
      ∀ (Q : ExteriorAmbient ≃ₗᵢ[ℝ] ExteriorAmbient) (N : Set ExteriorAmbient), Q '' range (D.rectangle (Real.sqrt t)) ⊆ N → ∀ x ∈ halfBox S,
        EdgeChart N (halfBox S) (0, 1) (D.a * Real.cosh x.1 / 2) (fun y => Q (neckPiece true χ ψ S D.a D.k 0 D.c (Function.uncurry D.B) (fun sign z => D.collar (Real.sqrt t) sign (z.re, z.im)) y)) x := by
  filter_upwards [half_neck_charts hc he hs hn hm hψ h0 h1 hM hK hr₀ ha ha1, neck_ring_size hc he hs hm hψ h0 h1 hM true (α := α) hK hr₀, sqrt_tendsto_zero.eventually (gt_mem_nhds (show 0 < 1 / 4 by norm_num))] with t main size small
  intro D s η S B' v H Q N hN x hx
  have all := main D s η S B' v H.cutoff H.valid H.regular H.middleNeumann H.collarNeumann H.waist H.slope H.middle H.graph H.gapMem H.gapNorm H.collar H.pos H.cut
  obtain ⟨S4, _, ring⟩ := size D.a 0 D.c D.k s η S B' H.valid.2.1.1 H.waist H.slope H.graph H.pos H.cut
  obtain ⟨-, E, a, b, c, d⟩ := all x hx.1 hx.2
  have sub : halfBox S ⊆ halfStrip := fun y hy => hy.2
  have b' := b.filter_mono (nhdsWithin_mono x sub)
  refine (EdgeChart.place (M := range (D.rectangle (Real.sqrt t))) ⟨hx, ?_, E, a, b', fun v => (c v).1, fun n => ?_⟩ Q).mono hN
  · filter_upwards [self_mem_nhdsWithin] with y hy using (all y hy.1 hy.2).1
  · have edge : x.2 = Real.pi / 2 ∨ x.2 = -(Real.pi / 2) := by
      by_contra q
      push Not at q
      have lt : |x.2| < Real.pi / 2 := lt_of_le_of_ne hx.2 fun h => by rcases (abs_eq (by positivity)).mp h with h | h; exacts [q.1 h, q.2 h]
      have := half_neck_strict H.valid (by linarith) S4 H.cut ψ lt (by rw [H.cutoff]; exact fun q => (ring x hx.1 (hx.2.trans (by linarith [Real.pi_le_four])) q).2) (fun sign z => D.collar (Real.sqrt t) sign (z.re, z.im))
      rw [H.cutoff] at this
      have e : _ = E x := b'.self_of_nhdsWithin hx
      rw [e, n] at this
      exact lt_irrefl _ this
    obtain ⟨l, l0, hl⟩ := d edge
    refine ⟨l, l0, ?_⟩
    have := HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => (x.1, s)) x.2 (a.differentiableAt (by norm_num)).hasFDerivAt ((hasDerivAt_const x.2 x.1).prodMk (hasDerivAt_id' x.2))
    exact this.unique hl


end Steklov.Realization.Nonlinear
