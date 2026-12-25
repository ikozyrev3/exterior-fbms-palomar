module

public import Mathlib.MeasureTheory.Measure.Complex
public import SteklovLean.Realization.Flux.Pairing

@[expose] public section

/-! # The cores of the half bridges of a stacking

The source `Ψ z` of the projected equation lives on the parts `|σ| ≤ 1` of the cores of the half bridges. The scale function of the surface is `a cosh σ` there, the union `stackCores` of these parts is closed, and it meets neither the sheets outside the bridges nor the tails of the bridges at the radii
between `a (cosh 1 + 1)` and `4 √τ` (`stacking_cores`). -/
noncomputable section
open Set Filter Topology Metric Function
open scoped ContDiff RealInnerProductSpace
namespace SteklovLean.Realization.Assembly
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.InitialError
  SteklovLean.Realization.Finite.StackOuter SteklovLean.Realization.Finite.FreeBoundary SteklovLean.Realization.Finite.AnnulusGraph
  SteklovLean.Realization.Flux
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
local notation "E3" => ExteriorAmbient
local notation "Plane" => ℝ × ℝ

theorem radius_of_polar {ϱ φ : ℝ} (h : 0 ≤ ϱ) {x : Plane} (h1 : x.1 = ϱ * Real.cos φ) (h2 : x.2 = ϱ * Real.sin φ) : flatRadius x = ϱ := by
  rw [show x = ray φ ϱ from Prod.ext h1 h2]
  exact flatRadius_ray h

section core
variable {T : StackHalfBridge} {ρ : ℝ}

/-- The radius of a core on `|σ| ≤ 1`. -/
theorem halfCore_radius (hv : T.valid ρ) {y : Plane} (hs : y ∈ halfStrip) (hy : |y.1| ≤ 1) : halfRad T y ≤ T.a * (Real.cosh 1 + 1) := by
  have c : Real.cosh y.1 ≤ Real.cosh 1 := by rw [Real.cosh_le_cosh, abs_of_pos one_pos]; exact hy
  have := mul_le_mul_of_nonneg_left c hv.2.1.1.le
  linarith [(abs_le.mp ((halfRad_facts hv).2.1 y hs)).2, hv.2.1.1]

theorem halfCore_first (hv : T.valid ρ) {y : Plane} (hs : y ∈ halfStrip) : forcedHalf T.χ T.a T.k T.c T.B y.1 y.2 0 ≤ halfRad T y := by
  rw [forced_first]
  exact mul_le_of_le_one_left ((halfRad_facts hv).2.2.1 y hs).le (Real.cos_le_one y.2)

/-- The radius of a point of the core in the chart of the sphere. -/
theorem halfCore_plane (hv : T.valid ρ) (hρ : 4 * ρ < 1) (ρ0 : 0 < ρ) {y : Plane} (hs : y ∈ halfStrip) (hy : |y.1| ≤ 1) : flatRadius (chartPlane (coreChart T y)) = halfRad T y := by
  have h1 : (forcedHalf T.χ T.a T.k T.c T.B y.1 y.2).ofLp 0 < 1 := by
    have h2 := halfCore_first hv hs
    have h3 := (halfCore_radius hv hs hy).trans hv.2.1.2.2.2
    change (forcedHalf T.χ T.a T.k T.c T.B y.1 y.2) 0 < 1
    linarith
  have k := (chartPlane_chart h1).1
  change chartPlane (coreChart T y) = _ at k
  rw [k]
  refine radius_of_polar (φ := y.2) ((halfRad_facts hv).2.2.1 y hs).le ?_ ?_
  · exact (forced_first T.χ T.a T.k T.c T.B y.1 y.2).trans (mul_comm _ _)
  · exact (forced_horizontal true T.χ T.a T.k 0 T.c T.B y.1 y.2).2

theorem halfCore_domain (hv : T.valid ρ) {y : Plane} (hs : y ∈ halfStrip) (hy : |y.1| ≤ 1) : y ∈ coreDomain T.χ T.a T.k T.c ρ :=
  ⟨hs, (halfCore_radius hv hs hy).trans hv.2.1.2.2.2⟩

/-- The core is continuous on `|σ| ≤ 1` if the middle graph is continuous near the origin. -/
theorem halfCore_continuousOn (hv : T.valid ρ) (hρ : 4 * ρ < 1) (ρ0 : 0 < ρ) {r₀ : ℝ} (hr : ρ < r₀) (hB : ContinuousOn (uncurry T.B) (ball 0 r₀)) : ContinuousOn (coreChart T) {y | y ∈ halfStrip ∧ |y.1| ≤ 1} := by
  have hf : Continuous (fun p : Plane => forcedFactor T.χ T.a T.k T.c p.1 p.2) := (forced_radius_smooth hv.1.1 true T.a T.k 0 T.c).continuous
  have hg : ContinuousOn (fun p : Plane => uncurry T.B (ray p.2 (T.a * Real.cosh p.1))) {y | y ∈ halfStrip ∧ |y.1| ≤ 1} := by
    refine hB.comp (by unfold ray; fun_prop) fun p hp => ?_
    have c : Real.cosh p.1 ≤ Real.cosh 1 := by rw [Real.cosh_le_cosh, abs_of_pos one_pos]; exact hp.2
    have c0 : 0 ≤ T.a * Real.cosh p.1 := mul_nonneg hv.2.1.1.le (Real.cosh_pos _).le
    have c1 : T.a * Real.cosh p.1 < r₀ := by
      have := mul_le_mul_of_nonneg_left c hv.2.1.1.le
      linarith [hv.2.1.2.2.2, hv.2.1.1]
    rw [mem_ball_zero_iff]
    refine lt_of_le_of_lt (max_le ?_ ?_) c1
    · change ‖T.a * Real.cosh p.1 * Real.cos p.2‖ ≤ _
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg c0]
      exact mul_le_of_le_one_right c0 (Real.abs_cos_le_one _)
    · change ‖T.a * Real.cosh p.1 * Real.sin p.2‖ ≤ _
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg c0]
      exact mul_le_of_le_one_right c0 (Real.abs_sin_le_one _)
  have h : ContinuousOn (fun p : Plane => forcedHalf T.χ T.a T.k T.c T.B p.1 p.2) {y | y ∈ halfStrip ∧ |y.1| ≤ 1} := by
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp_continuousOn (f := fun (p : Plane) i => forcedHalf T.χ T.a T.k T.c T.B p.1 p.2 i)
    apply continuousOn_pi.mpr
    intro i
    fin_cases i
    · change ContinuousOn (fun p : Plane => forcedHalf T.χ T.a T.k T.c T.B p.1 p.2 0) _
      simp only [forced_first]
      exact ((Real.continuous_cos.comp continuous_snd).mul hf).continuousOn
    · change ContinuousOn (fun p : Plane => forcedHalf T.χ T.a T.k T.c T.B p.1 p.2 1) _
      simp only [(show ∀ s φ, forcedHalf T.χ T.a T.k T.c T.B s φ 1 = forcedFactor T.χ T.a T.k T.c s φ * Real.sin φ from fun s φ => (forced_horizontal true T.χ T.a T.k 0 T.c T.B s φ).2)]
      exact (hf.mul (Real.continuous_sin.comp continuous_snd)).continuousOn
    · change ContinuousOn (fun p : Plane => forcedHalf T.χ T.a T.k T.c T.B p.1 p.2 2) _
      simp only [forced_vertical_identity]
      exact ((by fun_prop : Continuous fun p : Plane => T.a * p.1).continuousOn.add hg).add (by fun_prop : Continuous fun p : Plane => (T.a * Real.cosh p.1 - forcedFactor T.χ T.a T.k T.c p.1 p.2) * Real.sinh p.1).continuousOn
  intro p hp
  have hd : 0 < sphereChartDenom (forcedHalf T.χ T.a T.k T.c T.B p.1 p.2) := by
    have H := halfCore_first hv hp.1
    have r1 := (halfCore_radius hv hp.1 hp.2).trans hv.2.1.2.2.2
    unfold sphereChartDenom
    have q := sq_nonneg ‖forcedHalf T.χ T.a T.k T.c T.B p.1 p.2‖
    change _ ≤ halfRad T p at H
    change 0 < 1 - forcedHalf T.χ T.a T.k T.c T.B p.1 p.2 0 + _
    linarith
  exact (sphereChart_contDiffAt_of_denom_ne _ hd.ne').continuousAt.comp_continuousWithinAt (f := fun p : Plane => forcedHalf T.χ T.a T.k T.c T.B p.1 p.2) (h p hp)

/-- A point on the core and on a tail of a half bridge. -/
theorem halfCore_tail (hv : T.valid ρ) (hρ : 4 * ρ < 1) (ρ0 : 0 < ρ) {s : ℝ} {y x : Plane} (hs : y ∈ halfStrip) (hy : |y.1| ≤ 1) (hx : flatRadius x ≤ 4 * ρ) (e : coreChart T y = collarGraph T ρ s x) : flatRadius x ≤ T.a * (Real.cosh 1 + 1) := by
  have k := halfCore_plane hv hρ ρ0 hs hy
  rw [e, (plane_collar hρ hx).1] at k
  exact k.le.trans (halfCore_radius hv hs hy)

/-- The core `|σ| ≤ 1` does not meet the outer arcs. -/
theorem halfCore_arc (hv : T.valid ρ) (hρ : 4 * ρ < 1) (ρ0 : 0 < ρ) {f : Plane → ℝ} {φ : coreAngles} {y : Plane} (hs : y ∈ halfStrip) (hy : |y.1| ≤ 1) : coreChart T y ≠ outerArc ρ f φ := by
  intro e
  have k := halfCore_plane hv hρ ρ0 hs hy
  have l := (halfCore_radius hv hs hy).trans hv.2.1.2.2.2
  have h1 : (articlePregluingVerticalGraphPoint f (ray φ (4 * ρ))).ofLp 0 < 1 := by
    rw [articlePregluingVerticalGraphPoint_coord0]
    change 4 * ρ * Real.cos φ < 1
    have := mul_le_of_le_one_right (show 0 ≤ 4 * ρ by linarith) (Real.cos_le_one φ)
    linarith
  have p : chartPlane (outerArc ρ f φ) = ray φ (4 * ρ) := (chartPlane_chart h1).1.trans (articlePregluingVerticalGraphProjection_point _ _)
  rw [e, p, flatRadius_ray (by linarith)] at k
  linarith
end core

variable {N : ℕ → ℕ} (a : (i : ℕ) → Fin (N i) → Real.Angle) (o p : (i : ℕ) → Fin (N i) → ℝ) (ell : ℕ) (D : (i : ℕ) → Fin (N i) → StackHalfBridge)

/-- The parts `|σ| ≤ 1` of the cores of all bridges. -/
def stackCores : Set E3 := {X | ∃ i ∈ Finset.Ioo 0 ell, ∃ j, ∃ y ∈ halfStrip, |y.1| ≤ 1 ∧ X = 0 + stackFrame (a i j) (o i j) (p i j) (coreChart (D i j) y)}

variable {a o p ell D}

theorem stackCores_closed {ρ : ℝ} (hρ : 4 * ρ < 1) (ρ0 : 0 < ρ) (V : ∀ i ∈ Finset.Ioo 0 ell, ∀ j, (D i j).valid ρ) {r₀ : ℝ} (hr : ρ < r₀) (hB : ∀ i ∈ Finset.Ioo 0 ell, ∀ j, ContinuousOn (uncurry (D i j).B) (ball 0 r₀)) : IsClosed (stackCores a o p ell D) := by
  have e : stackCores a o p ell D = ⋃ i : Finset.Ioo 0 ell, ⋃ j, (fun y => 0 + stackFrame (a i.1 j) (o i.1 j) (p i.1 j) (coreChart (D i.1 j) y)) '' (Icc (-1 : ℝ) 1 ×ˢ Icc (-(Real.pi / 2)) (Real.pi / 2)) := by
    ext X
    simp only [mem_iUnion]
    constructor
    · rintro ⟨i, hi, j, y, h1, h2, rfl⟩
      exact ⟨⟨i, hi⟩, j, y, ⟨abs_le.mp h2, abs_le.mp h1⟩, rfl⟩
    · rintro ⟨⟨i, hi⟩, j, y, h, rfl⟩
      exact ⟨i, hi, j, y, abs_le.mpr h.2, abs_le.mpr h.1, rfl⟩
  rw [e]
  refine isClosed_iUnion_of_finite fun i => isClosed_iUnion_of_finite fun j => ?_
  have k : IsCompact (Icc (-1 : ℝ) 1 ×ˢ Icc (-(Real.pi / 2)) (Real.pi / 2)) := isCompact_Icc.prod isCompact_Icc
  refine (k.image_of_continuousOn ?_).isClosed
  refine continuousOn_const.add ((stackFrame (a i.1 j) (o i.1 j) (p i.1 j)).continuous.comp_continuousOn ?_)
  exact (halfCore_continuousOn (V i.1 i.2 j) hρ ρ0 hr (hB i.1 i.2 j)).mono fun y h => ⟨abs_le.mpr h.2, abs_le.mpr h.1⟩

theorem stackCores_scale {ρ δ : ℝ} {u : ℕ → stackCylinder → ℝ} {sc : (i : ℕ) → Fin (N i) → E3 → ℝ} {R : E3 → ℝ} (V : ∀ i ∈ Finset.Ioo 0 ell, ∀ j, (D i j).valid ρ)
    (hs : ∀ i ∈ Finset.Ioo 0 ell, ∀ j, (D i j).placedScale ρ (a i j) (o i j) (p i j) (sc i j)) (hR : stackingScale a o p ell ρ δ u D sc R) {i : ℕ} (hi : i ∈ Finset.Ioo 0 ell) (j) {y : Plane} (h1 : y ∈ halfStrip) (h2 : |y.1| ≤ 1) :
    0 + stackFrame (a i j) (o i j) (p i j) (coreChart (D i j) y) ∈ (D i j).patch ρ (a i j) (o i j) (p i j) ∧ R (0 + stackFrame (a i j) (o i j) (p i j) (coreChart (D i j) y)) = (D i j).a * Real.cosh y.1 := by
  obtain ⟨m, e⟩ := (hs i hi j).2.2.1 y (halfCore_domain (V i hi j) h1 h2)
  rw [zero_add]
  exact ⟨m, (hR.2.1 i hi j _ m).trans e⟩

/-- The tails do not meet the cores. -/
theorem stackCores_tail {ρ : ℝ} (hρ : 4 * ρ < 1) (ρ0 : 0 < ρ) (V : ∀ i ∈ Finset.Ioo 0 ell, ∀ j, (D i j).valid ρ)
    (mem : ∀ i ∈ Finset.Ioo 0 ell, ∀ j, ∀ y ∈ halfStrip, |y.1| ≤ 1 → 0 + stackFrame (a i j) (o i j) (p i j) (coreChart (D i j) y) ∈ (D i j).patch ρ (a i j) (o i j) (p i j))
    (pd : Pairwise fun x y : Σ i : Finset.Ioo 0 ell, Fin (N i) => Disjoint ((D x.1 x.2).patch ρ (a x.1 x.2) (o x.1 x.2) (p x.1 x.2)) ((D y.1 y.2).patch ρ (a y.1 y.2) (o y.1 y.2) (p y.1 y.2)))
    {i : ℕ} (hi : i ∈ Finset.Ioo 0 ell) (j) {s : ℝ} (hs : |s| = 1) {x : Plane} (x0 : 0 ≤ x.1) (h1 : (D i j).a * (Real.cosh 1 + 1) < flatRadius x) (h2 : flatRadius x ≤ 4 * ρ) :
    0 + stackFrame (a i j) (o i j) (p i j) (collarGraph (D i j) ρ s x) ∉ stackCores a o p ell D := by
  rintro ⟨i', hi', j', y, y1, y2, e⟩
  have m : 0 + stackFrame (a i j) (o i j) (p i j) (collarGraph (D i j) ρ s x) ∈ (D i j).patch ρ (a i j) (o i j) (p i j) := by
    rw [zero_add]
    exact mem_image_of_mem _ ((collar_graph (V i hi j) hρ hs).2.1 x ⟨x0, h1.le, h2⟩)
  by_cases h : (⟨⟨i', hi'⟩, j'⟩ : Σ i : Finset.Ioo 0 ell, Fin (N i)) = ⟨⟨i, hi⟩, j⟩
  · obtain ⟨e1, e2⟩ := Sigma.mk.inj h
    obtain rfl := congrArg Subtype.val e1
    obtain rfl := eq_of_heq e2
    exact absurd (halfCore_tail (V _ hi _) hρ ρ0 y1 y2 h2 ((stackFrame _ _ _).injective (add_left_cancel e)).symm) (not_le.mpr h1)
  · exact (pd h).le_bot ⟨mem i' hi' j' y y1 y2, mem_of_eq_of_mem e.symm m⟩

/-- The sheets outside the bridges do not meet the cores. -/
theorem stackCores_sheet {ρ ζ : ℝ} (hρ : 4 * ρ < 1) (ρ0 : 0 < ρ) {u : ℕ → stackCylinder → ℝ} (V : ∀ i ∈ Finset.Ioo 0 ell, ∀ j, (D i j).valid ρ)
    (mem : ∀ i ∈ Finset.Ioo 0 ell, ∀ j, ∀ y ∈ halfStrip, |y.1| ≤ 1 → 0 + stackFrame (a i j) (o i j) (p i j) (coreChart (D i j) y) ∈ (D i j).patch ρ (a i j) (o i j) (p i j))
    {k : ℕ} (hk : k ∈ Finset.Icc 1 ell) (sets : sheetSetting a o p ell ρ ζ u D k) {x : stackCylinder} (hx : x ∈ stackCut a o p ell ρ k (u k)) : outerSheet (4/5) (u k) x ∉ stackCores a o p ell D := by
  rintro ⟨i, hi, j, y, y1, y2, e⟩
  have m : outerSheet (4/5) (u k) x ∈ (D i j).patch ρ (a i j) (o i j) (p i j) := mem_of_eq_of_mem e (mem i hi j y y1 y2)
  have m' : outerSheet (4/5) (u k) x ∈ outerSheet (4/5) (u k) '' stackCut a o p ell ρ k (u k) := mem_image_of_mem _ hx
  obtain ⟨c1, c2, c3⟩ := sets.contact i hi j
  have arc (sg : ℝ) (h : outerSheet (4/5) (u k) x ∈ range ((D i j).arc ρ (a i j) (o i j) (p i j) sg)) : False := by
    obtain ⟨φ, hφ⟩ := h
    rw [e, zero_add] at hφ
    exact halfCore_arc (V i hi j) hρ ρ0 y1 y2 ((stackFrame _ _ _).injective hφ).symm
  by_cases k1 : k = i
  · subst k1; exact arc _ (c1.subset ⟨m, m'⟩)
  by_cases k2 : k = i + 1
  · subst k2; exact arc _ (c2.subset ⟨m, m'⟩)
  exact (c3 k hk k1 k2).le_bot ⟨m, m'⟩

/-- **The cores of the bridges of a stacking**: the scale function on them, and their separation from the tails and from the sheets. -/
theorem stacking_cores (gamma B m : ℕ) (v : (i : ℕ) → Fin (stackingPhaseCountExcess gamma B i + 1) → Real.Angle) (χ : ℝ → ℝ) (W : Plane → Plane) {q C d A : ℝ} (A₁ : ℝ) {r₀ : ℝ} (β δ K : ℝ) (hq : 0 < q) (hq1 : q ≤ 1) (hC : 0 < C) (hd : 0 < d) (hA : 0 < A) (hr₀ : 0 < r₀) :
    ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ y E O sc R, stackCase gamma B m v χ W q C d A A₁ r₀ β δ K τ y E O sc R →
      let n := stackingPhaseCountExcess gamma B
      let α := stackingPhysicalRadialGrowth (m+2) (fun r => q^(r-1)) (stackingPhysicalHeightOffset n m v y) |Real.log τ|
      let a := stackingPhysicalAngle n m v y
      let s := stackingPhysicalWaist n m v q τ y
      let u := stackingSheetField (m+2) (stackingHeightSourceCount n) a s α
      let o := stackMiddle a u
      let p := stackMiddleSlope a u
      let D := stackBridge n m v q τ y W χ E O
      let cores := stackCores a o p (m+2) D
      IsClosed cores ∧ (∀ i ∈ Finset.Ioo 0 (m+2), ∀ j, 0 < (D i j).a ∧
        (∀ z ∈ halfStrip, |z.1| ≤ 1 → R (0 + stackFrame (a i j) (o i j) (p i j) (coreChart (D i j) z)) = (D i j).a * Real.cosh z.1) ∧
        ∀ (sg : ℝ) (x : Plane), |sg| = 1 → 0 ≤ x.1 → (D i j).a * (Real.cosh 1 + 1) < flatRadius x → flatRadius x ≤ 4 * Real.sqrt τ → 0 + stackFrame (a i j) (o i j) (p i j) (collarGraph (D i j) (Real.sqrt τ) sg x) ∉ cores) ∧
      ∀ k ∈ Finset.Icc 1 (m+2), ∀ x ∈ stackCut a o p (m+2) (Real.sqrt τ) k (u k), outerSheet (4/5) (u k) x ∉ cores := by
  have hrt : Tendsto Real.sqrt (𝓝[>] 0) (𝓝 0) := by
    simpa using (Real.continuous_sqrt.tendsto 0).mono_left nhdsWithin_le_nhds
  filter_upwards [stack_sheet_setting (stackingPhaseCountExcess gamma B) m hq hq1 hC hd hA (show (0:ℝ) < 1/4 by norm_num), stack_patches_disjoint (stackingPhaseCountExcess gamma B) m hq hq1 hC hd hA,
    hrt.eventually_lt_const (show 0 < min (1/4) r₀ by positivity), self_mem_nhdsWithin] with τ set disj hρ (ht : 0 < τ) y E O sc R hcase n α a s u o p D cores
  have ρ0 : 0 < Real.sqrt τ := Real.sqrt_pos.mpr ht
  obtain ⟨r1, r2⟩ := lt_min_iff.mp hρ
  have hρ' : 4 * Real.sqrt τ < 1 := by linarith
  obtain ⟨⟨hY, sep, data⟩, V, T, -, hs, hR⟩ := hcase
  have V₁ : ∀ i ∈ Finset.Ioo 0 (m+2), ∀ j, (D i j).valid (Real.sqrt τ) := fun i hi j => (V i hi j).1
  have V₂ : ∀ i ∈ Finset.Ioo 0 (m+2), ∀ j, (D i j).patchHeights (Real.sqrt τ) (stackingHalfGapHeight α i + A*τ) := fun i hi j => (V i hi j).2.1
  have sets := set v y hY sep data D V₁ V₂ fun i hi j => (T i hi j).2
  have pd := disj v y hY sep data D V₂
  have sc' := fun i hi j y h1 h2 => stackCores_scale (u := u) V₁ hs hR (i := i) hi j (y := y) h1 h2
  have mem := fun i hi j y h1 h2 => (sc' i hi j y h1 h2).1
  have B0 : ∀ i ∈ Finset.Ioo 0 (m+2), ∀ j, ContinuousOn (uncurry (D i j).B) (ball 0 r₀) := fun i hi j => by
    obtain ⟨k, t, h⟩ := (T i hi j).1.2.1.1
    exact (h (1/2) (by norm_num) (by norm_num)).smooth.continuousOn
  exact ⟨stackCores_closed hρ' ρ0 V₁ r2 B0, fun i hi j => ⟨(V₁ i hi j).2.1.1, fun z h1 h2 => (sc' i hi j z h1 h2).2, fun sg x h1 h2 h3 h4 => stackCores_tail hρ' ρ0 V₁ mem pd hi j h1 h2 h3 h4⟩,
    fun k hk x hx => stackCores_sheet hρ' ρ0 V₁ mem hk (sets k hk) hx⟩


end SteklovLean.Realization.Assembly
