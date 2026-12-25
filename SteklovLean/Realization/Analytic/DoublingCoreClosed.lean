module

public import SteklovLean.Realization.Analytic.AmplitudeSource
public import SteklovLean.Realization.Analytic.DoublingCoreScale

@[expose] public section

/-! **The cores of the bridges of a doubling as a set.** The union of the parts `|σ| ≤ 1` of the cores of all bridges is closed, and the tails of the bridges with the radii between `a (cosh 1 + 1)` and `4 √τ` do not meet it (`doubling_cores_closed`): a tail of one bridge does not meet the cores of the other bridges, because the patches of the bridges are disjoint. -/
noncomputable section
open Set Filter Topology Metric Function
open scoped ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace Steklov.Realization.Analytic
open SteklovLean.Realization.Flux SteklovLean.Realization.Assembly
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.InitialError
  SteklovLean.Realization.Finite.StackOuter SteklovLean.Realization.Finite.FreeBoundary SteklovLean.Realization.Finite.ForceBallField
  SteklovLean.Realization.Finite.AnnulusGraph
local notation "E3" => ExteriorAmbient
local notation "Pl" => ℝ × ℝ

/-- The part `|σ| ≤ 1` of the core of a full bridge is closed. -/
theorem full_core_closed {T : FullBridge} {ρ : ℝ} (hv : T.valid ρ) : IsClosed {Y | ∃ y : Pl, |y.1| ≤ 1 ∧ Y = T.core y} := by
  have em : IsClosedEmbedding (fullCoreMap T.χ T.a T.k T.b T.c ρ T.B) := hv.2.2.2.1
  have c : IsClosed {p : fullDomain T.χ T.a T.k T.b T.c ρ | |p.val.1| ≤ 1} := isClosed_le (continuous_abs.comp (continuous_fst.comp continuous_subtype_val)) continuous_const
  have e : {Y | ∃ y : Pl, |y.1| ≤ 1 ∧ Y = T.core y} = fullCoreMap T.χ T.a T.k T.b T.c ρ T.B '' {p | |p.val.1| ≤ 1} := by
    ext Y
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨⟨(y.1, (y.2 : Real.Angle)), (core_radius_le hv.2.1.1 ((fullRad_facts hv).2.1 y) hy).trans hv.2.1.2.2.2⟩, hy, rfl⟩
    · rintro ⟨⟨⟨σ, θ⟩, h⟩, hy, rfl⟩
      refine ⟨(σ, θ.toReal), hy, ?_⟩
      exact congrArg (fun t : Real.Angle => _root_.SteklovLean.Realization.Finite.BridgeScale.fullPoint T.χ T.a T.k T.b T.c T.B (σ, t)) (Real.Angle.coe_toReal θ).symm
  rw [e]
  exact em.isClosedMap _ c

/-- The core of a half bridge is continuous on the part `|σ| ≤ 1` of the strip. -/
theorem coreChart_continuousOn {T : StackHalfBridge} {ρ : ℝ} (hv : T.valid ρ) (hρ : 4 * ρ < 1) (hB : Continuous (uncurry T.B)) : ContinuousOn (coreChart T) {y | y ∈ StackOuter.halfStrip ∧ |y.1| ≤ 1} := by
  have hf : Continuous (fun p : Pl => forcedFactor T.χ T.a T.k T.c p.1 p.2) := (forced_radius_smooth hv.1.1 true T.a T.k 0 T.c).continuous
  have hg : Continuous (fun p : Pl => uncurry T.B (ray p.2 (T.a * Real.cosh p.1))) := hB.comp (by unfold ray; fun_prop)
  have h : Continuous (fun p : Pl => forcedHalf T.χ T.a T.k T.c T.B p.1 p.2) := by
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (f := fun (p : Pl) i => forcedHalf T.χ T.a T.k T.c T.B p.1 p.2 i)
    apply continuous_pi
    intro i
    fin_cases i
    · change Continuous (fun p : Pl => forcedHalf T.χ T.a T.k T.c T.B p.1 p.2 0)
      simp only [forced_first]
      exact (Real.continuous_cos.comp continuous_snd).mul hf
    · change Continuous (fun p : Pl => forcedHalf T.χ T.a T.k T.c T.B p.1 p.2 1)
      simp only [(show ∀ s φ, forcedHalf T.χ T.a T.k T.c T.B s φ 1 = forcedFactor T.χ T.a T.k T.c s φ * Real.sin φ from fun s φ => (forced_horizontal true T.χ T.a T.k 0 T.c T.B s φ).2)]
      exact hf.mul (Real.continuous_sin.comp continuous_snd)
    · change Continuous (fun p : Pl => forcedHalf T.χ T.a T.k T.c T.B p.1 p.2 2)
      simp only [forced_vertical_identity]
      fun_prop
  intro p ⟨hp, hy⟩
  have r1 : halfRad T p ≤ ρ := (core_radius_le hv.2.1.1 ((halfRad_facts hv).2.1 p hp) hy).trans hv.2.1.2.2.2
  have hd : 0 < sphereChartDenom (forcedHalf T.χ T.a T.k T.c T.B p.1 p.2) := by
    have H := mul_le_of_le_one_left ((halfRad_facts hv).2.2.1 p hp).le (Real.cos_le_one p.2)
    unfold sphereChartDenom
    rw [forced_first]
    change _ * halfRad T p ≤ _ at H
    change 0 < _
    have q := sq_nonneg ‖forcedHalf T.χ T.a T.k T.c T.B p.1 p.2‖
    have H' : Real.cos p.2 * forcedFactor T.χ T.a T.k T.c p.1 p.2 ≤ halfRad T p := H
    linarith
  exact ((sphereChart_contDiffAt_of_denom_ne _ hd.ne').continuousAt.comp (f := fun p : Pl => forcedHalf T.χ T.a T.k T.c T.B p.1 p.2) h.continuousAt).continuousWithinAt

theorem half_core_closed {T : StackHalfBridge} {ρ : ℝ} (hv : T.valid ρ) (hρ : 4 * ρ < 1) (hB : Continuous (uncurry T.B)) : IsClosed {Y | ∃ y ∈ StackOuter.halfStrip, |y.1| ≤ 1 ∧ Y = coreChart T y} := by
  have k : IsCompact (Icc (-1 : ℝ) 1 ×ˢ Icc (-(Real.pi / 2)) (Real.pi / 2)) := isCompact_Icc.prod isCompact_Icc
  have e : {Y | ∃ y ∈ StackOuter.halfStrip, |y.1| ≤ 1 ∧ Y = coreChart T y} = coreChart T '' (Icc (-1 : ℝ) 1 ×ˢ Icc (-(Real.pi / 2)) (Real.pi / 2)) := by
    ext Y
    exact ⟨fun ⟨y, h1, h2, h3⟩ => ⟨y, ⟨abs_le.mp h2, abs_le.mp h1⟩, h3.symm⟩, fun ⟨y, h, h3⟩ => ⟨y, abs_le.mpr h.2, abs_le.mpr h.1, h3.symm⟩⟩
  rw [e]
  exact (k.image_of_continuousOn ((coreChart_continuousOn hv hρ hB).mono fun y h => ⟨abs_le.mpr h.2, abs_le.mpr h.1⟩)).isClosed

/-- The parts `|σ| ≤ 1` of the cores of all bridges. -/
def bridgeCores {γ b : ℕ} [NeZero γ] [NeZero b] {r d : ℝ} (X : SteklovLean.Realization.Assembly.DoublingData γ b r d) (χ : ℝ → ℝ) (α : ℝ) : Set E3 :=
  (⋃ i, (fun Y => centrePoint X.A (.inl i) + fullAxesAt X.A X.hu X.hu1 i Y) '' {Y | ∃ y : Pl, |y.1| ≤ 1 ∧ Y = (fullModel X.h X.hu X.hu1 i (X.B i) (X.gap i) χ).core y}) ∪
    ⋃ j, (fun Y => 0 + halfFrame (realizationCriticalParameter d) (X.A.boundaryAngle j) Y) '' {Y | ∃ y ∈ StackOuter.halfStrip, |y.1| ≤ 1 ∧ Y = coreChart ((X.D χ α).chartBridge X.a j) y}

/-- **The cores are closed and separated from the tails.** -/
theorem doubling_cores_closed (γ b : ℕ) [NeZero γ] [NeZero b] {χ : ℝ → ℝ} (hχ : profile χ) {α : ℝ} (ha : 0 < α) (ha1 : α < 1) {P : DoublingParameters} (hP : P.Admissible) :
    ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ F : IndependentDoublingForces γ b, ‖F‖ ≤ d ^ 2 → ∀ X : SteklovLean.Realization.Assembly.DoublingData γ b P.r d, DoublingMember χ α P F X →
      IsClosed (bridgeCores X χ α) ∧
      (∀ i, let T := fullModel X.h X.hu X.hu1 i (X.B i) (X.gap i) χ
        ∀ (s : ℝ) (x : Pl), |s| = 1 → T.a * (Real.cosh 1 + 1) < flatRadius x → flatRadius x ≤ 4 * Real.sqrt (referenceWaist γ b d) → centrePoint X.A (.inl i) + fullAxesAt X.A X.hu X.hu1 i (flatGraph (T.f s) x) ∉ bridgeCores X χ α) ∧
      ∀ j, let T := (X.D χ α).chartBridge X.a j
        ∀ (s : ℝ) (x : Pl), |s| = 1 → 0 ≤ x.1 → T.a * (Real.cosh 1 + 1) < flatRadius x → flatRadius x ≤ 4 * Real.sqrt (referenceWaist γ b d) →
          0 + halfFrame (realizationCriticalParameter d) (X.A.boundaryAngle j) (collarGraph T (Real.sqrt (referenceWaist γ b d)) s x) ∉ bridgeCores X χ α := by
  have core := doubling_core_scale γ b hχ ha ha1 hP
  obtain ⟨hr, hK, hL, -, -⟩ := hP
  obtain ⟨hc, he, hs, hn, hm⟩ := hχ
  obtain ⟨S₁, ε₁, C₁, hS₁, ⟨hε₁, hε₁1⟩, _, full⟩ := matched_full_rings γ b hc he hs hn hm hK ha ha1
  obtain ⟨L₁, -, set⟩ := matched_sheet_setting γ b
  have gp := half_pos (doublingSourceGamma_pos γ b)
  filter_upwards [core, set, full, waist_eventually_small gp (show (0 : ℝ) < 1 / 5 by norm_num), referenceWaist_varsigma γ b] with d core set full small hv F hF X hX
  obtain ⟨cF, cH⟩ := core F hF X hX
  obtain ⟨-, ⟨hz, ho, hB, hV, hD, hg, hq, hatt, s₁, s₂, s₃, -⟩, -⟩ := hX
  have ρ1 : Real.sqrt (referenceWaist γ b d) ≤ 1 / 5 := small _ hv
  have dis : Pairwise fun e f => Disjoint (X.Q χ α e) (X.Q χ α f) := ((set F hF X.z hz).2.2.2 X.h X.a X.hu X.hu1 hg hq hatt).patch_disjoint
  have mF (i) (y : Pl) (hy : |y.1| ≤ 1) : centrePoint X.A (.inl i) + fullAxesAt X.A X.hu X.hu1 i ((fullModel X.h X.hu X.hu1 i (X.B i) (X.gap i) χ).core y) ∈ X.Q χ α (.inl i) := by
    have v := (cF i).1
    refine ((fullScaled_of X.h X.hu X.hu1 i (X.B i) (X.gap i) χ (s₁ i) (r := X.R) fun Y hY => s₃.2.1 (.inl i) Y hY).2 y ?_).1
    exact (core_radius_le v.2.1.1 ((fullRad_facts v).2.1 y) hy).trans v.2.1.2.2.2
  have mH (j) (y : Pl) (hs : y ∈ StackOuter.halfStrip) (hy : |y.1| ≤ 1) : 0 + halfFrame (realizationCriticalParameter d) (X.A.boundaryAngle j) (coreChart ((X.D χ α).chartBridge X.a j) y) ∈ X.Q χ α (.inr j) := by
    have v := (cH j).1
    rw [zero_add]
    exact ((s₂ j).2.1 y ⟨hs, (core_radius_le v.2.1.1 ((halfRad_facts v).2.1 y hs) hy).trans v.2.1.2.2.2⟩).1
  refine ⟨?_, fun i => ?_, fun j => ?_⟩
  · refine (isClosed_iUnion_of_finite fun i => ?_).union (isClosed_iUnion_of_finite fun j => ?_)
    · exact (((fullAxesAt X.A X.hu X.hu1 i).toHomeomorph.trans (Homeomorph.addLeft (centrePoint X.A (.inl i)))).isClosedMap _ (full_core_closed (cF i).1))
    · have B0 : Continuous (uncurry ((X.D χ α).chartBridge X.a j).B) := (hV j).2.2.2.2.1
      exact (((halfFrame (realizationCriticalParameter d) (X.A.boundaryAngle j)).toHomeomorph.trans (Homeomorph.addLeft (0 : E3))).isClosedMap _ (half_core_closed (cH j).1 (by linarith) B0))
  · intro T s x hs h1 h2 hx
    have v : T.valid _ := (cF i).1
    have m : centrePoint X.A (.inl i) + fullAxesAt X.A X.hu X.hu1 i (flatGraph (T.f s) x) ∈ X.Q χ α (.inl i) := by
      have eP := (full F hF X.z hz X.hu X.hu1 X.h ho i (X.B i) (X.gap i) (hB i)).2
      have k := (full_collar_graph v (full_model_tailed X.h X.hu X.hu1 i (X.B i) (X.gap i) χ v) hs).2.1 x ⟨h1.le, h2⟩
      change _ ∈ range (X.G χ i)
      exact eP ▸ mem_image_of_mem _ k
    rcases hx with hx | hx
    · obtain ⟨i', _, ⟨y, hy, rfl⟩, e⟩ := mem_iUnion.mp hx
      by_cases ii : i' = i
      · subst ii
        exact absurd ((cF i').2.2 s y x hy e) (not_le.mpr h1)
      · exact (dis (fun h => ii (Sum.inl.inj h)) : Disjoint (X.Q χ α (.inl i')) (X.Q χ α (.inl i))).le_bot ⟨mF i' y hy, mem_of_eq_of_mem e m⟩
    · obtain ⟨j, _, ⟨y, hs, hy, rfl⟩, e⟩ := mem_iUnion.mp hx
      exact (dis (Sum.inr_ne_inl) : Disjoint (X.Q χ α (.inr j)) (X.Q χ α (.inl i))).le_bot ⟨mH j y hs hy, mem_of_eq_of_mem e m⟩
  · intro T s x hs x0 h1 h2 hx
    have v : T.valid _ := (cH j).1
    have m : 0 + halfFrame (realizationCriticalParameter d) (X.A.boundaryAngle j) (collarGraph T (Real.sqrt (referenceWaist γ b d)) s x) ∈ X.Q χ α (.inr j) := by
      have k := (collar_graph v (by linarith) hs).2.1 x ⟨x0, h1.le, h2⟩
      change _ ∈ range ((X.D χ α).patch X.a j)
      rw [HalfInputs.patch_range, zero_add]
      exact mem_image_of_mem _ k
    rcases hx with hx | hx
    · obtain ⟨i, _, ⟨y, hy, rfl⟩, e⟩ := mem_iUnion.mp hx
      exact (dis (Sum.inl_ne_inr) : Disjoint (X.Q χ α (.inl i)) (X.Q χ α (.inr j))).le_bot ⟨mF i y hy, mem_of_eq_of_mem e m⟩
    · obtain ⟨j', _, ⟨y, hs, hy, rfl⟩, e⟩ := mem_iUnion.mp hx
      by_cases jj : j' = j
      · subst jj
        exact absurd ((cH j').2.2 s y x hs hy h2 e) (not_le.mpr h1)
      · exact (dis (fun h => jj (Sum.inr.inj h)) : Disjoint (X.Q χ α (.inr j')) (X.Q χ α (.inr j))).le_bot ⟨mH j' y hs hy, mem_of_eq_of_mem e m⟩

/-- For necks of length at least `2` the closed cores of the matched charts are the cores of the bridges. -/
theorem matched_closedCores {γ b : ℕ} [NeZero γ] [NeZero b] {d r : ℝ} (hd : 0 < d) (hd1 : d ≤ 1 / 2) (X : SteklovLean.Realization.Assembly.DoublingData γ b r d) (F : IndependentDoublingForces γ b) (χ ψ : ℝ → ℝ) (α : ℝ) (ZF : Bool → Fin γ → ℂ → ExteriorAmbient) (ZH : Bool → Fin b → ℂ → ExteriorAmbient) (κ G) (len : ∀ e, 2 ≤ neckLen γ b hd F e) :
    (matchedCharts hd hd1 X.hu X.hu1 F X.z X.h X.a χ ψ X.B X.gap X.V X.v ZF ZH κ G).closedCores = bridgeCores X χ α := by
  obtain ⟨nF, nH⟩ := matched_neck_core hd hd1 X F χ ψ α ZF ZH κ G
  have lF (j) (p : Pl) (h : |p.1| ≤ 1) := (nF j).2 p (h.trans (by linarith [len (.inl j)]))
  have lH (j) (p : Pl) (h : |p.1| ≤ 1) := (nH j).2 p (h.trans (by linarith [len (.inr j)]))
  ext Y
  constructor
  · rintro (⟨j, p, hp, rfl⟩ | ⟨j, p, hp, hs, rfl⟩)
    · exact .inl (mem_iUnion.mpr ⟨residue γ j, _, ⟨p, hp, rfl⟩, (lF j p hp).symm⟩)
    · exact .inr (mem_iUnion.mpr ⟨residue b j, _, ⟨p, hs, hp, rfl⟩, (lH j p hp).symm⟩)
  · rintro (h | h)
    · obtain ⟨i, _, ⟨p, hp, rfl⟩, rfl⟩ := mem_iUnion.mp h
      obtain ⟨j, rfl⟩ := (residueEquiv γ).surjective i
      exact .inl ⟨j, p, hp, (lF j p hp).symm⟩
    · obtain ⟨i, _, ⟨p, hs, hp, rfl⟩, rfl⟩ := mem_iUnion.mp h
      obtain ⟨j, rfl⟩ := (residueEquiv b).surjective i
      exact .inr ⟨j, p, hp, hs, (lH j p hp).symm⟩


end Steklov.Realization.Analytic
