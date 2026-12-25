module

public import SteklovLean.Realization.Assembly.ActualInverse
public import SteklovLean.Realization.Assembly.CutPointReads
public import SteklovLean.Realization.Assembly.PiecesGlued
public import SteklovLean.Realization.Nonlinear.CutOriented

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace SteklovLean.Pointwise
end SteklovLean.Pointwise

@[expose] public section

/-! **One unit normal of a glued surface.** `M` is a connected surface glued from necks and sheets (`PiecesOn`), `ν` a unit normal of `M`. If the normals of the charts agree at the cuts up to the signs `ε`, `σ` (`CutNormals`), then one of `ν`, `-ν` is `ε` or `σ` times the normal of the chart in every piece (`PiecesOn.exists_normal`).
The inner product of `ν` with the signed normal of the chart is one continuous function on `M` with the values `±1`, so it is constant. `cutNormals_of_placed`: the cuts of the constructed surfaces have this property. -/
noncomputable section
open Set Metric Filter Function
open scoped ContDiff Topology NNReal RealInnerProductSpace Pointwise
namespace Steklov.Realization.Nonlinear
open Analytic Analytic.Collar Analytic.Jets Analytic.Neck Analytic.Interface SteklovLean.Realization.Finite SteklovLean.Realization.Finite.InitialError SteklovLean.Realization.Finite.FreeBoundary SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Flux
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option autoImplicit false
local notation "Pl" => ℝ × ℝ
local instance localInstance_170f7d5a_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- **A function on the glued space is continuous** if it is continuous on every piece. -/
theorem PieceGluing.continuousOn_function {κ X : Type*} [TopologicalSpace κ] [DiscreteTopology κ] [Finite κ] [TopologicalSpace X] [T2Space X] {M : Set X} {D : κ → Set Pl} {Y : κ → Pl → X} {End : κ → Set Pl} {τ : κ → Pl → κ} {μ : κ → Pl → Pl}
    (h : PieceGluing M D Y End τ μ) (hM : IsPreconnected M) {w : X → ℝ} {u : κ → Pl → ℝ} (hw : ∀ k, ∀ q ∈ D k, w (Y k q) = u k q) (cu : ∀ k, ∀ q ∈ D k, ContinuousWithinAt (u k) (D k) q) : ContinuousOn w M := by
  have piece (k : κ) (q : Pl) (hq : q ∈ D k) (W : Set ℝ) (hW : W ∈ 𝓝 (w (Y k q))) : ∃ A ∈ 𝓝 q, ∀ a ∈ A ∩ D k, w (Y k a) ∈ W := by
    rw [hw k q hq] at hW
    obtain ⟨A, hA, sub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp ((cu k q hq) hW)
    exact ⟨A, hA, fun a ha => by rw [hw k a ha.2]; exact sub ha⟩
  have atEnd (k : κ) (q : Pl) (e : q ∈ End k) : ContinuousWithinAt w M (Y k q) := by
    intro W hW
    obtain ⟨A, hA, sA⟩ := piece k q (h.endSub k e) W hW
    obtain ⟨B, hB, sB⟩ := piece (τ k q) (μ k q) (h.target k q e) W (by rw [h.same k q e]; exact hW)
    refine mem_map.mpr (mem_of_superset (h.endCovers k q e A hA B hB) ?_)
    rintro _ (⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩)
    · exact sA a ha
    · exact sB a ha
  intro x hx
  obtain ⟨k, q, hq, rfl⟩ := h.cover hM hx
  by_cases e : q ∈ End k
  · exact atEnd k q e
  by_cases t : ∃ k', ∃ q' ∈ End k', τ k' q' = k ∧ SamePoint (μ k' q') q
  · obtain ⟨k', q', e', rfl, s1, n, s2⟩ := t
    have p := h.periodicMap _ _ (h.target k' q' e') n
    rw [s1, ← s2, h.same k' q' e'] at p
    change ContinuousWithinAt w M (Y (τ k' q') (q.1, q.2))
    rw [p]
    exact atEnd k' q' e'
  · push Not at t
    intro W hW
    obtain ⟨A, hA, sA⟩ := piece k q hq W hW
    refine h.freeCovers k q hq e (fun k' q' e' he => t k' q' e' he) (mem_map.mpr ?_)
    filter_upwards [mem_nhdsWithin_of_mem_nhds hA, self_mem_nhdsWithin] with a a1 a2 using sA a ⟨a1, a2⟩

/-- The normal of a chart on its domain. -/
def withinNormal (D : Set Pl) (Y : Pl → ExteriorAmbient) (q : Pl) : ExteriorAmbient := unitCross (fderivWithin ℝ Y D q)

/-- The inner product with the normal of the surface. -/
def normalProduct (ν : ExteriorAmbient → ExteriorAmbient) (D : Set Pl) (Y : Pl → ExteriorAmbient) (q : Pl) : ℝ := ⟪ν (Y q), withinNormal D Y q⟫

section chart
variable {M : Set ExteriorAmbient} {ν : ExteriorAmbient → ExteriorAmbient} {D : Set Pl} {ξ x : Pl} {r : ℝ} {Y : Pl → ExteriorAmbient}

theorem normalProduct_spec (hν : unitNormalOn M ν) (h : EdgeChart M D ξ r Y x) (hr : 0 < r) (cv : Convex ℝ D) (fat : (_root_.interior D).Nonempty) :
    ContinuousWithinAt (normalProduct ν D Y) D x ∧ |normalProduct ν D Y x| = 1 ∧ ν (Y x) = normalProduct ν D Y x • withinNormal D Y x := by
  have m : Y x ∈ M := h.into.self_of_nhdsWithin h.mem
  obtain ⟨E, hE⟩ := id h.extends_
  have c1 : ContinuousWithinAt (fun q => ν (Y q)) D x := (hν.1 _ m).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨h.continuousWithinAt_edge, h.into⟩)
  have c2 : ContinuousWithinAt (withinNormal D Y) D x := edge_normal_continuous hE hr cv fat h.mem
  obtain ⟨s, hs, e⟩ := h.normal_sign hr cv fat (hν.2 _ m).1 (hν.2 _ m).2
  have n1 : ‖withinNormal D Y x‖ = 1 := by
    have k := (hν.2 _ m).1
    rw [e, norm_smul, Real.norm_eq_abs, hs, one_mul] at k
    exact k
  have p : normalProduct ν D Y x = s := by
    change ⟪ν (Y x), withinNormal D Y x⟫ = s
    rw [e, real_inner_smul_left]
    change s * ⟪withinNormal D Y x, withinNormal D Y x⟫ = s
    rw [real_inner_self_eq_norm_sq, n1]; ring
  exact ⟨c1.inner c2, by rw [p, hs], by rw [p]; exact e⟩

/-- On a strip in the first coordinate the product is periodic with the chart. -/
theorem normalProduct_shift (hD : ∀ q : Pl, ∀ t : ℝ, (q.1, q.2 + t) ∈ D ↔ q ∈ D) {c : ℝ} (hY : ∀ q : Pl, Y (q.1, q.2 + c) = Y q) (q : Pl) : normalProduct ν D Y (q.1, q.2 + c) = normalProduct ν D Y q ∧ withinNormal D Y (q.1, q.2 + c) = withinNormal D Y q := by
  have e : (fun x : Pl => Y (x + (0, c))) = Y := funext fun x => by
    rw [show x + (0, c) = (x.1, x.2 + c) from Prod.ext (add_zero _) rfl]; exact hY x
  have s : ((0, c) : Pl) +ᵥ D = D := by
    ext x
    rw [mem_vadd_set_iff_neg_vadd_mem]
    change -((0, c) : Pl) + x ∈ D ↔ _
    rw [show -((0, c) : Pl) + x = (x.1, x.2 + -c) from Prod.ext (by simp) (by simp [add_comm])]
    exact hD x (-c)
  have k := fderivWithin_comp_add_right (𝕜 := ℝ) (f := Y) (s := D) (x := q) ((0, c) : Pl)
  rw [e, s, show q + (0, c) = (q.1, q.2 + c) from Prod.ext (add_zero _) rfl] at k
  have n : withinNormal D Y (q.1, q.2 + c) = withinNormal D Y q := (congrArg unitCross k).symm
  refine ⟨?_, n⟩
  change ⟪ν (Y _), withinNormal D Y _⟫ = ⟪ν (Y q), withinNormal D Y q⟫
  rw [n, hY]
end chart

/-- The normals of the charts of a regular cut agree up to the side `s`. -/
theorem RegularCut.normals {N X Zc : Pl → ExteriorAmbient} {g m : Pl → Pl} {s S φ : ℝ} {D : Set Pl} (h : RegularCut N X Zc g m s S φ D) (hs : |s| = 1) (dm : DifferentiableAt ℝ m (0, φ)) (jm : 0 < planeJac m (0, φ)) :
    DifferentiableAt ℝ N (s * S, φ) ∧ DifferentiableAt ℝ X (m (0, φ)) ∧ chartNormal N (s * S, φ) = s • chartNormal X (m (0, φ)) := by
  have g0 : g (0, φ) = (s * S, φ) := h.coord.cut.self_of_nhds rfl
  have dN : DifferentiableAt ℝ N (g (0, φ)) := by rw [g0]; exact h.neckSmooth.differentiableAt (by norm_num)
  have dX := h.sheetSmooth.self_of_nhds.differentiableAt (by norm_num)
  have dg := h.coord.smooth.differentiableAt (by norm_num)
  have ss : s * s = 1 := by rw [← sq, ← sq_abs, hs, one_pow]
  have jg : 0 < s * planeJac g (0, φ) := by
    have a1 := h.coord.along.self_of_nhds rfl
    have : planeJac g (0, φ) = (fderiv ℝ g (0, φ) (1, 0)).1 := by simp [planeJac, a1]
    rw [this]; exact h.coord.across.self_of_nhds
  have n1 := chartNormal_comp_sign hs dN dg jg
  have n2 := chartNormal_comp_sign (s := 1) abs_one dX dm (by rwa [one_mul])
  have e : (fun v => N (g v)) =ᶠ[𝓝 (0, φ)] fun v => X (m v) := by filter_upwards [h.neck, h.sheet] with x a b using a.trans b.symm
  have n3 : chartNormal (fun v => N (g v)) (0, φ) = chartNormal (fun v => X (m v)) (0, φ) := by
    simp only [chartNormal]; rw [e.fderiv_eq (𝕜 := ℝ)]
  rw [g0] at n1 dN
  refine ⟨dN, dX, ?_⟩
  rw [n1, n2, one_smul] at n3
  rw [← n3, smul_smul, ss, one_smul]

variable {EF EH I : Type} {T : I → ReferenceSheet} {G : SurfaceCharts EF EH I T} {SF : EF → ℝ} {SH : EH → ℝ} {R : ℝ} {eF : EF × Bool ≃ Σ i, Fin (T i).γ} {eH : EH × Bool ≃ Σ i, Fin (T i).β} {M : Set ExteriorAmbient}

/-- **The normals of the charts agree at the inner points of the cuts**, up to the side of the neck. -/
structure CutNormals (G : SurfaceCharts EF EH I T) (SF : EF → ℝ) (SH : EH → ℝ) (R : ℝ) (eF : EF × Bool ≃ Σ i, Fin (T i).γ) (eH : EH × Bool ≃ Σ i, Fin (T i).β) : Prop where
  full : ∀ (p : EF × Bool) (φ : ℝ), let N := fun y => G.pF p.1 + G.qF p.1 (G.YF p.1 y); let c := cutCircle (T (eF p).1) R (.inl (eF p).2) φ
    DifferentiableAt ℝ N (endSign p.2 * SF p.1, φ) ∧ DifferentiableAt ℝ (G.X (eF p).1) c ∧ chartNormal N (endSign p.2 * SF p.1, φ) = endSign p.2 • chartNormal (G.X (eF p).1) c
  half : ∀ (p : EH × Bool) (φ : ℝ), |φ| < Real.pi / 2 → let N := fun y => 0 + G.qH p.1 (G.YH p.1 y); let c := cutCircle (T (eH p).1) R (.inr (eH p).2) φ
    DifferentiableAt ℝ N (endSign p.2 * SH p.1, φ) ∧ DifferentiableAt ℝ (G.X (eH p).1) c ∧ chartNormal N (endSign p.2 * SH p.1, φ) = endSign p.2 • chartNormal (G.X (eH p).1) c

theorem endSign_unit (r : Bool) : |endSign r| = 1 := by cases r <;> simp [endSign]

/-- The cuts of the constructed surfaces. -/
theorem cutNormals_of_placed {e₁ R₁ K₀ e₂ R₂ e₀ R₀ : ℝ} (HF : FullCutConstants e₁ R₁) (HH : Wide.HalfCutConstants K₀ e₂ R₂) (he1 : e₀ ≤ e₁) (hr1 : R₀ ≤ R₁) (he2 : e₀ ≤ e₂) (hr2 : R₀ ≤ R₂)
    (cuts : CutsPlaced G SF SH R eF eH e₀ R₀) : CutNormals G SF SH R eF eH := by
  refine ⟨fun p φ => ?_, fun p φ hφ => ?_⟩
  · obtain ⟨-, Z, c, hc, hc1, -, k⟩ := cuts.full p
    have r0 := k.radius
    have l0 : filledDoublingScale (T (eF p).1).d ((T (eF p).1).tF (eF p).2).val ≠ 0 := by rw [k.scale]; linarith [k.far]
    exact ((HF _ _ hc hc1 _ _ Z _ _ _ _ _ { k with small := k.small.trans hr1, collar := k.collar.imp fun _ a => ⟨a.1, a.2.1.trans he1, a.2.2⟩ } φ).1).normals (endSign_unit _) ((fullCutPoint_contDiff _ _ _ _ (n := 1)).contDiffAt.differentiableAt (by norm_num)) (fullCutPoint_jacobian_pos l0 r0 _ _ _)
  · obtain ⟨Z, θ, L, -, k⟩ := cuts.half p
    have C := ((HH _ _ _ Z _ θ L _ _ _ _ (k.mono he2 hr2)).2.1 φ hφ).1
    have n := C.normals (endSign_unit _) ((cutPoint_contDiff _ _ _ (n := 1)).contDiffAt.differentiableAt (by norm_num)) (cutPoint_jacobian_pos (by linarith [k.lower]) k.radius _ _)
    rw [← cutCircle_half] at n
    exact n

/-- The domains of the charts on which the normals are taken. -/
def strip (S : ℝ) : Set Pl := {q | |q.1| ≤ S}
theorem strip_convex (S : ℝ) : Convex ℝ (strip S) := by
  have e : strip S = Prod.fst ⁻¹' Icc (-S) S := by ext y; exact abs_le (a := y.1)
  rw [e]
  exact (convex_Icc _ _).linear_preimage (LinearMap.fst ℝ ℝ ℝ)
theorem strip_fat {S : ℝ} (hS : 0 < S) : (_root_.interior (strip S)).Nonempty :=
  ⟨(0, 0), mem_interior_iff_mem_nhds.mpr (mem_of_superset ((isOpen_lt (continuous_abs.comp continuous_fst) continuous_const).mem_nhds (show |((0, 0) : Pl).1| < S by simpa using hS)) fun _ h => (show |_| < S from h).le)⟩

/-- The signed products on the pieces. -/
def pieceProduct (G : SurfaceCharts EF EH I T) (SF : EF → ℝ) (SH : EH → ℝ) (ν : ExteriorAmbient → ExteriorAmbient) (εF : EF → ℝ) (εH : EH → ℝ) (σ : I → ℝ) : EF ⊕ EH ⊕ I → Pl → ℝ
  | .inl e => fun q => εF e * normalProduct ν (strip (SF e)) (fun y => G.pF e + G.qF e (G.YF e y)) q
  | .inr (.inl e) => fun q => εH e * normalProduct ν (halfBox (SH e)) (fun y => 0 + G.qH e (G.YH e y)) (q.1, wrap q.2)
  | .inr (.inr i) => fun q => σ i * normalProduct ν {q | filledDoublingA (T i).d ≤ q.1} (G.X i) q

namespace PiecesOn
variable (h : PiecesOn G SF SH R eF eH M)
include h

theorem edgeStrip (e : EF) {q : Pl} (hq : |q.1| ≤ SF e) (h2 : |q.2| < 4) : ∃ r, 0 < r ∧ EdgeChart M (strip (SF e)) (0, 1) r (fun y => G.pF e + G.qF e (G.YF e y)) q := by
  obtain ⟨r, r0, c⟩ := h.edgeF e q ⟨hq, h2.le⟩
  refine ⟨r, r0, edgeChart_domain c hq ?_⟩
  have near : {y : Pl | |y.2| < 4} ∈ 𝓝 q := (isOpen_lt (continuous_abs.comp continuous_snd) continuous_const).mem_nhds h2
  refine nhdsWithin_eq_nhdsWithin' near ?_
  ext y
  exact ⟨fun ⟨a, b⟩ => ⟨⟨a, (show |y.2| < 4 from b).le⟩, b⟩, fun ⟨a, b⟩ => ⟨a.1, b⟩⟩

variable {ν : ExteriorAmbient → ExteriorAmbient} (hν : unitNormalOn M ν)
include hν

/-- The product on a full neck, at every angle. -/
theorem full_product (e : EF) {q : Pl} (hq : |q.1| ≤ SF e) : let Y := fun y => G.pF e + G.qF e (G.YF e y)
    ContinuousWithinAt (normalProduct ν (strip (SF e)) Y) (strip (SF e)) q ∧ |normalProduct ν (strip (SF e)) Y q| = 1 ∧ ν (Y q) = normalProduct ν (strip (SF e)) Y q • withinNormal (strip (SF e)) Y q := by
  intro Y
  obtain ⟨n, hn⟩ := wrap_same q.2
  set c := n * (2 * Real.pi) with hc
  have per (q : Pl) : Y (q.1, q.2 + -c) = Y q := by
    have := h.chart_periodic (.inl e) q (-n)
    rw [show ((-n : ℤ) : ℝ) * (2 * Real.pi) = -c by push_cast; rw [hc]; ring] at this
    exact this
  have sh := normalProduct_shift (ν := ν) (D := strip (SF e)) (fun _ _ => Iff.rfl) per
  have q0 : ((q.1, q.2 + -c) : Pl) = (q.1, wrap q.2) := Prod.ext rfl (by change q.2 + -c = _; linarith)
  obtain ⟨r, r0, ch⟩ := h.edgeStrip e (q := (q.1, wrap q.2)) hq ((abs_wrap_le_pi _).trans_lt Real.pi_lt_four)
  obtain ⟨a1, a2, a3⟩ := normalProduct_spec hν ch r0 (strip_convex _) (strip_fat (h.posF e))
  rw [← q0] at a1 a2 a3
  rw [(sh q).1] at a2 a3
  rw [(sh q).2] at a3
  change ν (Y (q.1, q.2 + -c)) = _ at a3
  rw [per] at a3
  refine ⟨?_, a2, a3⟩
  have t : Tendsto (fun y : Pl => ((y.1, y.2 + -c) : Pl)) (𝓝[strip (SF e)] q) (𝓝[strip (SF e)] (q.1, q.2 + -c)) :=
    tendsto_nhdsWithin_iff.mpr ⟨((by fun_prop : Continuous fun y : Pl => ((y.1, y.2 + -c) : Pl)).tendsto q).mono_left nhdsWithin_le_nhds, by filter_upwards [self_mem_nhdsWithin] with y hy using hy⟩
  have k := a1.tendsto.comp t
  rw [(sh q).1] at k
  exact k.congr fun y => (sh y).1

theorem half_product (e : EH) {q : Pl} (hq : q ∈ halfBox (SH e)) : let Y := fun y => 0 + G.qH e (G.YH e y)
    ContinuousWithinAt (normalProduct ν (halfBox (SH e)) Y) (halfBox (SH e)) q ∧ |normalProduct ν (halfBox (SH e)) Y q| = 1 ∧ ν (Y q) = normalProduct ν (halfBox (SH e)) Y q • withinNormal (halfBox (SH e)) Y q := by
  intro Y
  obtain ⟨r, r0, ch⟩ := h.edgeH e q hq
  exact normalProduct_spec hν ch r0 (halfBox_convex _) (halfBox_fat (h.posH e))

theorem sheet_product (i : I) {q : Pl} (hq : q ∈ closedOutside (T i) R) :
    ContinuousWithinAt (normalProduct ν {q | filledDoublingA (T i).d ≤ q.1} (G.X i)) {q | filledDoublingA (T i).d ≤ q.1} q ∧ |normalProduct ν {q | filledDoublingA (T i).d ≤ q.1} (G.X i) q| = 1 ∧
      ν (G.X i q) = normalProduct ν {q | filledDoublingA (T i).d ≤ q.1} (G.X i) q • withinNormal {q | filledDoublingA (T i).d ≤ q.1} (G.X i) q := by
  obtain ⟨r, r0, ch⟩ := h.edgeX i q hq
  exact normalProduct_spec hν ch r0 (sideSet_convex _) (sideSet_fat _)
omit h hν in
/-- The products at a common point with agreeing normals. -/
theorem product_at_cut {N X : Pl → ExteriorAmbient} {DN DX : Set Pl} {a b : Pl} {s : ℝ} (cN : Convex ℝ DN) (fN : (_root_.interior DN).Nonempty) (ha : a ∈ DN) (cX : Convex ℝ DX) (fX : (_root_.interior DX).Nonempty) (hb : b ∈ DX) (e : X b = N a)
    (n : DifferentiableAt ℝ N a ∧ DifferentiableAt ℝ X b ∧ chartNormal N a = s • chartNormal X b) : normalProduct ν DN N a = s * normalProduct ν DX X b := by
  obtain ⟨d1, d2, n⟩ := n
  have e1 : withinNormal DN N a = chartNormal N a := congrArg unitCross (d1.fderivWithin (uniqueDiffOn_convex cN fN a ha))
  have e2 : withinNormal DX X b = chartNormal X b := congrArg unitCross (d2.fderivWithin (uniqueDiffOn_convex cX fX b hb))
  rw [normalProduct, normalProduct, e1, e2, n, e, real_inner_smul_right]

/-- The products on a full cut. -/
theorem full_cut_product (cn : CutNormals G SF SH R eF eH) (p : EF × Bool) (φ : ℝ) : normalProduct ν (strip (SF p.1)) (fun y => G.pF p.1 + G.qF p.1 (G.YF p.1 y)) (endSign p.2 * SF p.1, φ) =
    endSign p.2 * normalProduct ν {q | filledDoublingA (T (eF p).1).d ≤ q.1} (G.X (eF p).1) (cutCircle (T (eF p).1) R (.inl (eF p).2) φ) := by
  have ab : |endSign p.2 * SF p.1| = SF p.1 := by rw [abs_mul, endSign_unit, one_mul, abs_of_pos (h.posF _)]
  have sd : endSide ((endSign p.2 * SF p.1, φ) : Pl) = p.2 := endSide_eq (h.posF _) rfl
  have k := h.endF p.1 (q := (endSign p.2 * SF p.1, φ)) ab
  dsimp only at k
  rw [sd] at k
  have k1 : G.X (eF p).1 (cutCircle (T (eF p).1) R (.inl (eF p).2) φ) = G.pF p.1 + G.qF p.1 (G.YF p.1 (endSign p.2 * SF p.1, φ)) := k.1
  have k2 : cutCircle (T (eF p).1) R (.inl (eF p).2) φ ∈ {x : Pl | filledDoublingA (T (eF p).1).d ≤ x.1} := k.2.1.1
  exact product_at_cut (strip_convex _) (strip_fat (h.posF _)) (show _ ∈ strip (SF p.1) from ab.le) (sideSet_convex _) (sideSet_fat _) k2 k1 (cn.full p φ)

/-- The products on a half cut, the end points included. -/
theorem half_cut_product (cn : CutNormals G SF SH R eF eH) (p : EH × Bool) {φ : ℝ} (hφ : |φ| ≤ Real.pi / 2) : normalProduct ν (halfBox (SH p.1)) (fun y => 0 + G.qH p.1 (G.YH p.1 y)) (endSign p.2 * SH p.1, φ) =
    endSign p.2 * normalProduct ν {q | filledDoublingA (T (eH p).1).d ≤ q.1} (G.X (eH p).1) (cutCircle (T (eH p).1) R (.inr (eH p).2) φ) := by
  have pi := Real.pi_pos
  have ab : |endSign p.2 * SH p.1| = SH p.1 := by rw [abs_mul, endSign_unit, one_mul, abs_of_pos (h.posH _)]
  have box {t : ℝ} (ht : |t| ≤ Real.pi / 2) : ((endSign p.2 * SH p.1, t) : Pl) ∈ halfBox (SH p.1) := ⟨ab.le, ht⟩
  have sd (t : ℝ) : endSide ((endSign p.2 * SH p.1, t) : Pl) = p.2 := endSide_eq (h.posH _) rfl
  have pt {t : ℝ} (ht : |t| ≤ Real.pi / 2) : G.X (eH p).1 (cutCircle (T (eH p).1) R (.inr (eH p).2) t) = 0 + G.qH p.1 (G.YH p.1 (endSign p.2 * SH p.1, t)) ∧ cutCircle (T (eH p).1) R (.inr (eH p).2) t ∈ closedOutside (T (eH p).1) R := by
    have w : wrap t = t := wrap_of_abs_lt (by linarith)
    have k := h.endH p.1 (q := (endSign p.2 * SH p.1, t)) ab (by rw [w]; exact ht)
    dsimp only at k
    rw [sd, w] at k
    refine ⟨k.1.trans ?_, k.2.1⟩
    change 0 + G.qH p.1 (G.YH p.1 (_, wrap t)) = _
    rw [w]
  let J : Set ℝ := Ioo (-(Real.pi / 2)) (Real.pi / 2)
  have cJ : φ ∈ closure J := by rw [closure_Ioo (by linarith)]; exact abs_le.mp hφ
  have : (𝓝[J] φ).NeBot := mem_closure_iff_nhdsWithin_neBot.mp cJ
  have c1 := (h.half_product hν p.1 (box hφ)).1
  have c2 := (h.sheet_product hν (eH p).1 (pt hφ).2).1
  have t1 : Tendsto (fun t : ℝ => ((endSign p.2 * SH p.1, t) : Pl)) (𝓝[J] φ) (𝓝[halfBox (SH p.1)] (endSign p.2 * SH p.1, φ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨((by fun_prop : Continuous fun t : ℝ => ((endSign p.2 * SH p.1, t) : Pl)).tendsto φ).mono_left nhdsWithin_le_nhds, by filter_upwards [self_mem_nhdsWithin] with t ht using box (abs_lt.mpr ht).le⟩
  have cc : Continuous (cutCircle (T (eH p).1) R (.inr (eH p).2)) := by
    have e : cutCircle (T (eH p).1) R (.inr (eH p).2) = fun t => cutPoint (filledDoublingC (T (eH p).1).d) ((T (eH p).1).θH (eH p).2) R (0, t) := funext fun t => cutCircle_half _ _ _ _
    rw [e]
    exact (cutPoint_contDiff _ _ _ (n := 1)).continuous.comp (by fun_prop : Continuous fun t : ℝ => ((0, t) : Pl))
  have t2 : Tendsto (cutCircle (T (eH p).1) R (.inr (eH p).2)) (𝓝[J] φ) (𝓝[{q | filledDoublingA (T (eH p).1).d ≤ q.1}] cutCircle (T (eH p).1) R (.inr (eH p).2) φ) :=
    tendsto_nhdsWithin_iff.mpr ⟨(cc.tendsto φ).mono_left nhdsWithin_le_nhds, by filter_upwards [self_mem_nhdsWithin] with t ht using (pt (abs_lt.mpr ht).le).2.1⟩
  refine tendsto_nhds_unique_of_eventuallyEq (c1.tendsto.comp t1) ((c2.tendsto.comp t2).const_mul (endSign p.2)) ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : |t| < Real.pi / 2 := abs_lt.mpr ht
  exact product_at_cut (DX := {x : Pl | filledDoublingA (T (eH p).1).d ≤ x.1}) (halfBox_convex _) (halfBox_fat (h.posH _)) (box ht'.le) (sideSet_convex _) (sideSet_fat _) (pt ht'.le).2.1 (pt ht'.le).1 (cn.half p t ht')

/-- **The signed products are one constant on the surface.** -/
theorem product_constant [Finite EF] [Finite EH] [Finite I] (hM : IsPreconnected M) (cn : CutNormals G SF SH R eF eH) {εF : EF → ℝ} {εH : EH → ℝ} {σ : I → ℝ} (σ1 : ∀ i, |σ i| = 1) (eF1 : ∀ e, |εF e| = 1) (eH1 : ∀ e, |εH e| = 1)
    (oF : ∀ p : EF × Bool, σ (eF p).1 * endSign p.2 = εF p.1) (oH : ∀ p : EH × Bool, σ (eH p).1 * endSign p.2 = εH p.1) : ∃ c : ℝ, (c = 1 ∨ c = -1) ∧ ∀ k, ∀ q ∈ pieceDomain T SF SH R k, pieceProduct G SF SH ν εF εH σ k q = c := by
  let _ : TopologicalSpace (EF ⊕ EH ⊕ I) := ⊥
  have : DiscreteTopology (EF ⊕ EH ⊕ I) := ⟨rfl⟩
  have sq (b : Bool) : endSign b * endSign b = 1 := by cases b <;> simp [endSign]
  have gl := h.gluing
  have flip (s a b : ℝ) (hs : s * s = 1) : a * b = a * s * (s * b) := by linear_combination (-(a * b)) * hs
  obtain ⟨w, hw⟩ := gl.exists_function hM (u := pieceProduct G SF SH ν εF εH σ) (by
    rintro (e | e | i) q _ q' ⟨s1, n, s2⟩
    · have k := (normalProduct_shift (ν := ν) (D := strip (SF e)) (Y := fun y => G.pF e + G.qF e (G.YF e y)) (fun _ _ => Iff.rfl) (fun q => h.chart_periodic (.inl e) q n) q).1
      rw [s1, ← s2] at k
      exact congrArg (εF e * ·) k
    · change εH e * normalProduct ν _ _ (q'.1, wrap q'.2) = εH e * normalProduct ν _ _ (q.1, wrap q.2)
      rw [s2, wrap_shift, s1]
    · have k := (normalProduct_shift (ν := ν) (D := {q : Pl | filledDoublingA (T i).d ≤ q.1}) (Y := G.X i) (fun _ _ => Iff.rfl) (fun q => h.chartX_period i q n) q).1
      rw [s1, ← s2] at k
      exact congrArg (σ i * ·) k) (by
    rintro (e | e | i) q hq
    · have k := h.full_cut_product hν cn (e, endSide q) q.2
      have es : ((endSign (endSide q) * SF e, q.2) : Pl) = q := Prod.ext (endSide_spec (h.posF e) hq) rfl
      simp only [es] at k
      refine Eq.trans ?_ (congrArg (εF e * ·) k).symm
      rw [← oF (e, endSide q)]
      exact flip _ _ _ (sq _)
    · have k := h.half_cut_product hν cn (e, endSide q) (φ := wrap q.2) hq.2
      have es : ((endSign (endSide q) * SH e, wrap q.2) : Pl) = (q.1, wrap q.2) := Prod.ext (endSide_spec (h.posH e) hq.1) rfl
      simp only [es] at k
      refine Eq.trans ?_ (congrArg (εH e * ·) k).symm
      rw [← oH (e, endSide q)]
      exact flip _ _ _ (sq _)
    · exact absurd hq (notMem_empty q))
  have cw : ContinuousOn w M := gl.continuousOn_function hM hw (by
    rintro (e | e | i) q hq
    · exact continuousWithinAt_const.mul (h.full_product hν e hq).1
    · have b : ((q.1, wrap q.2) : Pl) ∈ halfBox (SH e) := hq
      have ev : ∀ᶠ y : Pl in 𝓝 q, wrap y.2 = y.2 - 2 * Real.pi * round (q.2 / (2 * Real.pi)) := (continuous_snd.tendsto q).eventually (wrap_eventually (by have := hq.2; linarith [Real.pi_pos]))
      have cn : ContinuousAt (fun y : Pl => wrap y.2) q := (by fun_prop : ContinuousAt (fun y : Pl => y.2 - 2 * Real.pi * round (q.2 / (2 * Real.pi))) q).congr (ev.mono fun _ h => h.symm)
      have t : Tendsto (fun y : Pl => ((y.1, wrap y.2) : Pl)) (𝓝[pieceDomain T SF SH R (.inr (.inl e))] q) (𝓝[halfBox (SH e)] (q.1, wrap q.2)) :=
        tendsto_nhdsWithin_iff.mpr ⟨(continuousAt_fst.prodMk cn).mono_left nhdsWithin_le_nhds, by filter_upwards [self_mem_nhdsWithin] with y hy using hy⟩
      exact ((h.half_product hν e b).1.tendsto.comp t).const_mul (εH e)
    · exact continuousWithinAt_const.mul ((h.sheet_product hν i hq).1.mono fun y hy => hy.1))
  have ab (k) (q) (hq : q ∈ pieceDomain T SF SH R k) : |pieceProduct G SF SH ν εF εH σ k q| = 1 := by
    rcases k with e | e | i
    · exact (abs_mul _ _).trans (by rw [eF1, (h.full_product hν e hq).2.1, one_mul])
    · exact (abs_mul _ _).trans (by rw [eH1, (h.half_product hν e (q := (q.1, wrap q.2)) hq).2.1, one_mul])
    · exact (abs_mul _ _).trans (by rw [σ1, (h.sheet_product hν i hq).2.1, one_mul])
  have maps : MapsTo w M ({1, -1} : Set ℝ) := fun X hX => by
    obtain ⟨k, q, hq, rfl⟩ := gl.cover hM hX
    rw [hw k q hq]
    exact (abs_eq zero_le_one).mp (ab k q hq)
  obtain ⟨i₀, q₀, h₀, -⟩ := h.one
  have m₀ := gl.into (.inr (.inr i₀)) q₀ h₀
  refine ⟨w (G.X i₀ q₀), maps m₀, fun k q hq => ?_⟩
  rw [← hw k q hq]
  exact hM.constant_of_mapsTo ((Set.toFinite _).isDiscrete) cw maps (gl.into k q hq) m₀

/-- **One unit normal of the surface which is the signed normal of the chart in every piece.** -/
theorem exists_normal [Finite EF] [Finite EH] [Finite I] (hM : IsPreconnected M) (cn : CutNormals G SF SH R eF eH) {εF : EF → ℝ} {εH : EH → ℝ} {σ : I → ℝ} (σ1 : ∀ i, |σ i| = 1) (eF1 : ∀ e, |εF e| = 1) (eH1 : ∀ e, |εH e| = 1)
    (oF : ∀ p : EF × Bool, σ (eF p).1 * endSign p.2 = εF p.1) (oH : ∀ p : EH × Bool, σ (eH p).1 * endSign p.2 = εH p.1) : ∃ ν' : ExteriorAmbient → ExteriorAmbient, unitNormalOn M ν' ∧
      (∀ e, ∀ q : Pl, |q.1| < SF e → ν' (G.pF e + G.qF e (G.YF e q)) = εF e • chartNormal (fun y => G.pF e + G.qF e (G.YF e y)) q) ∧
      (∀ e, ∀ q : Pl, |q.1| < SH e → |q.2| < Real.pi / 2 → ν' (0 + G.qH e (G.YH e q)) = εH e • chartNormal (fun y => 0 + G.qH e (G.YH e y)) q) ∧
      ∀ i, ∀ q ∈ closedOutside (T i) R, filledDoublingA (T i).d < q.1 → ν' (G.X i q) = σ i • chartNormal (G.X i) q := by
  obtain ⟨c, c1, hc⟩ := h.product_constant hν hM cn σ1 eF1 eH1 oF oH
  have key {ε P : ℝ} {N n : ExteriorAmbient} (e1 : |ε| = 1) (p1 : |P| = 1) (hN : N = P • n) (e : ε * P = c) : c • N = ε • n := by
    have p2 : P * P = 1 := by rw [← abs_mul_abs_self, p1, one_mul]
    rw [hN, smul_smul, ← e, mul_assoc, p2, mul_one]
  refine ⟨fun X => c • ν X, ?_, fun e q hq => ?_, fun e q hq hφ => ?_, fun i q hq ha => ?_⟩
  · refine ⟨hν.1.const_smul c, fun X hX => ⟨?_, ?_⟩⟩
    · rw [norm_smul, (hν.2 X hX).1, mul_one]
      rcases c1 with rfl | rfl <;> simp
    · have k := (hν.2 X hX).2
      unfold normalAt at k ⊢
      simp only [real_inner_smul_right]
      exact k.const_mul_left c
  · obtain ⟨-, a2, a3⟩ := h.full_product hν e hq.le
    have w : withinNormal (strip (SF e)) (fun y => G.pF e + G.qF e (G.YF e y)) q = chartNormal (fun y => G.pF e + G.qF e (G.YF e y)) q :=
      congrArg unitCross (fderivWithin_of_mem_nhds (mem_of_superset ((isOpen_lt (continuous_abs.comp continuous_fst) continuous_const).mem_nhds hq) fun _ h => (show |_| < SF e from h).le))
    rw [w] at a3
    exact key (eF1 e) a2 a3 (hc (.inl e) q hq.le)
  · have wr : wrap q.2 = q.2 := wrap_of_abs_lt (by linarith [Real.pi_pos])
    obtain ⟨-, a2, a3⟩ := h.half_product hν e (q := q) ⟨hq.le, hφ.le⟩
    have w : withinNormal (halfBox (SH e)) (fun y => 0 + G.qH e (G.YH e y)) q = chartNormal (fun y => 0 + G.qH e (G.YH e y)) q :=
      congrArg unitCross (fderivWithin_of_mem_nhds (mem_of_superset (((isOpen_lt (continuous_abs.comp continuous_fst) continuous_const).inter (isOpen_lt (continuous_abs.comp continuous_snd) continuous_const)).mem_nhds (show q ∈ {y : Pl | |y.1| < SH e} ∩ {y : Pl | |y.2| < Real.pi / 2} from ⟨hq, hφ⟩))
        fun y h => ⟨(show |y.1| < SH e from h.1).le, (show |y.2| < Real.pi / 2 from h.2).le⟩))
    rw [w] at a3
    have k := hc (.inr (.inl e)) q ⟨hq.le, by rw [wr]; exact hφ.le⟩
    change εH e * normalProduct ν _ _ (q.1, wrap q.2) = c at k
    rw [wr] at k
    exact key (eH1 e) a2 a3 k
  · obtain ⟨-, a2, a3⟩ := h.sheet_product hν i hq
    have w : withinNormal {q | filledDoublingA (T i).d ≤ q.1} (G.X i) q = chartNormal (G.X i) q := congrArg unitCross (fderivWithin_of_mem_nhds (sideSet_interior _ ha))
    rw [w] at a3
    exact key (σ1 i) a2 a3 (hc (.inr (.inr i)) q hq)
end PiecesOn


end Steklov.Realization.Nonlinear
