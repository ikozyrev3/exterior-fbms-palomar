module

public import SteklovLean.Realization.Nonlinear.MinimalHalfCut
public import SteklovLean.Realization.Nonlinear.PieceCut

@[expose] public section

/-! **The normals and the coordinates at the half cuts**: `halfCut_compat` gives the coordinate change to the neck and the relation of the normals inside the cut, `Atlas.oriented` the relation on the closed cut. -/
noncomputable section
open scoped NNReal ContDiff Topology RealInnerProductSpace
open Set Filter Function Metric
namespace Steklov.Realization.Nonlinear
open Analytic Holder Neck Collar Jets Interface
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.FreeBoundary SteklovLean.Realization.Finite.InitialError SteklovLean.Realization.Finite.AnnulusGraph
open SteklovLean.Realization.Finite.BridgeScale hiding patchPoint
open SteklovLean.Realization.Finite.BridgeTail SteklovLean.Realization.Flux SteklovLean.Realization.Flux.EndDecay
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000
set_option autoImplicit false
local instance localInstance_91134c19_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
local notation "Pl" => ℝ × ℝ

/-- Beyond the neck and near the cut the sheet is its collar chart. -/
theorem IsHalfCut.sheet_eq {T : ReferenceSheet} {N X : Pl → ExteriorAmbient} {Z : ℂ → ExteriorAmbient} {j : Fin T.β} {θ : Real.Angle} {a S s R e₀ R₀ : ℝ} (h : IsHalfCut T N X Z j θ a S s R e₀ R₀) (small : R₀ ≤ 1 / 4) {x : Pl} (hx : Real.exp x.1 < 37 / 20) :
    X (cutPoint (filledDoublingC T.d) (T.θH j) R x) = cutChart R Z x := by
  have r3 : R ≤ 1 / 4 := h.small.trans small
  obtain ⟨hθ, c2, c3, ⟨O, Zs, eZ, eX⟩, -, ha, hS, hs, hR, hcut, -, -, edge, apart, -⟩ := h
  have pi := Real.pi_gt_three
  have hc : 0 < filledDoublingC T.d := by linarith
  have hsc := filledDoublingScale_side T.pole.le T.le_half
  have e : centreCoord (sheetTau T.tF (.inr j)) (mixAngle T.θF T.θH (.inr j)) (filledDoublingScale T.d (sheetTau T.tF (.inr j))) (cutPoint (filledDoublingC T.d) (T.θH j) R x) = polarPoint R x := by
    change centreCoord (Real.artanh (filledDoublingC T.d)) (T.θH j) (filledDoublingScale T.d (filledDoublingA T.d)) _ = _
    rw [hsc]
    exact centreCoord_cutPoint hc hR _ (by nlinarith [Real.exp_pos x.1])
  rw [eX, gluedChart_near (j := .inr j) apart (by rw [e, norm_polarPoint hR]; nlinarith), e, eZ]
  rfl

theorem halfCut_compat : ∃ e₀ R₀ : ℝ, 0 < e₀ ∧ 0 < R₀ ∧ ∀ (T : ReferenceSheet) (N X : Pl → ExteriorAmbient) (Z : ℂ → ExteriorAmbient) (j : Fin T.β) (θ : Real.Angle) (a S s R : ℝ), IsHalfCut T N X Z j θ a S s R e₀ R₀ →
    NeckChange N X (cutPoint (filledDoublingC T.d) (T.θH j) R) s S (cutChange (halfFrame (filledDoublingC T.d) θ) a s R Z) ∧
    ∀ φ : ℝ, |φ| < Real.pi / 2 → DifferentiableAt ℝ N (s * S, φ) ∧ DifferentiableAt ℝ X (cutPoint (filledDoublingC T.d) (T.θH j) R (0, φ)) ∧
      chartNormal N (s * S, φ) = s • chartNormal X (cutPoint (filledDoublingC T.d) (T.θH j) R (0, φ)) := by
  obtain ⟨e₀, R₀, h1, h2, H⟩ := halfCut_change
  refine ⟨e₀, min R₀ (1 / 4), h1, lt_min h2 (by norm_num), fun T N X Z j θ a S s R h => ?_⟩
  obtain ⟨reg, cl⟩ := H T N X Z j θ a S s R (h.mono le_rfl (min_le_left _ _))
  generalize cutChange (halfFrame (filledDoublingC T.d) θ) a s R Z = g at reg cl ⊢
  have ex (φ : ℝ) : ∀ᶠ x : Pl in 𝓝 (0, φ), Real.exp x.1 < 37 / 20 := by
    refine (by fun_prop : ContinuousAt (fun x : Pl => Real.exp x.1) (0, φ)).eventually (gt_mem_nhds ?_)
    simp; norm_num
  refine ⟨⟨fun φ hφ => (cl φ hφ).1, fun φ hφ => (cl φ hφ).2.1, fun φ hφ => ?_⟩, fun φ hφ => ?_⟩
  · filter_upwards [(cl φ hφ).2.2.2, nhdsWithin_le_nhds (ex φ)] with x a b
    exact ⟨a.1, a.2.1, a.2.2.trans (h.sheet_eq (min_le_right _ _) b).symm⟩
  · have C := reg φ hφ
    have g0 : g (0, φ) = (s * S, φ) := C.coord.cut.self_of_nhds rfl
    have dN : DifferentiableAt ℝ N (g (0, φ)) := by rw [g0]; exact C.neckSmooth.differentiableAt (by norm_num)
    have dX := C.sheetSmooth.self_of_nhds.differentiableAt (by norm_num)
    have dg := C.coord.smooth.differentiableAt (by norm_num)
    have dm : DifferentiableAt ℝ (cutPoint (filledDoublingC T.d) (T.θH j) R) (0, φ) := (cutPoint_contDiff _ _ _ (n := 1)).contDiffAt.differentiableAt (by norm_num)
    have hs := h.sign
    have ss : s * s = 1 := by rw [← sq, ← sq_abs, hs, one_pow]
    have jg : 0 < s * planeJac g (0, φ) := by
      have a1 := C.coord.along.self_of_nhds rfl
      have a2 := C.coord.across.self_of_nhds
      have : planeJac g (0, φ) = (fderiv ℝ g (0, φ) (1, 0)).1 := by simp [planeJac, a1]
      rw [this]; exact a2
    have jm := cutPoint_jacobian_pos (c := filledDoublingC T.d) (by linarith [h.lower]) h.radius (T.θH j) (0, φ)
    have n1 := chartNormal_comp_sign hs dN dg jg
    have n2 := chartNormal_comp_sign (s := 1) abs_one dX dm (by rwa [one_mul])
    have e : (fun v => N (g v)) =ᶠ[𝓝 (0, φ)] fun v => X (cutPoint (filledDoublingC T.d) (T.θH j) R v) := by
      filter_upwards [C.neck, C.sheet] with x a b using a.trans b.symm
    have n3 : chartNormal (fun v => N (g v)) (0, φ) = chartNormal (fun v => X (cutPoint (filledDoublingC T.d) (T.θH j) R v)) (0, φ) := by
      simp only [chartNormal]; rw [e.fderiv_eq (𝕜 := ℝ)]
    rw [g0] at n1 dN
    refine ⟨dN, dX, ?_⟩
    rw [n1, n2, one_smul] at n3
    rw [← n3, smul_smul, ss, one_smul]

/-- The normal of a chart with edge is continuous. -/
theorem edge_normal_continuous {D : Set Pl} {w : Pl} {ρ : ℝ} {Y E : Pl → ExteriorAmbient} {x : Pl} (h : IsEdgeExtension D w ρ Y x E) (hρ : 0 < ρ) (cv : Convex ℝ D) (fat : (_root_.interior D).Nonempty) (hx : x ∈ D) :
    ContinuousWithinAt (fun y => unitCross (fderivWithin ℝ Y D y)) D x := by
  have near := h.deriv_near cv fat
  have inj : Injective (fderiv ℝ E x) := (injective_iff_map_eq_zero _).mpr fun v hv => by
    have k := h.lower v
    rw [hv, norm_zero] at k
    exact norm_le_zero_iff.mp (nonpos_of_mul_nonpos_right k hρ)
  have c1 := h.smooth.fderiv_right (m := 1) (by norm_num)
  obtain ⟨O, hO, cO⟩ := c1.contDiffOn (m := 1) le_rfl (by simp)
  have cx : ContinuousAt (fun z => crossOf (fderiv ℝ E z)) x := (crossOf_continuousOn cO.continuousOn).continuousAt (by simpa using hO)
  have cn : ContinuousAt (fun z => unitCross (fderiv ℝ E z)) x := (cx.norm.inv₀ (norm_ne_zero_iff.mpr (crossOf_ne_zero inj))).smul cx
  exact cn.continuousWithinAt.congr_of_eventuallyEq (near.mono fun y hy => congrArg unitCross hy.2) (congrArg unitCross (near.self_of_nhdsWithin hx).2)

variable {M : Set ExteriorAmbient} {EF EH I : Type} {T : I → ReferenceSheet} {G : SurfaceCharts EF EH I T} {SF : EF → ℝ} {SH : EH → ℝ} {R m : ℝ} {eH : EH × Bool ≃ Σ i, Fin (T i).β}
namespace Atlas
variable (h : G.IsBrokenAtlas SF SH R m M eH)
include h

/-- **The normals agree on the closed cuts** if they agree inside them. -/
theorem oriented (inn : ∀ (c : EH × Bool) (φ : ℝ), |φ| < Real.pi / 2 → DifferentiableAt ℝ (fun y => G.qH c.1 (G.YH c.1 y)) (endSign c.2 * SH c.1, φ) ∧ DifferentiableAt ℝ (G.X (eH c).1) (cutOf T R eH c (0, φ)) ∧
      chartNormal (fun y => G.qH c.1 (G.YH c.1 y)) (endSign c.2 * SH c.1, φ) = endSign c.2 • chartNormal (G.X (eH c).1) (cutOf T R eH c (0, φ))) : Oriented G SH R eH := by
  have pi := Real.pi_pos
  have ex : Real.exp ((0 : ℝ)) < 37 / 20 := by norm_num
  have open' (c : EH × Bool) (φ : ℝ) (hφ : |φ| < Real.pi / 2) : unitCross (fderivWithin ℝ (fun y => G.qH c.1 (G.YH c.1 y)) (halfBox (SH c.1)) (endSign c.2 * SH c.1, φ)) =
      endSign c.2 • unitCross (fderivWithin ℝ (G.X (eH c).1) {q | filledDoublingA (T (eH c).1).d ≤ q.1} (cutOf T R eH c (0, φ))) := by
    obtain ⟨d1, d2, n⟩ := inn c φ hφ
    rw [d1.fderivWithin (uniqueDiffOn_convex (halfBox_convex _) (halfBox_fat (h.length _)) _ (end_mem h c hφ.le)),
      d2.fderivWithin (uniqueDiffOn_convex (sideSet_convex _) (sideSet_fat _) _ (cutOf_mem h c (x := (0, φ)) le_rfl ex hφ.le).1)]
    exact n
  intro c φ hφ
  let J : Set ℝ := Ioo (-(Real.pi / 2)) (Real.pi / 2)
  have cJ : φ ∈ closure J := by rw [closure_Ioo (by linarith)]; exact abs_le.mp hφ
  haveI : (𝓝[J] φ).NeBot := mem_closure_iff_nhdsWithin_neBot.mp cJ
  have m₀ := end_mem h c hφ
  have m₁ := cutOf_mem h c (x := (0, φ)) le_rfl ex hφ
  obtain ⟨E₁, h1⟩ := (neck_edge h c.1 m₀).extends_
  obtain ⟨E₂, h2⟩ := (sheet_edge h (eH c).1 m₁).extends_
  have c1 := edge_normal_continuous h1 (neck_rate h c.1 _) (halfBox_convex _) (halfBox_fat (h.length _)) m₀
  have c2 := edge_normal_continuous h2 (sheet_rate h (eH c).1 _) (sideSet_convex _) (sideSet_fat _) m₁.1
  have t1 : Tendsto (fun t : ℝ => ((endSign c.2 * SH c.1, t) : Pl)) (𝓝[J] φ) (𝓝[halfBox (SH c.1)] (endSign c.2 * SH c.1, φ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨((by fun_prop : Continuous fun t : ℝ => ((endSign c.2 * SH c.1, t) : Pl)).tendsto φ).mono_left nhdsWithin_le_nhds, by
      filter_upwards [self_mem_nhdsWithin] with t ht using end_mem h c (abs_lt.mpr ht).le⟩
  have t2 : Tendsto (fun t : ℝ => cutOf T R eH c (0, t)) (𝓝[J] φ) (𝓝[{q | filledDoublingA (T (eH c).1).d ≤ q.1}] cutOf T R eH c (0, φ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨(((cutPoint_contDiff _ _ _ (n := 1)).continuous.comp (by fun_prop : Continuous fun t : ℝ => ((0, t) : Pl))).tendsto φ).mono_left nhdsWithin_le_nhds, by
      filter_upwards [self_mem_nhdsWithin] with t ht using (cutOf_mem h c (x := (0, t)) le_rfl ex (abs_lt.mpr ht).le).1⟩
  refine tendsto_nhds_unique_of_eventuallyEq (c1.tendsto.comp t1) ((c2.tendsto.comp t2).const_smul (endSign c.2)) ?_
  filter_upwards [self_mem_nhdsWithin] with t ht using open' c t (abs_lt.mpr ht)
end Atlas


end Steklov.Realization.Nonlinear
