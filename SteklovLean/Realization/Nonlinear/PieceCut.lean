module

public import SteklovLean.Realization.Nonlinear.MinimalCut
public import SteklovLean.Realization.Nonlinear.PieceLocal

@[expose] public section

/-! **The local properties of the global height at the cuts.** The chart is the sheet in the polar coordinates of the cut; the height is the glued height. -/
noncomputable section
open scoped NNReal ContDiff Topology RealInnerProductSpace
open Set Filter Function Metric
namespace Steklov.Realization.Nonlinear
open Analytic Holder Neck Collar Jets
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.FreeBoundary SteklovLean.Realization.Finite.InitialError SteklovLean.Realization.Finite.AnnulusGraph
open SteklovLean.Realization.Finite.BridgeScale hiding patchPoint
open SteklovLean.Realization.Flux SteklovLean.Realization.Flux.EndDecay
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000
set_option autoImplicit false
local instance localInstance_458672f1_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
local notation "Pl" => ℝ × ℝ
local notation "Phase" => ExteriorAmbient × ExteriorAmbient
variable {M : Set ExteriorAmbient}

theorem comp_near {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : Pl → F} {g : Pl → Pl} {f' : Pl →L[ℝ] F} {g' : Pl →L[ℝ] Pl} {B D : Set Pl} {x : Pl} (hf : HasFDerivWithinAt f f' D (g x)) (hg : HasFDerivWithinAt g g' B x) (ev : ∀ᶠ z in 𝓝[B] x, g z ∈ D) :
    HasFDerivWithinAt (fun z => f (g z)) (f'.comp g') B x := by
  have n1 : 𝓝[g ⁻¹' D ∩ B] x = 𝓝[B] x := nhdsWithin_inter_of_mem ev
  have k : HasFDerivWithinAt (fun z => f (g z)) (f'.comp g') (g ⁻¹' D ∩ B) x := hf.comp x (hg.mono inter_subset_right) fun z hz => hz.1
  exact k.mono_of_mem_nhdsWithin (by rw [← n1]; exact self_mem_nhdsWithin)

/-- A height with the local properties has a flat graph in every chart at an inner point. -/
theorem IsHeightAt.flat {r : ExteriorAmbient → ℝ} {μ : ℝ} {ν : ExteriorAmbient → ExteriorAmbient} {β : Phase × ℝ → Phase} {w : ExteriorAmbient → ℝ} (hν : unitNormalOn M ν) (ext : ∀ X ∈ M, 1 ≤ ‖X‖) {E : Pl → ExteriorAmbient} {D : Set Pl} {z : Pl}
    (h : IsHeightAt M r μ ν β w (E z)) (c : InitialError.surfaceChart M E D z) (hz : z ∈ _root_.interior D) : FlatAt (graphOver β ν w ∘ E) z := by
  obtain ⟨E', D', x, c', e, -, -, l⟩ := h
  obtain ⟨J, cJ, J0, -, eq, dJ⟩ := chart_change c c' e.symm
  have nh : 𝓝[D] z = 𝓝 z := nhdsWithin_eq_nhds.mpr (mem_interior_iff_mem_nhds.mp hz)
  rw [nh] at eq
  have iJ : Injective (fderiv ℝ J z) := by
    have k := c.inj
    rw [dJ] at k
    exact Injective.of_comp (f := fderiv ℝ E' x) k
  rcases l with ⟨i, cG, tr⟩ | ⟨n, v', h1, -⟩
  · obtain ⟨s, hs, ev⟩ := sign_near hν c'
    have k := tr s hs (by rw [← e]; exact ev.self_of_nhdsWithin c'.mem)
    rw [trace_smul] at k
    have s0 : s ≠ 0 := fun q => by rw [q, abs_zero] at hs; exact zero_ne_one hs
    exact FlatAt.comp ((mul_eq_zero.mp k).resolve_left s0) cG cJ iJ J0 (eq.mono fun q hq => congrArg (graphOver β ν w) hq)
  · exfalso
    obtain ⟨u, hu⟩ : ∃ u, fderiv ℝ J z u = v' := (LinearMap.injective_iff_surjective (f := (fderiv ℝ J z : Pl →ₗ[ℝ] Pl))).mp iJ v'
    have k := interior_off_sphere ext c hz n u
    rw [dJ] at k
    change ⟪_, fderiv ℝ E' x (fderiv ℝ J z u)⟫ = 0 at k
    rw [hu, h1, inner_neg_right, real_inner_self_eq_norm_sq, n] at k
    norm_num at k

theorem cutBand_convex : Convex ℝ cutBand := by
  have e : cutBand = {x : Pl | -(Real.pi / 2) ≤ x.2} ∩ {x : Pl | x.2 ≤ Real.pi / 2} := by ext x; change |x.2| ≤ Real.pi / 2 ↔ _; rw [abs_le]; rfl
  rw [e]
  exact ((convex_Ici _).is_linear_preimage (f := fun q : Pl => q.2) ⟨fun _ _ => rfl, fun _ _ => rfl⟩).inter ((convex_Iic _).is_linear_preimage (f := fun q : Pl => q.2) ⟨fun _ _ => rfl, fun _ _ => rfl⟩)

theorem cutBand_nhds {x : Pl} (h : |x.2| < Real.pi / 2) : cutBand ∈ 𝓝 x := mem_of_superset ((isOpen_lt (by fun_prop : Continuous fun z : Pl => |z.2|) continuous_const).mem_nhds h) fun z (h : |z.2| < Real.pi / 2) => (h.le : |z.2| ≤ Real.pi / 2)

/-- The half of the strip on the side of the neck. -/
def innerBand : Set Pl := cutBand ∩ {x | x.1 ≤ 0}
theorem innerBand_convex : Convex ℝ innerBand := cutBand_convex.inter ((convex_Iic _).is_linear_preimage (f := fun q : Pl => q.1) ⟨fun _ _ => rfl, fun _ _ => rfl⟩)
theorem innerBand_fat : (_root_.interior innerBand).Nonempty := by
  refine ⟨(-1, 0), mem_interior_iff_mem_nhds.mpr (inter_mem (cutBand_nhds (by simp; positivity)) ?_)⟩
  exact mem_of_superset ((isOpen_lt continuous_fst continuous_const).mem_nhds (show ((-1, 0) : Pl).1 < 0 by norm_num)) fun z (h : z.1 < 0) => (h.le : z.1 ≤ 0)

/-- **The neck in the coordinates `m` of the cut**, on the closed strip. -/
structure NeckChange (N X : Pl → ExteriorAmbient) (m : Pl → Pl) (s S : ℝ) (g : Pl → Pl) : Prop where
  base : ∀ φ : ℝ, |φ| ≤ Real.pi / 2 → g (0, φ) = (s * S, φ)
  smooth : ∀ φ : ℝ, |φ| ≤ Real.pi / 2 → ContDiffWithinAt ℝ 2 g cutBand (0, φ)
  near : ∀ φ : ℝ, |φ| ≤ Real.pi / 2 → ∀ᶠ x in 𝓝[cutBand] ((0, φ) : Pl), (x.1 ≤ 0 → s * (g x).1 ≤ S) ∧ |(g x).2| ≤ Real.pi / 2 ∧ N (g x) = X (m x)

/-- On the side of the neck the coordinates are in the neck. -/
theorem NeckChange.inner {N X : Pl → ExteriorAmbient} {m : Pl → Pl} {s S : ℝ} {g : Pl → Pl} (h : NeckChange N X m s S g) (hs : |s| = 1) (hS : 0 < S) {φ : ℝ} (hφ : |φ| ≤ Real.pi / 2) : ∀ᶠ x in 𝓝[innerBand] ((0, φ) : Pl), g x ∈ halfBox S := by
  have sub : 𝓝[innerBand] ((0, φ) : Pl) ≤ 𝓝[cutBand] (0, φ) := nhdsWithin_mono _ inter_subset_left
  have c : Tendsto (fun x => s * (g x).1) (𝓝[cutBand] ((0, φ) : Pl)) (𝓝 (s * (g (0, φ)).1)) := (continuous_const.mul continuous_fst).continuousAt.tendsto.comp (h.smooth φ hφ).continuousWithinAt
  have ss : s * s = 1 := by rw [← sq, ← sq_abs, hs, one_pow]
  have p : 0 < s * (g (0, φ)).1 := by rw [h.base φ hφ, ← mul_assoc, ss, one_mul]; exact hS
  filter_upwards [sub (h.near φ hφ), sub (c.eventually (lt_mem_nhds p)), self_mem_nhdsWithin] with x h1 h2 h3
  refine ⟨?_, h1.2.1⟩
  have a : |(g x).1| = s * (g x).1 := by rw [← abs_of_pos h2, abs_mul, hs, one_mul]
  rw [a]; exact h1.1 h3.2

/-- The angle is not changed on the cut. -/
theorem NeckChange.along {N X : Pl → ExteriorAmbient} {m : Pl → Pl} {s S : ℝ} {g : Pl → Pl} (h : NeckChange N X m s S g) {φ : ℝ} (hφ : |φ| ≤ Real.pi / 2) {g' : Pl →L[ℝ] Pl} (hg : HasFDerivWithinAt g g' cutBand (0, φ)) : g' (0, 1) = (0, 1) := by
  have pi := Real.pi_pos
  let J : Set ℝ := Icc (-(Real.pi / 2)) (Real.pi / 2)
  have hJ : φ ∈ J := abs_le.mp hφ
  have l : HasDerivWithinAt (fun t : ℝ => ((0, t) : Pl)) (0, 1) J φ := ((hasDerivAt_const φ (0 : ℝ)).prodMk (hasDerivAt_id φ)).hasDerivWithinAt
  have d1 : HasDerivWithinAt (fun t : ℝ => g (0, t)) (g' (0, 1)) J φ := hg.comp_hasDerivWithinAt φ l fun t ht => abs_le.mpr ht
  have d2 : HasDerivWithinAt (fun t : ℝ => g (0, t)) (0, 1) J φ :=
    ((hasDerivAt_const φ (s * S)).prodMk (hasDerivAt_id φ)).hasDerivWithinAt.congr (fun t ht => h.base t (abs_le.mpr ht)) (h.base φ hφ)
  exact (uniqueDiffOn_Icc (by linarith) φ hJ).eq_deriv _ d1 d2

variable {EF EH I : Type} {T : I → ReferenceSheet} {G : SurfaceCharts EF EH I T} {SF : EF → ℝ} {SH : EH → ℝ} {R m : ℝ} {eH : EH × Bool ≃ Σ i, Fin (T i).β}
  {ν : ExteriorAmbient → ExteriorAmbient} {η : ℝ} {V : Set Phase} {β : Phase × ℝ → Phase} {r : ExteriorAmbient → ℝ} {μ : ℝ}

namespace Atlas
variable (h : G.IsBrokenAtlas SF SH R m M eH) {uN : EH → Pl → ℝ} {uS : I → Pl → ℝ}
include h

/-- **The sheet in the polar coordinates of the cut is a chart of the surface.** -/
theorem cut_chart (c : EH × Bool) {φ : ℝ} (hφ : |φ| ≤ Real.pi / 2) : ∃ E : Pl → ExteriorAmbient, InitialError.surfaceChart M E cutBand (0, φ) ∧
    ∀ᶠ z in 𝓝[cutBand] ((0, φ) : Pl), G.X (eH c).1 (cutOf T R eH c z) = E z ∧ unitCross (fderivWithin ℝ (G.X (eH c).1) {q | filledDoublingA (T (eH c).1).d ≤ q.1} (cutOf T R eH c z)) = chartNormal E z := by
  have q0 := cutOf_mem h c (x := (0, φ)) le_rfl (by norm_num) hφ
  obtain ⟨E, hE, ch⟩ := h.charts.sheet_chart h.edges h.pos h.exterior h.hasCharts (filledDoublingScale_pos_all (T (eH c).1).pole.le (T (eH c).1).le_half) (hole_pos h _) q0.1 q0.2
  let k := cutOf T R eH c
  have sk (n : ℕ∞) (x : Pl) : ContDiffAt ℝ n k x := (cutPoint_contDiff _ _ _).contDiffAt
  have dk (x : Pl) : DifferentiableAt ℝ k x := (sk 1 x).differentiableAt (by norm_num)
  have jk (x : Pl) : 0 < planeJac k x := cutPoint_jacobian_pos (doublingC_pos _).ne' h.radius _ x
  have side (x : Pl) (hx : x ∈ cutBand) : filledDoublingA (T (eH c).1).d ≤ (k x).1 := by
    change Real.artanh _ ≤ Real.artanh _ + (polarPoint R x).re / _
    refine le_add_of_nonneg_right (div_nonneg ?_ (doublingC_pos _).le)
    rw [polarPoint_re]
    exact mul_nonneg h.radius.le (mul_nonneg (Real.exp_pos _).le (Real.cos_nonneg_of_neg_pi_div_two_le_of_le (abs_le.mp hx).1 (abs_le.mp hx).2))
  have tk : Tendsto k (𝓝[cutBand] ((0, φ) : Pl)) (𝓝[{q | filledDoublingA (T (eH c).1).d ≤ q.1}] (k (0, φ))) :=
    tendsto_nhdsWithin_iff.mpr ⟨(dk _).continuousAt.continuousWithinAt, by filter_upwards [self_mem_nhdsWithin] with x hx using side x hx⟩
  have mk : map k (𝓝[cutBand] ((0, φ) : Pl)) = 𝓝[{q | filledDoublingA (T (eH c).1).d ≤ q.1}] (k (0, φ)) := by
    refine le_antisymm tk fun W hW => ?_
    exact mem_of_superset (cutPoint_image (doublingC_pos _) h.radius _ hφ hW) (by rintro _ ⟨x, hx, rfl⟩; exact hx.1)
  have near := hE.deriv_near ch.convex ch.fat
  have smE : ∀ᶠ y in 𝓝 (k (0, φ)), ContDiffAt ℝ 2 E y := ch.smooth.eventually (by simp)
  refine ⟨fun z => E (k z), ⟨ch.smooth.comp _ (sk 2 _), ?_, cutBand_convex, ⟨(0, 0), mem_interior_iff_mem_nhds.mpr (cutBand_nhds (by simp; positivity))⟩, hφ, ?_⟩, ?_⟩
  · refine injective_of_cross ?_
    rw [crossOf_comp (ch.smooth.differentiableAt (by norm_num)) (dk _)]
    exact smul_ne_zero (jk _).ne' (crossOf_ne_zero ch.inj)
  · rw [← ch.nhds, ← mk, map_map]; rfl
  · filter_upwards [tk.eventually near, (tk.mono_right nhdsWithin_le_nhds).eventually smE] with z h1 h2
    refine ⟨h1.1, ?_⟩
    rw [h1.2]
    exact (chartNormal_comp (h2.differentiableAt (by norm_num)) (dk z) (jk z)).symm

/-- Beyond the cut the points are strictly outside all cuts. -/
theorem cutOf_strict (p : EH × Bool) {x : Pl} (h0 : 0 < x.1) (hx : Real.exp x.1 < 37 / 20) (j : Fin (T (eH p).1).γ ⊕ Fin (T (eH p).1).β) :
    sheetHole R (T (eH p).1).tF j < holeDist (sheetTau (T (eH p).1).tF j) (mixAngle (T (eH p).1).θF (T (eH p).1).θH j) (cutOf T R eH p x) := by
  by_cases e : j = .inr (eH p).2
  · subst e
    rw [holeDist_cutOf h p hx]
    exact lt_mul_of_one_lt_right (hole_pos h _ _) (Real.one_lt_exp_iff.mpr h0)
  · have lp := filledDoublingScale_pos_all (T (eH p).1).pole.le (T (eH p).1).le_half (sheetTau (T (eH p).1).tF j)
    have k := (h.apart (eH p).1 (cutOf T R eH p x) (.inr (eH p).2) j (Ne.symm e) (by rw [centreCoord_cutOf h.radius h.narrow p hx, norm_polarPoint h.radius]; nlinarith [h.radius])).1
    rw [norm_centreCoord lp] at k
    change R / filledDoublingScale (T (eH p).1).d (sheetTau (T (eH p).1).tF j) < _
    rw [div_lt_iff₀ lp]
    linarith [h.radius]

/-- **The global height has the local properties at the cuts**, if the glued height is `C²` in the coordinates of the cut. -/
theorem cut_isHeightAt (F : FlowSetting M ν η V β) (one : G.CoversOnce SH R M eH) (hu : Agrees T SH R eH uN uS) (ho : Oriented G SH R eH) (P : PieceRegular G SH R m r μ β uN uS) (small : ∀ p : Piece T SH R, |pieceValue uN uS p| < η) (small' : ∀ X ∈ M, |globalHeight G SH R uN uS ν X| < η)
    (rp : ∀ X ∈ M, 0 < r X) (hμ : 0 ≤ μ) (c : EH × Bool) {g : Pl → Pl} (C : NeckChange (fun y => G.qH c.1 (G.YH c.1 y)) (G.X (eH c).1) (cutOf T R eH c) (endSign c.2) (SH c.1) g) {φ : ℝ} (hφ : |φ| ≤ Real.pi / 2)
    (cH : ContDiffWithinAt ℝ 2 (fun z : Pl => if z.1 ≤ 0 then endSign c.2 * uN c.1 (g z) else uS (eH c).1 (cutOf T R eH c z)) cutBand (0, φ)) :
    IsHeightAt M r μ ν β (globalHeight G SH R uN uS ν) (pieceMap G SH R (.inl ⟨c.1, ⟨_, end_mem h c hφ⟩⟩)) := by
  obtain ⟨E, ch, rdE⟩ := cut_chart h c hφ
  let s := endSign c.2
  let N : Pl → ExteriorAmbient := fun y => G.qH c.1 (G.YH c.1 y)
  let B := halfBox (SH c.1)
  let p₀ : Pl := (s * SH c.1, φ)
  have hs : |s| = 1 := by simp only [s]; cases c.2 <;> simp [endSign]
  have ss : s * s = 1 := endSign_mul_self c.2
  have hS := h.length c.1
  have m₀ : p₀ ∈ B := end_mem h c hφ
  have g0 : g (0, φ) = p₀ := C.base φ hφ
  have z0 : ((0, φ) : Pl) ∈ cutBand := hφ
  have z1 : ((0, φ) : Pl) ∈ innerBand := ⟨hφ, le_refl (0 : ℝ)⟩
  have sub : 𝓝[innerBand] ((0, φ) : Pl) ≤ 𝓝[cutBand] (0, φ) := nhdsWithin_mono _ inter_subset_left
  have eN : ∀ᶠ z in 𝓝[cutBand] ((0, φ) : Pl), N (g z) = E z := by filter_upwards [C.near φ hφ, rdE] with z a b using a.2.2.trans b.1
  have e0 : N p₀ = E (0, φ) := by rw [← g0]; exact eN.self_of_nhdsWithin z0
  have inn := C.inner hs hS hφ
  have cg : Tendsto g (𝓝[innerBand] ((0, φ) : Pl)) (𝓝[B] p₀) := tendsto_nhdsWithin_iff.mpr ⟨by rw [← g0]; exact (C.smooth φ hφ).continuousWithinAt.mono_left sub, inn⟩
  let u : Pl → ℝ := fun z => if z.1 ≤ 0 then s * uN c.1 (g z) else uS (eH c).1 (cutOf T R eH c z)
  have u0 : u (0, φ) = s * uN c.1 p₀ := by simp only [u]; rw [g0]; simp
  -- the extension of the neck
  have edge := neck_edge h c.1 m₀
  obtain ⟨EN, hEN⟩ := edge.extends_
  have nearN := hEN.deriv_near (halfBox_convex _) (halfBox_fat hS)
  have injN : Injective (fderiv ℝ EN p₀) := (injective_iff_map_eq_zero _).mpr fun v hv => by
    have k := hEN.lower v
    rw [hv, norm_zero] at k
    exact norm_le_zero_iff.mp (nonpos_of_mul_nonpos_right k (neck_rate h c.1 _))
  -- the sign
  obtain ⟨t, ht, sgn⟩ := sign_near F.normal ch
  have n1 : ⟪chartNormal E (0, φ), chartNormal E (0, φ)⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq]
    change ‖unitCross _‖ ^ 2 = 1
    rw [unitCross_norm ch.inj, one_pow]
  let f : Pl → ℝ := fun y => ⟪ν (N y), unitCross (fderivWithin ℝ N B y)⟫
  have f0 : f p₀ = s * t := by
    have a := ho c φ hφ
    have b := (rdE.self_of_nhdsWithin z0).2
    have d : ν (E (0, φ)) = t • chartNormal E (0, φ) := sgn.self_of_nhdsWithin z0
    change ⟪ν (N p₀), unitCross (fderivWithin ℝ N B p₀)⟫ = _
    rw [e0, d]
    change ⟪_, unitCross (fderivWithin ℝ (fun y => G.qH c.1 (G.YH c.1 y)) (halfBox (SH c.1)) (endSign c.2 * SH c.1, φ))⟫ = _
    rw [a, b, real_inner_smul_left, real_inner_smul_right, n1]; ring
  have fsq (y : Pl) (hy : y ∈ B) : f y ^ 2 = 1 := normal_unit h F.normal (.inl ⟨c.1, ⟨y, hy⟩⟩)
  have cN : ContinuousWithinAt N B p₀ := edge.continuousWithinAt
  have cf : ContinuousWithinAt f B p₀ := by
    have k1 : ContinuousWithinAt (fun y => ν (N y)) B p₀ := (F.normal.1 (N p₀) (into h (.inl ⟨c.1, ⟨p₀, m₀⟩⟩))).comp cN fun y hy => into h (.inl ⟨c.1, ⟨y, hy⟩⟩)
    have c1 := hEN.smooth.fderiv_right (m := 1) (by norm_num)
    obtain ⟨O, hO, cO⟩ := c1.contDiffOn (m := 1) le_rfl (by simp)
    have cx : ContinuousAt (fun z => crossOf (fderiv ℝ EN z)) p₀ := (crossOf_continuousOn cO.continuousOn).continuousAt (by simpa using hO)
    have cn : ContinuousAt (fun z => unitCross (fderiv ℝ EN z)) p₀ := (cx.norm.inv₀ (norm_ne_zero_iff.mpr (crossOf_ne_zero injN))).smul cx
    have k2 : ContinuousWithinAt (fun y => unitCross (fderivWithin ℝ N B y)) B p₀ := cn.continuousWithinAt.congr_of_eventuallyEq (nearN.mono fun y hy => congrArg unitCross hy.2) (congrArg unitCross (nearN.self_of_nhdsWithin m₀).2)
    exact k1.inner k2
  have fn : ∀ᶠ y in 𝓝[B] p₀, f y = s * t := by
    have st : |s * t| = 1 := by rw [abs_mul, hs, ht, one_mul]
    have k := (cf.sub (continuousWithinAt_const (b := s * t))).abs.eventually (gt_mem_nhds (show |f p₀ - s * t| < 1 by rw [f0]; simp))
    filter_upwards [k, self_mem_nhdsWithin] with y h1 h2
    have a := abs_eq_abs.mp ((show |f y| = |s * t| by rw [st, ← sq_eq_sq₀ (abs_nonneg _) zero_le_one, sq_abs, fsq y h2, one_pow]))
    rcases a with a | a
    · exact a
    · exfalso
      change |f y - s * t| < 1 at h1
      rw [a, show -(s * t) - s * t = -(2 * (s * t)) by ring, abs_neg, abs_mul, st] at h1
      norm_num at h1
  -- the height in the chart
  have rd : ∀ᶠ z in 𝓝[cutBand] ((0, φ) : Pl), globalHeight G SH R uN uS ν (E z) = ⟪ν (E z), chartNormal E z⟫ * u z := by
    have ex : ∀ᶠ z in 𝓝[cutBand] ((0, φ) : Pl), Real.exp z.1 < 37 / 20 :=
      ((by fun_prop : ContinuousAt (fun x : Pl => Real.exp x.1) (0, φ)).eventually (gt_mem_nhds (show Real.exp ((0, φ) : Pl).1 < 37 / 20 by simp; norm_num))).filter_mono nhdsWithin_le_nhds
    have inn' : ∀ᶠ z in 𝓝[cutBand] ((0, φ) : Pl), z.1 ≤ 0 → g z ∈ B ∧ f (g z) = s * t := by
      have k := inn.and (cg.eventually fn)
      rw [innerBand, nhdsWithin_inter', eventually_inf_principal] at k
      exact k
    filter_upwards [ex, inn', rdE, eN, sgn, self_mem_nhdsWithin, ch.nearby] with z h1 h2 h3 h4 h5 h6 h7
    by_cases hz : z.1 ≤ 0
    · obtain ⟨a, b⟩ := h2 hz
      have k := height_eq h (ν := ν) one hu ho (.inl ⟨c.1, ⟨g z, a⟩⟩)
      change globalHeight G SH R uN uS ν (N (g z)) = f (g z) * uN c.1 (g z) at k
      rw [h4, b] at k
      have n1 : ‖unitCross (fderiv ℝ E z)‖ = 1 := unitCross_norm h7.inj
      rw [k, h5, real_inner_smul_left]
      change _ = t * ⟪unitCross (fderiv ℝ E z), unitCross (fderiv ℝ E z)⟫ * u z
      rw [real_inner_self_eq_norm_sq, n1]
      simp only [u]
      rw [if_pos hz]; ring
    · have a := cutOf_mem h c (x := z) (not_le.mp hz).le h1 h6
      have k := height_eq h (ν := ν) one hu ho (.inr ⟨(eH c).1, ⟨_, a⟩⟩)
      change globalHeight G SH R uN uS ν (G.X (eH c).1 (cutOf T R eH c z)) = ⟪ν (G.X (eH c).1 (cutOf T R eH c z)), unitCross (fderivWithin ℝ (G.X (eH c).1) _ (cutOf T R eH c z))⟫ * uS (eH c).1 (cutOf T R eH c z) at k
      rw [h3.2, h3.1] at k
      rw [k]
      simp only [u]
      rw [if_neg hz]
  -- the derivatives
  obtain ⟨L, dL, bL, nL⟩ := P.neckGrad c.1 p₀ m₀
  have uB := uniqueDiffOn_convex innerBand_convex innerBand_fat _ z1
  have dg := ((C.smooth φ hφ).differentiableWithinAt (by norm_num)).hasFDerivWithinAt
  have dgB := dg.mono (inter_subset_left : innerBand ⊆ cutBand)
  have along := C.along hφ dg
  have dN : HasFDerivWithinAt N (fderiv ℝ EN p₀) B p₀ := (hEN.smooth.differentiableAt (by norm_num)).hasFDerivAt.hasFDerivWithinAt.congr_of_eventuallyEq hEN.eq (hEN.eq.self_of_nhdsWithin m₀)
  have DE : fderiv ℝ E (0, φ) = (fderiv ℝ EN p₀).comp (fderivWithin ℝ g cutBand (0, φ)) := by
    have k1 : HasFDerivWithinAt E (fderiv ℝ E (0, φ)) innerBand (0, φ) := (ch.smooth.differentiableAt (by norm_num)).hasFDerivAt.hasFDerivWithinAt
    have k2 := comp_near (f := N) (by rw [g0]; exact dN) dgB inn
    exact uB.eq k1 (k2.congr_of_eventuallyEq (Filter.Eventually.mono (Filter.Eventually.filter_mono sub eN) fun z hz => hz.symm) (eN.self_of_nhdsWithin z0).symm)
  have DU : fderivWithin ℝ u cutBand (0, φ) = s • L.comp (fderivWithin ℝ g cutBand (0, φ)) := by
    have k1 : HasFDerivWithinAt u (fderivWithin ℝ u cutBand (0, φ)) innerBand (0, φ) := (cH.differentiableWithinAt (by norm_num)).hasFDerivWithinAt.mono inter_subset_left
    have k2 := (comp_near (f := uN c.1) (by rw [g0]; exact dL) dgB inn).const_mul s
    refine uB.eq k1 (k2.congr_of_eventuallyEq ?_ (by rw [u0, g0]))
    filter_upwards [self_mem_nhdsWithin] with z hz using if_pos hz.2
  have eP : pieceMap G SH R (.inl ⟨c.1, ⟨_, end_mem h c hφ⟩⟩) = E (0, φ) := e0
  have mE : E (0, φ) ∈ M := chart_point ch
  have hr : N p₀ = E (0, φ) := e0
  rw [eP]
  refine isHeightAt_of_chart small' F.flow F.smooth F.phases h.exterior F.normal F.charts ch cH ?_ rd (fun v => ?_) ?_
  · change |u (0, φ)| < η
    rw [u0, abs_mul, hs, one_mul]
    exact small (.inl ⟨c.1, ⟨p₀, m₀⟩⟩)
  · change |fderivWithin ℝ u cutBand (0, φ) v| ≤ _
    rw [DU, DE]
    change |s * L _| ≤ _ * ‖fderiv ℝ EN p₀ _‖
    rw [abs_mul, hs, one_mul]
    have k := bL (fderivWithin ℝ g cutBand (0, φ) v)
    change _ ≤ μ / r (N p₀) * _ at k
    rw [hr] at k
    exact k.trans (mul_le_mul_of_nonneg_left (hEN.lower _) (div_nonneg hμ (rp _ mE).le))
  · rcases hφ.lt_or_eq with lt | eq
    · have hi : ((0, φ) : Pl) ∈ _root_.interior cutBand := mem_interior_iff_mem_nhds.mpr (cutBand_nhds lt)
      have nh : 𝓝[cutBand] ((0, φ) : Pl) = 𝓝 (0, φ) := nhdsWithin_eq_nhds.mpr (cutBand_nhds lt)
      refine .inl ⟨hi, .inl fun cG => flat_limit cG ?_⟩
      have ev : ∀ᶠ z in 𝓝 ((0, φ) : Pl), 0 < z.1 → FlatAt (graphOver β ν (globalHeight G SH R uN uS ν) ∘ E) z := by
        rw [← nh]
        have ex : ∀ᶠ z in 𝓝[cutBand] ((0, φ) : Pl), Real.exp z.1 < 37 / 20 :=
          ((by fun_prop : ContinuousAt (fun x : Pl => Real.exp x.1) (0, φ)).eventually (gt_mem_nhds (show Real.exp ((0, φ) : Pl).1 < 37 / 20 by simp; norm_num))).filter_mono nhdsWithin_le_nhds
        have it : ∀ᶠ z in 𝓝[cutBand] ((0, φ) : Pl), |z.2| < Real.pi / 2 := ((continuous_snd.abs.continuousAt (x := ((0, φ) : Pl))).eventually (gt_mem_nhds lt)).filter_mono nhdsWithin_le_nhds
        filter_upwards [ex, it, rdE, ch.nearby, self_mem_nhdsWithin] with z h1 h2 h3 h4 h5 hz
        have a := cutOf_mem h c (x := z) hz.le h1 h5
        have k := sheet_isHeightAt h F one hu ho P small small' rp hμ (i := (eH c).1) (q := ⟨_, a⟩) (cutOf_strict h c hz h1)
        change IsHeightAt M r μ ν β _ (G.X (eH c).1 (cutOf T R eH c z)) at k
        rw [h3.1] at k
        exact k.flat F.normal h.exterior h4 (mem_interior_iff_mem_nhds.mpr (cutBand_nhds h2))
      have fr : ∃ᶠ z in 𝓝 ((0, φ) : Pl), 0 < z.1 := by
        have t : Tendsto (fun t : ℝ => ((t, φ) : Pl)) (𝓝[>] 0) (𝓝 (0, φ)) := ((by fun_prop : Continuous fun t : ℝ => ((t, φ) : Pl)).tendsto 0).mono_left nhdsWithin_le_nhds
        exact t.frequently (Eventually.frequently (by filter_upwards [self_mem_nhdsWithin] with x hx using hx))
      exact (fr.and_eventually ev).mono fun z hz => hz.2 hz.1
    · have n : ‖E (0, φ)‖ = 1 := by rw [← e0]; exact h.edges.neck c.1 p₀ eq
      obtain ⟨l, l0, hl⟩ := hEN.radial (by rw [← (nearN.self_of_nhdsWithin m₀).1]; exact h.edges.neck c.1 p₀ eq)
      refine .inr ⟨n, -l⁻¹ • (0, 1), ?_, ?_⟩
      · rw [DE]
        change fderiv ℝ EN p₀ (fderivWithin ℝ g cutBand (0, φ) _) = _
        rw [map_smul, along, map_smul, hl, smul_smul, neg_mul, inv_mul_cancel₀ l0, neg_one_smul, ← (nearN.self_of_nhdsWithin m₀).1]
        exact congrArg Neg.neg e0
      · change fderivWithin ℝ u cutBand (0, φ) _ = 0
        rw [DU]
        change s * L (fderivWithin ℝ g cutBand (0, φ) _) = 0
        rw [map_smul, along, map_smul, nL (h.edges.neck c.1 p₀ eq), smul_zero, mul_zero]

/-- The glued heights are `C²` at the cuts. -/
def CutRegularHeight (G : SurfaceCharts EF EH I T) (SH : EH → ℝ) (R : ℝ) (eH : EH × Bool ≃ Σ i, Fin (T i).β) (uN : EH → Pl → ℝ) (uS : I → Pl → ℝ) : Prop :=
  ∀ c : EH × Bool, ∃ g : Pl → Pl, NeckChange (fun y => G.qH c.1 (G.YH c.1 y)) (G.X (eH c).1) (cutOf T R eH c) (endSign c.2) (SH c.1) g ∧
    ∀ φ : ℝ, |φ| ≤ Real.pi / 2 → ContDiffWithinAt ℝ 2 (fun z : Pl => if z.1 ≤ 0 then endSign c.2 * uN c.1 (g z) else uS (eH c).1 (cutOf T R eH c z)) cutBand (0, φ)

/-- **The global height is a height on the surface, and its graph is minimal.** -/
theorem global_height (F : FlowSetting M ν η V β) (one : G.CoversOnce SH R M eH) (hu : Agrees T SH R eH uN uS) (ho : Oriented G SH R eH) (P : PieceRegular G SH R m r μ β uN uS) (Q : CutRegularHeight G SH R eH uN uS)
    (small : ∀ p : Piece T SH R, |pieceValue uN uS p| ≤ μ) (hμ : μ < η) (hμ0 : 0 ≤ μ) (rp : ∀ X ∈ M, 0 < r X) :
    heightOn M r μ (globalHeight G SH R uN uS ν) ∧ sourceEq M β ν r (globalHeight G SH R uN uS ν) fun _ => 0 := by
  have b := height_le h F.normal one hu ho small
  have s1 := fun p : Piece T SH R => (small p).trans_lt hμ
  have s2 := fun X hX => (b X hX).trans_lt hμ
  refine heightOn_of_local b (fun X hX => ?_) h.exterior
  obtain ⟨p, rfl⟩ := one.1 X hX
  rcases cases h p with ⟨e, x, rfl, lt⟩ | ⟨i, q, rfl, st⟩ | ⟨c, φ, hφ, r⟩
  · exact neck_isHeightAt h F one hu ho P s1 s2 rp hμ0 lt
  · exact sheet_isHeightAt h F one hu ho P s1 s2 rp hμ0 st
  · obtain ⟨g, C, cH⟩ := Q c
    rw [← resp h r]
    exact cut_isHeightAt h F one hu ho P s1 s2 rp hμ0 c C hφ (cH φ hφ)
end Atlas

end Steklov.Realization.Nonlinear
