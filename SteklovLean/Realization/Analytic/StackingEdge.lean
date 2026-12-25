module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Topology.Homotopy.Lifting
public import SteklovLean.Realization.Analytic.HalfTube
public import SteklovLean.Realization.Finite.EdgeNeumann
public import SteklovLean.Realization.Finite.InitialStackScalar

@[expose] public section

/-! **prop:operator, the edge condition of the stacking.** The plateau of a half bridge of the stacking satisfies the Neumann condition at every point of the edge near the mark,
not only in the limit at the mark: a field with the Robin condition, multiplied by the vertical factor of the annulus, has zero normal derivative in the chart of the mark;
the recentring is conformal and preserves this. -/
noncomputable section
open Set Metric Filter Topology Function
open scoped ContDiff
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.ScaledHolder SteklovLean.Realization.Finite.BridgeTail
open SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.InitialError SteklovLean.Realization.Finite.AnnulusGraph SteklovLean.Realization.Finite.StackOuter
namespace Steklov.Realization.Analytic.Collar
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option autoImplicit false

local notation "Pl" => ℝ × ℝ
local notation "E₃" => ExteriorAmbient

/-- The point of the annulus with coordinates `(t - artanh (4/5), φ)`. -/
def markCylinder (θ : ℝ) (w : Pl) (h : 0 ≤ w.1) : stackCylinder := (⟨stackTime + w.1, le_add_of_nonneg_right h⟩, ((θ + w.2 : ℝ) : AddCircle (2 * Real.pi)))

theorem markDenom {W : Pl → Pl} {δ : ℝ} (hW : marksInverse W δ) {x : Pl} (hx : ‖x‖ ≤ δ) :
    stackGraphDenom (markBase W) x = sphereChartDenom (articleActualAnnulusChart (4 / 5) 0 0 (stackTime + (W x).1) (0 + (W x).2)) := by
  have h1 : (articleAnnulusVerticalParam (4 / 5) 0 (stackTime + (W x).1, 0 + (W x).2)).1 = x := (hW.inverse 0 x (mem_closedBall_zero_iff.mpr hx)).1
  have h2 : (x, markBase W x) = articleAnnulusVerticalParam (4 / 5) 0 (stackTime + (W x).1, 0 + (W x).2) := Prod.ext h1.symm rfl
  unfold stackGraphDenom
  rw [h2]
  congr 1
  ext i
  fin_cases i <;> rfl

/-- Near a mark the inverse chart is a local homeomorphism. -/
theorem mark_open {W : Pl → Pl} {δ : ℝ} (hW : marksInverse W δ) : ∀ᶠ x in 𝓝 (0 : Pl), ContinuousAt (nativeBoundaryHorizontal (4 / 5) 0) (W x) ∧
    ∀ᶠ w in 𝓝 (W x), W (nativeBoundaryHorizontal (4 / 5) 0 w) = w := by
  obtain ⟨ε, hε, H⟩ := nativeChart_smooth_uniform
  filter_upwards [hW.near, hW.near.eventually_nhds, ball_mem_nhds (0 : Pl) hW.pos, hW.smooth.continuousAt.eventually (by rw [hW.zero]; exact ball_mem_nhds _ hε)] with x h1 _ h3 h4
  have sP : ContDiffAt ℝ ∞ (nativeBoundaryHorizontal (4 / 5) 0) (W x) := by
    have := (H (4 / 5) (by norm_num) le_rfl 0 (W x) h4).1
    rwa [Real.Angle.toReal_zero] at this
  have inv : ∀ᶠ z in 𝓝 x, nativeBoundaryHorizontal (4 / 5) 0 (W z) = z := by
    filter_upwards [isOpen_ball.mem_nhds h3] with z hz using (hW.inverse 0 z (ball_subset_closedBall hz)).1
  have dW := (h1.1.differentiableAt (by simp)).hasFDerivAt
  have dP := (sP.differentiableAt (by simp)).hasFDerivAt
  have e : (fderiv ℝ (nativeBoundaryHorizontal (4 / 5) 0) (W x)).comp (fderiv ℝ W x) = ContinuousLinearMap.id ℝ Pl :=
    (HasFDerivAt.comp x dP dW).unique ((hasFDerivAt_id x).congr_of_eventuallyEq inv)
  have inj : Injective (fderiv ℝ W x).toLinearMap := fun a b hab => by
    have h := congrArg (fderiv ℝ (nativeBoundaryHorizontal (4 / 5) 0) (W x)) (show fderiv ℝ W x a = fderiv ℝ W x b from hab)
    have ha := congrArg (fun L : Pl →L[ℝ] Pl => L a) e
    have hb := congrArg (fun L : Pl →L[ℝ] Pl => L b) e
    exact ha.symm.trans (h.trans hb)
  have sur : (fderiv ℝ W x).range = ⊤ := LinearMap.range_eq_top.mpr (LinearMap.injective_iff_surjective.mp inj)
  have m : map W (𝓝 x) = 𝓝 (W x) := (h1.1.hasStrictFDerivAt (by simp)).map_nhds_eq_of_surj sur
  refine ⟨sP.continuousAt, ?_⟩
  rw [← m, eventually_map]
  filter_upwards [inv] with z hz
  rw [hz]

/-- **From the Robin to the Neumann condition**, at every point of the edge near a mark. -/
theorem mark_field_neumann {W : Pl → Pl} {δ : ℝ} (hW : marksInverse W δ) : ∀ᶠ y : ℝ in 𝓝 0, ∀ (θ : ℝ) (u : stackCylinder → ℝ), stackRobinGerm (θ + (W (0, y)).2) u →
    ∀ H : Pl → ℝ, DifferentiableAt ℝ H (0, y) → (∀ᶠ x in 𝓝 ((0, y) : Pl), ∀ h : 0 ≤ (W x).1, H x = stackGraphDenom (markBase W) x * stackGraphArea (markBase W) x * u (markCylinder θ (W x) h)) →
      fderiv ℝ H (0, y) (1, 0) = 0 := by
  have line : Tendsto (fun y : ℝ => ((0, y) : Pl)) (𝓝 0) (𝓝 0) := (continuous_const.prodMk continuous_id).tendsto _
  have cW : Tendsto (fun y : ℝ => W (0, y)) (𝓝 0) (𝓝 0) := by
    have := hW.smooth.continuousAt.tendsto.comp line; rwa [hW.zero] at this
  let L := (articleAnnulusHalfCenterFrame (4 / 5) 0 0).symm
  have reg : ∀ᶠ φ : ℝ in 𝓝 0, L (annulusPosition (4 / 5) stackTime φ) + sphereChartXAxis ≠ 0 := by
    have ha : Continuous (fun φ => annulusPosition (4 / 5) stackTime φ) := by
      suffices ContDiff ℝ ∞ (fun φ => annulusPosition (4 / 5) stackTime φ) from this.continuous
      apply (contDiff_piLp 2).mpr
      intro i
      fin_cases i <;> simp [annulusPosition, annulusCoordinates] <;> fun_prop
    apply ((L.continuous.comp ha).add continuous_const).continuousAt.eventually_ne
    change (articleAnnulusHalfCenterFrame (4 / 5) 0 0).symm (annulusPosition (4 / 5) stackTime 0) + sphereChartXAxis ≠ 0
    rw [articleAnnulusHalfCenterFrame_symm_center (by norm_num) (by norm_num)]
    exact axis_double
  have base := (markBase_neumann hW).eventually_nhds
  filter_upwards [line.eventually (mark_open hW), line.eventually hW.near, base, line (ball_mem_nhds (0 : Pl) hW.pos), ((continuous_snd.tendsto (0 : Pl)).comp cW).eventually reg,
    line.eventually hW.near.eventually_nhds] with y h1 h2 h3 h4 h5 h6 θ u hu H dH eH
  obtain ⟨F, sF, eF, rF⟩ := hu
  set w := W (0, y) with hw
  obtain ⟨i1, -, i3, i4⟩ := hW.inverse 0 (0, y) (ball_subset_closedBall h4)
  have w0 : w.1 = 0 := le_antisymm (not_lt.mp fun h => lt_irrefl _ (i4.mp h)) (i3.mpr le_rfl)
  let B := markBase W
  have area : ContDiffAt ℝ 2 (stackGraphArea B) (0, y) ∧ fderiv ℝ (stackGraphArea B) (0, y) (1, 0) = 0 := by
    refine density_neumann h2.2 ?_
    have near : ∀ᶠ z : ℝ in 𝓝 y, ContDiffAt ℝ ∞ B (0, z) := by
      have c : Tendsto (fun z : ℝ => ((0, z) : Pl)) (𝓝 y) (𝓝 (0, y)) := (continuous_const.prodMk continuous_id).tendsto _
      filter_upwards [c.eventually h6] with z hz using hz.2
    filter_upwards [h3, near] with z a b
    have dx : HasDerivAt (fun x : ℝ => (x, z)) ((1, 0) : Pl) 0 := (hasDerivAt_id' _).prodMk (hasDerivAt_const _ _)
    exact ((b.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt (f := fun x : ℝ => (x, z)) 0 dx).unique a
  have pos (x) : 0 < stackGraphArea B x := by unfold stackGraphArea; positivity
  let G := fun x => H x / stackGraphArea B x
  have dA := area.1.differentiableAt (by simp)
  have dG : DifferentiableAt ℝ G (0, y) := by
    simp only [G, div_eq_mul_inv]
    exact dH.mul (dA.inv (pos _).ne')
  let P := articleHorizontalProjection (articleAnnulusVerticalParam (4 / 5) 0)
  let f : Pl → ℝ := fun q => F (q.1, θ + q.2)
  have eP (q : Pl) : P q = nativeBoundaryHorizontal (4 / 5) 0 (q.1 - stackTime, q.2) := by
    change P q = P (stackTime + (q.1 - stackTime), 0 + q.2)
    rw [add_sub_cancel, zero_add]
  have q0 : P (stackTime, w.2) = (0, y) := by
    rw [eP, sub_self, show ((0 : ℝ), w.2) = w from Prod.ext w0.symm rfl]; exact i1
  have cq : Tendsto (fun q : Pl => ((q.1 - stackTime, q.2) : Pl)) (𝓝 (stackTime, w.2)) (𝓝 w) :=
    Continuous.tendsto' (by fun_prop) _ _ (Prod.ext (by simp [w0]) rfl)
  have cP : Tendsto P (𝓝 (stackTime, w.2)) (𝓝 (0, y)) := by
    have c : Tendsto (nativeBoundaryHorizontal (4 / 5) 0) (𝓝 w) (𝓝 (0, y)) := by
      have := h1.1.tendsto; rwa [i1] at this
    exact (c.comp cq).congr fun q => (eP q).symm
  have link : ∀ᶠ q in 𝓝 (Real.artanh (4 / 5), w.2), 0 ≤ q.1 - Real.artanh (4 / 5) → G (P q) = sphereChartDenom (articleActualAnnulusChart (4 / 5) 0 0 q.1 q.2) * f q := by
    have cF : Tendsto (fun q : Pl => ((q.1, θ + q.2) : Pl)) (𝓝 (stackTime, w.2)) (𝓝 (stackTime, θ + w.2)) := Continuous.tendsto (by fun_prop) _
    filter_upwards [cq.eventually h1.2, cP.eventually eH, cF.eventually eF, cP.eventually (isOpen_ball.mem_nhds h4)] with q a b c d hq
    have a' : W (P q) = (q.1 - stackTime, q.2) := by rw [eP]; exact a
    have hq' : 0 ≤ (W (P q)).1 := by rw [a']; exact hq
    have pt : markCylinder θ (W (P q)) hq' = stackNativePoint (q.1, θ + q.2) (sub_nonneg.mp hq) := by
      refine Prod.ext (Subtype.ext ?_) ?_
      · change stackTime + (W (P q)).1 = q.1; rw [a']; ring
      · change ((θ + (W (P q)).2 : ℝ) : AddCircle (2 * Real.pi)) = ((θ + q.2 : ℝ) : AddCircle (2 * Real.pi)); rw [a']
    have den := markDenom hW (mem_ball_zero_iff.mp d).le
    rw [a', add_sub_cancel, zero_add] at den
    change H (P q) / stackGraphArea B (P q) = _
    rw [b hq', pt, ← c (sub_nonneg.mp hq), den, mul_right_comm, mul_div_assoc, div_self (pos _).ne', mul_one]
  have n := articleActualField_neumann_of_robin_at_boundary (c := 4 / 5) (θ := 0) (φ := w.2) (by norm_num) (by norm_num) h5 f rF.hasDerivWithinAt G link (by
    change DifferentiableAt ℝ G (P (stackTime, w.2)); rw [q0]; exact dG)
  change HasDerivAt (fun x => G (x, (P (stackTime, w.2)).2)) 0 0 at n
  rw [q0] at n
  have dx : HasDerivAt (fun x : ℝ => (x, y)) ((1, 0) : Pl) 0 := (hasDerivAt_id' _).prodMk (hasDerivAt_const _ _)
  have n1 : fderiv ℝ G (0, y) (1, 0) = 0 := (dG.hasFDerivAt.comp_hasDerivAt (f := fun x : ℝ => (x, y)) 0 dx).unique n
  have eq : H = fun x => G x * stackGraphArea B x := funext fun x => (div_mul_cancel₀ _ (pos x).ne').symm
  rw [eq, fderiv_fun_mul dG dA]
  simp [n1, area.2]

theorem mark_first {W : Pl → Pl} {δ : ℝ} (hW : marksInverse W δ) {y : ℝ} (hy : ((0, y) : Pl) ∈ ball (0 : Pl) δ) : (W (0, y)).1 = 0 := by
  obtain ⟨-, -, i3, i4⟩ := hW.inverse 0 (0, y) (ball_subset_closedBall hy)
  exact le_antisymm (not_lt.mp fun h => lt_irrefl _ (i4.mp h)) (i3.mpr le_rfl)

/-- **The half gap of the stacking satisfies the Neumann condition** on the edge near every mark. -/
theorem stackGap_neumann {W : Pl → Pl} {δ : ℝ} (hW : marksInverse W δ) {d : ℝ} (hd : 0 < d) : ∃ r : ℝ, 0 < r ∧ ∀ (n : ℕ → ℕ) (m : ℕ)
      (v : (i : ℕ) → Fin (n i + 1) → Real.Angle) (z : StackingNormalizedHeightInput n m) (s : (i : ℕ) → Fin (stackingHeightSourceCount n i) → ℝ) (α : ℕ → ℝ),
      stackingPhaseMetricSeparated n m v z.2.1 d → ∀ i, 0 < i ∧ i < m + 2 → ∀ j, ∀ y : ℝ, y ≠ 0 → |y| < r →
        edgeNeumann (gapPlane (stackGap W (m + 2) (stackingPhysicalAngle n m v z) s α i j)) y := by
  obtain ⟨r₁, hr₁, lift⟩ := stack_gap_lift hW hd
  have line : Tendsto (fun y : ℝ => ((0, y) : Pl)) (𝓝 0) (𝓝 0) := (continuous_const.prodMk continuous_id).tendsto _
  obtain ⟨r₂, hr₂, main⟩ := Metric.eventually_nhds_iff_ball.mp ((mark_field_neumann hW).and (line.eventually hW.near.eventually_nhds))
  refine ⟨min (min r₁ r₂) (min δ (min (d / 4) (1 / 4))), by have := hW.pos; positivity, fun n m v z s α sep i hi j y hy0 hy => ?_⟩
  simp only [lt_min_iff] at hy
  obtain ⟨⟨y1, y2⟩, y3, y4, y5⟩ := hy
  have ny : ‖((0, y) : Pl)‖ = |y| := by simp [Prod.norm_def]
  have mδ : ((0, y) : Pl) ∈ ball (0 : Pl) δ := by rw [mem_ball_zero_iff, ny]; exact y3
  obtain ⟨G, sG, eG⟩ := lift n m v z s α sep i hi j (0, y) le_rfl (fun h => hy0 (congrArg Prod.snd h)) (by rw [ny]; exact y1)
  obtain ⟨m1, m2⟩ := main y (by rw [mem_ball_zero_iff, Real.norm_eq_abs]; exact y2)
  let a := stackingPhysicalAngle n m v z
  let N := stackingHeightSourceCount n
  refine ⟨G, sG.of_le (by simp), ?_, ?_⟩
  · filter_upwards [mem_nhdsWithin_of_mem_nhds eG, self_mem_nhdsWithin] with x h hx using h hx
  refine m1 (a i j).toReal (fun q => stackingHalfGap (m + 2) N a s α i q) ?_ G (sG.differentiableAt (by simp)) ?_
  · -- the Robin condition away from the poles
    let w := W (0, y)
    have w1 : w.1 = 0 := mark_first hW mδ
    obtain ⟨i1, i2, -, -⟩ := hW.inverse 0 (0, y) (ball_subset_closedBall mδ)
    have w2 : w.2 ≠ 0 := by
      intro h
      have h0 := (hW.inverse 0 0 (mem_closedBall_self hW.pos.le)).1
      rw [hW.zero] at h0
      rw [show W (0, y) = 0 from Prod.ext w1 h, h0] at i1
      exact hy0 (congrArg Prod.snd i1).symm
    have w3 : |w.2| ≤ 4 * |y| := by have := (norm_snd_le w).trans i2; rwa [ny] at this
    let vv : Option (StackingOtherSources (m + 2) N i j) → AddCircle (2 * Real.pi) := fun k => k.elim (a i j) (stackingOtherAngle (m + 2) N a i j)
    let ww : Option (StackingOtherSources (m + 2) N i j) → ℝ := fun k => k.elim (s i j) (stackingOtherWeight (m + 2) N s i j)
    have ang : (((a i j).toReal + w.2 : ℝ) : Real.Angle) = a i j + (w.2 : Real.Angle) := by rw [Real.Angle.coe_add, Real.Angle.coe_toReal]
    have far {i' : ℕ} (hi' : 0 < i' ∧ i' < m + 2) (k : ℕ) (hk : i = k - 1 ∨ i = k) (hk' : i' = k - 1 ∨ i' = k) (j' : Fin (N i'))
        (ne : (⟨i, j⟩ : Σ i, Fin (N i)) ≠ ⟨i', j'⟩) : (((a i j).toReal + w.2 : ℝ) : Real.Angle) ≠ a i' j' := by
      intro e
      have h1 := stack_marks_angle sep hi hi' hk hk' j j' ne
      change d < dist (a i' j') (a i j) at h1
      rw [← e, ang, dist_eq_norm, add_sub_cancel_left] at h1
      have h2 : ‖(w.2 : Real.Angle)‖ ≤ ‖w.2‖ := QuotientAddGroup.norm_mk_le_norm
      rw [Real.norm_eq_abs] at h2
      linarith
    have R := stack_native_robin vv ww (stackingHalfGapHeight α i) ((a i j).toReal + w.2) (by
      rintro (_ | k)
      · intro e
        have h0 : (w.2 : Real.Angle) = 0 := by
          have e' : (((a i j).toReal + w.2 : ℝ) : Real.Angle) = a i j := e
          rw [ang] at e'; simpa using e'
        have hpi : |w.2| < Real.pi := by linarith [Real.pi_gt_three]
        have h3 := Real.Angle.toReal_coe_eq_self_iff.mpr ⟨(abs_lt.mp hpi).1, (abs_lt.mp hpi).2.le⟩
        rw [h0, Real.Angle.toReal_zero] at h3
        exact w2 h3.symm
      · rcases k with k | k | k
        · exact far hi i (.inr rfl) (.inr rfl) k.1 (fun h => k.2 (eq_of_heq (Sigma.mk.inj h).2).symm)
        · exact far k.2 i (.inr rfl) (.inl rfl) k.1 (fun h => by have := congrArg Sigma.fst h; simp only at this; omega)
        · exact far k.2 (i + 1) (.inl rfl) (.inr rfl) k.1 (fun h => by have := congrArg Sigma.fst h; simp only at this; omega))
    have eq : (fun q => stackingHalfGap (m + 2) N a s α i q) = fun x => stackingHalfGapHeight α i * upsilon (4 / 5) x.1 +
        ∑ k, ww k * boundaryCylinderPoleFieldExtension (4 / 5) (vv k) x := by
      funext q
      rw [stackingHalfGap_signed_sources (m + 2) N a s α i j hi q, Fintype.sum_option, add_assoc]
      rfl
    rw [eq]
    exact R
  · filter_upwards [eG, isOpen_ball.mem_nhds mδ, m2] with x h hx hB h0
    have hx' := (mem_ball_zero_iff.mp hx).le
    have x0 : 0 ≤ x.1 := (hW.inverse 0 x (ball_subset_closedBall hx)).2.2.1.mp h0
    rw [← h x0]
    refine (stackGap_factor hW (m + 2) a s α i j hx' x0 (hB.2.differentiableAt (by simp))).trans ?_
    congr 2
    rw [(collarSource_position (c := 4 / 5) (by norm_num) (a i j) h0).2.2]
    rfl

/-- **The midpoint of the two sheets satisfies the Neumann condition**, uniformly in the parameters. -/
theorem middleHeight_neumann {W : Pl → Pl} {δ : ℝ} (hW : marksInverse W δ) {J : Type} [Fintype J] {l u : ℝ} (hl : 0 < l) (hu : u < 2 * Real.pi) :
    ∃ r : ℝ, 0 < r ∧ ∀ y : ℝ, |y| < r → ∀ (β : ℝ) (w ψ : J → ℝ), (∀ j, ψ j ∈ Icc l u) →
      DifferentiableAt ℝ (fun x => middleHeight W ((β, (w, ψ)), x)) (0, y) ∧ fderiv ℝ (fun x => middleHeight W ((β, (w, ψ)), x)) (0, y) (1, 0) = 0 := by
  have line : Tendsto (fun y : ℝ => ((0, y) : Pl)) (𝓝 0) (𝓝 0) := (continuous_const.prodMk continuous_id).tendsto _
  have cW : Tendsto (fun y : ℝ => W (0, y)) (𝓝 0) (𝓝 0) := by
    have := hW.smooth.continuousAt.tendsto.comp line; rwa [hW.zero] at this
  obtain ⟨ε, hε, fld⟩ := uniform_near (K := ({stackTime} : Set ℝ) ×ˢ Icc l u) (isCompact_singleton.prod isCompact_Icc)
    (P := fun q : Pl => ContDiffAt ℝ ∞ (fun z : Pl => BoundaryCollar.field (4 / 5) z.1 z.2) q) (by
      rintro ⟨t, ψ⟩ ⟨ht, hψ⟩
      obtain rfl : t = stackTime := ht
      exact collar_field_near ⟨hl.trans_le hψ.1, hψ.2.trans_lt hu⟩)
  let e := min ε (min l (2 * Real.pi - u))
  have he : 0 < e := lt_min hε (lt_min hl (by linarith))
  have fac := ((graph_factors_smooth (markBase_jet hW).1).of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).eventually (by norm_num)
  obtain ⟨r, hr, main⟩ := Metric.eventually_nhds_iff_ball.mp ((mark_field_neumann hW).and ((line.eventually hW.near).and ((line.eventually fac).and (cW (ball_mem_nhds (0 : Pl) he)))))
  refine ⟨r, hr, fun y hy β w ψ hψ => ?_⟩
  obtain ⟨m1, m2, m3, m4⟩ := main y (by rw [mem_ball_zero_iff, Real.norm_eq_abs]; exact hy)
  have m4 : W (0, y) ∈ ball (0 : Pl) e := m4
  have inside {q : Pl} (hq : q ∈ ball (0 : Pl) e) (j : J) : ψ j + q.2 ∈ Ioo (0 : ℝ) (2 * Real.pi) := by
    have a := (norm_snd_le q).trans_lt (mem_ball_zero_iff.mp hq)
    rw [Real.norm_eq_abs, abs_lt] at a
    have e2 : e ≤ l := (min_le_right _ _).trans (min_le_left _ _)
    have e3 : e ≤ 2 * Real.pi - u := (min_le_right _ _).trans (min_le_right _ _)
    constructor <;> linarith [(hψ j).1, (hψ j).2]
  have sf (j : J) : ContDiffAt ℝ ∞ (fun x : Pl => BoundaryCollar.field (4 / 5) (stackTime + (W x).1) (ψ j + (W x).2)) (0, y) := by
    have h := fld (stackTime, ψ j) ⟨rfl, hψ j⟩ (stackTime + (W (0, y)).1, ψ j + (W (0, y)).2) (by
      rw [Prod.dist_eq, dist_eq_norm, dist_eq_norm]
      simp only [add_sub_cancel_left]
      exact (mem_ball_zero_iff.mp m4).trans_le (min_le_left _ _))
    exact ContDiffAt.comp (g := fun z : Pl => BoundaryCollar.field (4 / 5) z.1 z.2) (f := fun x => (stackTime + (W x).1, ψ j + (W x).2)) (0, y) h
      ((contDiffAt_const.add m2.1.fst).prodMk (contDiffAt_const.add m2.1.snd))
  have dU : DifferentiableAt ℝ (fun x : Pl => upsilon (4 / 5) (stackTime + (W x).1)) (0, y) := by
    have h : ContDiff ℝ ∞ (upsilon (4 / 5)) := by fun_prop
    exact ((h.contDiffAt.comp (0, y) (contDiffAt_const.add m2.1.fst)).differentiableAt (by simp))
  have dM : DifferentiableAt ℝ (fun x => middleHeight W ((β, (w, ψ)), x)) (0, y) := by
    refine DifferentiableAt.mul (m3.differentiableAt (by norm_num)) ((dU.const_mul β).add (DifferentiableAt.fun_sum fun j _ => ((sf j).differentiableAt (by simp)).const_mul (w j)))
  refine ⟨dM, ?_⟩
  let vv : J → AddCircle (2 * Real.pi) := fun j => ((-ψ j : ℝ) : AddCircle (2 * Real.pi))
  have cw : ∀ᶠ x in 𝓝 ((0, y) : Pl), W x ∈ ball (0 : Pl) e := m2.1.continuousAt (isOpen_ball.mem_nhds m4)
  refine m1 0 (fun x => β * upsilon (4 / 5) x.1 + ∑ j, w j * boundaryCylinderPoleFieldExtension (4 / 5) (vv j) x) (stack_native_robin vv w β _ fun j h => ?_) _ dM ?_
  · have h' : ((ψ j + (W (0, y)).2 : ℝ) : AddCircle (2 * Real.pi)) = 0 := by
      rw [zero_add] at h
      rw [AddCircle.coe_add, h, ← AddCircle.coe_add, add_neg_cancel, AddCircle.coe_zero]
    obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff _).mp h'
    obtain ⟨a1, a2⟩ := inside m4 j
    rw [← hk, zsmul_eq_mul] at a1 a2
    have pp := Real.two_pi_pos
    have b1 : (0 : ℝ) < k := by by_contra h; nlinarith [not_lt.mp h]
    have b2 : (k : ℝ) < 1 := by by_contra h; nlinarith [not_lt.mp h]
    have c1 : 0 < k := by exact_mod_cast b1
    have c2 : k < 1 := by exact_mod_cast b2
    omega
  · filter_upwards [cw] with x hx h0
    change stackGraphDenom (markBase W) x * stackGraphArea (markBase W) x * (β * upsilon (4 / 5) (stackTime + (W x).1) + _) = _
    congr 2
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    refine (collar_field_pole (θ := 0) (v := vv j) (ψ := ψ j) (by simp only [vv]; rw [← AddCircle.coe_add, neg_add_cancel, AddCircle.coe_zero]) (W x) h0 (inside hx j)).trans ?_
    exact congrArg _ (Prod.ext rfl (show (0 : AddCircle (2 * Real.pi)) + _ = ((0 + (W x).2 : ℝ) : AddCircle (2 * Real.pi)) by rw [zero_add, zero_add]))

/-- **The middle graph of a half bridge of the stacking satisfies the Neumann condition** on the edge: the recentring is conformal and preserves the normal line of the edge. -/
theorem middle_graph_neumann {W : Pl → Pl} {δ : ℝ} (hW : marksInverse W δ) {J : Type} [Fintype J] {l u : ℝ} (hl : 0 < l) (hu : u < 2 * Real.pi) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (b p β : ℝ) (w ψ : J → ℝ), |b| < ε → |p| < ε → |β| < ε → ‖w‖ < ε → (∀ j, ψ j ∈ Icc l u) → ∀ (B : Pl → ℝ) (X : Pl → Pl) (r : ℝ),
      (∀ y ∈ ball (0 : Pl) r, ‖X y‖ < ε ∧ middleSurface W (((b, p), (β, (w, ψ))), X y) = (y, B y)) → (∀ y ∈ ball (0 : Pl) r, ContDiffAt ℝ ∞ B y) →
      ∀ t : ℝ, |t| < r → fderiv ℝ B (0, t) (1, 0) = 0 := by
  obtain ⟨r₁, hr₁, mid⟩ := middleHeight_neumann (J := J) hW hl hu
  have line : Tendsto (fun y : ℝ => ((0, y) : Pl)) (𝓝 0) (𝓝 0) := (continuous_const.prodMk continuous_id).tendsto _
  obtain ⟨r₂, hr₂, base⟩ := Metric.eventually_nhds_iff_ball.mp ((markBase_neumann hW).and (line.eventually hW.near))
  let K : Set (MiddleFrame J × Pl) := (fun ψ : J → ℝ => (((0, 0), (0, (0, ψ))), 0)) '' Set.pi univ fun _ => Icc l u
  have hK : IsCompact K := (isCompact_univ_pi fun _ => isCompact_Icc).image (by fun_prop)
  obtain ⟨ε₃, h₃, G⟩ := uniform_near hK (P := GoodPoint W δ 1 univ) (by
    rintro _ ⟨ψ, hψ, rfl⟩
    exact good_near hW one_pos univ_mem ψ fun j => ⟨hl.trans_le (hψ j (mem_univ j)).1, (hψ j (mem_univ j)).2.trans_lt hu⟩)
  let ε := min ε₃ (min r₁ r₂)
  have hε : 0 < ε := lt_min h₃ (lt_min hr₁ hr₂)
  have ε1 : ε ≤ ε₃ := min_le_left _ _
  have ε2 : ε ≤ r₁ := (min_le_right _ _).trans (min_le_left _ _)
  have ε3 : ε ≤ r₂ := (min_le_right _ _).trans (min_le_right _ _)
  clear_value ε
  refine ⟨ε, hε, fun b p β w ψ hb hp hβ hw hψ B X r gr sB t ht => ?_⟩
  have good (x : Pl) (hx : x ∈ ball (0 : Pl) ε) : GoodPoint W δ 1 univ (((b, p), (β, (w, ψ))), x) := by
    refine G _ ⟨ψ, fun j _ => hψ j, rfl⟩ _ (lt_of_lt_of_le ?_ ε1)
    rw [mem_ball_zero_iff] at hx
    simp only [Prod.dist_eq, dist_zero_right, dist_self, Real.norm_eq_abs]
    exact max_lt (max_lt (max_lt hb hp) (max_lt hβ (max_lt hw hε))) (by simpa [Prod.norm_def] using hx)
  have mt : ((0, t) : Pl) ∈ ball (0 : Pl) r := by rw [mem_ball_zero_iff]; simpa [Prod.norm_def] using ht
  have near := isOpen_ball.mem_nhds mt
  let f : MiddleFrame J := ((b, p), (β, (w, ψ)))
  let Sf : Pl → Pl × ℝ := fun x => middleSurface W (f, x)
  have hor {y : Pl} (hy : y ∈ ball (0 : Pl) r) : horizontal W f (X y) = y := congrArg Prod.fst (gr y hy).2
  have inB {y : Pl} (hy : y ∈ ball (0 : Pl) r) : X y ∈ ball (0 : Pl) ε := mem_ball_zero_iff.mpr (gr y hy).1
  set x := X (0, t) with hx
  have cX : ContinuousAt X (0, t) := by
    have l : LipschitzOnWith 2 X (ball (0 : Pl) r) := LipschitzOnWith.of_dist_le_mul fun a ha a' ha' => by
      have k := horizontal_expand good (inB ha) (inB ha')
      rw [hor ha, hor ha'] at k
      simpa [dist_eq_norm] using k
    exact l.continuousOn.continuousAt near
  have g := good x (inB mt)
  obtain ⟨s1, -, inj⟩ := horizontal_deriv g
  have sX : ContDiffAt ℝ ∞ X (0, t) := right_inverse_smooth_of_continuous s1 inj cX (by filter_upwards [near] with y hy using hor hy)
  have dX := (sX.differentiableAt (by simp)).hasFDerivAt
  have dB := ((sB _ mt).differentiableAt (by simp)).hasFDerivAt
  -- the base point lies on the edge
  let h : Pl → ℝ := fun y => markBase W y + middleHeight W ((β, (w, ψ)), y)
  let T := articleHalfRecenteringMap b p
  let Λ := articleVerticalGraphLift h
  have e0 : (T (Λ x)).ofLp 0 = 0 := congrArg (fun z : Pl × ℝ => z.1.1) (gr _ mt).2
  have L0 : (Λ x).ofLp 0 = x.1 := by simp [Λ, articleVerticalGraphLift, articleVerticalProductCLM]
  have x0 : x.1 = 0 := by
    rw [← L0]; exact (articleHalfRecenteringMap_preserves_edge_side_on_regular_chart b p (Λ x) g.denom g.axis).2.mp e0
  have ex : x = (0, x.2) := Prod.ext x0 rfl
  have nx := (norm_snd_le x).trans_lt (gr _ mt).1
  rw [Real.norm_eq_abs] at nx
  have nx1 : |x.2| < r₁ := nx.trans_le ε2
  have nx2 : |x.2| < r₂ := nx.trans_le ε3
  obtain ⟨m1, m2⟩ := mid x.2 nx1 β w ψ hψ
  obtain ⟨n1, n2⟩ := base x.2 (by rw [mem_ball_zero_iff, Real.norm_eq_abs]; exact nx2)
  have dx : HasDerivAt (fun s : ℝ => (s, x.2)) ((1, 0) : Pl) 0 := (hasDerivAt_id' _).prodMk (hasDerivAt_const _ _)
  have db := n2.2.differentiableAt (by simp)
  have n1' : fderiv ℝ (markBase W) (0, x.2) (1, 0) = 0 := (db.hasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => (s, x.2)) 0 dx).unique n1
  have dh : HasFDerivAt h (fderiv ℝ (markBase W) (0, x.2) + fderiv ℝ (fun y => middleHeight W ((β, (w, ψ)), y)) (0, x.2)) x := by
    rw [ex]; exact db.hasFDerivAt.add m1.hasFDerivAt
  have dΛ : HasFDerivAt Λ (articleVerticalProductCLM.comp ((ContinuousLinearMap.id ℝ Pl).prod _)) x :=
    articleVerticalProductCLM.hasFDerivAt.comp x ((hasFDerivAt_id x).prodMk dh)
  have sT : ContDiffAt ℝ 1 T (Λ x) := by
    have a : ContDiffAt ℝ 1 sphereChart (Λ x) := (sphereChart_contDiffAt_of_denom_ne _ g.denom.ne').of_le (by simp)
    have b' : ContDiffAt ℝ 1 (articleHalfRecenteringQTranspose b p) (sphereChart (Λ x)) :=
      ((articleHalfRecenteringQTransposeLinearIsometry b p).contDiff (n := 1)).contDiffAt
    have c : ContDiffAt ℝ 1 sphereChartInverse (articleHalfRecenteringQTranspose b p (sphereChart (Λ x))) := (sphereChartInverse_contDiffAt_of_not_southPole _ g.axis).of_le (by simp)
    have ab : ContDiffAt ℝ 1 (fun X => articleHalfRecenteringQTranspose b p (sphereChart X)) (Λ x) :=
      ContDiffAt.comp (g := fun X => articleHalfRecenteringQTranspose b p X) (f := fun X => sphereChart X) (Λ x) b' a
    exact ContDiffAt.comp (g := fun X => sphereChartInverse X) (f := fun X => articleHalfRecenteringQTranspose b p (sphereChart X)) (Λ x) c ab
  have dT := (sT.differentiableAt (by norm_num)).hasFDerivAt
  obtain ⟨c, hc, ec⟩ := articleHalfRecenteringMap_fderiv_preserves_edge_normal b p (Λ x) (L0.trans x0) g.axis
  -- the derivative of the surface in the normal direction
  let Q : E₃ →L[ℝ] Pl × ℝ := (((EuclideanSpace.proj (0 : Fin 3) : E₃ →L[ℝ] ℝ).prod (EuclideanSpace.proj 1)).prod (EuclideanSpace.proj 2))
  have dS : HasFDerivAt Sf (Q.comp ((fderiv ℝ T (Λ x)).comp (articleVerticalProductCLM.comp ((ContinuousLinearMap.id ℝ Pl).prod _)))) x :=
    HasFDerivAt.comp (g := fun X => Q X) (f := fun y => T (Λ y)) x Q.hasFDerivAt (HasFDerivAt.comp (g := T) (f := Λ) x dT dΛ)
  have v1 : articleVerticalProductCLM (((1, 0) : Pl), (0 : ℝ)) = EuclideanSpace.single 0 1 := by
    ext i; fin_cases i <;> simp [articleVerticalProductCLM]
  have S1 : fderiv ℝ Sf x (1, 0) = (((c, 0) : Pl), 0) := by
    rw [dS.fderiv]
    have z : (fderiv ℝ (markBase W) (0, x.2) + fderiv ℝ (fun y => middleHeight W ((β, (w, ψ)), y)) (0, x.2)) (1, 0) = 0 := by
      rw [ContinuousLinearMap.add_apply, n1', m2, add_zero]
    change Q (fderiv ℝ T (Λ x) (articleVerticalProductCLM (((1, 0) : Pl), (fderiv ℝ (markBase W) (0, x.2) + fderiv ℝ (fun y => middleHeight W ((β, (w, ψ)), y)) (0, x.2)) (1, 0)))) = _
    rw [z, v1, ec]
    ext <;> simp [Q]
  have comp : HasFDerivAt (fun y => Sf (X y)) ((fderiv ℝ Sf x).comp (fderiv ℝ X (0, t))) (0, t) := HasFDerivAt.comp (g := Sf) (0, t) dS.differentiableAt.hasFDerivAt dX
  have both : HasFDerivAt (fun y => Sf (X y)) ((ContinuousLinearMap.id ℝ Pl).prod (fderiv ℝ B (0, t))) (0, t) :=
    ((hasFDerivAt_id _).prodMk dB).congr_of_eventuallyEq (by filter_upwards [near] with y hy using (gr y hy).2)
  have E (v : Pl) : fderiv ℝ Sf x (fderiv ℝ X (0, t) v) = (v, fderiv ℝ B (0, t) v) := congrArg (fun L : Pl →L[ℝ] Pl × ℝ => L v) (comp.unique both)
  have dH : fderiv ℝ (horizontal W f) x = (ContinuousLinearMap.fst ℝ Pl ℝ).comp (fderiv ℝ Sf x) :=
    ((ContinuousLinearMap.fst ℝ Pl ℝ).hasFDerivAt.comp x dS.differentiableAt.hasFDerivAt).fderiv
  have e1 : fderiv ℝ X (0, t) (c, 0) = (1, 0) := inj (by
    change fderiv ℝ (horizontal W f) x _ = fderiv ℝ (horizontal W f) x _
    rw [dH]
    change (fderiv ℝ Sf x _).1 = (fderiv ℝ Sf x _).1
    rw [E, S1])
  have e2 := congrArg Prod.snd (E (c, 0))
  rw [e1, S1] at e2
  have e3 : ((c, 0) : Pl) = c • (1, 0) := by ext <;> simp
  rw [e3, map_smul, smul_eq_mul] at e2
  exact (mul_eq_zero.mp e2.symm).resolve_left hc

end Steklov.Realization.Analytic.Collar
