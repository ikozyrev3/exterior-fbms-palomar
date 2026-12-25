module

public import SteklovLean.Realization.Finite.ArticleStackingCollarChart
public import SteklovLean.Realization.Finite.ArticleStackingMiddleGraph
public import SteklovLean.Realization.Finite.ArticleStackingRectangles

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! The constructed stacking surface lies outside the open unit ball and meets
the unit sphere exactly in the rims of the cut sheets and the bridge edges. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace SteklovLean.Realization.Finite.BridgeScale
open ForceBallField

private abbrev Plane := ℝ × ℝ

/-- Close to the rim, a low sheet touches the sphere only along the rim. -/
theorem stack_near_axis :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (f : stackCylinder → ℝ) (q : stackCylinder),
      (q.1 : ℝ) - Real.artanh (4/5) < ε → |f q| < ε → (q.1 : ℝ) ≠ Real.artanh (4/5) →
      1 < ‖outerSheet (4/5) f q‖ := by
  obtain ⟨a,ha,H⟩ := stackCollarChart_error (m := 1/2) (by norm_num)
  obtain ⟨b,hb,E⟩ := outerSheet_sphere
  refine ⟨min a b,by positivity,?_⟩
  intro f q hq hf hne
  let θ : Real.Angle := q.2
  let r : stackCylinder := boundaryCylinderPoint (4/5) q.2
  let g : stackCylinder → ℝ := fun _ => f q
  let t := (q.1 : ℝ) - Real.artanh (4/5)
  have ht0 : 0 ≤ t := sub_nonneg.mpr q.1.property
  have ht : 0 < t := lt_of_le_of_ne ht0 (Ne.symm (sub_ne_zero.mpr hne))
  have lq : collarLift θ q = (t,0) := by simp [collarLift,θ,t]
  have lr : collarLift θ r = (0,0) := by simp [collarLift,θ,r,boundaryCylinderPoint]
  have hv : ‖(collarLift θ q,f q)‖ < a := by
    rw [lq,Prod.norm_def,Prod.norm_def]
    simp only [Real.norm_eq_abs,abs_zero,abs_of_pos ht]
    exact max_lt (max_lt (lt_min_iff.mp hq).1 ha) (lt_min_iff.mp hf).1
  have hu : ‖(collarLift θ r,g r)‖ < a := by
    rw [lr,Prod.norm_def,Prod.norm_def]
    simp only [Real.norm_eq_abs,abs_zero,max_self]
    exact max_lt ha (lt_min_iff.mp hf).1
  have h := H θ 0 0 (collarLift θ r,g r) (collarLift θ q,f q) (by simpa using ha)
    (by simpa using ha) hu hv
  rw [stackCollarChart_graph,stackCollarChart_graph] at h
  have e1 : ‖(collarLift θ q,f q) - (collarLift θ r,g r)‖ = t := by
    rw [lq,lr,Prod.norm_def,Prod.norm_def]
    simp [g,abs_of_pos ht,ht0]
  have h1 := (norm_fst_le _).trans h
  rw [e1] at h1
  have zero : (stackCollarCoord θ 0 0 (outerSheet (4/5) g r)).1 = 0 := by
    change (sphereChartInverse (stackCutFrame θ 0 0 (outerSheet (4/5) g r))).ofLp 0 = 0
    rw [sphereChartInverse_axis_coord,stackCutFrame_norm,
      E (by norm_num) (by norm_num) g q.2 (lt_min_iff.mp hf).2]
    ring
  have h2 : |(stackCollarCoord θ 0 0 (outerSheet (4/5) f q)).1 - 4/5*t| ≤ 1/2*t := by
    have e : ((stackCollarCoord θ 0 0 (outerSheet (4/5) f q) -
        stackCollarCoord θ 0 0 (outerSheet (4/5) g r) -
        (4/5:ℝ) • (collarLift θ q - collarLift θ r))).1 =
        (stackCollarCoord θ 0 0 (outerSheet (4/5) f q)).1 - 4/5*t := by
      rw [Prod.fst_sub,Prod.fst_sub,zero,lq,lr]
      simp
    rw [← e]
    exact h1
  have pos : 0 < (stackCollarCoord θ 0 0 (outerSheet (4/5) f q)).1 := by
    linarith [(abs_le.mp h2).1]
  change 0 < (sphereChartInverse (stackCutFrame θ 0 0 (outerSheet (4/5) f q))).ofLp 0 at pos
  rw [sphereChartInverse_axis_coord,stackCutFrame_norm] at pos
  by_contra! hZ
  exact pos.not_ge (mul_nonpos_of_nonneg_of_nonpos (by positivity)
    (by nlinarith [norm_nonneg (outerSheet (4/5) f q)]))

/-- A sheet of small relative height moves its base point by a small relative
distance. -/
theorem stack_relative_shift :
    ∃ κ C : ℝ, 0 < κ ∧ 0 < C ∧ ∀ (f : stackCylinder → ℝ) (q : stackCylinder),
      |f q| ≤ κ*‖annulusCylinderPosition (4/5) q‖ →
      ‖outerSheet (4/5) f q - annulusCylinderPosition (4/5) q‖ ≤ C*|f q| := by
  obtain ⟨δ,C,hδ,hC,H⟩ := endpoint_displacement
  refine ⟨min (1/8) (δ/8),C+1,by positivity,by positivity,?_⟩
  intro f q hf
  let P := annulusCylinderPosition (4/5) q
  have hn := articleAnnulusCylinderNormal_unit (4/5) q
  rw [real_inner_self_eq_norm_sq] at hn
  have hn' : ‖articleAnnulusCylinderNormal (4/5) q‖ = 1 := by
    nlinarith [norm_nonneg (articleAnnulusCylinderNormal (4/5) q)]
  have hP : 1 ≤ ‖P‖ := annulusCylinderPosition_exterior (by norm_num) (by norm_num) q
  rcases le_or_gt |f q| δ with h|h
  · exact (H P _ (f q) hP hn' h).trans (by linarith [abs_nonneg (f q)])
  have h1 := hf.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg P))
  have h2 := hf.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg P))
  have h3 : 8 < ‖P‖ := by
    have : δ*8 < δ*‖P‖ := by linarith
    exact lt_of_mul_lt_mul_left this hδ.le
  have hflat : 3 + 2*|f q| * ‖articleAnnulusCylinderNormal (4/5) q‖ < ‖P‖ := by
    rw [hn']
    linarith
  change ‖AnnulusGraph.endpoint ((P,articleAnnulusCylinderNormal (4/5) q),f q) - P‖ ≤ _
  rw [(AnnulusGraph.relative_flat hflat).1,add_sub_cancel_left,norm_smul,hn',Real.norm_eq_abs,
    mul_one]
  linarith [mul_nonneg hC.le (abs_nonneg (f q))]

/-- A sheet of small relative height lies outside the open ball and meets the
sphere only along the rim. -/
theorem stack_sheet_exterior :
    ∃ κ : ℝ, 0 < κ ∧ ∀ (f : stackCylinder → ℝ) (q : stackCylinder),
      |f q| ≤ κ*‖annulusCylinderPosition (4/5) q‖ →
      1 ≤ ‖outerSheet (4/5) f q‖ ∧
        (‖outerSheet (4/5) f q‖ = 1 ↔ (q.1 : ℝ) = Real.artanh (4/5)) := by
  obtain ⟨ε,hε,near⟩ := stack_near_axis
  obtain ⟨b,hb,E⟩ := outerSheet_sphere
  obtain ⟨κ,C,hκ,hC,shift⟩ := stack_relative_shift
  let η := min 1 (ε^2/96)
  have hη : 0 < η := by unfold η; positivity
  refine ⟨min κ (min (min (ε/4) (b/4)) (η/(4*C))),by positivity,?_⟩
  intro f q hf
  let P := annulusCylinderPosition (4/5) q
  have hP : 1 ≤ ‖P‖ := annulusCylinderPosition_exterior (by norm_num) (by norm_num) q
  have f1 := hf.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg P))
  have f2 := hf.trans (mul_le_mul_of_nonneg_right
    ((min_le_right _ _).trans (min_le_left _ _)) (norm_nonneg P))
  have f3 := hf.trans (mul_le_mul_of_nonneg_right
    ((min_le_right _ _).trans (min_le_right _ _)) (norm_nonneg P))
  by_cases hrim : (q.1 : ℝ) = Real.artanh (4/5)
  · have e : q = boundaryCylinderPoint (4/5) q.2 := Prod.ext (Subtype.ext hrim) rfl
    have hP1 : ‖P‖ = 1 := by
      unfold P
      rw [e]
      exact stack_centre_unit q.2
    have hZ : ‖outerSheet (4/5) f q‖ = 1 := by
      have hs : |f (boundaryCylinderPoint (4/5) q.2)| < b := by
        rw [← e]
        rw [hP1,mul_one] at f2
        linarith [min_le_right (ε/4) (b/4)]
      rw [e]
      exact E (by norm_num) (by norm_num) f q.2 hs
    exact ⟨hZ.ge,iff_of_true hZ hrim⟩
  suffices hz : 1 < ‖outerSheet (4/5) f q‖ from ⟨hz.le,iff_of_false hz.ne' hrim⟩
  rcases lt_or_ge ‖P‖ (1+η) with h|h
  · have h2 : ‖P‖ < 2 := by linarith [min_le_left (1:ℝ) (ε^2/96)]
    have hh := cylinder_height_bound (by norm_num : (0:ℝ) < 4/5) (by norm_num) stack_neck q
    change _ ≤ ‖P‖^2 at hh
    apply near f q _ _ hrim
    · have h3 : ‖P‖^2 ≤ 1+3*η := by nlinarith [min_le_left (1:ℝ) (ε^2/96),norm_nonneg P]
      have h4 := min_le_right (1:ℝ) (ε^2/96)
      change η ≤ _ at h4
      apply lt_of_pow_lt_pow_left₀ 2 hε.le
      have : 0 < ε^2 := by positivity
      linarith
    · have h5 : min (ε/4) (b/4) * ‖P‖ ≤ ε/4*2 :=
        mul_le_mul (min_le_left _ _) h2.le (norm_nonneg _) (by positivity)
      linarith
  · have h1 := shift f q f1
    have h2 : C*|f q| ≤ η/4*‖P‖ := by
      have := mul_le_mul_of_nonneg_left f3 hC.le
      have e : C*(η/(4*C)) = η/4 := by
        have := hC.ne'
        field_simp
      rwa [← mul_assoc,e] at this
    have h3 := norm_sub_norm_le P (outerSheet (4/5) f q)
    rw [norm_sub_rev] at h3
    change ‖outerSheet (4/5) f q - P‖ ≤ _ at h1
    have hη1 : η ≤ 1 := min_le_left _ _
    have h4 : (1-η/4)*(1+η) ≤ (1-η/4)*‖P‖ := mul_le_mul_of_nonneg_left h (by linarith)
    nlinarith

/-- The cut sheets of the stacking are exterior and meet the sphere exactly in
their rims. -/
theorem stack_physical_exterior (n : ℕ → ℕ) (m : ℕ) :
    ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ (v : (i : ℕ) → Fin (n i+1) → Real.Angle) (q : ℝ)
      (z : StackingNormalizedHeightInput n m), 0 < q → q ≤ 1 →
      ‖z.2.2‖ < |Real.log τ| →
      stackingPhysicalNormalizedEndData n m v q τ |Real.log τ| z →
      let α := stackingPhysicalRadialGrowth (m+2) (fun r => q^(r-1))
        (stackingPhysicalHeightOffset n m v z) |Real.log τ|
      let a := stackingPhysicalAngle n m v z
      let u := stackingSheetField (m+2) (stackingHeightSourceCount n) a
        (stackingPhysicalWaist n m v q τ z) α
      ∀ k ∈ Finset.Icc 1 (m+2), ∀ x ∈ stackBase a (m+2) (Real.sqrt τ) k,
        1 ≤ ‖outerSheet (4/5) (u k) x‖ ∧
          (‖outerSheet (4/5) (u k) x‖ = 1 ↔ (x.1 : ℝ) = Real.artanh (4/5)) := by
  obtain ⟨κ,hκ,ext⟩ := stack_sheet_exterior
  have h : Tendsto (fun τ : ℝ => τ) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  filter_upwards [stack_physical_small n m hκ,self_mem_nhdsWithin,
    h.eventually_lt_const zero_lt_one,h.eventually_lt_const (Real.exp_pos (-12))]
    with τ small ht ht1 hlog
  change 0 < τ at ht
  intro v q z hq hq1 hs data α a u k hk x hx
  have et := stacking_exp_neg_abs_log τ ht ht1
  have hl : 12 < |Real.log τ| := by
    linarith [(Real.log_lt_iff_lt_exp ht).mpr hlog,neg_le_abs (Real.log τ)]
  have sub := stackBase_retained a ht ht1 hl hx
  have le : τ ≤ Real.exp (-(2*|Real.log τ|/3)) :=
    et.symm.trans_le (Real.exp_le_exp.mpr (by linarith))
  have keep : x ∈ stackRetained (m+2) (stackingHeightSourceCount n) a τ k :=
    ⟨fun hi j => le.trans (sub.1 hi j),fun hi j => le.trans (sub.2 hi j)⟩
  obtain ⟨bm,ba⟩ := stack_physical_bounds hq hq1 ht hs et data
  have := stackSize_pos n m
  exact ext _ x ((stack_relative ht ht1.le (by positivity) bm k (ba k hk) _ keep).2.trans
    (mul_le_mul_of_nonneg_right small (norm_nonneg _)))

/-- The part of the surface given by one half bridge with its collars. -/
def StackHalfBridge.patch (D : StackHalfBridge) (ρ : ℝ) (θ : Real.Angle) (b p : ℝ) :
    Set ExteriorAmbient := stackFrame θ b p '' range (D.rectangle ρ)

theorem StackHalfBridge.patch_slice (D : StackHalfBridge) {ρ : ℝ} (θ : Real.Angle) (b p : ℝ)
    (h : D.valid ρ) (hρ : 4*ρ < 1) :
    D.patch ρ θ b p ⊆ {X | 1 ≤ ‖X‖} ∧
      D.patch ρ θ b p ∩ {X | ‖X‖ = 1} = ⋃ side, range (D.edge ρ θ b p side) := by
  obtain ⟨⟨c1,c2,c3,c4,c5⟩,⟨d1,d2,d3,d4⟩,_⟩ := h
  have ext : rectangleExterior (D.rectangle ρ) :=
    extendedRectangle_exterior c1 c2 c3 c4 c5 d1 d2 d3 d4 hρ D.B D.gap D.outer
  have sl := ext.slice
  constructor
  · rintro _ ⟨_,⟨t,rfl⟩,rfl⟩
    change 1 ≤ ‖stackFrame θ b p (D.rectangle ρ t)‖
    rw [LinearIsometryEquiv.norm_map]
    exact (ext t).1
  ext X
  constructor
  · rintro ⟨⟨Y,hY,rfl⟩,hX⟩
    change ‖stackFrame θ b p Y‖ = 1 at hX
    rw [LinearIsometryEquiv.norm_map] at hX
    have : Y ∈ ⋃ side, range (rectangleSide (D.rectangle ρ) side) := sl ▸ ⟨hY,hX⟩
    obtain ⟨side,t,rfl⟩ := mem_iUnion.mp this
    exact mem_iUnion.mpr ⟨side,t,rfl⟩
  · intro hX
    obtain ⟨side,t,rfl⟩ := mem_iUnion.mp hX
    have : rectangleSide (D.rectangle ρ) side t ∈ range (D.rectangle ρ) ∩ {X | ‖X‖ = 1} :=
      sl ▸ mem_iUnion.mpr ⟨side,t,rfl⟩
    refine ⟨⟨_,this.1,rfl⟩,?_⟩
    change ‖stackFrame θ b p _‖ = 1
    rw [LinearIsometryEquiv.norm_map]
    exact this.2

/-- The capless stacking surface: the cut sheets together with the bridge
patches at all marks of the interfaces `1, …, ell-1`. -/
def stackSurface {N : ℕ → ℕ} (a : (i : ℕ) → Fin (N i) → Real.Angle)
    (o p : (i : ℕ) → Fin (N i) → ℝ) (ell : ℕ) (ρ : ℝ) (u : ℕ → stackCylinder → ℝ)
    (D : (i : ℕ) → Fin (N i) → StackHalfBridge) : Set ExteriorAmbient :=
  (⋃ k : Finset.Icc 1 ell, outerSheet (4/5) (u k) '' stackCut a o p ell ρ k (u k)) ∪
    ⋃ i : Finset.Ioo 0 ell, ⋃ j, (D i j).patch ρ (a i j) (o i j) (p i j)

/-- The expected boundary: the retained rims and the bridge edges. -/
def stackRim {N : ℕ → ℕ} (a : (i : ℕ) → Fin (N i) → Real.Angle)
    (o p : (i : ℕ) → Fin (N i) → ℝ) (ell : ℕ) (ρ : ℝ) (u : ℕ → stackCylinder → ℝ)
    (D : (i : ℕ) → Fin (N i) → StackHalfBridge) : Set ExteriorAmbient :=
  (⋃ k : Finset.Icc 1 ell,
    stackBoundaryCurve (u k) '' retainedAngles (stackCut a o p ell ρ k (u k))) ∪
    ⋃ i : Finset.Ioo 0 ell, ⋃ j, ⋃ side, range ((D i j).edge ρ (a i j) (o i j) (p i j) side)

theorem stackSurface_slice {N : ℕ → ℕ} {a : (i : ℕ) → Fin (N i) → Real.Angle}
    {o p : (i : ℕ) → Fin (N i) → ℝ} {ell : ℕ} {ρ : ℝ} {u : ℕ → stackCylinder → ℝ}
    {D : (i : ℕ) → Fin (N i) → StackHalfBridge} (hρ : 4*ρ < 1)
    (sheet : ∀ k ∈ Finset.Icc 1 ell, ∀ x ∈ stackBase a ell ρ k,
      1 ≤ ‖outerSheet (4/5) (u k) x‖ ∧
        (‖outerSheet (4/5) (u k) x‖ = 1 ↔ (x.1 : ℝ) = Real.artanh (4/5)))
    (val : ∀ i ∈ Finset.Ioo 0 ell, ∀ j, (D i j).valid ρ) :
    stackSurface a o p ell ρ u D ⊆ {X | 1 ≤ ‖X‖} ∧
      stackSurface a o p ell ρ u D ∩ {X | ‖X‖ = 1} = stackRim a o p ell ρ u D := by
  have bridge (i : Finset.Ioo 0 ell) (j) :=
    (D i j).patch_slice (a i j) (o i j) (p i j) (val i i.property j) hρ
  constructor
  · rintro X (hX|hX)
    · obtain ⟨k,x,hx,rfl⟩ := mem_iUnion.mp hX
      exact (sheet k k.property x hx.1).1
    · obtain ⟨i,hX⟩ := mem_iUnion.mp hX
      obtain ⟨j,hX⟩ := mem_iUnion.mp hX
      exact (bridge i j).1 hX
  ext X
  constructor
  · rintro ⟨hX|hX,h1⟩
    · obtain ⟨k,x,hx,rfl⟩ := mem_iUnion.mp hX
      have e : x = boundaryCylinderPoint (4/5) x.2 :=
        Prod.ext (Subtype.ext ((sheet k k.property x hx.1).2.mp h1)) rfl
      refine Or.inl (mem_iUnion.mpr ⟨k,x.2,?_,?_⟩)
      · change boundaryCylinderPoint (4/5) x.2 ∈ stackCut a o p ell ρ k (u k)
        rw [← e]
        exact hx
      · change outerSheet (4/5) (u k) (boundaryCylinderPoint (4/5) x.2) = _
        rw [← e]
    · obtain ⟨i,hX⟩ := mem_iUnion.mp hX
      obtain ⟨j,hX⟩ := mem_iUnion.mp hX
      refine Or.inr (mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨j,?_⟩⟩)
      rw [← (bridge i j).2]
      exact ⟨hX,h1⟩
  · rintro (hX|hX)
    · obtain ⟨k,θ,hθ,rfl⟩ := mem_iUnion.mp hX
      exact ⟨Or.inl (mem_iUnion.mpr ⟨k,_,hθ,rfl⟩),(sheet k k.property _ hθ.1).2.mpr rfl⟩
    · obtain ⟨i,hX⟩ := mem_iUnion.mp hX
      obtain ⟨j,hX⟩ := mem_iUnion.mp hX
      rw [← (bridge i j).2] at hX
      exact ⟨Or.inr (mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨j,hX.1⟩⟩),hX.2⟩

/-- `B` is the recentred middle graph at the mark `(i,j)`: over the disk of radius `r` it
is the image of the half sum of the two neighbouring sheets under the recentring with the
displacement `b` and the slope `p`, and it is tangent to the horizontal plane at the mark. On the
whole edge of the half disk it satisfies the Neumann condition. -/
def stackMiddleGraph {N : ℕ → ℕ} (W : Plane → Plane) (ell : ℕ) (r : ℝ)
    (a : (i : ℕ) → Fin (N i) → Real.Angle) (s : (i : ℕ) → Fin (N i) → ℝ) (α : ℕ → ℝ)
    (b p : ℝ) (i : ℕ) (j : Fin (N i)) (B : ℝ → ℝ → ℝ) : Prop :=
  ∃ (ψ : middlePoles N i → ℝ) (X : Plane → Plane),
    middleLifts a i ell (show AddCircle (2*Real.pi) from a i j) ψ ∧
    (∀ y ∈ Metric.ball (0:Plane) r,
      middleSurface W (((b,p),((α i + α (i+1))/2,(middleWeight s i ell,ψ))),X y) =
        (y,Function.uncurry B y)) ∧
    Function.uncurry B 0 = 0 ∧ fderiv ℝ (Function.uncurry B) 0 = 0 ∧
    ∀ t : ℝ, |t| < r → fderiv ℝ (Function.uncurry B) (0,t) (1,0) = 0


end SteklovLean.Realization.Finite.BridgeScale
