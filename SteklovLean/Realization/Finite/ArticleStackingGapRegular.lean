module

public import SteklovLean.Realization.Finite.ArticleSheetImmersion
public import SteklovLean.Realization.Finite.ArticleStackingGapEstimate
public import SteklovLean.Realization.Finite.ArticleStackingMiddleSmooth

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! The vertical half gap of two adjacent sheets extends smoothly across the rim near
every point of a small half disk except the mark. -/
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace SteklovLean.Realization.Finite.BridgeScale
private abbrev Plane := ℝ × ℝ

/-- The function on the half plane extends to class `C⁶` near `x`. -/
def halfExtends (f : ℝ × ℝ → ℝ) (x : ℝ × ℝ) : Prop :=
  ∃ G : ℝ × ℝ → ℝ, ContDiffAt ℝ 6 G x ∧ ∀ᶠ y : ℝ × ℝ in 𝓝 x, 0 ≤ y.1 → f y = G y

/-- The area density of the annulus in the horizontal chart. -/
def gapDensity (W : ℝ × ℝ → ℝ × ℝ) (x : ℝ × ℝ) : ℝ :=
  heightGraphAreaDensity (boundaryBaseHeight (4/5) 0 W) ⟨x.1,x.2⟩

theorem gapDensity_eq (W : ℝ × ℝ → ℝ × ℝ) (θ : ℝ) (x : ℝ × ℝ) :
    heightGraphAreaDensity (boundaryBaseHeight (4/5) θ W) ⟨x.1,x.2⟩ = gapDensity W x := by
  have : boundaryBaseHeight (4/5) θ W = boundaryBaseHeight (4/5) 0 W := by
    funext z
    unfold boundaryBaseHeight
    rw [nativeBoundaryChartHeight_rotate]
  unfold gapDensity
  rw [this]

theorem gapDensity_smooth {W : ℝ × ℝ → ℝ × ℝ} {x : ℝ × ℝ} (h : ContDiffAt ℝ ∞ (markBase W) x) :
    ContDiffAt ℝ ∞ (gapDensity W) x := by
  let e : Plane → ℂ := fun x => ⟨x.1,x.2⟩
  have he : ContDiff ℝ ∞ e := by
    have : e = Complex.equivRealProdCLM.symm := by
      funext x
      apply Complex.ext <;> simp [e]
    rw [this]
    exact Complex.equivRealProdCLM.symm.contDiff
  let f := boundaryBaseHeight (4/5) 0 W
  have hf : ContDiffAt ℝ ∞ f (e x) := by
    have hm : ContDiffAt ℝ ∞ (markBase W) ((fun z : ℂ => (z.re,z.im)) (e x)) := h
    exact ContDiffAt.comp (g := markBase W) (f := fun z : ℂ => (z.re,z.im)) (e x) hm
      (Complex.equivRealProdCLM.contDiff.contDiffAt)
  have hd : ContDiffAt ℝ ∞ (fderiv ℝ f) (e x) := hf.fderiv_right (by simp)
  have hc : ContDiffAt ℝ ∞ (fun x => fderiv ℝ f (e x)) x :=
    ContDiffAt.comp (g := fderiv ℝ f) (f := e) x hd he.contDiffAt
  have h1 := hc.clm_apply (contDiffAt_const (c := (1:ℂ)))
  have h2 := hc.clm_apply (contDiffAt_const (c := Complex.I))
  change ContDiffAt ℝ ∞ (fun x => Real.sqrt (1+(fderiv ℝ f (e x) 1)^2+(fderiv ℝ f (e x) Complex.I)^2)) x
  refine ContDiffAt.sqrt ((contDiffAt_const.add (h1.pow 2)).add (h2.pow 2)) ?_
  positivity

/-- The denominator of the vertical chart is smooth near the mark. -/
theorem verticalDenom_near {c : ℝ} (hc : 0 < c) (hc1 : c < 1) (θ : ℝ) :
    ∀ᶠ w in 𝓝 (0 : Plane), ContDiffAt ℝ ∞ (nativeBoundaryVerticalDenom c θ) w := by
  have hpos : ContDiff ℝ ∞ (fun w : Plane => annulusPosition c (Real.artanh c+w.1) (θ+w.2)) := by
    apply (contDiff_piLp 2).2
    intro i
    fin_cases i <;> simp [annulusPosition,annulusCoordinates,annulusRadius,annulusHeight] <;> fun_prop
  let Y : Plane → ExteriorAmbient := fun w => (articleAnnulusHalfCenterFrame c θ 0).symm
    (annulusPosition c (Real.artanh c+w.1) (θ+w.2))
  have hY : ContDiff ℝ ∞ Y :=
    (articleAnnulusHalfCenterFrame c θ 0).symm.toAffineIsometry.toContinuousAffineMap.contDiff.comp hpos
  have h0 : Y 0 + sphereChartXAxis ≠ 0 := by
    apply sphereChart_nearXAxis_add_ne_zero
    simp [Y,articleAnnulusHalfCenterFrame_symm_center hc hc1]
  filter_upwards [(hY.continuous.add continuous_const).continuousAt.eventually_ne h0] with w hw
  have hchart : ContDiffAt ℝ ∞ (fun x => sphereChartInverse (Y x)) w :=
    ((sphereChartInverse_contDiffAt_of_not_southPole _ hw).of_le (by simp)).comp w hY.contDiffAt
  exact (sphereChartDenom_contDiff.of_le (by simp)).contDiffAt.comp w hchart

theorem verticalDenom_rotate (θ : ℝ) :
    nativeBoundaryVerticalDenom (4/5) θ = nativeBoundaryVerticalDenom (4/5) 0 := by
  funext w
  simp only [nativeBoundaryVerticalDenom,articleActualAnnulusChart_rotate,zero_add]

/-- Marks of one sheet are separated in angle. -/
theorem stack_marks_angle {n : ℕ → ℕ} {m k : ℕ} {v : (i : ℕ) → Fin (n i+1) → Real.Angle}
    {z : StackingNormalizedHeightInput n m} {d : ℝ}
    (sep : stackingPhaseMetricSeparated n m v z.2.1 d)
    {i i' : ℕ} (hi : 0 < i ∧ i < m+2) (hi' : 0 < i' ∧ i' < m+2) (hk : i = k-1 ∨ i = k)
    (hk' : i' = k-1 ∨ i' = k) (x : Fin (stackingHeightSourceCount n i))
    (y : Fin (stackingHeightSourceCount n i'))
    (hne : (⟨i,x⟩ : Σ i, Fin (stackingHeightSourceCount n i)) ≠ ⟨i',y⟩) :
    d < dist (stackingPhysicalAngle n m v z i' y) (stackingPhysicalAngle n m v z i x) := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.1.ne'
  obtain ⟨r',rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi'.1.ne'
  rw [stackingPhysicalAngle_active n m v z ⟨r,by omega⟩ x,
    stackingPhysicalAngle_active n m v z ⟨r',by omega⟩ y]
  rcases lt_trichotomy r r' with h|h|h
  · obtain rfl : r' = r+1 := by omega
    exact sep.2 ⟨r,by omega⟩ y x
  · subst h
    exact sep.1 ⟨r,by omega⟩ y x (fun e => hne (by rw [e]))
  · obtain rfl : r = r'+1 := by omega
    rw [dist_comm]
    exact sep.2 ⟨r',by omega⟩ x y

/-- The half gap of the stacking extends smoothly across the edge at every point near a mark. -/
theorem stack_gap_lift {W : ℝ × ℝ → ℝ × ℝ} {δ : ℝ} (hW : marksInverse W δ) {d : ℝ}
    (hd : 0 < d) : ∃ r : ℝ, 0 < r ∧ ∀ (n : ℕ → ℕ) (m : ℕ)
      (v : (i : ℕ) → Fin (n i+1) → Real.Angle) (z : StackingNormalizedHeightInput n m)
      (s : (i : ℕ) → Fin (stackingHeightSourceCount n i) → ℝ) (α : ℕ → ℝ),
      stackingPhaseMetricSeparated n m v z.2.1 d →
      ∀ i, 0 < i ∧ i < m+2 → ∀ j, ∀ x : ℝ × ℝ, 0 ≤ x.1 → x ≠ 0 → ‖x‖ < r →
        ∃ G : ℝ × ℝ → ℝ, ContDiffAt ℝ ∞ G x ∧ ∀ᶠ y : ℝ × ℝ in 𝓝 x, 0 ≤ y.1 →
          stackGap W (m+2) (stackingPhysicalAngle n m v z) s α i j ⟨y.1,y.2⟩ = G y := by
  have ev1 : ∀ᶠ x in 𝓝 (0:Plane), ContDiffAt ℝ ∞ (gapDensity W) x :=
    hW.near.mono fun x h => gapDensity_smooth h.2
  have ev2 : ∀ᶠ x in 𝓝 (0:Plane), ContDiffAt ℝ ∞ W x := hW.near.mono fun x h => h.1
  have ev3 : ∀ᶠ x in 𝓝 (0:Plane), ContDiffAt ℝ ∞ (nativeBoundaryVerticalDenom (4/5) 0) (W x) := by
    refine hW.smooth.continuousAt.eventually ?_
    rw [hW.zero]
    exact verticalDenom_near (by norm_num) (by norm_num) 0
  obtain ⟨r,hr,H⟩ := Metric.eventually_nhds_iff_ball.mp (ev1.and (ev2.and ev3))
  refine ⟨min r (min δ (min (d/4) (1/4))),by have := hW.pos; positivity,?_⟩
  intro n m v z s α sep i hi j x hx hx0 hxr
  simp only [lt_min_iff] at hxr
  obtain ⟨hr1,hr2,hr3,hr4⟩ := hxr
  obtain ⟨c1,c2,c3⟩ := H x (by simpa using hr1)
  let a := stackingPhysicalAngle n m v z
  let θ := (a i j).toReal
  have inv (y : Plane) (hy : ‖y‖ < δ) := hW.inverse 0 y (by simpa using hy.le)
  obtain ⟨i1,i2,i3,_⟩ := inv x hr2
  have hw0 : W x ≠ 0 := by
    intro e
    have h0 := (inv 0 (by simpa using hW.pos)).1
    rw [hW.zero] at h0
    rw [e,h0] at i1
    exact hx0 i1.symm
  let Z : Plane → Plane := fun y => (Real.artanh (4/5)+(W y).1,θ+(W y).2)
  have hZ : ContDiffAt ℝ ∞ Z x :=
    (contDiffAt_const.add c2.fst).prodMk (contDiffAt_const.add c2.snd)
  have ht : Real.artanh (4/5) ≤ (Z x).1 := le_add_of_nonneg_right (i3.mpr hx)
  have b2 : |(W x).2| ≤ 4*‖x‖ := (norm_snd_le (W x)).trans i2
  have hθ : ((θ : ℝ) : Real.Angle) = a i j := Real.Angle.coe_toReal _
  have ang : (((Z x).2 : ℝ) : Real.Angle) = a i j + ((W x).2 : Real.Angle) := by
    change ((θ+(W x).2 : ℝ) : Real.Angle) = _
    rw [Real.Angle.coe_add,hθ]
  have lifts (k : ℕ) (hk : i = k-1 ∨ i = k) :
      ∃ G, liftsTo (stackingSheetField (m+2) (stackingHeightSourceCount n) a s α k) (Z x) G := by
    refine sheet_lifts (t := (Z x).1) (φ := (Z x).2) k ht ?_
    intro i' hk' hi' j' e
    have e1 : (Z x).1 = Real.artanh (4/5) :=
      congrArg (fun q : stackCylinder => (q.1 : ℝ)) e
    have e2 : (((Z x).2 : ℝ) : Real.Angle) = a i' j' := congrArg (fun q : stackCylinder => q.2) e
    rw [ang] at e2
    have w1 : (W x).1 = 0 := by
      change Real.artanh (4/5) + (W x).1 = _ at e1
      linarith
    by_cases hh : (⟨i,j⟩ : Σ i, Fin (stackingHeightSourceCount n i)) = ⟨i',j'⟩
    · cases hh
      have h0 : ((W x).2 : Real.Angle) = 0 := by simpa using e2
      have hpi : |(W x).2| < Real.pi := by linarith [Real.pi_gt_three]
      have h3 := Real.Angle.toReal_coe_eq_self_iff.mpr
        ⟨(abs_lt.mp hpi).1,(abs_lt.mp hpi).2.le⟩
      rw [h0,Real.Angle.toReal_zero] at h3
      exact hw0 (Prod.ext w1 h3.symm)
    · have h1 := stack_marks_angle sep hi hi' hk hk' j j' hh
      change d < dist (a i' j') (a i j) at h1
      rw [← e2,dist_eq_norm,add_sub_cancel_left] at h1
      have h2 : ‖((W x).2 : Real.Angle)‖ ≤ ‖(W x).2‖ := QuotientAddGroup.norm_mk_le_norm
      rw [Real.norm_eq_abs] at h2
      linarith
  obtain ⟨G1,s1,g1⟩ := lifts i (.inr rfl)
  obtain ⟨G2,s2,g2⟩ := lifts (i+1) (.inl (by omega))
  refine ⟨fun y => gapDensity W y * (nativeBoundaryVerticalDenom (4/5) 0 (W y) *
    ((G2 (Z y) - G1 (Z y))/2)),?_,?_⟩
  · have t1 : ContDiffAt ℝ ∞ (fun y => G1 (Z y)) x :=
      ContDiffAt.comp (g := G1) (f := Z) x s1 hZ
    have t2 : ContDiffAt ℝ ∞ (fun y => G2 (Z y)) x :=
      ContDiffAt.comp (g := G2) (f := Z) x s2 hZ
    have t3 : ContDiffAt ℝ ∞ (fun y => nativeBoundaryVerticalDenom (4/5) 0 (W y)) x :=
      ContDiffAt.comp (g := nativeBoundaryVerticalDenom (4/5) 0) (f := W) x c3 c2
    exact c1.mul (t3.mul ((t2.sub t1).div_const 2))
  · filter_upwards [hZ.continuousAt.eventually g1,hZ.continuousAt.eventually g2,
      continuous_norm.continuousAt.eventually_lt_const hr2] with y e1 e2 hy h0
    have hw : 0 ≤ (W y).1 := (inv y hy).2.2.1.mpr h0
    have hT : Real.artanh (4/5) ≤ (Z y).1 := le_add_of_nonneg_right hw
    have q : ((⟨(Z y).1,hT⟩,((Z y).2 : AddCircle (2*Real.pi))) : stackCylinder) =
        (⟨Real.artanh (4/5)+(W y).1,le_add_of_nonneg_right hw⟩,
          (show AddCircle (2*Real.pi) from a i j)+((W y).2 : AddCircle (2*Real.pi))) := by
      refine Prod.ext rfl ?_
      change ((θ+(W y).2 : ℝ) : Real.Angle) = a i j + ((W y).2 : Real.Angle)
      rw [Real.Angle.coe_add,hθ]
    have k1 := e1 hT
    have k2 := e2 hT
    rw [q] at k1 k2
    change heightGraphAreaDensity (boundaryBaseHeight (4/5) (a i j).toReal W) ⟨y.1,y.2⟩ *
      stackingVerticalHalfGapPullback (m+2) (stackingHeightSourceCount n) a s α i j (W y) = _
    rw [gapDensity_eq]
    congr 1
    unfold stackingVerticalHalfGapPullback
    rw [dite_eq_left hw]
    dsimp only
    rw [verticalDenom_rotate]
    congr 1
    change (_ - _)/2 = _
    rw [← k1,← k2]
    rfl


end SteklovLean.Realization.Finite.BridgeScale
