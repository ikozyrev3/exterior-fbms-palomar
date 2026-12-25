module

public import SteklovLean.Realization.Finite.ArticleStackingSmall
public import SteklovLean.Realization.Finite.ArticleTubeSmooth

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! The sheets of the stacking are immersed up to the rim. Away from its poles the
sheet field extends smoothly across the rim in lifted coordinates, and the
sheet is a small graph in the auxiliary tube. -/
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace SteklovLean.Realization.Finite.BridgeScale
open AnnulusGraph
open FraserSargentProperEmbedding (HalfCylinder)
private abbrev Plane := ℝ × ℝ

/-- `G` extends the cylinder function `f` near the lifted point `y₀`. -/
def liftsTo {c : ℝ} (f : HalfCylinder (Real.artanh c) → ℝ) (y₀ : ℝ × ℝ) (G : ℝ × ℝ → ℝ) : Prop :=
  ContDiffAt ℝ ∞ G y₀ ∧ ∀ᶠ y : ℝ × ℝ in 𝓝 y₀, ∀ h : Real.artanh c ≤ y.1,
    f (⟨y.1,h⟩,(y.2 : AddCircle (2*Real.pi))) = G y

/-- The pole field extends smoothly near each point of the closed cylinder except the pole. -/
theorem pole_lifts {c : ℝ} (hc : 0 < c) (hc1 : c < 1) (v : AddCircle (2*Real.pi)) {t φ : ℝ} (ht : Real.artanh c ≤ t)
    (hne : (⟨⟨t,ht⟩,(φ : AddCircle (2*Real.pi))⟩ : HalfCylinder (Real.artanh c)) ≠ boundaryCylinderPoint c v) :
    ∃ G, liftsTo (boundaryCylinderPoleFieldExtension c v) (t,φ) G := by
  have : Fact (0 < 2*Real.pi) := ⟨by positivity⟩
  obtain ⟨ψ,⟨h0,h1⟩,hψ⟩ : ∃ ψ ∈ Ico (0:ℝ) (2*Real.pi),
      (ψ : AddCircle (2*Real.pi)) = (φ : AddCircle (2*Real.pi)) - v := by
    have h := AddCircle.coe_image_Ico_eq (2*Real.pi) 0
    have hm : (φ : AddCircle (2*Real.pi)) - v ∈
        ((↑) : ℝ → AddCircle (2*Real.pi)) '' Ico 0 (0+2*Real.pi) := by rw [h]; trivial
    rw [zero_add] at hm
    obtain ⟨ψ,h1,h2⟩ := hm
    exact ⟨ψ,h1,h2⟩
  have pos : t = Real.artanh c → ψ ∈ Ioo (0:ℝ) (2*Real.pi) := by
    intro e
    refine ⟨h0.lt_of_ne fun h => hne ?_,h1⟩
    rw [← h,AddCircle.coe_zero] at hψ
    exact Prod.ext (Subtype.ext e) (sub_eq_zero.mp hψ.symm)
  let s : Plane → Plane := fun y => (y.1,ψ+(y.2-φ))
  have hs : s (t,φ) = (t,ψ) := by simp [s]
  have hsc : ContDiff ℝ ∞ s := by unfold s; fun_prop
  refine ⟨fun y => BoundaryCollar.field c (s y).1 (s y).2,?_,?_⟩
  · have h := (BoundaryCollar.smooth_extension hc hc1 ht pos v).1
    rw [← hs] at h
    exact ContDiffAt.comp (g := fun z : Plane => BoundaryCollar.field c z.1 z.2) (f := s)
      (t,φ) h hsc.contDiffAt
  have near : ∀ᶠ y : Plane in 𝓝 (t,φ),
      y.1 = Real.artanh c → (s y).2 ∈ Ioo (0:ℝ) (2*Real.pi) := by
    rcases ht.eq_or_lt with e | e
    · have hc : ContinuousAt (fun y => (s y).2) (t,φ) := hsc.continuous.snd.continuousAt
      have hm : Ioo (0:ℝ) (2*Real.pi) ∈ 𝓝 ((fun y => (s y).2) (t,φ)) := by
        change _ ∈ 𝓝 (s (t,φ)).2
        rw [hs]
        exact isOpen_Ioo.mem_nhds (pos e.symm)
      filter_upwards [hc.eventually hm] with y hy _ using hy
    · filter_upwards [continuous_fst.continuousAt.eventually_const_lt e] with y hy h
      exact (hy.ne' h).elim
  filter_upwards [near] with y hy h
  rw [BoundaryCollar.closed_eq hc hc1 (show Real.artanh c ≤ (s y).1 from h)
    hy v,boundaryCylinderPolePullback,dite_eq_left (show Real.artanh c ≤ (s y).1 from h)]
  congr 1
  refine Prod.ext rfl ?_
  change (y.2 : AddCircle (2*Real.pi)) = v + ((ψ+(y.2-φ) : ℝ) : AddCircle (2*Real.pi))
  rw [AddCircle.coe_add,AddCircle.coe_sub,hψ]
  abel

section Sheet
variable {ell : ℕ} {n : ℕ → ℕ} {angle : (i : ℕ) → Fin (n i) → Real.Angle}
    {waist : (i : ℕ) → Fin (n i) → ℝ} {α : ℕ → ℝ}

theorem interface_lifts (i : ℕ) {t φ : ℝ} (ht : Real.artanh (4/5) ≤ t)
    (hne : 0 < i ∧ i < ell → ∀ j, (⟨⟨t,ht⟩,(φ : AddCircle (2*Real.pi))⟩ : stackCylinder) ≠
      boundaryCylinderPoint (4/5) (angle i j)) :
    ∃ G, liftsTo (stackingInterfaceField ell n angle waist i) (t,φ) G := by
  unfold stackingInterfaceField
  by_cases hi : 0 < i ∧ i < ell
  · choose G hG using fun j => pole_lifts (by norm_num) (by norm_num) (angle i j) ht (hne hi j)
    refine ⟨fun y => ∑ j, waist i j * G j y,
      ContDiffAt.sum fun j _ => contDiffAt_const.mul (hG j).1,?_⟩
    filter_upwards [eventually_all.mpr fun j => (hG j).2] with y hy h
    refine (ite_eq_left hi).trans (Finset.sum_congr rfl fun j _ => ?_)
    exact congrArg (waist i j * ·) (hy j h)
  · refine ⟨fun _ => 0,contDiffAt_const,Eventually.of_forall fun y h => ?_⟩
    exact ite_eq_right hi

/-- The sheet field extends smoothly near each point which is not one of its marks. -/
theorem sheet_lifts (k : ℕ) {t φ : ℝ} (ht : Real.artanh (4/5) ≤ t)
    (hne : ∀ i, (i = k-1 ∨ i = k) → 0 < i ∧ i < ell → ∀ j,
      (⟨⟨t,ht⟩,(φ : AddCircle (2*Real.pi))⟩ : stackCylinder) ≠
        boundaryCylinderPoint (4/5) (angle i j)) :
    ∃ G, liftsTo (stackingSheetField ell n angle waist α k) (t,φ) G := by
  obtain ⟨G,hG,eG⟩ := interface_lifts (waist := waist) (k-1) ht (hne _ (.inl rfl))
  obtain ⟨H,hH,eH⟩ := interface_lifts (waist := waist) k ht (hne _ (.inr rfl))
  refine ⟨fun y => α k * upsilon (4/5) y.1 + G y - H y,?_,?_⟩
  · have hu : ContDiffAt ℝ ∞ (fun y : Plane => α k * upsilon (4/5) y.1) (t,φ) := by fun_prop
    exact (hu.add hG).sub hH
  · filter_upwards [eG,eH] with y h1 h2 h
    unfold stackingSheetField
    rw [h1 h,h2 h]

end Sheet

/-- A small graph over the annulus whose height extends smoothly is, in lifted
coordinates, the restriction of an immersion of a full neighbourhood. -/
theorem outerSheet_immersion : ∃ ε : ℝ, 0 < ε ∧ ∀ c : ℝ, 1/2 ≤ c → c ≤ 4/5 →
    ∀ (f : HalfCylinder (Real.artanh c) → ℝ) {t φ : ℝ}
    (ht : Real.artanh c ≤ t) {G : ℝ × ℝ → ℝ}, liftsTo f (t,φ) G →
    |f (⟨t,ht⟩,(φ : AddCircle (2*Real.pi)))| ≤ ε * ‖annulusCylinderPosition c
      (⟨t,ht⟩,(φ : AddCircle (2*Real.pi)))‖ →
    let Φ := fun y => tubeMap c (y,G y)
    ContDiffAt ℝ ∞ Φ (t,φ) ∧ Function.Injective (fderiv ℝ Φ (t,φ)) ∧
      ∀ᶠ y : ℝ × ℝ in 𝓝 (t,φ), ∀ h : Real.artanh c ≤ y.1,
        outerSheet c f (⟨y.1,h⟩,(y.2 : AddCircle (2*Real.pi))) = Φ y := by
  obtain ⟨ε₁,hε₁,H⟩ := tubeRegular_wide
  obtain ⟨ε₂,hε₂,T⟩ := tubeSmooth_wide
  refine ⟨min ε₁ ε₂,by positivity,fun c h1' h2' f t φ ht G hG hs => ?_⟩
  have e0 : f (⟨t,ht⟩,(φ : AddCircle (2*Real.pi))) = G (t,φ) := hG.2.self_of_nhds ht
  rw [e0,annulusCylinderPosition_coe] at hs
  have hs₁ := hs.trans (mul_le_mul_of_nonneg_right (min_le_left ε₁ ε₂) (norm_nonneg _))
  have hs₂ := hs.trans (mul_le_mul_of_nonneg_right (min_le_right ε₁ ε₂) (norm_nonneg _))
  obtain ⟨_,h2⟩ := tube_graph_immersion (H c h1' h2' t φ (G (t,φ)) ht hs₁) (hG.1.of_le (by simp))
  have h1 : ContDiffAt ℝ ∞ (fun y : ℝ × ℝ => tubeMap c (y,G y)) (t,φ) :=
    ContDiffAt.comp (g := tubeMap c) (f := fun y : ℝ × ℝ => (y,G y)) (t,φ)
      (T c h1' h2' t φ (G (t,φ)) ht hs₂) (contDiffAt_id.prodMk hG.1)
  refine ⟨h1,h2,?_⟩
  filter_upwards [hG.2] with y hy h
  change endpoint ((annulusCylinderPosition c (⟨y.1,h⟩,(y.2 : AddCircle (2*Real.pi))),
    articleAnnulusCylinderNormal c (⟨y.1,h⟩,(y.2 : AddCircle (2*Real.pi)))),
      f (⟨y.1,h⟩,(y.2 : AddCircle (2*Real.pi)))) = _
  rw [hy h,annulusCylinderPosition_coe,articleAnnulusCylinderNormal_coe]
  rfl

/-- For small waists every sheet of the physical stacking is immersed at each retained
point, including the rim: in lifted coordinates it is the restriction of an
smooth immersion of a full plane neighbourhood. -/
theorem stack_sheets_immersed (n : ℕ → ℕ) (m : ℕ) :
    ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ (v : (i : ℕ) → Fin (n i+1) → Real.Angle) (q : ℝ)
      (p : StackingNormalizedHeightInput n m), 0 < q → q ≤ 1 →
      ‖p.2.2‖ < |Real.log τ| →
      stackingPhysicalNormalizedEndData n m v q τ |Real.log τ| p →
      let α := stackingPhysicalRadialGrowth (m+2) (fun r => q^(r-1))
        (stackingPhysicalHeightOffset n m v p) |Real.log τ|
      let angle := stackingPhysicalAngle n m v p
      let u := stackingSheetField (m+2) (stackingHeightSourceCount n) angle
        (stackingPhysicalWaist n m v q τ p) α
      ∀ k ∈ Finset.Icc 1 (m+2), ∀ (t φ : ℝ) (ht : Real.artanh (4/5) ≤ t),
        ((⟨t,ht⟩,(φ : AddCircle (2*Real.pi))) : stackCylinder) ∈
          stackRetained (m+2) (stackingHeightSourceCount n) angle τ k →
        ∃ (G : ℝ × ℝ → ℝ), liftsTo (u k) (t,φ) G ∧
          let Φ := fun y => tubeMap (4/5) (y,G y)
          ContDiffAt ℝ ∞ Φ (t,φ) ∧ Function.Injective (fderiv ℝ Φ (t,φ)) ∧
          ∀ᶠ y : ℝ × ℝ in 𝓝 (t,φ), ∀ h : Real.artanh (4/5) ≤ y.1,
            outerSheet (4/5) (u k) (⟨y.1,h⟩,(y.2 : AddCircle (2*Real.pi))) = Φ y := by
  obtain ⟨ε,hε,imm⟩ := outerSheet_immersion
  have h : Tendsto (fun τ : ℝ => τ) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  filter_upwards [stack_physical_small n m hε,self_mem_nhdsWithin,
    h.eventually_lt_const zero_lt_one] with τ b ht0 ht1
  change 0 < τ at ht0
  intro v q p hq hq1 hs data α angle u k hk t φ ht hmem
  obtain ⟨bm,ba⟩ := stack_physical_bounds hq hq1 ht0 hs (stacking_exp_neg_abs_log τ ht0 ht1) data
  have := stackSize_pos n m
  have rel := (stack_relative ht0 ht1.le (by positivity) bm k (ba k hk) _ hmem).2.trans
    (mul_le_mul_of_nonneg_right b (norm_nonneg _))
  obtain ⟨G,hG⟩ := sheet_lifts (ell := m+2) (n := stackingHeightSourceCount n) (angle := angle)
    (waist := stackingPhysicalWaist n m v q τ p) (α := α) k ht (by
      intro i hik hi j e
      have h0 : τ ≤ cylinderPoleChordSeparation (boundaryCylinderPoint (4/5) (angle i j))
          (⟨t,ht⟩,(φ : AddCircle (2*Real.pi))) := by
        rcases hik with rfl | rfl
        · exact hmem.1 hi j
        · exact hmem.2 hi j
      rw [(cylinderPoleChordSeparation_eq_zero_iff _ _).mpr e] at h0
      linarith)
  exact ⟨G,hG,imm (4/5) (by norm_num) le_rfl (u k) ht hG rel⟩

end SteklovLean.Realization.Finite.BridgeScale
