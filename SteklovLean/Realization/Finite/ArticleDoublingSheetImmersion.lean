module

public import SteklovLean.Realization.Finite.ArticleSheetImmersion
public import SteklovLean.Realization.Finite.ArticleSheetNormal
public import SteklovLean.Realization.Finite.ReflectedHalfGapJets

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! The two sheets of the doubling are immersed up to the rim. The field of an
interior pole extends smoothly across the rim in lifted coordinates. -/
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace SteklovLean.Realization.Finite.BridgeScale
open FraserSargentProperEmbedding (HalfCylinder)
open ForceBallField
private abbrev Plane := ℝ × ℝ
variable {c : ℝ}

/-- The field of an interior pole extends smoothly near each point of the closed cylinder
except the pole. -/
theorem interior_lifts (hc : 0 < c) (hc1 : c < 1) (hd : criticality c ≠ 0)
    (p : InteriorCylinderPole c) (hp : Real.artanh c + 1 ≤ (p.1.1 : ℝ))
    {t φ : ℝ} (ht : Real.artanh c ≤ t)
    (hne : (⟨⟨t,ht⟩,(φ : AddCircle (2*Real.pi))⟩ : HalfCylinder (Real.artanh c)) ≠ p.1) :
    ∃ G, liftsTo (interiorCylinderPoleFieldExtension c p) (t,φ) G := by
  let θ := Real.Angle.toReal (((0 : AddCircle (2*Real.pi)) : Real.Angle)-(p.1.2 : Real.Angle))
  have phase (x : ℝ) : ((x : AddCircle (2*Real.pi)) : Real.Angle) - (p.1.2 : Real.Angle) =
      ((θ+x : ℝ) : Real.Angle) := by
    have h := nativeChart_relative_phase p 0 x
    rwa [zero_add] at h
  have ha0 := Real.artanh_pos ⟨hc,hc1⟩
  have sep : Complex.exp ((t : ℂ)+((θ+φ : ℝ) : ℂ)*Complex.I) ≠ Complex.exp (p.1.1 : ℂ) := by
    apply (cylinderComplexPoint_ne_iff_native_separation _ _ _).mpr
    have h := halfCylinder_ne_pole_separation p.1 _ hne
    change _ ∨ ((φ : AddCircle (2*Real.pi)) : Real.Angle) - (p.1.2 : Real.Angle) ≠ 0 at h
    rwa [phase] at h
  have hmap : ContDiff ℝ ∞ (fun x : Plane => ((x.1,(p.1.1 : ℝ)),θ+x.2)) := by fun_prop
  have hE : ContDiffAt ℝ ∞ (fun x : Plane => interiorNonreflectedError c x.1 p.1.1 (θ+x.2)) (t,φ) :=
    ContDiffAt.comp (g := fun y : (ℝ × ℝ) × ℝ => interiorNonreflectedError c y.1.1 y.1.2 y.2)
      (f := fun x : Plane => ((x.1,(p.1.1 : ℝ)),θ+x.2)) (t,φ)
      (interiorNonreflectedError_contDiffAt hc hc1 hd ((t,p.1.1),θ+φ) sep) hmap.contDiffAt
  have hF : ContDiffAt ℝ ∞ (fun x : Plane => interiorFlatLogTarget x.1 p.1.1 (θ+x.2) 0) (t,φ) :=
    ContDiffAt.comp (g := fun y : (ℝ × ℝ) × (ℝ × ℝ) => interiorFlatLogTarget y.1.1 y.2.1 y.1.2 y.2.2)
      (f := fun x : Plane => ((x.1,θ+x.2),((p.1.1 : ℝ),(0 : ℝ)))) (t,φ)
      (interiorFlatLogTarget_contDiffAt ((t,θ+φ),((p.1.1 : ℝ),(0 : ℝ))) (by simpa using sep))
      (by fun_prop)
  have hR : ContDiffAt ℝ ∞ (fun x : Plane => greenReflectedSeries c p.1.1 (x.1,θ+x.2)) (t,φ) :=
    ContDiffAt.comp (g := fun q : (ℝ × ℝ) × ℝ => greenReflectedSeries c q.1.2 (q.1.1,q.2))
      (f := fun x : Plane => ((x.1,(p.1.1 : ℝ)),θ+x.2)) (t,φ)
      (greenReflectedSeries_joint_contDiffAt_halfGap hc hc1 (by linarith) (by linarith)
        (by linarith)) hmap.contDiffAt
  refine ⟨_,(hF.add hE).sub ((contDiffAt_const (c := (2:ℝ))).mul hR),?_⟩
  have hC : Continuous (fun x : Plane => Complex.exp ((x.1 : ℂ)+((θ+x.2 : ℝ) : ℂ)*Complex.I)) := by
    fun_prop
  filter_upwards [(isOpen_ne_fun hC continuous_const).mem_nhds sep] with x hx h
  let q : HalfCylinder (Real.artanh c) := (⟨x.1,h⟩,(x.2 : AddCircle (2*Real.pi)))
  have hq : q ≠ p.1 := by
    intro e
    rcases (cylinderComplexPoint_ne_iff_native_separation x.1 p.1.1 (θ+x.2)).mp hx with h | h
    · exact h (congrArg (fun q : HalfCylinder (Real.artanh c) => (q.1 : ℝ)) e)
    · apply h
      rw [← phase x.2]
      exact sub_eq_zero.mpr (congrArg Prod.snd e)
  have hh := interiorCylinderPoleField_sub_target_eq_nonreflected hc hc1 p ⟨q,hq⟩ (θ+x.2) (phase x.2)
  rw [interiorCylinderPoleFieldExtension,dite_eq_right hq]
  change interiorCylinderPoleField c p ⟨q,hq⟩ - interiorFlatLogTarget x.1 p.1.1 (θ+x.2) 0 = _ at hh
  change interiorCylinderPoleField c p ⟨q,hq⟩ = interiorFlatLogTarget x.1 p.1.1 (θ+x.2) 0 +
    interiorNonreflectedError c x.1 p.1.1 (θ+x.2) - 2*greenReflectedSeries c p.1.1 (x.1,θ+x.2)
  change _ = interiorNonreflectedError c x.1 p.1.1 (θ+x.2) -
    2*greenReflectedSeries c p.1.1 (x.1,θ+x.2) at hh
  linarith

variable {U V : Type} [Fintype U] [Fintype V]

/-- Both sheet fields of the doubling extend smoothly near each point which is not a pole. -/
theorem doubling_lifts (hc : 0 < c) (hc1 : c < 1) (hd : criticality c ≠ 0) (τ d : ℝ)
    (A : FiniteDoublingData c U V) (hp : ∀ i, Real.artanh c + 1 ≤ ((A.fullPole i).1.1 : ℝ))
    {t φ : ℝ} (ht : Real.artanh c ≤ t)
    (hne : ∀ j, (⟨⟨t,ht⟩,(φ : AddCircle (2*Real.pi))⟩ : HalfCylinder (Real.artanh c)) ≠ seamPole A j)
    (i : Fin 2) : ∃ G, liftsTo (doublingSheets τ d A i) (t,φ) G := by
  choose P hP using fun j => pole_lifts hc hc1 (A.boundaryAngle j) ht (hne (.inr j))
  choose Q hQ using fun j => interior_lifts hc hc1 hd (A.fullPole j) (hp j) ht (hne (.inl j))
  let G : Plane → ℝ := fun y => τ * (A.background/d * upsilon c y.1 +
    ∑ j, A.boundaryWeight j * P j y + ∑ j, A.fullWeight j * Q j y)
  have hG : liftsTo (finiteDoublingField τ d A) (t,φ) G := by
    constructor
    · have hu : ContDiffAt ℝ ∞ (fun y : Plane => A.background/d * upsilon c y.1) (t,φ) :=
        contDiffAt_const.mul ((upsilon_contDiff c).contDiffAt.comp _ contDiffAt_fst)
      exact contDiffAt_const.mul ((hu.add (ContDiffAt.sum fun j _ =>
        contDiffAt_const.mul (hP j).1)).add (ContDiffAt.sum fun j _ => contDiffAt_const.mul (hQ j).1))
    · filter_upwards [eventually_all.mpr fun j => (hP j).2,eventually_all.mpr fun j => (hQ j).2]
        with y h1 h2 h
      unfold finiteDoublingField normalizedFiniteDoublingField
      simp only [G,h1 _ h,h2 _ h]
  by_cases hi : i = 0
  · refine ⟨fun y => -G y,hG.1.neg,?_⟩
    filter_upwards [hG.2] with y hy h
    simp only [doublingSheets,hi,ite_true,hy h]
  · refine ⟨G,hG.1,?_⟩
    filter_upwards [hG.2] with y hy h
    simp only [doublingSheets,hi,ite_false,hy h]

/-- For small waists both sheets of the doubling are immersed at each point away from the
poles, including the rim: locally they are restrictions of immersions of class `C⁶`. -/
theorem doubling_sheets_immersed {G L : ℝ} (hg : 0 < G) (hL : 0 < L) :
    ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ v : ℝ, v ≤ -G →
      let τ := finiteDoublingWaistScale v d
      ∀ A : FiniteDoublingData (realizationCriticalParameter d) U V,
      |A.background| ≤ L → (∑ j, |A.boundaryWeight j|) ≤ L → (∑ i, |A.fullWeight i|) ≤ L →
      (∀ i, Real.artanh (realizationCriticalParameter d) + 1 ≤ ((A.fullPole i).1.1 : ℝ)) →
      ∀ q, poleSeparated A τ q → ∀ i : Fin 2,
        ∃ Φ, sheetExt (doublingSheets τ d A i) (cylinderLift q q) Φ ∧
          Function.Injective (fderiv ℝ Φ (cylinderLift q q)) := by
  obtain ⟨ε,hε,imm⟩ := outerSheet_immersion
  filter_upwards [relative_small hg hL hε,self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0:ℝ) < 1/2)).filter_mono nhdsWithin_le_nhds]
    with d small hd hd1 v hv τ A hbg hb hf hp q hq i
  change 0 < d at hd
  have hc := realizationCriticalParameter_mem_Ioo (show d ∈ Ioo (0:ℝ) 1 from ⟨hd,by linarith⟩)
  have he := realizationCriticalParameter_criticality (show d ≤ 1 by linarith)
  have hhalf := realizationCriticalParameter_ge_half hd1.le
  have hcsq : (realizationCriticalParameter d)^2 = (1-d)/2 := Real.sq_sqrt (by linarith)
  have hc4 : realizationCriticalParameter d ≤ 4/5 := by nlinarith [hc.1]
  have ht : 0 < τ := finiteDoublingWaistScale_pos _ _
  obtain ⟨ht1,hs⟩ := small v hv
  have rel : |doublingSheets τ d A i q| ≤ ε * ‖annulusCylinderPosition _ q‖ := by
    have h := (doubling_relative hhalf hc.2 (critical_neck_lower hd hd1) ht ht1 q τ hd he A hbg hb hf
      hq).trans (mul_le_mul_of_nonneg_right hs (norm_nonneg _))
    unfold doublingSheets
    split <;> simpa only [abs_neg] using h
  have hne (j) : q ≠ seamPole A j := by
    rintro e
    have h0 : cylinderPoleChordSeparation (seamPole A j) q = 0 :=
      (cylinderPoleChordSeparation_eq_zero_iff _ _).mpr e
    have h1 : τ ≤ cylinderPoleChordSeparation (seamPole A j) q := by
      cases j with
      | inl j => exact hq.1 j
      | inr j => exact hq.2 j
    linarith
  have eq := cylinderLift_coe q q
  obtain ⟨H,hH⟩ := doubling_lifts hc.1 hc.2 (by rw [he]; exact hd.ne') τ d A hp
    (t := (cylinderLift q q).1) (φ := (cylinderLift q q).2) q.1.property
    (fun j => by rw [eq]; exact hne j) i
  obtain ⟨h1,h2,h3⟩ := imm _ hhalf hc4 _ (t := (cylinderLift q q).1) q.1.property hH
    (by rw [eq]; exact rel)
  exact ⟨_,⟨h1,h3⟩,h2⟩

end SteklovLean.Realization.Finite.BridgeScale
