module

public import SteklovLean.Realization.Finite.DoublingEndPatch
public import SteklovLean.Realization.Finite.DoublingSheetWindow

@[expose] public section

/-!
# The initial error of a doubling on its ends

On the end regions `t ≥ T+2` the scale function is `λ(t)`, and the norm of the source space uses unit patches of
the coordinates `(t,θ)` with the weight `e^{δt}`.
-/

noncomputable section
open Set Filter Metric Topology
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace SteklovLean.Realization.Finite.StackOuter
open BridgeScale AnnulusGraph InitialError FieldChord
open FraserSargentProperEmbedding (HalfCylinder)
local notation "Plane" => ℝ × ℝ
variable {U V : Type} [Fintype U] [Fintype V]

/-- The weighted norm on an end region `t ≥ t₁`: `q` is read in the coordinates `(t,θ)` of the sheet, multiplied
by `e^{δt}`, and bounded with its Hölder quotients in patches of size one. -/
def endNormFrom (t₁ : ℝ) (Φ : Plane → ExteriorAmbient) (α δ B : ℝ) (q : ExteriorAmbient → ℝ) : Prop :=
  ∀ x : Plane, t₁ ≤ x.1 → |Real.exp (δ*x.1)*q (Φ x)| ≤ B ∧
    ∀ y : Plane, t₁ ≤ y.1 → dist x y ≤ 1 →
      |Real.exp (δ*x.1)*q (Φ x)-Real.exp (δ*y.1)*q (Φ y)| ≤ B*dist x y^α


theorem endNormFrom.mono {t₁ α δ B B' : ℝ} {Φ : Plane → ExteriorAmbient} {q : ExteriorAmbient → ℝ}
    (h : endNormFrom t₁ Φ α δ B q) (hB : B ≤ B') : endNormFrom t₁ Φ α δ B' q := fun x hx =>
  ⟨(h x hx).1.trans hB,fun y hy hd => ((h x hx).2 y hy hd).trans
    (mul_le_mul_of_nonneg_right hB (Real.rpow_nonneg dist_nonneg α))⟩

/-- The points of the end regions are interior points of the sheet in the surface. -/
theorem doublingSetting.end_nhds {τ d : ℝ} {A : FiniteDoublingData (realizationCriticalParameter d) U V}
    {P : U ⊕ V → Set ExteriorAmbient} (H : doublingSetting A τ d P) (N : nearCentres A τ d)
    (hc : 0 < realizationCriticalParameter d) (hc1 : realizationCriticalParameter d < 1)
    (hn : 1/4 ≤ neckScale (realizationCriticalParameter d)) (hρ : Real.sqrt τ ≤ 1/200000) (i : Fin 2)
    {q : HalfCylinder (Real.artanh (realizationCriticalParameter d))}
    (hq : realizationCriticalHeight d+2 ≤ (q.1 : ℝ)) :
    verticalSheets A τ d i ∈ 𝓝 q ∧
      outerSheet (realizationCriticalParameter d) (doublingSheets τ d A i) '' verticalSheets A τ d i ∈
        𝓝[doublingSurface A τ d P] (outerSheet (realizationCriticalParameter d) (doublingSheets τ d A i) q) := by
  have ρ0 := Real.sqrt_nonneg τ
  have cd (e) : 1/8 ≤ centreDistance (seamPole A e) q := by
    have h₁ := ambient_chord_lower hn (seamPole A e) q
    have h₂ : |(q.1 : ℝ)-(seamPole A e).1| ≤ cylinderPoleChordSeparation (seamPole A e) q :=
      le_add_of_nonneg_right (norm_nonneg _)
    change _ ≤ 8*centreDistance _ q at h₁
    linarith [(abs_le.mp (h₂.trans h₁)).2,H.top e]
  have mem {z : HalfCylinder (Real.artanh (realizationCriticalParameter d))}
      (hz : ∀ e, 16*Real.sqrt τ < centreDistance (seamPole A e) z) : z ∈ verticalSheets A τ d i :=
    ⟨fun e => by linarith [hz e],mem_iInter.mpr fun e => .inl (hz e).le⟩
  have hq' : ∀ e, 16*Real.sqrt τ < centreDistance (seamPole A e) q := fun e => by linarith [cd e]
  constructor
  · have ev : ∀ᶠ z in 𝓝 q, ∀ e, 16*Real.sqrt τ < centreDistance (seamPole A e) z :=
      eventually_all.mpr fun e => (centreDistance_continuous hc hc1
        (seamPole A e)).continuousAt.eventually_const_lt (hq' e)
    exact ev.mono fun z hz => mem hz
  · refine H.surface_nhds (mem hq') fun e => .inl ?_
    by_contra! hlt
    have h := ((N i q (mem hq') e).1 (by linarith)).2.1
    linarith [cd e]

/-- **The ends of a doubling in the window.** The weighted source is at most `C |log τ|² τ²`. -/
theorem doubling_end_window {G L δ δ₁ C₀ α : ℝ} (hg : 0 < G) (hL : 0 < L) (hδ : δ < 1) (ha : 0 < α)
    (ha1 : α < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ u : ℝ, u ≤ -G →
      let τ := finiteDoublingWaistScale u d
      let c := realizationCriticalParameter d
      ∀ A : FiniteDoublingData c U V, mass A ≤ L →
      (∀ i, |((A.fullPole i).1.1 : ℝ)-realizationCriticalHeight d| ≤ 1) →
      ∀ {P : U ⊕ V → Set ExteriorAmbient} {R : ExteriorAmbient → ℝ},
      doublingSetting A τ d P → nearCentres A τ d → doublingScaleEnds A τ δ₁ C₀ R →
      ∀ {ν : ExteriorAmbient → ExteriorAmbient} {H : ExteriorAmbient → ℝ},
        unitNormalOn (doublingSurface A τ d P) ν →
        (∀ X ∈ doublingSurface A τ d P, curvatureAt (doublingSurface A τ d P) (ν X) X (H X)) →
      ∀ i, endNormFrom (realizationCriticalHeight d+2)
        (fun x => outerSheet c (doublingSheets τ d A i) (cylinderPoint (Real.artanh c) x)) α δ
          (C*|Real.log τ|^2*τ^2) (fun X => articleSectionTwoAuxiliaryAmbientOmega X*R X^2*H X) := by
  obtain ⟨ε,C,hε,hC,main⟩ := doubling_end_estimate (U := U) (V := V) hδ ha ha1 hL
  refine ⟨C/G^2,by positivity,?_⟩
  filter_upwards [main,waist_eventually_small hg (by norm_num : (0:ℝ) < 1/200000),waist_power hg hε 0 1,
    self_mem_nhdsWithin,(eventually_lt_nhds (by norm_num : (0:ℝ) < 1/2)).filter_mono nhdsWithin_le_nhds]
    with d main small pw hd hd1 u hu τ c A hm hp P R set N hR ν H hν hH i
  change 0 < d at hd
  have hc : c ∈ Ioo (0:ℝ) 1 := realizationCriticalParameter_mem_Ioo ⟨hd,by linarith⟩
  have hn : 1/4 ≤ neckScale c := critical_neck_lower hd hd1
  have ht : 0 < τ := finiteDoublingWaistScale_pos u d
  have hρ : Real.sqrt τ ≤ 1/200000 := small u hu
  have p₁ : Real.sqrt τ*d⁻¹ ≤ ε := by simpa using pw u hu
  let a := sheetFactor τ i
  have fa : |a| = τ := sheetFactor_abs ht.le i
  have ta : |a| *d⁻¹ ≤ ε := by
    rw [fa]
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr hd.le)) p₁
    nth_rewrite 1 [← Real.mul_self_sqrt ht.le]
    exact mul_le_of_le_one_left (Real.sqrt_nonneg _) (by linarith)
  obtain ⟨val,est⟩ := main A hp hm set.top a ta
  let f := a • StripJacobi.translated d A
  let T := Real.artanh c
  let t₁ := realizationCriticalHeight d+2
  let E : Set Plane := {x | t₁ ≤ x.1}
  let Φ := auxSheet c f
  let q := outerSheet c (doublingSheets τ d A i)
  have hT : T ≤ realizationCriticalHeight d := by
    unfold realizationCriticalHeight
    linarith [Real.log_nonneg ((one_le_div hd).mpr (by linarith : d ≤ 1))]
  have hE : Convex ℝ E := convex_halfSpace_ge (LinearMap.fst ℝ ℝ ℝ).isLinear _
  have EU : E ⊆ upperHalf T := fun x hx => by
    have h : t₁ ≤ x.1 := hx
    change T ≤ x.1
    linarith
  have eq (x : Plane) (hx : realizationCriticalHeight d+3/2 ≤ x.1) : Φ x = q (cylinderPoint T x) := by
    refine (outerSheet_lift _ _ (show T ≤ x.1 by linarith) ?_).symm
    rw [doublingSheets_factor]
    exact val x hx
  have ends (x : Plane) (hx : x ∈ E) : t₁ ≤ ((cylinderPoint T x).1 : ℝ) := by
    rw [cylinderPoint_eq (EU hx)]
    exact hx
  have nh (x : Plane) (hx : x ∈ E) := set.end_nhds N hc.1 hc.2 hn hρ i (ends x hx)
  have side₁ : ContinuousOn (fun y : Plane => referenceNormal c f y.1 y.2) E := by
    intro y hy
    obtain ⟨sm,⟨_,_,h₃⟩,_⟩ := est y hy
    refine (referenceNormal_continuousAt hc.1 hc.2 sm fun h => ?_).continuousWithinAt
    rw [h,inner_zero_right] at h₃
    exact lt_irrefl _ h₃
  have side₂ : ∀ y ∈ E, ContDiffAt ℝ 2 Φ y ∧ Function.Injective (fderiv ℝ Φ y) ∧
      0 < detJet (jet (referenceNormal c f y.1 y.2) Φ y.1 y.2 1) ∧
      0 < inner ℝ (oriented (jet (referenceNormal c f y.1 y.2) Φ y.1 y.2 1))
        (referenceNormal c f y.1 y.2) := by
    intro y hy
    obtain ⟨h₁,h₂,h₃⟩ := (est y hy).2.1
    exact ⟨h₁,injective_of_detJet h₁ h₂,h₂,h₃⟩
  have side₃ : ∀ y ∈ E, map Φ (𝓝[upperHalf T] y) = 𝓝[doublingSurface A τ d P] (Φ y) := by
    intro y hy
    have hy' : t₁ ≤ y.1 := hy
    obtain ⟨n₁,n₂⟩ := nh y hy
    refine sheet_nhds (sheet_closedEmbedding set.family i).isEmbedding (EU hy) n₁
      (fun Y hY => .inl (mem_iUnion.mpr ⟨i,hY⟩)) n₂ ?_
    have ev : ∀ᶠ z : Plane in 𝓝 y, realizationCriticalHeight d+3/2 < z.1 :=
      continuous_fst.continuousAt.eventually_const_lt (by linarith)
    filter_upwards [ev.filter_mono nhdsWithin_le_nhds] with z hz using eq z hz.le
  obtain ⟨σ,hσ,cur⟩ := curvature_in_chart hν hH (Φ := Φ)
    (n := fun y => referenceNormal c f y.1 y.2) (upperHalf_convex T) (upperHalf_fat T)
    hE.isPreconnected EU side₁ side₂ side₃
  have val' (x : Plane) (hx : x ∈ E) :
      Real.exp (δ*x.1)*(articleSectionTwoAuxiliaryAmbientOmega (q (cylinderPoint T x))*
        R (q (cylinderPoint T x))^2*H (q (cylinderPoint T x))) = σ*weightedAux δ c f x := by
    have hx' : t₁ ≤ x.1 := hx
    have r₁ : R (q (cylinderPoint T x)) = annulusRadius c (cylinderPoint T x).1 :=
      (hR i (cylinderPoint T x) (mem_of_mem_nhds (nh x hx).1)).1 (ends x hx)
    rw [r₁,← eq x (by linarith),cur x hx,cylinderPoint_eq (EU hx)]
    change _ = σ*(Real.exp (δ*x.1)*(articleSectionTwoAuxiliaryAmbientOmega (Φ x)*
      annulusRadius c x.1^2*jetTrace (jet (referenceNormal c f x.1 x.2) Φ x.1 x.2 1)))
    ring
  have size : C*(a*d⁻¹)^2 ≤ C/G^2*|Real.log τ|^2*τ^2 := by
    have h₁ := pow_le_pow_left₀ (inv_nonneg.mpr hd.le) (waist_log_lower hg hd hu).2 2
    change d⁻¹^2 ≤ (|Real.log τ|/G)^2 at h₁
    have h₂ : (a*d⁻¹)^2 = τ^2*d⁻¹^2 := by rw [mul_pow,← sq_abs a,fa]
    rw [h₂]
    calc C*(τ^2*d⁻¹^2) ≤ C*(τ^2*(|Real.log τ|/G)^2) := by gcongr
      _ = _ := by ring
  refine endNormFrom.mono ?_ size
  intro x hx
  obtain ⟨_,_,m₁,m₂⟩ := est x hx
  constructor
  · beta_reduce
    rw [val' x hx,abs_mul,hσ,one_mul]
    exact m₁
  · intro y hy hxy
    beta_reduce
    rw [val' x hx,val' y hy,← mul_sub,abs_mul,hσ,one_mul]
    exact m₂ y hy hxy

end SteklovLean.Realization.Finite.StackOuter
