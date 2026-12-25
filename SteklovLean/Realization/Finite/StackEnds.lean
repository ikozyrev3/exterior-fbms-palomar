module

public import SteklovLean.Realization.Finite.EndPatch
public import SteklovLean.Realization.Finite.StackSheetSetting

@[expose] public section

/-!
# The initial error of the stacking on its ends

On the end regions `t ≥ t₀+1` the scale function is `λ(t)`, and the norm of the source space uses unit patches of
the coordinates `(t,θ)` with the weight `e^{δt}`.
-/

noncomputable section
open Set Filter Metric Topology
open scoped ContDiff
namespace SteklovLean.Realization.Finite.StackOuter
open AnnulusGraph ScaledHolder BridgeScale InitialError
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
local notation "Plane" => ℝ × ℝ
local notation "T₀" => Real.artanh (4/5 : ℝ)

/-- The weighted norm on an end region: `q` is read in the coordinates `(t,θ)` of the sheet, multiplied by
`e^{δt}`, and bounded with its Hölder quotients in patches of size one. -/
def endNormAt (Φ : Plane → ExteriorAmbient) (α δ B : ℝ) (q : ExteriorAmbient → ℝ) : Prop :=
  ∀ x : Plane, T₀+1 ≤ x.1 → |Real.exp (δ*x.1)*q (Φ x)| ≤ B ∧
    ∀ y : Plane, T₀+1 ≤ y.1 → dist x y ≤ 1 →
      |Real.exp (δ*x.1)*q (Φ x)-Real.exp (δ*y.1)*q (Φ y)| ≤ B*dist x y^α

variable {N : ℕ → ℕ} {a : (i : ℕ) → Fin (N i) → Real.Angle}
  {o p : (i : ℕ) → Fin (N i) → ℝ} {ell : ℕ} {ρ ζ δ : ℝ} {u : ℕ → stackCylinder → ℝ}
  {D : (i : ℕ) → Fin (N i) → StackHalfBridge} {k : ℕ}

theorem end_distance (θ : AddCircle (2*Real.pi)) {q : stackCylinder} (hq : T₀+1 ≤ (q.1 : ℝ)) :
    1/8 ≤ centreDistance (boundaryCylinderPoint (4/5) θ) q := by
  have h₁ := ambient_chord_lower stack_neck (boundaryCylinderPoint (4/5) θ) q
  have h₂ : |(q.1 : ℝ)-T₀| ≤ cylinderPoleChordSeparation (boundaryCylinderPoint (4/5) θ) q :=
    le_add_of_nonneg_right (norm_nonneg _)
  have h₃ := le_abs_self ((q.1 : ℝ)-T₀)
  change _ ≤ 8*centreDistance _ q at h₁
  linarith

/-- The points of the end region are interior points of the sheet in the surface. -/
theorem sheetSetting.end_nhds (H : sheetSetting a o p ell ρ ζ u D k) (hζ : ζ ≤ 1/4) (hρ : 0 < ρ)
    (hρ1 : ρ ≤ 1/400) {q : stackCylinder} (hq : T₀+1 ≤ (q.1 : ℝ)) :
    stackCut a o p ell ρ k (u k) ∈ 𝓝 q ∧
      outerSheet (4/5) (u k) '' stackCut a o p ell ρ k (u k) ∈
        𝓝[stackSurface a o p ell ρ u D] (outerSheet (4/5) (u k) q) := by
  have cd (j : stackMarks ell N k) : 1/8 ≤ centreDistance (stackCentre a j) q := end_distance _ hq
  have mem : q ∈ stackCut a o p ell ρ k (u k) := H.cut_mem hρ (fun j => by linarith [cd j])
    fun j hj => absurd hj (not_le.mpr (by linarith [cd j]))
  constructor
  · have ev : ∀ᶠ z in 𝓝 q, ∀ j : stackMarks ell N k, 16*ρ < centreDistance (stackCentre a j) z :=
      eventually_all.mpr fun j => (centreDistance_continuous (by norm_num : (0:ℝ) < 4/5) (by norm_num)
        (stackCentre a j)).continuousAt.eventually_const_lt (by linarith [cd j])
    exact ev.mono fun z hz => H.cut_mem hρ (fun j => by linarith [hz j])
      fun j hj => absurd hj (not_le.mpr (hz j))
  · refine H.surface_nhds hρ (by linarith) mem fun i hi j _ => .inl ?_
    rcases le_total ‖annulusCylinderPosition (4/5) q‖ 4 with h | h
    · have h₁ := (abs_le.mp (H.distance hζ hρ mem.1 h hi j)).1
      have h₂ := end_distance (a i j) hq
      linarith
    · have h₁ := H.far q mem.1 h
      have h₂ : ‖stackPoint (a i j) (o i j) (p i j)‖ = 1 := by
        unfold stackPoint
        rw [LinearIsometryEquiv.norm_map]
        simp [sphereChartXAxis]
      have h₃ := norm_sub_norm_le (outerSheet (4/5) (u k) q) (stackPoint (a i j) (o i j) (p i j))
      linarith

/-- **The surface on an end region.** -/
theorem stack_sheet_end (hζ : ζ ≤ 1/4) {α ρ₀ : ℝ} (δ : ℝ) (ha : 0 < α) (ha1 : α < 1) (hρ₀ : 0 < ρ₀) :
    ∃ C r₀ : ℝ, 0 < C ∧ 0 < r₀ ∧
      ∀ {N : ℕ → ℕ} {a : (i : ℕ) → Fin (N i) → Real.Angle} {o p : (i : ℕ) → Fin (N i) → ℝ} {ell : ℕ}
        {ρ δ₁ C₀ κ₀ : ℝ} {u : ℕ → stackCylinder → ℝ} {D : (i : ℕ) → Fin (N i) → StackHalfBridge} {k : ℕ}
        {R : ExteriorAmbient → ℝ}, 0 < ρ → ρ ≤ 1/400 → κ₀*ρ^2 ≤ r₀^2 →
        sheetSetting a o p ell ρ ζ u D k → stackingScaleEnds a o p ell ρ δ₁ C₀ u R →
        ∀ {b B : ℝ} {w : stackMarks ell N k → ℝ}, 0 ≤ B →
          let f := wallField b (markAngle (ell := ell) (k := k) a) w
          wallBound α ρ₀ κ₀ (ρ^2) B (markAngle (ell := ell) (k := k) a) f → endBound α δ B f →
          (∀ x : Plane, T₀+1 ≤ x.1 → |f x*curvature (4/5) x.1| ≤ 1/2) →
          (∀ r : ℝ, 0 < r → ∀ (x : Plane) (hx : x ∈ wallRegion (markAngle (ell := ell) (k := k) a) r),
            u k (⟨x.1,hx.1⟩,(x.2 : AddCircle (2*Real.pi))) = f x) →
        ∀ {ν : ExteriorAmbient → ExteriorAmbient} {H : ExteriorAmbient → ℝ},
          unitNormalOn (stackSurface a o p ell ρ u D) ν →
          (∀ X ∈ stackSurface a o p ell ρ u D, curvatureAt (stackSurface a o p ell ρ u D) (ν X) X (H X)) →
          endNormAt (fun x => outerSheet (4/5) (u k) (cylinderPoint T₀ x)) α δ (C*B)
            (fun X => articleSectionTwoAuxiliaryAmbientOmega X*R X^2*H X) := by
  obtain ⟨C,r₀,hC,hr₀,est⟩ := end_estimate δ ha ha1 hρ₀
  refine ⟨C,r₀,hC,hr₀,?_⟩
  intro N a o p ell ρ δ₁ C₀ κ₀ u D k R hρ hρ1 hκ set hR b B w hB f wb eb small val ν H hν hH
  have main := est hB hκ wb eb small
  let E : Set Plane := {x | T₀+1 ≤ x.1}
  let Φ := auxSheet (4/5) f
  have hE : Convex ℝ E := by
    intro x hx y hy a b ha hb hab
    change T₀+1 ≤ a*x.1+b*y.1
    have h₁ : a*(T₀+1) ≤ a*x.1 := mul_le_mul_of_nonneg_left hx ha
    have h₂ : b*(T₀+1) ≤ b*y.1 := mul_le_mul_of_nonneg_left hy hb
    have h₃ : a*(T₀+1)+b*(T₀+1) = T₀+1 := by rw [← add_mul,hab,one_mul]
    linarith
  have wall (x : Plane) (hx : T₀+1/2 ≤ x.1) : x ∈ wallRegion (markAngle (ell := ell) (k := k) a) (1/2) := by
    refine ⟨by linarith,fun j => ?_⟩
    have : 0 ≤ angleChord ((-markAngle a j+x.2 : ℝ) : Real.Angle) := norm_nonneg _
    linarith
  have eq (x : Plane) (hx : T₀+1/2 ≤ x.1) : Φ x = outerSheet (4/5) (u k) (cylinderPoint T₀ x) := by
    have hx' : T₀ ≤ x.1 := by linarith
    rw [cylinderPoint_eq hx']
    exact (outerSheet_planar (u k) f x hx' (val (1/2) (by norm_num) x (wall x hx))).symm
  have EU : E ⊆ upperHalf T₀ := fun x hx => by
    have h : T₀+1 ≤ x.1 := hx
    change T₀ ≤ x.1
    linarith
  have ends (x : Plane) (hx : x ∈ E) : T₀+1 ≤ ((cylinderPoint T₀ x).1 : ℝ) := by
    rw [cylinderPoint_eq (EU hx)]
    exact hx
  have smooth (x : Plane) (hx : x ∈ E) : ContDiffAt ℝ 2 f x := by
    have h : T₀+1 ≤ x.1 := hx
    exact (wallField_solution b _ w (by norm_num) (by norm_num) (wall x (by linarith))).1.of_le (by simp)
  have side₁ : ContinuousOn (fun y : Plane => referenceNormal (4/5) f y.1 y.2) E := by
    intro y hy
    refine (referenceNormal_continuousAt (by norm_num) (by norm_num) (smooth y hy) fun h => ?_).continuousWithinAt
    have := (main y hy).1.2.2
    rw [h,inner_zero_right] at this
    exact lt_irrefl _ this
  have side₂ : ∀ y ∈ E, ContDiffAt ℝ 2 Φ y ∧ Function.Injective (fderiv ℝ Φ y) ∧
      0 < detJet (jet (referenceNormal (4/5) f y.1 y.2) Φ y.1 y.2 1) ∧
      0 < inner ℝ (oriented (jet (referenceNormal (4/5) f y.1 y.2) Φ y.1 y.2 1))
        (referenceNormal (4/5) f y.1 y.2) := by
    intro y hy
    obtain ⟨h₁,h₂,h₃⟩ := (main y hy).1
    exact ⟨h₁,injective_of_detJet h₁ h₂,h₂,h₃⟩
  have side₃ : ∀ y ∈ E, map Φ (𝓝[upperHalf T₀] y) = 𝓝[stackSurface a o p ell ρ u D] (Φ y) := by
    intro y hy
    have hy' : T₀+1 ≤ y.1 := hy
    obtain ⟨n₁,n₂⟩ := set.end_nhds hζ hρ hρ1 (ends y hy)
    refine sheet_nhds set.embedding (EU hy) n₁
      (fun Y hY => .inl (mem_iUnion.mpr ⟨⟨k,set.mem⟩,hY⟩)) n₂ ?_
    have ev : ∀ᶠ z : Plane in 𝓝 y, T₀+1/2 < z.1 :=
      continuous_fst.continuousAt.eventually_const_lt (by linarith)
    filter_upwards [ev.filter_mono nhdsWithin_le_nhds] with z hz using eq z hz.le
  obtain ⟨σ,hσ,cur⟩ := curvature_in_chart hν hH (Φ := Φ)
    (n := fun y => referenceNormal (4/5) f y.1 y.2) (upperHalf_convex T₀) (upperHalf_fat T₀)
    hE.isPreconnected EU side₁ side₂ side₃
  · have val' (x : Plane) (hx : x ∈ E) :
        Real.exp (δ*x.1)*(articleSectionTwoAuxiliaryAmbientOmega (outerSheet (4/5) (u k) (cylinderPoint T₀ x))*
          R (outerSheet (4/5) (u k) (cylinderPoint T₀ x))^2*
            H (outerSheet (4/5) (u k) (cylinderPoint T₀ x))) = σ*weightedAux δ (4/5) f x := by
      have hx' : T₀+1 ≤ x.1 := hx
      have r₁ := (hR k set.mem (cylinderPoint T₀ x)
        (mem_of_mem_nhds (set.end_nhds hζ hρ hρ1 (ends x hx)).1)).1 (ends x hx)
      rw [r₁,← eq x (by linarith),cur x hx,cylinderPoint_eq (EU hx)]
      change _ = σ*(Real.exp (δ*x.1)*(articleSectionTwoAuxiliaryAmbientOmega (Φ x)*
        annulusRadius (4/5) x.1^2*jetTrace (jet (referenceNormal (4/5) f x.1 x.2) Φ x.1 x.2 1)))
      ring
    intro x hx
    obtain ⟨_,m₁,m₂⟩ := main x hx
    constructor
    · beta_reduce
      rw [val' x hx,abs_mul,hσ,one_mul]
      exact m₁
    · intro y hy hd
      beta_reduce
      rw [val' x hx,val' y hy,← mul_sub,abs_mul,hσ,one_mul]
      exact m₂ y hy hd

/-- **The ends of the constructed stacking.** In unit patches of `(t,θ)` with the weight `e^{δt}`, `0 ≤ δ < 1`,
the normalized mean curvature is at most `C τ²|log τ|⁶`. -/
theorem stacking_sheet_ends (N : ℕ → ℕ) (M : ℕ) {q C d A α δ δ₁ C₀ : ℝ} (hq : 0 < q) (hq1 : q ≤ 1)
    (hC : 0 < C) (hd : 0 < d) (hA : 0 < A) (ha : 0 < α) (ha1 : α < 1) (hδ : δ < 1) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ᶠ τ : ℝ in 𝓝[>] 0,
      ∀ (w : (i : ℕ) → Fin (N i+1) → Real.Angle) (z : StackingNormalizedHeightInput N M),
      ‖z.2.2‖ < C → stackingPhaseMetricSeparated N M w z.2.1 d →
      stackingPhysicalNormalizedEndData N M w q τ |Real.log τ| z →
      let β := stackingPhysicalRadialGrowth (M+2) (fun r => q^(r-1))
        (stackingPhysicalHeightOffset N M w z) |Real.log τ|
      let a := stackingPhysicalAngle N M w z
      let u := stackingSheetField (M+2) (stackingHeightSourceCount N) a
        (stackingPhysicalWaist N M w q τ z) β
      let o := stackMiddle a u
      let p := stackMiddleSlope a u
      let ρ := Real.sqrt τ
      ∀ D : (i : ℕ) → Fin (stackingHeightSourceCount N i) → StackHalfBridge,
        (∀ i ∈ Finset.Ioo 0 (M+2), ∀ j, (D i j).valid ρ) →
        (∀ i ∈ Finset.Ioo 0 (M+2), ∀ j,
          (D i j).patchHeights ρ (stackingHalfGapHeight β i + A*τ)) →
        (∀ i ∈ Finset.Ioo 0 (M+2), ∀ j, ∃ g₁ g₂ : ℝ × ℝ → stackCylinder,
          stackSheetGraph (a i j) (o i j) (p i j) ρ (u i) (stackBase a (M+2) ρ i) g₁
            ((D i j).outer (-1)) ∧
          stackSheetGraph (a i j) (o i j) (p i j) ρ (u (i+1)) (stackBase a (M+2) ρ (i+1)) g₂
            ((D i j).outer 1)) →
        ∀ R : ExteriorAmbient → ℝ, stackingScaleEnds a o p (M+2) ρ δ₁ C₀ u R →
        let S := stackSurface a o p (M+2) ρ u D
        ∀ (ν : ExteriorAmbient → ExteriorAmbient) (H : ExteriorAmbient → ℝ), unitNormalOn S ν →
          (∀ X ∈ S, curvatureAt S (ν X) X (H X)) →
        ∀ k ∈ Finset.Icc 1 (M+2),
          endNormAt (fun x => outerSheet (4/5) (u k) (cylinderPoint T₀ x)) α δ (C₁*(τ^2*|Real.log τ|^6))
            (fun X => articleSectionTwoAuxiliaryAmbientOmega X*R X^2*H X) := by
  obtain ⟨ρ₀,C₂,hρ₀,hC₂,sheets⟩ := stacking_sheets N M (δ := δ) (κ := 1) hδ ha ha1 one_pos le_rfl
  obtain ⟨C₃,r₀,hC₃,hr₀,ends⟩ := stack_sheet_end (ζ := 1/4) le_rfl δ ha ha1 hρ₀
  have hr : Tendsto Real.sqrt (𝓝[>] 0) (𝓝 0) := by
    simpa using (Real.continuous_sqrt.tendsto 0).mono_left nhdsWithin_le_nhds
  refine ⟨C₃*C₂,by positivity,?_⟩
  filter_upwards [sheets,stack_sheet_setting N M hq hq1 hC hd hA (show (0:ℝ) < 1/4 by norm_num),
    self_mem_nhdsWithin,hr.eventually_lt_const (by norm_num : (0:ℝ) < 1/400),
    hr.eventually_lt_const hr₀,Real.tendsto_log_nhdsGT_zero.eventually_le_atBot (-C)]
    with τ sheets set ht hρ hρ' hlog
  change 0 < τ at ht
  intro w z hz sep data β a u o p ρ D V T G R hR S ν H hν hH k hk
  have hz' : ‖z.2.2‖ < |Real.log τ| := by linarith [neg_le_abs (Real.log τ)]
  obtain ⟨val,est,est',small⟩ := sheets w q z hq hq1 hz' data k hk
  have e : ρ^2 = τ := Real.sq_sqrt ht.le
  have B0 : 0 ≤ C₂*(τ^2*|Real.log τ|^6) := by positivity
  have h := ends (κ₀ := 1) (Real.sqrt_pos.mpr ht) hρ.le
    (by rw [one_mul]; exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hρ'.le 2) (set w z hz sep data D V T G k hk)
    hR B0 (by rw [e]; exact est) est' small val hν hH
  rw [mul_assoc]
  exact h

end SteklovLean.Realization.Finite.StackOuter
