module

public import SteklovLean.Realization.Finite.DoublingScaledCharts
public import SteklovLean.Realization.Finite.InitialStackInner
public import SteklovLean.Realization.Finite.InitialStackOuter
public import SteklovLean.Realization.Finite.StackHalfScaled
public import SteklovLean.Realization.Finite.StackSheetScaled

@[expose] public section

/-!
# Charts of bounded geometry at all points of a stacking

`stacking_data_charts`: for the data of the construction there is, at every point `X` of the surface, a chart with a constant
which does not depend on `τ`, at the scale `R X`, and `R` is at least `cτ`. The points are the points of the sheets outside
the seams and the points of the half bridges, including their cores, the matching annuli, the seams and the boundary.
-/

noncomputable section
open Set Filter Metric Topology Function
open scoped ContDiff
namespace SteklovLean.Realization.Finite.StackOuter
open AnnulusGraph ScaledHolder BridgeScale InitialError BridgeCurvature FreeBoundary StackHalfBridge
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
local notation "Plane" => ℝ × ℝ

/-- **The half bridges of the construction** satisfy the estimates on the bridge and on both matching annuli, and their
waists are at least `τ/A`. -/
theorem stacking_half_rings {A r₀ β A₁ : ℝ} {χ : ℝ → ℝ} (hA : 0 < A) (hr₀ : 0 < r₀) (hβ : 0 < β) (hβ1 : β < 1)
    (hc : ContDiff ℝ ∞ χ) (he : ∀ x, χ (-x) = χ x) (hs : tsupport χ ⊆ Ioo (-1) 1) (hn : ∀ x, 0 ≤ χ x) (hm : 0 < forceMass χ) :
    ∃ S ε K : ℝ, 0 ≤ S ∧ (0 < ε ∧ ε ≤ 1/16) ∧ 0 < K ∧ ∀ᶠ τ : ℝ in 𝓝[>] 0,
      ∀ (a c : ℝ) (B : ℝ → ℝ → ℝ) (v : ℂ → ℝ) (O : ℝ → Plane → ℝ),
      halfInnerData A r₀ τ a c β B v → halfOuterData A₁ τ β B v O →
      let D := halfBridgeOf χ a c B v O
      D.valid (Real.sqrt τ) → D.hasNormal (Real.sqrt τ) →
      heightsRegular D (Real.sqrt τ) ∧ halfRings D τ β S ε (K*(τ^2*|Real.log τ|^2)) ∧ 1/A*τ ≤ D.a := by
  obtain ⟨S,ε,C₂,hS,⟨hε,hε1⟩,hC₂,bridges⟩ := stacking_bridges hc he hs hn hm (A := A) hr₀ hβ hβ1
  obtain ⟨C₃,hC₃,inner⟩ := stacking_inner hc he hs hn hm (A := A) hr₀ hβ hβ1
  have hrt : Tendsto Real.sqrt (𝓝[>] 0) (𝓝 0) := by
    simpa using (Real.continuous_sqrt.tendsto 0).mono_left nhdsWithin_le_nhds
  refine ⟨S,ε,C₂+C₃+|A₁|,hS.le,⟨hε,hε1⟩,by positivity,?_⟩
  filter_upwards [bridges,inner,self_mem_nhdsWithin,stacking_waist_small (S := S) hA hε,
    hrt.eventually_lt_const (show 0 < 2/5*r₀ by positivity)] with τ bridges inner ht waist hρ4
  change 0 < τ at ht
  intro a c B v O in₁ out₁ D hv nor
  have hρ0 : 0 < Real.sqrt τ := Real.sqrt_pos.mpr ht
  have B0 : 0 ≤ τ^2*|Real.log τ|^2 := by positivity
  have c₁ : C₂*(τ^2*|Real.log τ|^2) ≤ (C₂+C₃+|A₁|)*(τ^2*|Real.log τ|^2) :=
    mul_le_mul_of_nonneg_right (by linarith [abs_nonneg A₁]) B0
  have c₂ : C₃*(τ^2*|Real.log τ|^2) ≤ (C₂+C₃+|A₁|)*(τ^2*|Real.log τ|^2) :=
    mul_le_mul_of_nonneg_right (by linarith [abs_nonneg A₁]) B0
  have c₃ : A₁*(τ^2*|Real.log τ|^2) ≤ (C₂+C₃+|A₁|)*(τ^2*|Real.log τ|^2) :=
    mul_le_mul_of_nonneg_right (by linarith [le_abs_self A₁]) B0
  have ap : 0 < a := in₁.2.1
  have er := bridgeError_mono ap hε (bridges _ _ _ _ in₁ O) c₁
  have col (e : ℝ) (he' : |e| = 1) : D.a*(Real.cosh 1+1) < D.a/ε ∧
      CollarRings D (Real.sqrt τ) e (D.a/ε) β ((C₂+C₃+|A₁|)*(τ^2*|Real.log τ|^2)) := by
    obtain ⟨g₁,s₁,b₁,e₁⟩ := inner _ _ _ _ in₁ O e he'
    obtain ⟨g₂,s₂,b₂,e₂⟩ := out₁ e he'
    exact collar_rings hv he' rfl hε hε1 er ⟨g₁,s₁,ringBound_mono b₁ hρ0 c₂,e₁⟩
      ⟨g₂,s₂,ringBound_mono b₂ hρ0 c₃,fun x hx h => e₂ x hx h _ _ _ _⟩
  obtain ⟨w₁,w₂⟩ := waist a in₁.2.2.2.1
  refine ⟨?_,⟨hv,w₁,w₂,(col 1 abs_one).1,er,fun i => (col _ (sheetSign_abs i)).2⟩,?_⟩
  · obtain ⟨⟨k,t,mg⟩,_⟩ := in₁
    exact heightsRegular_of hρ0 (by linarith) (mg β hβ hβ1) nor
  · change 1/A*τ ≤ a
    rw [one_div,inv_mul_le_iff₀ hA]
    exact in₁.2.2.1

/-- **Charts of bounded geometry at all points of the constructed stackings.** -/
theorem stacking_data_charts (n : ℕ → ℕ) (m : ℕ) {q C d A r₀ β A₁ δ δ₁ C₀ : ℝ} {W : Plane → Plane} {χ : ℝ → ℝ} (hq : 0 < q)
    (hq1 : q ≤ 1) (hC : 0 < C) (hd : 0 < d) (hA : 0 < A) (hr₀ : 0 < r₀) (hβ : 0 < β) (hβ1 : β < 1) (hδ : 0 < δ) (hδ1 : δ ≤ 1/8)
    (hc : ContDiff ℝ ∞ χ) (he : ∀ x, χ (-x) = χ x) (hs : tsupport χ ⊆ Ioo (-1) 1) (hn : ∀ x, 0 ≤ χ x) (hm : 0 < forceMass χ) :
    ∃ C₁ c₁ : ℝ, 0 < C₁ ∧ 0 < c₁ ∧
    ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ (v : (i : ℕ) → Fin (n i+1) → Real.Angle) (y : StackingNormalizedHeightInput n m),
      ‖y.2.2‖ < C → stackingPhaseMetricSeparated n m v y.2.1 d →
      stackingPhysicalNormalizedEndData n m v q τ |Real.log τ| y →
      let α := stackingPhysicalRadialGrowth (m+2) (fun r => q^(r-1))
        (stackingPhysicalHeightOffset n m v y) |Real.log τ|
      let a := stackingPhysicalAngle n m v y
      let s := stackingPhysicalWaist n m v q τ y
      let u := stackingSheetField (m+2) (stackingHeightSourceCount n) a s α
      let o := stackMiddle a u
      let p := stackMiddleSlope a u
      let ρ := Real.sqrt τ
      ∀ (E : (i : ℕ) → Fin (stackingHeightSourceCount n i) → ℝ → ℝ → ℝ)
        (O : (i : ℕ) → Fin (stackingHeightSourceCount n i) → ℝ → Plane → ℝ),
        let D := fun i j => halfBridgeOf χ (s i j) (stackGapSlope (m+2) a s α i j) (E i j)
          (stackGap W (m+2) a s α i j) (O i j)
        (∀ i ∈ Finset.Ioo 0 (m+2), ∀ j, (D i j).valid ρ ∧
          (D i j).patchHeights ρ (stackingHalfGapHeight α i + A*τ) ∧ (D i j).hasNormal ρ) →
        (∀ i ∈ Finset.Ioo 0 (m+2), ∀ j,
          (stackMiddleGraph W (m+2) r₀ a s α (o i j) (p i j) i j (E i j) ∧
            halfInnerData A r₀ τ (s i j) (stackGapSlope (m+2) a s α i j) β (E i j)
              (stackGap W (m+2) a s α i j) ∧
            InitialError.halfOuterData A₁ τ β (E i j) (stackGap W (m+2) a s α i j) (O i j)) ∧
          ∃ g₁ g₂ : Plane → stackCylinder,
            stackSheetGraph (a i j) (o i j) (p i j) ρ (u i) (stackBase a (m+2) ρ i) g₁ (O i j (-1)) ∧
            stackSheetGraph (a i j) (o i j) (p i j) ρ (u (i+1)) (stackBase a (m+2) ρ (i+1)) g₂ (O i j 1)) →
        ∀ (sc : (i : ℕ) → Fin (stackingHeightSourceCount n i) → ExteriorAmbient → ℝ) (R : ExteriorAmbient → ℝ),
          (∀ i ∈ Finset.Ioo 0 (m+2), ∀ j, (D i j).placedScale ρ (a i j) (o i j) (p i j) (sc i j)) →
          stackingScale a o p (m+2) ρ δ u D sc R → stackingScaleEnds a o p (m+2) ρ δ₁ C₀ u R →
          scaledCharts (stackSurface a o p (m+2) ρ u D) R C₁ ∧ ∀ X ∈ stackSurface a o p (m+2) ρ u D, c₁*τ ≤ R X := by
  obtain ⟨S,ε,K,hS,⟨hε,hε1⟩,hK,rings⟩ := stacking_half_rings (A₁ := A₁) hA hr₀ hβ hβ1 hc he hs hn hm
  obtain ⟨L,hL,mass⟩ := stacking_field_mass n m
  obtain ⟨C₂,hC₂,bridge⟩ := stack_half_scaled
  obtain ⟨C₃,hC₃,sheet⟩ := stack_sheet_scaled hδ hδ1 hL
  have hrt : Tendsto Real.sqrt (𝓝[>] 0) (𝓝 0) := by
    simpa using (Real.continuous_sqrt.tendsto 0).mono_left nhdsWithin_le_nhds
  refine ⟨C₂+C₃,min (1/A) (1/3),by positivity,by positivity,?_⟩
  filter_upwards [rings,mass,sheet,self_mem_nhdsWithin,(eventually_lt_nhds one_pos).filter_mono nhdsWithin_le_nhds,
    stack_sheet_setting n m hq hq1 hC hd hA (show (0:ℝ) < 1/4 by norm_num),stack_patches_disjoint n m hq hq1 hC hd hA,
    stacking_sheet_extends n m (C := C) (d := d) hq hq1,hrt.eventually_lt_const (by norm_num : (0:ℝ) < 1/(21*8192)),
    Real.tendsto_log_nhdsGT_zero.eventually_le_atBot (-C)]
    with τ rings mass sheet ht t1 set disj ext hρ1 hlog v y hY sep data α a s u o p ρ E O D V T sc R hsc hR hRe
  change 0 < τ at ht
  have ρ0 : 0 < ρ := Real.sqrt_pos.mpr ht
  change ρ < _ at hρ1
  have hY' : ‖y.2.2‖ < |Real.log τ| := by linarith [neg_le_abs (Real.log τ)]
  have V₁ : ∀ i ∈ Finset.Ioo 0 (m+2), ∀ j, (D i j).valid ρ := fun i hi j => (V i hi j).1
  have V₂ : ∀ i ∈ Finset.Ioo 0 (m+2), ∀ j, (D i j).patchHeights ρ (stackingHalfGapHeight α i + A*τ) :=
    fun i hi j => (V i hi j).2.1
  have G := fun i hi j => (T i hi j).2
  have sets := set v y hY sep data D V₁ V₂ G
  have pd := disj v y hY sep data D V₂
  have half (i : ℕ) (hi : i ∈ Finset.Ioo 0 (m+2)) (j) :=
    rings _ _ _ _ _ (T i hi j).1.2.1 (T i hi j).1.2.2 (V i hi j).1 (V i hi j).2.2
  have exts := ext v y hY sep data o p
  have both (X : ExteriorAmbient) (hX : X ∈ stackSurface a o p (m+2) ρ u D) : min (1/A) (1/3)*τ ≤ R X ∧
      ∃ Φ T y, surfaceChart (stackSurface a o p (m+2) ρ u D) Φ T y ∧ Φ y = X ∧ chartScale Φ y (R X) (C₂+C₃) := by
    have pos : 0 < R X := (hR.1 X hX).2
    have up {C' : ℝ} (hC' : 0 < C') (le : C' ≤ C₂+C₃) {Φ : Plane → ExteriorAmbient} {z : Plane}
        (h : chartScale Φ z (R X) C') : chartScale Φ z (R X) (C₂+C₃) :=
      h.mono pos hC' pos (by positivity) (mul_le_mul_of_nonneg_right le pos.le) (mul_le_mul_of_nonneg_right le pos.le)
    rcases stack_cases ρ0 (by linarith) sets pd V₁ G hX with ⟨k,hk,x,hx,rfl,n₁,n₂⟩ | ⟨i,hi,j,hj⟩
    · obtain ⟨hb,hw⟩ := mass v q y hq hq1 hY' data k hk
      obtain ⟨low,Φ,T',z,c₁,c₂,c₃⟩ := sheet (sets k hk) hR hRe hb hw (fun r hr z hz => sheet_wallField a s α hr hz) x hx n₁ n₂
      refine ⟨?_,Φ,T',z,c₁,c₂,up hC₃ (by linarith) c₃⟩
      have h₁ : τ ≤ Real.sqrt τ := Real.le_sqrt_of_sq_le (by rw [sq]; exact mul_le_of_le_one_left ht.le t1.le)
      have h₂ := mul_le_mul_of_nonneg_right (min_le_right (1/A) (1/3)) ht.le
      linarith
    · have eR : R X = sc i j X := hR.2.1 i hi j X hj
      obtain ⟨low,Φ,T',z,c₁,c₂,c₃⟩ := bridge ρ0 (by linarith) sets pd V₁ G (fun i hi j => (half i hi j).1) exts hS hε hε1 hi j
        (half i hi j).2.1 (hsc i hi j) hj
      rw [← eR] at low c₃
      exact ⟨(mul_le_mul_of_nonneg_right (min_le_left _ _) ht.le).trans ((half i hi j).2.2.trans low),
        Φ,T',z,c₁,c₂,up hC₂ (by linarith) c₃⟩
  exact ⟨fun X hX => (both X hX).2,fun X hX => (both X hX).1⟩

end SteklovLean.Realization.Finite.StackOuter
