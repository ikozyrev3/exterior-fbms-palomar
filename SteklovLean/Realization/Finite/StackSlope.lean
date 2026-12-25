module

public import SteklovLean.Realization.Finite.DoublingSlope
public import SteklovLean.Realization.Finite.StackFreeBoundaryFamily
public import SteklovLean.Realization.Finite.StackScaledCharts
public import SteklovLean.Realization.Finite.StackSheetSlope

@[expose] public section

/-!
# The normal part of the position vector on a stacking

`stacking_data_slope`: `|⟨X,N⟩| ≤ (C/τ)(|X|-1)` at all points of the constructed surfaces.
-/

noncomputable section
open Set Filter Metric Topology Function
open scoped ContDiff RealInnerProductSpace
namespace SteklovLean.Realization.Finite.StackOuter
open AnnulusGraph ScaledHolder BridgeScale InitialError BridgeCurvature FreeBoundary StackHalfBridge
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
local notation "Plane" => ℝ × ℝ
local notation "T₀" => Real.artanh (4/5 : ℝ)

/-- **The Neumann conditions of the half bridges of the construction**: for the middle graph and for both collars. -/
theorem stacking_data_neumann (n : ℕ → ℕ) (m : ℕ) {q C d A r₀ δ₀ β A₁ : ℝ} {W : Plane → Plane} {χ : ℝ → ℝ} (hq : 0 < q)
    (hq1 : q ≤ 1) (hC : 0 < C) (hd : 0 < d) (hr₀ : 0 < r₀) (hβ : 0 < β) (hβ1 : β < 1) (hW : marksInverse W δ₀) :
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
        ∀ i ∈ Finset.Ioo 0 (m+2), ∀ j,
          (∀ t : ℝ, |t| < 4*ρ → DifferentiableAt ℝ (uncurry (D i j).B) (0,t) ∧ fderiv ℝ (uncurry (D i j).B) (0,t) (1,0) = 0) ∧
          ∀ e t, (D i j).a*(Real.cosh 1+1) < |t| → |t| < 4*ρ → edgeNeumann ((D i j).collar ρ (sheetSign e)) t := by
  obtain ⟨r₁,hr₁,gap⟩ := stack_gap_neumann hW hd
  obtain ⟨ε₂,hε₂,outer⟩ := stack_outer_neumann
  have hrt : Tendsto Real.sqrt (𝓝[>] 0) (𝓝 0) := by
    simpa using (Real.continuous_sqrt.tendsto 0).mono_left nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin,hrt.eventually_lt_const (show 0 < r₀/4 by positivity),
    hrt.eventually_lt_const (show 0 < r₁/4 by positivity),stacking_base_extends n m (C := C) (d := d) hq hq1,
    hrt.eventually_lt_const (by norm_num : (0:ℝ) < 1/(21*8192)),stack_sheet_size n m (show 0 < ε₂/2 by positivity),
    Real.tendsto_log_nhdsGT_zero.eventually_le_atBot (-C)]
    with τ ht hρ₀ hρ₁ ext hρ1 size hlog v y hY sep data α a s u o p ρ E O D V T i hi j
  change 0 < τ at ht
  change ρ < _ at hρ₀ hρ₁ hρ1
  have ρ0 : 0 < ρ := Real.sqrt_pos.mpr ht
  have hY' : ‖y.2.2‖ < |Real.log τ| := by linarith [neg_le_abs (Real.log τ)]
  have i' := Finset.mem_Ioo.mp hi
  obtain ⟨⟨⟨_,_,_,_,_,_,neu⟩,⟨⟨k,t',mg⟩,_⟩,_⟩,g₁,g₂,G₁,G₂⟩ := T i hi j
  have nB (t : ℝ) (ht' : |t| < 4*ρ) : ContDiffAt ℝ 2 (uncurry (D i j).B) (0,t) ∧
      fderiv ℝ (uncurry (D i j).B) (0,t) (1,0) = 0 := by
    have m₀ : ((0,t) : Plane) ∈ ball (0:Plane) r₀ := by
      rw [mem_ball_zero_iff]; simpa [Prod.norm_def] using ht'.trans (by linarith)
    exact ⟨((mg β hβ hβ1).smooth.contDiffAt (isOpen_ball.mem_nhds m₀)).of_le (by simp),neu t (ht'.trans (by linarith))⟩
  have reg : heightsRegular (D i j) ρ := heightsRegular_of ρ0 (by linarith) (mg β hβ hβ1) (V i hi j).2.2
  have base (k : ℕ) (hk : k ∈ Finset.Icc 1 (m+2)) : ∀ x ∈ stackBase a (m+2) ρ k, (x.1 : ℝ) = T₀ →
      |u k x| < ε₂ ∧ ∃ Φ, sheetExt (u k) (cylinderLift x x) Φ := fun x hx rim => by
    refine ⟨?_,(ext v y hY sep data k hk x hx).imp fun _ h => h.1⟩
    have h := size v q y hq hq1 hY' data k hk x hx
    rw [(annulusCylinderPosition_sphere_iff (by norm_num) (by norm_num) x).mpr rim,mul_one] at h
    exact h.trans_lt (half_lt_self hε₂)
  have nO (e : ℝ) (he : |e| = 1) (t : ℝ) (t₁ : 3*ρ < |t|) (t₂ : |t| < 4*ρ) : edgeNeumann ((D i j).outer e) t := by
    rcases (abs_eq zero_le_one).mp he with rfl | rfl
    · exact outer _ α G₂ ρ0 (by linarith) (base _ (Finset.mem_Icc.mpr ⟨by omega,by omega⟩)) t t₁ t₂
    · exact outer _ α G₁ ρ0 (by linarith) (base _ (Finset.mem_Icc.mpr ⟨by omega,by omega⟩)) t t₁ t₂
  exact ⟨fun t ht' => ⟨(nB t ht').1.differentiableAt (by norm_num),(nB t ht').2⟩,
    fun e t t₁ t₂ => bridge_collar_neumann (V i hi j).1 (sheetSign_abs e) reg nB
      (fun t t0 ht' => gap n m v y s α sep i i' j t t0 (ht'.trans (by linarith))) (nO _ (sheetSign_abs e)) t₁ t₂⟩

/-- **The normal part of the position vector** at all points of the constructed stackings. -/
theorem stacking_data_slope (n : ℕ → ℕ) (m : ℕ) {q C d A r₀ δ₀ β A₁ δ : ℝ} {W : Plane → Plane} {χ : ℝ → ℝ} (hq : 0 < q)
    (hq1 : q ≤ 1) (hC : 0 < C) (hd : 0 < d) (hA : 0 < A) (hr₀ : 0 < r₀) (hβ : 0 < β) (hβ1 : β < 1) (hδ : 0 < δ) (hδ1 : δ ≤ 1/8)
    (hW : marksInverse W δ₀)
    (hc : ContDiff ℝ ∞ χ) (he : ∀ x, χ (-x) = χ x) (hs : tsupport χ ⊆ Ioo (-1) 1) (hn : ∀ x, 0 ≤ χ x) (hm : 0 < forceMass χ) :
    ∃ C₁ : ℝ, 0 < C₁ ∧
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
          stackingScale a o p (m+2) ρ δ u D sc R → (∀ X ∈ stackSurface a o p (m+2) ρ u D, 1 ≤ ‖X‖) →
          ∀ X ∈ stackSurface a o p (m+2) ρ u D, slopeAt (stackSurface a o p (m+2) ρ u D) X (C₁/τ) := by
  obtain ⟨S,ε,K,hS,⟨hε,hε1⟩,hK,rings⟩ := stacking_half_rings (A₁ := A₁) hA hr₀ hβ hβ1 hc he hs hn hm
  obtain ⟨L,hL,mass⟩ := stacking_field_mass n m
  obtain ⟨C₂,hC₂,bridge⟩ := half_bridge_slope
  obtain ⟨C₃,ζ,hC₃,hζ,hζ1,sheet⟩ := stack_sheet_slope hδ hδ1 hL
  have hrt : Tendsto Real.sqrt (𝓝[>] 0) (𝓝 0) := by
    simpa using (Real.continuous_sqrt.tendsto 0).mono_left nhdsWithin_le_nhds
  refine ⟨A*C₂+C₃,by positivity,?_⟩
  filter_upwards [rings,mass,sheet,self_mem_nhdsWithin,stack_sheet_setting n m hq hq1 hC hd hA hζ,
    stack_patches_disjoint n m hq hq1 hC hd hA,hrt.eventually_lt_const (by norm_num : (0:ℝ) < 1/(21*8192)),
    Real.tendsto_log_nhdsGT_zero.eventually_le_atBot (-C),
    stacking_data_neumann n m (A := A) (A₁ := A₁) (χ := χ) hq hq1 hC hd hr₀ hβ hβ1 hW,
    stacking_data_free n m (A₁ := A₁) hq hq1 hC hd hA hr₀ hβ hβ1 hW hc he hs hn hm]
    with τ rings mass sheet ht set disj hρ1 hlog neu free v y hY sep data α a s u o p ρ E O D V T sc R hR ext X hX
  change 0 < τ at ht
  have ρ0 : 0 < ρ := Real.sqrt_pos.mpr ht
  change ρ < _ at hρ1
  have hY' : ‖y.2.2‖ < |Real.log τ| := by linarith [neg_le_abs (Real.log τ)]
  have V₁ : ∀ i ∈ Finset.Ioo 0 (m+2), ∀ j, (D i j).valid ρ := fun i hi j => (V i hi j).1
  have V₂ : ∀ i ∈ Finset.Ioo 0 (m+2), ∀ j, (D i j).patchHeights ρ (stackingHalfGapHeight α i + A*τ) :=
    fun i hi j => (V i hi j).2.1
  have G := fun i hi j => (T i hi j).2
  have sets := set v y hY sep data D V₁ V₂ G
  have sets' : ∀ k ∈ Finset.Icc 1 (m+2), sheetSetting a o p (m+2) ρ (1/4) u D k := fun k hk =>
    { sets k hk with shift := fun q hq h => ((sets k hk).shift q hq h).trans (mul_le_mul_of_nonneg_right hζ1 ρ0.le) }
  have fb := free v y hY sep data E O V T
  rcases stack_cases ρ0 (by linarith) sets' (disj v y hY sep data D V₂) V₁ G hX with ⟨k,hk,x,hx,rfl,n₁,n₂⟩ | ⟨i,hi,j,hj⟩
  · obtain ⟨hb,hw⟩ := mass v q y hq hq1 hY' data k hk
    refine (sheet (sets k hk) hR fb hb hw (fun r hr z hz => sheet_wallField a s α hr hz)
      (fun φ h => sheet_robin_at s α k φ fun i hik hi j => h ⟨⟨⟨i,hi.2⟩,hi.1,hik⟩,j⟩) x hx n₁ (ext _ hX)).le (ext _ hX) ?_
    exact div_le_div_of_nonneg_right (by linarith [mul_pos hA hC₂]) ht.le
  · obtain ⟨Y,hY₁,rfl⟩ := id hj
    obtain ⟨reg,hr,wa⟩ := rings _ _ _ _ _ (T i hi j).1.2.1 (T i hi j).1.2.2 (V i hi j).1 (V i hi j).2.2
    obtain ⟨nB,nC⟩ := neu v y hY sep data E O V T i hi j
    have sl := bridge hr ρ0 (by linarith) hS hε hε1 reg nB nC hY₁
      (((ext _ hX).trans_eq ((stackFrame (a i j) (o i j) (p i j)).norm_map Y)))
    refine ((sl.image (stackFrame (a i j) (o i j) (p i j))).enlarge ?_).le (ext _ hX) ?_
    · exact fun Z hZ => .inr (mem_iUnion.mpr ⟨⟨i,hi⟩,mem_iUnion.mpr ⟨j,hZ⟩⟩)
    · refine (div_le_div_of_nonneg_left hC₂.le (by positivity : 0 < 1/A*τ) wa).trans ?_
      rw [show C₂/(1/A*τ) = A*C₂/τ by field_simp]
      exact div_le_div_of_nonneg_right (by linarith) ht.le

end SteklovLean.Realization.Finite.StackOuter
