module

public import SteklovLean.Realization.Finite.BoundaryAngle
public import SteklovLean.Realization.Finite.StackSlope

@[expose] public section

/-!
# Curves of the surfaces on the unit sphere

At every point of a surface on the unit sphere there is a curve of the surface on the sphere with nonzero velocity: the edge of
the chart. `chart_sphere_curve` is the general statement, `sheet_sphere_curve` and `bridge_sphere_curve` the cases of a sheet
and of a half bridge, `stacking_data_curve` the constructed stackings. With `scaled_auxiliary_angle` this gives
`stacking_data_auxiliary`: the auxiliary normal graphs over the stackings are immersed, exterior and orthogonal to the sphere.
-/

noncomputable section
open Set Filter Metric Topology Function
open scoped ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace SteklovLean.Realization.Finite.StackOuter
open BridgeScale BridgeCurvature InitialError AnnulusGraph ScaledHolder FreeBoundary StackHalfBridge
open FraserSargentProperEmbedding (HalfCylinder)
local notation "Plane" => ℝ × ℝ
local notation "Phase" => ExteriorAmbient × ExteriorAmbient
local notation "Ω" => articleSectionTwoAuxiliaryAmbientOmega

/-- An edge of a chart on the sphere gives a curve on the sphere. -/
theorem chart_sphere_curve {M : Set ExteriorAmbient} {Φ : Plane → ExteriorAmbient} {D : Set Plane} {y v : Plane}
    (ch : surfaceChart M Φ D y) (v0 : v ≠ 0) (mem : ∀ᶠ s in 𝓝[Ici 0] (0:ℝ), y+s • v ∈ D)
    (n : ∀ᶠ s in 𝓝[Ici 0] (0:ℝ), ‖Φ (y+s • v)‖ = 1) : sphereCurve M (Φ y) := by
  have line : HasDerivAt (fun s : ℝ => y+s • v) v 0 := by simpa using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add y
  have y0 : y+(0:ℝ) • v = y := by simp
  have dΦ : HasFDerivAt Φ (fderiv ℝ Φ y) (y+(0:ℝ) • v) := by
    rw [y0]; exact (ch.smooth.differentiableAt (by norm_num)).hasFDerivAt
  refine ⟨fun s => Φ (y+s • v),fderiv ℝ Φ y v,fun h => v0 (ch.inj (h.trans (map_zero _).symm)),by simp only [y0],
    (dΦ.comp_hasDerivAt (0:ℝ) line).hasDerivWithinAt,?_⟩
  have t : Tendsto (fun s : ℝ => y+s • v) (𝓝[Ici 0] 0) (𝓝[D] y) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,mem⟩
    have := line.continuousAt.tendsto
    rw [y0] at this
    exact this.mono_left nhdsWithin_le_nhds
  have t' : Tendsto Φ (𝓝[D] y) (𝓝[M] (Φ y)) := ch.nhds.le
  exact ((t'.comp t).eventually self_mem_nhdsWithin).and n

/-- The edge of a sheet, if the points of the rim near `x` lie on the sphere. -/
theorem sheet_sphere_curve {c : ℝ} {f : HalfCylinder (Real.artanh c) → ℝ} {M : Set ExteriorAmbient} {Φ : Plane → ExteriorAmbient}
    {x : HalfCylinder (Real.artanh c)} {S : Set (HalfCylinder (Real.artanh c))}
    (ch : surfaceChart M Φ (upperHalf (Real.artanh c)) (cylinderLift x x)) (hΦ : sheetExt f (cylinderLift x x) Φ) (hS : S ∈ 𝓝 x)
    (n : ∀ q ∈ S, (q.1 : ℝ) = Real.artanh c → ‖outerSheet c f q‖ = 1) (rim : (x.1 : ℝ) = Real.artanh c) :
    sphereCurve M (Φ (cylinderLift x x)) := by
  let y := cylinderLift x x
  have y₁ : y.1 = Real.artanh c := rim
  have hy : y ∈ upperHalf (Real.artanh c) := x.1.2
  have e₀ : cylinderPoint (Real.artanh c) y = x := by rw [cylinderPoint_eq hy]; exact cylinderLift_coe x x
  have first (s : ℝ) : (y+s • ((0,1) : Plane)).1 = Real.artanh c := by simp [y₁]
  have mem (s : ℝ) : y+s • ((0,1) : Plane) ∈ upperHalf (Real.artanh c) := (first s).ge
  refine chart_sphere_curve ch (v := (0,1)) (by simp) (.of_forall mem) ?_
  have lim : Tendsto (fun s : ℝ => y+s • ((0,1) : Plane)) (𝓝[Ici 0] 0) (𝓝[upperHalf (Real.artanh c)] y) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,.of_forall mem⟩
    have : Continuous (fun s : ℝ => y+s • ((0,1) : Plane)) := by fun_prop
    have := this.continuousAt.tendsto (x := (0:ℝ))
    rw [zero_smul,add_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have t : Tendsto (cylinderPoint (Real.artanh c)) (𝓝[upperHalf (Real.artanh c)] y) (𝓝 x) := by
    have := cylinderPoint_nhds hy
    rw [e₀] at this
    exact this.le
  filter_upwards [(t.comp lim).eventually hS,(lim.mono_right nhdsWithin_le_nhds).eventually hΦ.extends_] with s h₁ h₂
  rw [← h₂ (mem s),← cylinderPoint_eq (mem s)]
  exact n _ h₁ (by rw [cylinderPoint_eq (mem s)]; exact first s)

/-- The points of the chart plane go to the sphere, and only they. -/
theorem sphereChart_axis {Y : ExteriorAmbient} (h : Y.ofLp 0 = 0) : ‖sphereChart Y‖ = 1 := by
  have den : 0 < sphereChartDenom Y := by rw [sphereChartDenom,h]; positivity
  have := sphereChart_norm_sq_sub_one Y den.ne'
  rw [h,mul_zero,zero_div] at this
  nlinarith [norm_nonneg (sphereChart Y)]

theorem sphereChart_axis_of {Y : ExteriorAmbient} (h1 : Y.ofLp 0 < 1/2) (e : ‖sphereChart Y‖ = 1) : Y.ofLp 0 = 0 := by
  have den : 0 < sphereChartDenom Y := by unfold sphereChartDenom; nlinarith [sq_nonneg ‖Y‖]
  have h := sphereChart_norm_sq_sub_one Y den.ne'
  rw [e,one_pow,sub_self,eq_comm,div_eq_zero_iff] at h
  linarith [h.resolve_right den.ne']

/-- **The edge of a half bridge**, placed by an isometry in a surface with charts at the seam. -/
theorem bridge_sphere_curve {B : StackHalfBridge} {τ α S ε E : ℝ} (rings : halfRings B τ α S ε E)
    (hρ : 0 < Real.sqrt τ) (hρ1 : Real.sqrt τ ≤ 1/400) (hS : 0 ≤ S) (hε : 0 < ε) (hε1 : ε ≤ 1/16)
    (reg : heightsRegular B (Real.sqrt τ)) {M : Set ExteriorAmbient} (L : ExteriorAmbient ≃ₗᵢ[ℝ] ExteriorAmbient)
    (sub : L '' range (B.rectangle (Real.sqrt τ)) ⊆ M)
    (seam : ∀ (i : Fin 2), ∀ y ∈ halfPlane, flatRadius y = 4*Real.sqrt τ → ∃ Ψ, surfaceChart M Ψ halfPlane y ∧
      Ψ y = L (collarGraph B (Real.sqrt τ) (sheetSign i) y) ∧
      ∀ᶠ z in 𝓝[halfPlane] y, flatRadius z ≤ 4*Real.sqrt τ → L (collarGraph B (Real.sqrt τ) (sheetSign i) z) = Ψ z)
    {Y : ExteriorAmbient} (hY : Y ∈ range (B.rectangle (Real.sqrt τ))) (n : ‖Y‖ = 1) : sphereCurve M (L Y) := by
  obtain ⟨hv,small,lo₂,lo₁,err,_⟩ := rings
  set ρ := Real.sqrt τ
  have hρ4 : 4*ρ < 1 := by linarith
  obtain ⟨⟨c1,c2,c3,c4,c5⟩,⟨d1,d2,d3,d4⟩,_⟩ := id hv
  have lo0 : 0 < B.a/ε := div_pos d1 hε
  rcases patch_cases hv hρ hε hε1 hS err hY with ⟨x,hx,hxS,rfl⟩ | ⟨e,he,y,hy,y₁,y₂,rfl⟩
  · obtain ⟨cat,e₁,_⟩ := err.1 x hxS ((show |x.2| ≤ Real.pi/2 from hx).trans (by linarith [Real.pi_le_four]))
    have sm : ContDiffAt ℝ 2 (coreChart B) x := (cat x (mem_ball_self one_pos)).1
    have dev := abs_le.mp (forced_deviation c1 c2 c3 c4 c5 d1 d2 d3 x.1 (show |x.2| ≤ Real.pi/2 from hx))
    have ch : B.a*Real.cosh x.1 ≤ B.a*Real.cosh (S+1) :=
      mul_le_mul_of_nonneg_left (by rw [Real.cosh_le_cosh,abs_of_pos (show 0 < S+1 by linarith)]; linarith) d1.le
    have ch1 : B.a*1 ≤ B.a*Real.cosh x.1 := mul_le_mul_of_nonneg_left (Real.one_le_cosh _) d1.le
    have f0 : 0 < forcedFactor B.χ B.a B.k B.c x.1 x.2 := by linarith [dev.1]
    have f1 : forcedFactor B.χ B.a B.k B.c x.1 x.2 < ρ := by linarith [dev.2]
    have c0 : 0 ≤ Real.cos x.2 := by
      obtain ⟨b₁,b₂⟩ := abs_le.mp (show |x.2| ≤ Real.pi/2 from hx)
      exact Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) b₂
    have cx : Real.cos x.2 = 0 := by
      have h := sphereChart_axis_of (Y := forcedHalf B.χ B.a B.k B.c B.B x.1 x.2) (by
        change forcedHalf B.χ B.a B.k B.c B.B x.1 x.2 0 < 1/2
        rw [forced_first]
        nlinarith [Real.cos_le_one x.2]) n
      change forcedHalf B.χ B.a B.k B.c B.B x.1 x.2 0 = 0 at h
      rw [forced_first] at h
      exact (mul_eq_zero.mp h).resolve_right f0.ne'
    refine sphereCurve.mono (sphereCurve.image ?_ L) sub
    refine chart_sphere_curve (D := halfStrip) (v := (1,0)) ⟨sm,injective_of_detJet sm (e₁ x (mem_ball_self one_pos)).1,
      halfStrip_convex,halfStrip_fat,hx,core_nhds hv hx f1 sm.continuousAt⟩ (by simp) (.of_forall fun s => ?_) (.of_forall fun s => ?_)
    · change |(x+s • ((1,0) : Plane)).2| ≤ Real.pi/2
      simpa using (show |x.2| ≤ Real.pi/2 from hx)
    · refine sphereChart_axis ?_
      change forcedHalf B.χ B.a B.k B.c B.B _ (x+s • ((1,0) : Plane)).2 0 = 0
      rw [forced_first,show (x+s • ((1,0) : Plane)).2 = x.2 by simp,cx,zero_mul]
  · obtain ⟨i,rfl⟩ := sheetSign_cases he
    have y₃ : B.a*(Real.cosh 1+1) < flatRadius y := by rcases y₁ with h | h <;> linarith
    have r0 : 0 < flatRadius y := lt_trans (mul_pos d1 (by positivity)) y₃
    have y0 : y.1 = 0 := by
      have le : y.1 ≤ flatRadius y := (le_abs_self _).trans (Real.abs_le_sqrt (by
        unfold articlePregluingRadiusSq; linarith [sq_nonneg y.2]))
      have h := sphereChart_axis_of (Y := articlePregluingVerticalGraphPoint (B.collar ρ (sheetSign i)) y)
        (by rw [articlePregluingVerticalGraphPoint_coord0]; linarith) n
      rwa [articlePregluingVerticalGraphPoint_coord0] at h
    obtain ⟨_,z⟩ := y
    dsimp only at y0
    subst y0
    rw [flatRadius_edge] at y₂ y₃ r0
    -- the curve along the edge, towards the centre
    have pt (s : ℝ) : ((0,z) : Plane)+s • ((0,-z) : Plane) = (0,(1-s)*z) := by
      ext
      · simp
      · simp; ring
    have mem (s : ℝ) : ((0,z) : Plane)+s • ((0,-z) : Plane) ∈ halfPlane := by rw [pt]; exact le_refl (0:ℝ)
    have rad : ∀ᶠ s in 𝓝[Ici 0] (0:ℝ), flatRadius (((0,z) : Plane)+s • ((0,-z) : Plane)) ≤ 4*ρ := by
      filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (Iio_mem_nhds (show (0:ℝ) < 1 by norm_num))] with s h₁ h₂
      rw [pt,flatRadius_edge,abs_mul,abs_of_nonneg (by linarith [mem_Iio.mp h₂])]
      exact (mul_le_of_le_one_left (abs_nonneg z) (by linarith [mem_Ici.mp h₁])).trans y₂
    have lim : Tendsto (fun s : ℝ => ((0,z) : Plane)+s • ((0,-z) : Plane)) (𝓝[Ici 0] 0) (𝓝[halfPlane] (0,z)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_,.of_forall mem⟩
      have : Continuous (fun s : ℝ => ((0,z) : Plane)+s • ((0,-z) : Plane)) := by fun_prop
      have := this.continuousAt.tendsto (x := (0:ℝ))
      rw [zero_smul,add_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    have v0 : ((0,-z) : Plane) ≠ 0 := by
      intro h
      have := congrArg Prod.snd h
      exact (abs_pos.mp r0) (neg_eq_zero.mp this)
    have sph (s : ℝ) : ‖collarGraph B ρ (sheetSign i) (((0,z) : Plane)+s • ((0,-z) : Plane))‖ = 1 := by
      refine sphereChart_axis ?_
      rw [articlePregluingVerticalGraphPoint_coord0,pt]
    rcases y₂.lt_or_eq with lt | eq
    · obtain ⟨Φ,s,inj,eΦ,nh,ev⟩ := collar_chart hv hρ4 (sheetSign_abs i) reg hy (by rw [flatRadius_edge]; exact y₃)
        (by rw [flatRadius_edge]; exact lt)
      refine sphereCurve.mono (sphereCurve.image ?_ L) sub
      rw [← eΦ]
      exact chart_sphere_curve ⟨s,inj,halfPlane_convex,halfPlane_fat,hy,nh⟩ v0 (.of_forall mem)
        ((lim.eventually ev).mono fun s h => by rw [← h]; exact sph s)
    · obtain ⟨Ψ,ch,e₀,ev⟩ := seam i (0,z) hy (by rw [flatRadius_edge]; exact eq)
      rw [← e₀]
      refine chart_sphere_curve ch v0 (.of_forall mem) ?_
      filter_upwards [lim.eventually ev,rad] with s h₁ h₂
      rw [← h₁ h₂,L.norm_map]
      exact sph s

/-- **The edge of the constructed stackings.** -/
theorem stacking_data_curve (n : ℕ → ℕ) (m : ℕ) {q C d A r₀ β A₁ : ℝ} {W : Plane → Plane} {χ : ℝ → ℝ} (hq : 0 < q)
    (hq1 : q ≤ 1) (hC : 0 < C) (hd : 0 < d) (hA : 0 < A) (hr₀ : 0 < r₀) (hβ : 0 < β) (hβ1 : β < 1)
    (hc : ContDiff ℝ ∞ χ) (he : ∀ x, χ (-x) = χ x) (hs : tsupport χ ⊆ Ioo (-1) 1) (hn : ∀ x, 0 ≤ χ x) (hm : 0 < forceMass χ) :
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
        ∀ X ∈ stackSurface a o p (m+2) ρ u D, ‖X‖ = 1 → sphereCurve (stackSurface a o p (m+2) ρ u D) X := by
  obtain ⟨S,ε,K,hS,⟨hε,hε1⟩,hK,rings⟩ := stacking_half_rings (A₁ := A₁) hA hr₀ hβ hβ1 hc he hs hn hm
  have hrt : Tendsto Real.sqrt (𝓝[>] 0) (𝓝 0) := by
    simpa using (Real.continuous_sqrt.tendsto 0).mono_left nhdsWithin_le_nhds
  filter_upwards [rings,self_mem_nhdsWithin,
    stack_sheet_setting n m hq hq1 hC hd hA (show (0:ℝ) < 1/4 by norm_num),stack_patches_disjoint n m hq hq1 hC hd hA,
    stacking_sheet_extends n m (C := C) (d := d) hq hq1,hrt.eventually_lt_const (by norm_num : (0:ℝ) < 1/(21*8192)),
    Real.tendsto_log_nhdsGT_zero.eventually_le_atBot (-C),stack_physical_exterior n m]
    with τ rings ht set disj ext hρ1 hlog sphere v y hY sep data α a s u o p ρ E O D V T X hX nX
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
  rcases stack_cases ρ0 (by linarith) sets pd V₁ G hX with ⟨k,hk,x,hx,rfl,n₁,n₂⟩ | ⟨i,hi,j,hj⟩
  · obtain ⟨Φ,hΦ,inj⟩ := exts k hk x hx
    obtain ⟨ch,eΦ⟩ := sheet_chart (sets k hk) hΦ inj n₁ n₂
    have sph := sphere v q y hq hq1 hY' data k hk
    rw [← eΦ]
    exact sheet_sphere_curve ch hΦ n₁ (fun q hq r => (sph q hq.1).2.mpr r) ((sph x hx.1).2.mp nX)
  · obtain ⟨Y,hY₁,rfl⟩ := id hj
    exact bridge_sphere_curve (half i hi j).2.1 ρ0 (by linarith) hS hε hε1 (half i hi j).1 (stackFrame (a i j) (o i j) (p i j))
      (fun Z hZ => .inr (mem_iUnion.mpr ⟨⟨i,hi⟩,mem_iUnion.mpr ⟨j,hZ⟩⟩))
      (fun e y hy h => stack_seam_chart ρ0 (by linarith) sets pd V₁ G (fun i hi j => (half i hi j).1) exts hi j
        (by fin_cases e <;> simp [sheetSign]) hy h)
      hY₁ (((stackFrame (a i j) (o i j) (p i j)).norm_map Y).symm.trans nX)

/-- **Auxiliary normal graphs of height `cτ`** over the constructed stackings are immersed, lie on the correct side of the
sphere and meet the sphere orthogonally if `du(ν) = 0` for the conormal `ν`. The number `c` does not depend on `τ`. -/
theorem stacking_data_auxiliary (n : ℕ → ℕ) (m : ℕ) {q C d A r₀ δ₀ β A₁ δ δ₁ C₀ : ℝ} {W : Plane → Plane} {χ : ℝ → ℝ}
    (hq : 0 < q) (hq1 : q ≤ 1) (hC : 0 < C) (hd : 0 < d) (hA : 0 < A) (hr₀ : 0 < r₀) (hβ : 0 < β) (hβ1 : β < 1) (hδ : 0 < δ)
    (hδ1 : δ ≤ 1/8) (hW : marksInverse W δ₀)
    (hc : ContDiff ℝ ∞ χ) (he : ∀ x, χ (-x) = χ x) (hs : tsupport χ ⊆ Ioo (-1) 1) (hn : ∀ x, 0 ≤ χ x) (hm : 0 < forceMass χ) :
    ∃ c : ℝ, 0 < c ∧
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
          let M := stackSurface a o p (m+2) ρ u D
          (∀ X ∈ M, 1 ≤ ‖X‖) →
          ∀ {η : ℝ} {V : Set Phase} {b : Phase × ℝ → Phase}, auxiliaryFlow η V b → ContDiffOn ℝ ∞ b (V ×ˢ ball (0 : ℝ) η) →
          ∀ X ∈ M, ∃ Φ T z, surfaceChart M Φ T z ∧ Φ z = X ∧
            ∀ {e : ℝ} {w : Plane → ℝ} {w' : Plane →L[ℝ] ℝ}, |e| = 1 → HasFDerivWithinAt w w' T z →
              (X,(Ω X)⁻¹ • e • unitCross (fderiv ℝ Φ z)) ∈ V → (∀ v, |w' v| ≤ c*‖fderiv ℝ Φ z v‖) → |w z| < η →
              |w z| ≤ c*τ →
              let Γ := auxiliaryChartGraph b Φ (fun y => e • unitCross (fderiv ℝ Φ y)) w
              ∃ G' : Plane →L[ℝ] ExteriorAmbient, HasFDerivWithinAt Γ G' T z ∧ Injective G' ∧
                (∀ v, ‖G' v-fderiv ℝ Φ z v‖ ≤ 1/2*‖fderiv ℝ Φ z v‖) ∧
                (1 < ‖X‖ → 1 < ‖Γ z‖) ∧
                (‖X‖ = 1 → ‖Γ z‖ = 1 ∧ ∃ ν : Plane, fderiv ℝ Φ z ν = -X ∧
                  (w' ν = 0 → ∃ l : ℝ, |l| ≤ 1/2 ∧ G' ν = (1-l) • -Γ z)) := by
  obtain ⟨C₁,c₁,hC₁,hc₁,charts⟩ := stacking_data_charts n m (A₁ := A₁) (W := W) (δ₁ := δ₁) (C₀ := C₀) hq hq1 hC hd hA hr₀ hβ hβ1 hδ hδ1 hc he hs hn hm
  obtain ⟨C₂,hC₂,slope⟩ := stacking_data_slope n m (A₁ := A₁) hq hq1 hC hd hA hr₀ hβ hβ1 hδ hδ1 hW hc he hs hn hm
  obtain ⟨c,hc',main⟩ := scaled_auxiliary_angle hC₁ (show 0 < 4*c₁*C₂ by positivity)
  refine ⟨min c (c*(4*c₁)),by positivity,?_⟩
  filter_upwards [charts,slope,stacking_data_free n m (A₁ := A₁) hq hq1 hC hd hA hr₀ hβ hβ1 hW hc he hs hn hm,
    stacking_data_curve n m (W := W) (A₁ := A₁) hq hq1 hC hd hA hr₀ hβ hβ1 hc he hs hn hm,self_mem_nhdsWithin,
    (eventually_lt_nhds (show 0 < 1/(4*c₁) by positivity)).filter_mono nhdsWithin_le_nhds]
    with τ charts slope free curve ht t1 v y hY sep data α a s u o p ρ E O D V T sc R hsc hR hRe M ext η V' b fl smooth X hX
  change 0 < τ at ht
  rw [lt_div_iff₀ (by positivity)] at t1
  obtain ⟨ch,low⟩ := charts v y hY sep data E O V T sc R hsc hR hRe
  have sl := slope v y hY sep data E O V T sc R hR ext
  obtain ⟨Φ,Q,z,h₁,h₂,h₃⟩ := main fl smooth (M := M) (R := R) (τ := 4*c₁*τ) (by positivity) (by linarith) ext ch
    (fun X hX => by linarith [low X hX])
    (fun X hX => by rw [mul_div_mul_left _ _ (by positivity : 4*c₁ ≠ 0)]; exact sl X hX) (free v y hY sep data E O V T)
    (curve v y hY sep data E O V T) X hX
  refine ⟨Φ,Q,z,h₁,h₂,?_⟩
  intro e w w' he' dw hp bw hη hle
  exact h₃ he' dw hp (fun v => (bw v).trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg _))) hη
    (hle.trans ((mul_le_mul_of_nonneg_right (min_le_right _ _) ht.le).trans_eq (by ring)))

end SteklovLean.Realization.Finite.StackOuter
