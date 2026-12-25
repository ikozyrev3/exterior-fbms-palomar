module

public import SteklovLean.Realization.Finite.StackCollarNhds

@[expose] public section

/-!
# Charts of the stacking at the half bridges and the sheets

At every point of the surface away from the seams there is a `C²` chart (`surfaceChart`): the parameter map of the
core, the graph of an extension of the collar height, or an extension of the sheet over the rim.
-/

noncomputable section
open Set Filter Metric Topology Function
open scoped ContDiff
namespace SteklovLean.Realization.Finite.StackOuter
open AnnulusGraph ScaledHolder BridgeScale InitialError BridgeCurvature StackHalfBridge
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
local notation "Plane" => ℝ × ℝ
local notation "T₀" => Real.artanh (4/5 : ℝ)

theorem halfPlane_convex : Convex ℝ halfPlane := by
  intro y hy z hz p q hp hq _
  change 0 ≤ p*y.1+q*z.1
  exact add_nonneg (mul_nonneg hp hy) (mul_nonneg hq hz)

theorem halfPlane_fat : (interior halfPlane).Nonempty := by
  refine ⟨(1,0),mem_interior.mpr ⟨{y | 0 < y.1},fun y h => (show (0:ℝ) < y.1 from h).le,
    isOpen_lt continuous_const continuous_fst,?_⟩⟩
  change (0:ℝ) < 1
  norm_num

theorem flatRadius_sq (x : Plane) : flatRadius x^2 = articlePregluingRadiusSq x :=
  Real.sq_sqrt (by unfold articlePregluingRadiusSq; positivity)

/-- The half collar is a neighbourhood in the half plane of the points between its radii. -/
theorem halfCollar_mem {ρ : ℝ} (hρ : 0 < ρ) {x : Plane} (h₁ : ρ < flatRadius x) (h₂ : flatRadius x < 4*ρ) :
    halfCollar ρ ∈ 𝓝[halfPlane] x := by
  filter_upwards [self_mem_nhdsWithin,(flatRadius_continuous.continuousAt.eventually_const_lt h₁).filter_mono
    nhdsWithin_le_nhds,(flatRadius_continuous.continuousAt.eventually_lt_const h₂).filter_mono nhdsWithin_le_nhds]
    with y h₀ h₁ h₂
  refine ⟨h₀,?_,?_⟩
  · rw [← flatRadius_sq]; exact pow_le_pow_left₀ hρ.le h₁.le 2
  · rw [← flatRadius_sq]; exact pow_le_pow_left₀ (Real.sqrt_nonneg _) h₂.le 2

variable {D : StackHalfBridge} {ρ d : ℝ}

/-- The forced tail extends smoothly over the boundary of the half plane. -/
theorem tail_extension (hv : D.valid ρ) (hd : |d| = 1) {r α : ℝ} (hr : 5/2*ρ ≤ r)
    (hB : MemScaledHolder (ball (0 : Plane) r) 6 α r (uncurry D.B)) {x : Plane} (hx : x ∈ halfPlane)
    (h₁ : D.a*(Real.cosh 1+1) < flatRadius x) (h₂ : flatRadius x ≤ 2*ρ) :
    ∃ G : Plane → ℝ, ContDiffAt ℝ 6 G x ∧ tailHeight D.χ D.a D.k D.c d D.B =ᶠ[𝓝[halfPlane] x] G := by
  obtain ⟨⟨c1,c2,c3,c4,c5⟩,⟨d1,d2,d3,d4⟩,_,_⟩ := hv
  have x0 : 0 < flatRadius x := lt_trans (by positivity) h₁
  let ρ' := max (D.a*(Real.cosh 1+1)) (flatRadius x/2)
  have p₁ : ρ' < flatRadius x := max_lt h₁ (by linarith)
  have p₂ : flatRadius x < 4*ρ' := by linarith [le_max_right (D.a*(Real.cosh 1+1)) (flatRadius x/2)]
  have p₀ : 0 < ρ' := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  have nb := halfCollar_mem p₀ p₁ p₂
  have hx' : x ∈ halfCollar ρ' := mem_of_mem_nhdsWithin hx nb
  obtain ⟨g,hg,_,_,heq⟩ := tailCoordinates_extension c1 c2 c3 c4 c5 d1 d2 d3 (le_max_left _ _) hd hx'
  have hgx : g x = tailCoordinates D.χ D.a D.k D.c d x := (heq.self_of_nhdsWithin hx').symm
  obtain ⟨_,hφ,hr',_⟩ := tailCoordinates_spec c1 c2 c3 c4 c5 d1 d2 d3 (le_max_left _ _) hd hx'
  set q := tailCoordinates D.χ D.a D.k D.c d
  let t := d*(q x).1
  have H : forcedFactor D.χ D.a D.k D.c t (q x).2 = flatRadius x :=
    (show forcedFactor D.χ D.a D.k D.c t (q x).2 = forcedFactor D.χ D.a (d*D.k) D.c (q x).1 (q x).2
      from forced_reflect c2 true D.a D.k 0 D.c (q x).2 (q x).1 d hd).trans hr'
  have hrad := (abs_le.mp (forced_deviation c1 c2 c3 c4 c5 d1 d2 d3 t hφ)).1
  rw [H] at hrad
  have ch := Real.one_le_cosh 1
  have a2 : D.a*2 ≤ D.a*(Real.cosh 1+1) := mul_le_mul_of_nonneg_left (by linarith) d1.le
  have hw : D.a*Real.cosh t < r := by linarith
  let A := fun p : Plane => (d*p.1,p.2)
  have hA : ContDiff ℝ 6 A := by unfold A; fun_prop
  have hF : ContDiffAt ℝ 6 (signedLift D.χ D.a D.k D.c d D.B) (g x) := by
    rw [hgx]
    change ContDiffAt ℝ 6 (forcedLift D.χ D.a D.k D.c D.B ∘ A) (q x)
    exact (forcedLift_regular c1 d1 D.B hB hw D.k D.c (q x).2).comp (q x) hA.contDiffAt
  refine ⟨fun y => signedLift D.χ D.a D.k D.c d D.B (g y) 2,
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => ℝ) (2 : Fin 3)).contDiff.contDiffAt.comp x
      (hF.comp x (hg.of_le (by simp))),?_⟩
  filter_upwards [heq.filter_mono (nhdsWithin_le_iff.mpr nb)] with y hy
  rw [← hy]
  simp only [signedLift,q,tailCoordinates,tailHeight,← mul_assoc,show d*d = 1 by nlinarith [sq_abs d],one_mul]

/-- The heights of the half bridge extend over the boundary of the half plane. -/
def heightsRegular (D : StackHalfBridge) (ρ : ℝ) : Prop :=
  (∃ r α : ℝ, 5/2*ρ ≤ r ∧ MemScaledHolder (ball (0 : Plane) r) 6 α r (uncurry D.B)) ∧
    ∀ d : ℝ, |d| = 1 → collarRegular ρ (articlePregluingPlateauGraph d (uncurry D.B) D.gap) ∧
      edgeRegular ρ (D.outer d)

/-- The collar height extends smoothly over the boundary of the half plane. -/
theorem collar_extension (hv : D.valid ρ) (hd : |d| = 1) (reg : heightsRegular D ρ) {x : Plane}
    (hx : x ∈ halfPlane) (h₁ : D.a*(Real.cosh 1+1) < flatRadius x) (h₂ : flatRadius x < 4*ρ) :
    ∃ G : Plane → ℝ, ContDiffAt ℝ 6 G x ∧ D.collar ρ d =ᶠ[𝓝[halfPlane] x] G := by
  obtain ⟨⟨r,α,hr,hB⟩,reg⟩ := reg
  obtain ⟨hpl,ho⟩ := reg d hd
  have hρ : 0 < ρ := lt_of_lt_of_le (mul_pos hv.2.1.1 (by positivity)) hv.2.1.2.2.2
  have rad (y : Plane) (c : ℝ) (hc : 0 ≤ c) (h : flatRadius y ≤ c) : articlePregluingRadiusSq y ≤ c^2 := by
    rw [← flatRadius_sq]; exact pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
  have rad' (y : Plane) (c : ℝ) (hc : 0 ≤ c) (h : c ≤ flatRadius y) : c^2 ≤ articlePregluingRadiusSq y := by
    rw [← flatRadius_sq]; exact pow_le_pow_left₀ hc h 2
  have wt (g h : Plane → ℝ) (u v : ℝ) (hg : ContDiffAt ℝ 6 g x) (hh : ContDiffAt ℝ 6 h x) :
      ContDiffAt ℝ 6 (articlePregluingGraphBlend u v g h) x := by
    have hw : ContDiffAt ℝ 6 (articlePregluingRadialWeight u v) x :=
      articlePregluingRadialWeight_contDiff.contDiffAt.of_le (by simp)
    exact (hw.mul hg).add ((contDiffAt_const.sub hw).mul hh)
  rcases lt_trichotomy (flatRadius x) ρ with h | h | h
  · obtain ⟨G,hG,e⟩ := tail_extension hv hd hr hB hx h₁ (by linarith)
    refine ⟨G,hG,?_⟩
    filter_upwards [e,(flatRadius_continuous.continuousAt.eventually_lt_const h).filter_mono nhdsWithin_le_nhds]
      with y hy h'
    rw [collar_tail hρ h'.le,hy]
  · obtain ⟨G,hG,e⟩ := tail_extension hv hd hr hB hx h₁ (by linarith)
    obtain ⟨P,hP,e'⟩ := hpl x ⟨hx,rad' x ρ hρ.le h.ge,rad x _ (by positivity) h₂.le⟩
    refine ⟨articlePregluingInnerInterpolation ρ G P,wt _ _ _ _ hG hP,?_⟩
    filter_upwards [e,self_mem_nhdsWithin,(eventually_nhdsWithin_iff.mp e').filter_mono nhdsWithin_le_nhds,
      (flatRadius_continuous.continuousAt.eventually_lt_const (show flatRadius x < 2*ρ by linarith)).filter_mono
        nhdsWithin_le_nhds] with y hy h₀ hP' h'
    rcases le_total (flatRadius y) ρ with k | k
    · rw [collar_tail hρ k,hy,articlePregluingInnerInterpolation_eq_tail hρ _ _ _ (rad y ρ hρ.le k)]
    · have := hP' ⟨h₀,rad' y ρ hρ.le k,rad y _ (by positivity) (by linarith)⟩
      unfold StackHalfBridge.collar interpolant
      rw [articlePregluingThreeStageInterpolation_eq_inner hρ _ _ _ _ (rad y _ (by positivity) h'.le)]
      simp only [articlePregluingInnerInterpolation,articlePregluingGraphBlend,hy,this]
  · have nb := halfCollar_mem hρ h h₂
    have hx' := mem_of_mem_nhdsWithin hx nb
    obtain ⟨P,hP,e'⟩ := hpl x hx'
    let tl := tailHeight D.χ D.a D.k D.c d D.B
    obtain ⟨O,hO,e₂⟩ := ho.interpolation hρ tl P hx'
    have e₃ := (interpolation_plateau_congr tl (D.outer d) e').trans e₂
    have cont : Continuous articlePregluingRadiusSq := by unfold articlePregluingRadiusSq; fun_prop
    have hOut : ContDiffAt ℝ 6 (articlePregluingOuterInterpolation ρ P O) x := by
      rcases lt_or_ge (articlePregluingRadiusSq x) ((3*ρ)^2) with k | k
      · refine hP.congr_of_eventuallyEq ?_
        filter_upwards [cont.continuousAt.eventually_lt_const k] with y hy
        exact articlePregluingOuterInterpolation_eq_plateau hρ _ _ _ hy.le
      · exact wt _ _ _ _ hP (hO k).1
    have fin : ∃ G : Plane → ℝ, ContDiffAt ℝ 6 G x ∧
        articlePregluingThreeStageInterpolation ρ tl P O =ᶠ[𝓝[halfCollar ρ] x] G := by
      rcases le_or_gt (flatRadius x) (2*ρ) with k | k
      · obtain ⟨G,hG,e⟩ := tail_extension hv hd hr hB hx h₁ k
        refine ⟨articlePregluingThreeStageInterpolation ρ G P O,wt _ _ _ _ hG hOut,?_⟩
        filter_upwards [e.filter_mono (nhdsWithin_mono _ fun y (hy : y ∈ halfCollar ρ) => hy.1)] with y hy
        have hy' : tl y = G y := hy
        simp only [articlePregluingThreeStageInterpolation,articlePregluingGraphBlend,hy']
      · refine ⟨_,hOut,?_⟩
        filter_upwards [(flatRadius_continuous.continuousAt.eventually_const_lt k).filter_mono nhdsWithin_le_nhds]
          with y hy
        exact articlePregluingThreeStageInterpolation_eq_outer hρ _ _ _ _ (rad' y _ (by positivity) hy.le)
    obtain ⟨G,hG,e⟩ := fin
    exact ⟨G,hG,(e₃.trans e).filter_mono (nhdsWithin_le_iff.mpr nb)⟩

variable {N : ℕ → ℕ} {a : (i : ℕ) → Fin (N i) → Real.Angle} {o p : (i : ℕ) → Fin (N i) → ℝ} {ell : ℕ}
  {ζ : ℝ} {u : ℕ → stackCylinder → ℝ} {E : (i : ℕ) → Fin (N i) → StackHalfBridge} {k : ℕ}

/-- A chart of the bridge rectangle gives a chart of the surface inside the seam. -/
theorem patch_chart (hρ : 0 < ρ) (hρ1 : ρ ≤ 1/120)
    (H : ∀ k ∈ Finset.Icc 1 ell, sheetSetting a o p ell ρ ζ u E k)
    (pd : Pairwise fun x y : Σ i : Finset.Ioo 0 ell, Fin (N i) =>
      Disjoint ((E x.1 x.2).patch ρ (a x.1 x.2) (o x.1 x.2) (p x.1 x.2))
        ((E y.1 y.2).patch ρ (a y.1 y.2) (o y.1 y.2) (p y.1 y.2)))
    {i : ℕ} (hi : i ∈ Finset.Ioo 0 ell) (j : Fin (N i)) {Φ : Plane → ExteriorAmbient} {S : Set Plane} {y : Plane}
    (s : ContDiffAt ℝ 2 Φ y) (inj : Injective (fderiv ℝ Φ y)) (cv : Convex ℝ S) (ft : (interior S).Nonempty)
    (hy : y ∈ S) (nh : map Φ (𝓝[S] y) = 𝓝[range ((E i j).rectangle ρ)] (Φ y))
    (mem : Φ y ∈ range ((E i j).rectangle ρ)) (hr : flatRadius (chartPlane (Φ y)) ≠ 4*ρ) :
    surfaceChart (stackSurface a o p ell ρ u E) (stackFrame (a i j) (o i j) (p i j) ∘ Φ) S y := by
  let L := stackFrame (a i j) (o i j) (p i j)
  have mP : L (Φ y) ∈ (E i j).patch ρ (a i j) (o i j) (p i j) := mem_image_of_mem _ mem
  refine ⟨L.toContinuousLinearEquiv.contDiff.contDiffAt.comp y s,?_,cv,ft,hy,?_⟩
  · have e : fderiv ℝ (L ∘ Φ) y = (L.toContinuousLinearEquiv : ExteriorAmbient →L[ℝ] ExteriorAmbient).comp
        (fderiv ℝ Φ y) := L.toContinuousLinearEquiv.comp_fderiv
    intro v w h
    rw [e] at h
    exact inj (L.injective h)
  · have nb := stack_patch_nhds hρ hρ1 H pd hi j mP (by
      unfold stackRadius
      rw [show (stackFrame (a i j) (o i j) (p i j)).symm (L (Φ y)) = Φ y from L.symm_apply_apply _]
      exact hr)
    have sub : (E i j).patch ρ (a i j) (o i j) (p i j) ⊆ stackSurface a o p ell ρ u E := fun X hX =>
      .inr (mem_iUnion.mpr ⟨⟨i,hi⟩,mem_iUnion.mpr ⟨j,hX⟩⟩)
    have e₂ : 𝓝[stackSurface a o p ell ρ u E] (L (Φ y)) = 𝓝[L '' range ((E i j).rectangle ρ)] (L (Φ y)) :=
      le_antisymm (nhdsWithin_le_iff.mpr nb) (nhdsWithin_mono _ sub)
    change map (L ∘ Φ) (𝓝[S] y) = 𝓝[stackSurface a o p ell ρ u E] (L (Φ y))
    rw [e₂,← map_map,nh]
    exact L.toHomeomorph.isEmbedding.map_nhdsWithin_eq _ _

/-- The graph of the extended collar height is a chart of the bridge rectangle. -/
theorem collar_chart (hv : D.valid ρ) (hs : 4*ρ < 1) (hd : |d| = 1) (reg : heightsRegular D ρ) {x : Plane}
    (hx : x ∈ halfPlane) (h₁ : D.a*(Real.cosh 1+1) < flatRadius x) (h₂ : flatRadius x < 4*ρ) :
    ∃ Φ : Plane → ExteriorAmbient, ContDiffAt ℝ 2 Φ x ∧ Injective (fderiv ℝ Φ x) ∧ Φ x = collarGraph D ρ d x ∧
      map Φ (𝓝[halfPlane] x) = 𝓝[range (D.rectangle ρ)] (Φ x) ∧ collarGraph D ρ d =ᶠ[𝓝[halfPlane] x] Φ := by
  obtain ⟨G,hG,e⟩ := collar_extension hv hd reg hx h₁ h₂
  have x1 : x.1 < 1 := by
    have : x.1 ≤ flatRadius x := (le_abs_self _).trans (Real.abs_le_sqrt (by
      unfold articlePregluingRadiusSq; linarith [sq_nonneg x.2]))
    linarith
  obtain ⟨s,inj⟩ := graph_chart_regular hG x1
  have ev : collarGraph D ρ d =ᶠ[𝓝[halfPlane] x] chartGraph G := chartGraph_congr e
  have e₀ : collarGraph D ρ d x = chartGraph G x := ev.self_of_nhdsWithin hx
  refine ⟨chartGraph G,s.of_le (by norm_num),inj,e₀.symm,?_,ev⟩
  rw [← e₀,← (collar_graph hv hs hd).2.2.1 x hx h₁ h₂]
  exact Filter.map_congr ev.symm

/-- An extension of the sheet over the rim is a chart of the surface. -/
theorem sheet_chart (H : sheetSetting a o p ell ρ ζ u E k) {x : stackCylinder} {Φ : Plane → ExteriorAmbient}
    (hΦ : sheetExt (u k) (cylinderLift x x) Φ) (inj : Injective (fderiv ℝ Φ (cylinderLift x x)))
    (n₁ : stackCut a o p ell ρ k (u k) ∈ 𝓝 x)
    (n₂ : outerSheet (4/5) (u k) '' stackCut a o p ell ρ k (u k) ∈
      𝓝[stackSurface a o p ell ρ u E] (outerSheet (4/5) (u k) x)) :
    surfaceChart (stackSurface a o p ell ρ u E) Φ (upperHalf T₀) (cylinderLift x x) ∧
      Φ (cylinderLift x x) = outerSheet (4/5) (u k) x := by
  have hy : cylinderLift x x ∈ upperHalf T₀ := x.1.2
  have e₀ : cylinderPoint T₀ (cylinderLift x x) = x := by
    rw [cylinderPoint_eq hy]; exact cylinderLift_coe x x
  have ev : ∀ᶠ z in 𝓝[upperHalf T₀] (cylinderLift x x), Φ z = outerSheet (4/5) (u k) (cylinderPoint T₀ z) := by
    filter_upwards [hΦ.extends_.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with z hz hz'
    rw [cylinderPoint_eq hz']
    exact (hz hz').symm
  refine ⟨⟨hΦ.smooth.of_le (by norm_num),inj,upperHalf_convex _,upperHalf_fat _,hy,?_⟩,?_⟩
  · exact sheet_nhds H.embedding hy (by rwa [e₀])
      (fun Y hY => .inl (mem_iUnion.mpr ⟨⟨k,H.mem⟩,hY⟩)) (by rwa [e₀]) ev
  · rw [ev.self_of_nhdsWithin hy,e₀]

end SteklovLean.Realization.Finite.StackOuter
