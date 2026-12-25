module

public import SteklovLean.Realization.Finite.HalfGraphScale
public import SteklovLean.Realization.Finite.PatchFreeBoundary
public import SteklovLean.Realization.Finite.RadialSlope

@[expose] public section

/-!
# The normal part of the position vector on the collars of a half bridge

`collar_slope`: at a point of a collar at the radius `r = |y|` the normals satisfy `|⟨X,N⟩| ≤ (C/r)(|X|-1)`, with a universal
constant. The curve of `curve_slope` is the arc of radius `r` from the edge of the half plane to `y`. The estimate includes the
sphere, the rim `r = 4ρ` and their corners.
-/

noncomputable section
open Set Filter Metric Topology Function
open scoped ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace SteklovLean.Realization.Finite.StackOuter
open BridgeScale BridgeCurvature InitialError AnnulusGraph StackHalfBridge FreeBoundary
local notation "Plane" => ℝ × ℝ
variable {D : StackHalfBridge} {ρ d : ℝ}

/-- The collar height extends smoothly over the edge and over the rim. -/
theorem collar_rim_extension (hv : D.valid ρ) (hd : |d| = 1) (reg : heightsRegular D ρ) {x : Plane}
    (hx : x ∈ halfPlane) (h₁ : D.a*(Real.cosh 1+1) < flatRadius x) (h₂ : flatRadius x ≤ 4*ρ) :
    ∃ G : Plane → ℝ, ContDiffAt ℝ 6 G x ∧ ∀ᶠ z in 𝓝[halfPlane] x, flatRadius z ≤ 4*ρ → D.collar ρ d z = G z := by
  rcases h₂.lt_or_eq with h₂ | h₂
  · obtain ⟨G,sG,eG⟩ := collar_extension hv hd reg hx h₁ h₂
    exact ⟨G,sG,eG.mono fun _ h _ => h⟩
  have hρ : 0 < ρ := lt_of_lt_of_le (mul_pos hv.2.1.1 (by positivity)) hv.2.1.2.2.2
  have m : x ∈ halfCollar ρ := by
    refine ⟨hx,?_⟩
    rw [← flatRadius_sq,h₂]
    constructor <;> nlinarith
  obtain ⟨hpl,ho⟩ := reg.2 d hd
  obtain ⟨Q,sQ,eQ⟩ := hpl _ m
  obtain ⟨O,sO,eO⟩ := ho.interpolation hρ (tailHeight D.χ D.a D.k D.c d D.B) Q m
  have e₃ := (interpolation_plateau_congr (tailHeight D.χ D.a D.k D.c d D.B) (D.outer d) eQ).trans eO
  have big : (3*ρ)^2 ≤ articlePregluingRadiusSq x := by rw [← flatRadius_sq,h₂]; nlinarith
  have hw : ContDiffAt ℝ 6 (articlePregluingRadialWeight (3*ρ) (4*ρ)) x :=
    articlePregluingRadialWeight_contDiff.contDiffAt.of_le (by simp)
  refine ⟨articlePregluingOuterInterpolation ρ Q O,
    (hw.mul sQ).add ((contDiffAt_const.sub hw).mul (sO big).1),?_⟩
  have near : ∀ᶠ z in 𝓝[halfPlane] x, 2*ρ < flatRadius z :=
    (flatRadius_continuous.continuousAt.eventually_const_lt (by rw [h₂]; linarith)).filter_mono nhdsWithin_le_nhds
  filter_upwards [near,(eventually_nhdsWithin_iff.mp e₃).filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with z a b hz hz'
  have mz : z ∈ halfCollar ρ := by
    refine ⟨hz,?_⟩
    rw [← flatRadius_sq]
    exact ⟨pow_le_pow_left₀ hρ.le (by linarith) 2,pow_le_pow_left₀ (Real.sqrt_nonneg _) hz' 2⟩
  refine (b mz).trans ?_
  exact articlePregluingThreeStageInterpolation_eq_outer hρ _ _ _ _
    (by rw [← flatRadius_sq]; exact pow_le_pow_left₀ (by positivity) a.le 2)

/-- The height of the collar. -/
theorem collar_height_le (hv : D.valid ρ) (hd : |d| = 1) {x : Plane} (hx : x ∈ tailPlane D.a ρ) :
    |D.collar ρ d x| ≤ 6*ρ := by
  obtain ⟨⟨c1,c2,c3,c4,c5⟩,⟨d1,d2,d3,d4⟩,hb,_⟩ := id hv
  have hρ : 0 < ρ := lt_of_lt_of_le (by positivity) d4
  rcases le_total ρ (flatRadius x) with h | h
  · refine hb.2 d hd x ⟨hx.1,?_⟩
    rw [← flatRadius_sq]
    exact ⟨pow_le_pow_left₀ hρ.le h 2,pow_le_pow_left₀ (Real.sqrt_nonneg _) hx.2.2 2⟩
  · obtain ⟨w,hw,w₁,w₂,w₃,_⟩ := collar_on_core hv hd hx h
    have r0 : 0 < flatRadius x := lt_of_lt_of_le (by positivity) hx.2.1
    obtain ⟨_,_,u⟩ := tailParam_spec c1 c2 c3 c4 c5 d1 d2 d3 hx.2.1 hd hw
    have e := u w.1 (by linarith) w₂
    have k : D.collar ρ d x = (forcedHalf D.χ D.a D.k D.c D.B w.1 w.2).ofLp 2 := by
      rw [collar_tail hρ h,w₃]
      unfold tailHeight
      simp only [ray_square,Real.sqrt_sq r0.le,ray_half_angle r0 hw,← e]
    rw [k]
    exact hb.1 _ _ hw (by rw [w₂]; exact h)

theorem collar_size (hv : D.valid ρ) (hd : |d| = 1) (hs : ρ ≤ 1/100) {x : Plane} (hx : x ∈ tailPlane D.a ρ) :
    ‖articlePregluingVerticalGraphPoint (D.collar ρ d) x‖ ≤ 1/2 := by
  have hρ : 0 < ρ := lt_of_lt_of_le (mul_pos hv.2.1.1 (by positivity)) hv.2.1.2.2.2
  have h := collar_height_le hv hd hx
  have q : flatRadius x^2 = x.1^2+x.2^2 := flatRadius_sq x
  have q' : flatRadius x^2 ≤ (4*ρ)^2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hx.2.2 2
  have h' : (D.collar ρ d x)^2 ≤ (6*ρ)^2 := sq_le_sq' (abs_le.mp h).1 (abs_le.mp h).2
  refine (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp ?_
  have e : ‖articlePregluingVerticalGraphPoint (D.collar ρ d) x‖^2 = x.1^2+x.2^2+(D.collar ρ d x)^2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_three,articlePregluingVerticalGraphPoint]
  rw [e,← q]
  nlinarith

/-- The arc of constant radius leaves the sphere in the direction of the position vector. -/
theorem collar_arc_start {y : ℝ} (n : rimNeumann (D.collar ρ d) (4*ρ) y) (h₂ : |y| ≤ 4*ρ) :
    HasDerivWithinAt (fun s : ℝ => collarGraph D ρ d (|y| *Real.sin s,y*Real.cos s))
      ((|y| *(sphereChartDenom (articlePregluingVerticalGraphPoint (D.collar ρ d) (0,y)))⁻¹) • collarGraph D ρ d (0,y))
      (Ici 0) 0 := by
  obtain ⟨G,sG,eG,dG⟩ := n
  let γ := fun s : ℝ => ((|y| *Real.sin s,y*Real.cos s) : Plane)
  have γ0 : γ 0 = (0,y) := by simp [γ]
  have rγ (s : ℝ) : flatRadius (γ s) = |y| := by
    unfold flatRadius articlePregluingRadiusSq
    rw [show (γ s).1^2+(γ s).2^2 = |y|^2 by
      change (|y| *Real.sin s)^2+(y*Real.cos s)^2 = _
      rw [mul_pow,mul_pow,sq_abs,← mul_add,Real.sin_sq_add_cos_sq,mul_one],Real.sqrt_sq (abs_nonneg y)]
  have dγ : HasDerivAt γ (|y|,0) 0 := by
    have := ((Real.hasDerivAt_sin 0).const_mul |y|).prodMk ((Real.hasDerivAt_cos 0).const_mul y)
    simpa using this
  have side : ∀ᶠ s in 𝓝[Ici 0] (0:ℝ), γ s ∈ halfPlane := by
    have : ∀ᶠ s in 𝓝 (0:ℝ), s < Real.pi := eventually_lt_nhds Real.pi_pos
    filter_upwards [self_mem_nhdsWithin,this.filter_mono nhdsWithin_le_nhds] with s (a : 0 ≤ s) b
    exact mul_nonneg (abs_nonneg y) (Real.sin_nonneg_of_nonneg_of_le_pi a b.le)
  let Y := articlePregluingVerticalGraphPoint G (0,y)
  have Y0 : Y.ofLp 0 = 0 := articlePregluingVerticalGraphPoint_coord0 G (0,y)
  have den : 0 < sphereChartDenom Y := by rw [sphereChartDenom,Y0]; positivity
  have e₀ : D.collar ρ d (0,y) = G (0,y) := eG.self_of_nhds (le_refl (0:ℝ)) (by rw [flatRadius_edge]; exact h₂)
  have eY : articlePregluingVerticalGraphPoint (D.collar ρ d) (0,y) = Y := by
    unfold Y articlePregluingVerticalGraphPoint
    rw [e₀]
  have val : ∀ᶠ s in 𝓝[Ici 0] (0:ℝ), chartGraph G (γ s) = collarGraph D ρ d (γ s) := by
    have lim : Tendsto γ (𝓝[Ici 0] 0) (𝓝 (0,y)) := by
      have := dγ.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Ici 0))
      rwa [γ0] at this
    filter_upwards [lim.eventually eG,side] with s a b
    unfold collarGraph chartGraph articlePregluingVerticalGraphPoint
    rw [a b (by rw [rγ]; exact h₂)]
  have X₀ : collarGraph D ρ d (0,y) = sphereChart Y := congrArg sphereChart eY
  obtain ⟨T,hT,cT⟩ := graphPoint_derivative sG
  have h : HasDerivAt (fun s => chartGraph G (γ s)) (sphereChartDerivative Y (T (|y|,0))) 0 := by
    have a := (sphereChart_hasFDerivAt Y den.ne').comp ((0,y) : Plane) hT
    rw [← γ0] at a
    exact a.comp_hasDerivAt (0:ℝ) dγ
  have t : T (|y|,0) = |y| • sphereChartXAxis := by
    obtain ⟨a,b,c⟩ := cT (|y|,0)
    have c' : fderiv ℝ G (0,y) (|y|,0) = 0 := by
      rw [show ((|y|,0) : Plane) = |y| • (1,0) by ext <;> simp,map_smul,dG,smul_zero]
    ext i
    fin_cases i
    · exact a.trans (by simp [sphereChartXAxis])
    · exact b.trans (by simp [sphereChartXAxis])
    · exact (c.trans c').trans (by simp [sphereChartXAxis])
  rw [t,map_smul,sphereChartDerivative_boundary_axis Y Y0,smul_smul] at h
  rw [X₀,eY]
  refine h.hasDerivWithinAt.congr_of_eventuallyEq (val.mono fun _ h => h.symm) ?_
  exact (val.self_of_nhdsWithin self_mem_Ici).symm

/-- The derivatives of a map along a curve `c` with `c'' = -c`. -/
theorem arc_jet {Φ : Plane → ExteriorAmbient} {c c' : ℝ → Plane} (h₁ : ∀ t, HasDerivAt c (c' t) t)
    (h₂ : ∀ t, HasDerivAt c' (-c t) t) (sc : ContDiff ℝ 2 c) {s : ℝ} (h : ContDiffAt ℝ 2 Φ (c s)) :
    ContDiffAt ℝ 2 (fun t => Φ (c t)) s ∧ deriv (fun t => Φ (c t)) s = fderiv ℝ Φ (c s) (c' s) ∧
      deriv (deriv fun t => Φ (c t)) s = fderiv ℝ (fderiv ℝ Φ) (c s) (c' s) (c' s)+fderiv ℝ Φ (c s) (-c s) := by
  have one {t : ℝ} (k : DifferentiableAt ℝ Φ (c t)) : HasDerivAt (fun t => Φ (c t)) (fderiv ℝ Φ (c t) (c' t)) t :=
    k.hasFDerivAt.comp_hasDerivAt t (h₁ t)
  refine ⟨h.comp s sc.contDiffAt,(one (h.differentiableAt (by norm_num))).deriv,?_⟩
  have ev : deriv (fun t => Φ (c t)) =ᶠ[𝓝 s] fun t => fderiv ℝ Φ (c t) (c' t) :=
    (sc.continuous.continuousAt.eventually (h.eventually (by simp))).mono fun t k =>
      (one (k.differentiableAt (by norm_num))).deriv
  rw [ev.deriv_eq]
  have d2 := ((h.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt s (h₁ s)
  exact (d2.clm_apply (h₂ s)).deriv

/-- **The collars of the half bridges**: the normal part of the position vector is at most `C(|X|-1)/|y|`. -/
theorem collar_slope : ∃ C : ℝ, 0 < C ∧ ∀ {D : StackHalfBridge} {ρ d lo α E : ℝ}, CollarRings D ρ d lo α E → D.valid ρ →
    |d| = 1 → 0 < lo → ρ ≤ 1/100 → heightsRegular D ρ →
    (∀ y, D.a*(Real.cosh 1+1) < |y| → |y| < 4*ρ → edgeNeumann (D.collar ρ d) y) →
    ∀ {y : Plane}, y ∈ halfPlane → D.a*(Real.cosh 1+1) < flatRadius y → 2*lo ≤ flatRadius y → flatRadius y ≤ 4*ρ →
      slopeAt (range (D.rectangle ρ)) (collarGraph D ρ d y) (C/flatRadius y) := by
  obtain ⟨C,hC,jets⟩ := collarRings_graphScale
  refine ⟨20*C,by positivity,?_⟩
  intro D ρ d lo α E rings hv hd hlo hρ1 reg nC y hy h₁ h₂ h₃
  have hρ : 0 < ρ := lt_of_lt_of_le (mul_pos hv.2.1.1 (by positivity)) hv.2.1.2.2.2
  have hs : 4*ρ < 1 := by linarith
  obtain ⟨_,inR,_⟩ := collar_graph hv hs hd
  set r := flatRadius y with er
  have r0 : 0 < r := by linarith
  have r1 : r ≤ 1 := by linarith
  have rsq : y.1^2+y.2^2 = r^2 := (flatRadius_sq y).symm
  have y0 : 0 ≤ y.1 := hy
  have y1 : y.1 ≤ r := (le_abs_self _).trans (Real.abs_le_sqrt (by unfold articlePregluingRadiusSq; linarith [sq_nonneg y.2]))
  -- the nearest point of the edge
  obtain ⟨e,e1,ey⟩ : ∃ e : ℝ, (e = 1 ∨ e = -1) ∧ e*|y.2| = y.2 := by
    rcases le_total 0 y.2 with h | h
    · exact ⟨1,.inl rfl,by rw [one_mul,abs_of_nonneg h]⟩
    · exact ⟨-1,.inr rfl,by rw [abs_of_nonpos h]; ring⟩
  have ae : |e| = 1 := by rcases e1 with rfl | rfl <;> norm_num
  let T := Real.arcsin (y.1/r)
  have q0 : 0 ≤ y.1/r := by positivity
  have q1 : y.1/r ≤ 1 := (div_le_one r0).mpr y1
  have T0 : 0 ≤ T := Real.arcsin_nonneg.mpr q0
  have T1 : T ≤ Real.pi/2 := Real.arcsin_le_pi_div_two _
  have sT : r*Real.sin T = y.1 := by
    rw [Real.sin_arcsin (by linarith) q1]; field_simp
  have cT : r*Real.cos T = |y.2| := by
    have c0 : 0 ≤ Real.cos T := Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [Real.pi_pos]) T1
    refine (sq_eq_sq₀ (by positivity) (abs_nonneg _)).mp ?_
    rw [sq_abs]
    have h : r^2*(Real.sin T^2+Real.cos T^2) = r^2 := by rw [Real.sin_sq_add_cos_sq,mul_one]
    have h' : (r*Real.sin T)^2 = y.1^2 := by rw [sT]
    linarith [mul_pow r (Real.sin T) 2,mul_pow r (Real.cos T) 2]
  let z := e*r
  have az : |z| = r := by simp only [z]; rw [abs_mul,ae,one_mul,abs_of_pos r0]
  let c := fun s : ℝ => ((|z| *Real.sin s,z*Real.cos s) : Plane)
  let c' := fun s : ℝ => ((|z| *Real.cos s,-(z*Real.sin s)) : Plane)
  have c₁ (s : ℝ) : HasDerivAt c (c' s) s := by
    have := ((Real.hasDerivAt_sin s).const_mul |z|).prodMk ((Real.hasDerivAt_cos s).const_mul z)
    rwa [mul_neg] at this
  have c₂ (s : ℝ) : HasDerivAt c' (-c s) s := by
    have := ((Real.hasDerivAt_cos s).const_mul |z|).prodMk ((Real.hasDerivAt_sin s).const_mul z).neg
    rwa [mul_neg] at this
  have sc : ContDiff ℝ 2 c := by unfold c; fun_prop
  have cr (s : ℝ) : flatRadius (c s) = r := by
    unfold flatRadius articlePregluingRadiusSq
    rw [show (c s).1^2+(c s).2^2 = r^2 by
      change (|z| *Real.sin s)^2+(z*Real.cos s)^2 = _
      rw [mul_pow,mul_pow,← sq_abs z,az,← mul_add,Real.sin_sq_add_cos_sq,mul_one],Real.sqrt_sq r0.le]
  have cT' : c T = y := by
    ext
    · change |z| *Real.sin T = _; rw [az,sT]
    · change z*Real.cos T = _
      simp only [z]; rw [mul_assoc,cT,ey]
  have c0 : c 0 = (0,z) := by simp [c]
  have hp {s : ℝ} (h : s ∈ Icc 0 T) : c s ∈ halfPlane :=
    mul_nonneg (abs_nonneg z) (Real.sin_nonneg_of_nonneg_of_le_pi h.1 (by linarith [h.2,Real.pi_pos]))
  have mem {s : ℝ} (h : s ∈ Icc 0 T) : c s ∈ tailPlane D.a ρ := ⟨hp h,by rw [cr]; exact h₁.le,by rw [cr]; exact h₃⟩
  have z₁ : D.a*(Real.cosh 1+1) < |z| := by rwa [az]
  have z₂ : |z| ≤ 4*ρ := by rwa [az]
  have rn := collar_rim_neumann hv hd reg nC z₁ z₂
  have mT : T ∈ Icc 0 T := ⟨T0,le_rfl⟩
  have m0 : (0:ℝ) ∈ Icc 0 T := ⟨le_rfl,T0⟩
  have co : (articlePregluingVerticalGraphPoint (D.collar ρ d) y).ofLp 0 = y.1 := articlePregluingVerticalGraphPoint_coord0 _ _
  have far : y.1/2 ≤ ‖collarGraph D ρ d y‖-1 := by
    have := sphereChart_height (collar_size hv hd hρ1 (cT' ▸ mem mT)) (by rw [co]; exact y0)
    rwa [co] at this
  intro N hN n
  rcases T0.lt_or_eq with T0' | T0'
  swap
  · have e₀ : y = (0,z) := by rw [← cT',← T0',c0]
    have o := (collar_position hv hs hd z₁ z₂ rn).orthogonal (by rw [← e₀]; exact hN)
    rw [← e₀] at o
    rw [o,abs_zero]
    exact mul_nonneg (by positivity) (by linarith)
  let Y := articlePregluingVerticalGraphPoint (D.collar ρ d) (0,z)
  have Y0 : Y.ofLp 0 = 0 := articlePregluingVerticalGraphPoint_coord0 _ _
  have den : 0 < sphereChartDenom Y := by rw [sphereChartDenom,Y0]; positivity
  have den2 : sphereChartDenom Y ≤ 2 := by
    have h : ‖Y‖ ≤ 1/2 := collar_size hv hd hρ1 (c0 ▸ mem m0)
    have := pow_le_pow_left₀ (norm_nonneg _) h 2
    rw [sphereChartDenom,Y0]
    linarith
  let l := |z| *(sphereChartDenom Y)⁻¹
  have l1 : r/2 ≤ |l| := by
    have : 0 < l := mul_pos (by rw [az]; exact r0) (inv_pos.mpr den)
    rw [abs_of_pos this]
    simp only [l]
    rw [az,← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left r0.le den den2
  have start : HasDerivWithinAt (fun s => collarGraph D ρ d (c s)) (l • collarGraph D ρ d (c 0)) (Icc 0 T) 0 := by
    rw [c0]
    exact (collar_arc_start rn z₂).mono Icc_subset_Ici_self
  have nc (s : ℝ) : ‖c s‖ ≤ r := by
    refine max_le ?_ ?_
    · change ‖|z| *Real.sin s‖ ≤ r
      rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs,abs_abs,az]
      exact mul_le_of_le_one_right r0.le (Real.abs_sin_le_one s)
    · change ‖z*Real.cos s‖ ≤ r
      rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs,az]
      exact mul_le_of_le_one_right r0.le (Real.abs_cos_le_one s)
  have nc' (s : ℝ) : ‖c' s‖ ≤ r := by
    refine max_le ?_ ?_
    · change ‖|z| *Real.cos s‖ ≤ r
      rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs,abs_abs,az]
      exact mul_le_of_le_one_right r0.le (Real.abs_cos_le_one s)
    · change ‖-(z*Real.sin s)‖ ≤ r
      rw [norm_neg,norm_mul,Real.norm_eq_abs,Real.norm_eq_abs,az]
      exact mul_le_of_le_one_right r0.le (Real.abs_sin_le_one s)
  have loc : tameCurve (fun s => collarGraph D ρ d (c s)) T (C*r) (2*C*r) := by
    intro s hs'
    obtain ⟨G,sG,eG⟩ := collar_rim_extension hv hd reg (hp hs') (by rw [cr]; exact h₁) (by rw [cr]; exact h₃)
    have x1 : (c s).1 < 1 := by
      have : |(c s).1| ≤ ‖c s‖ := norm_fst_le (c s)
      linarith [le_abs_self (c s).1,nc s]
    have sΨ : ContDiffAt ℝ 2 (chartGraph G) (c s) := (graph_chart_regular sG x1).1.of_le (by norm_num)
    have ev : ∀ᶠ z in 𝓝[halfPlane] (c s), flatRadius z ≤ 4*ρ → collarGraph D ρ d z = chartGraph G z := by
      filter_upwards [eG] with z h h'
      unfold collarGraph chartGraph articlePregluingVerticalGraphPoint
      rw [h h']
    have sc' := jets rings hlo hρ hρ1 (hp hs') (by rw [cr]; exact h₂) (by rw [cr]; exact h₃) sΨ
      (LinearIsometryEquiv.refl ℝ ExteriorAmbient) ev
    rw [cr] at sc'
    obtain ⟨_,j₁,j₂⟩ := rescaled_jet r sΨ
    have b₁ (v : Plane) : ‖fderiv ℝ (chartGraph G) (c s) v‖ ≤ C*‖v‖ := by
      have h := sc'.upper v
      rw [j₁,norm_smul,Real.norm_eq_abs,abs_of_pos r0] at h
      exact le_of_mul_le_mul_left (by linarith) r0
    have b₂ (v w : Plane) : r*‖fderiv ℝ (fderiv ℝ (chartGraph G)) (c s) v w‖ ≤ C*(‖v‖*‖w‖) := by
      have h := sc'.second v w
      rw [j₂,norm_smul,norm_smul,Real.norm_eq_abs,abs_of_pos r0] at h
      exact le_of_mul_le_mul_left (by linarith) r0
    obtain ⟨g₀,g₁,g₂⟩ := arc_jet c₁ c₂ sc sΨ
    have lim : Tendsto c (𝓝[Icc 0 T] s) (𝓝[halfPlane] (c s)) := tendsto_nhdsWithin_iff.mpr
      ⟨sc.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,by
        filter_upwards [self_mem_nhdsWithin] with t ht using hp ht⟩
    refine ⟨fun t => chartGraph G (c t),g₀,(lim.eventually ev).mono fun t h => h (by rw [cr]; exact h₃),?_,?_⟩
    · rw [g₁]
      exact (b₁ _).trans (mul_le_mul_of_nonneg_left (nc' s) hC.le)
    · rw [g₂]
      have k₁ : ‖fderiv ℝ (fderiv ℝ (chartGraph G)) (c s) (c' s) (c' s)‖ ≤ C*r := by
        have h := (b₂ (c' s) (c' s)).trans (mul_le_mul_of_nonneg_left
          (mul_le_mul (nc' s) (nc' s) (norm_nonneg _) r0.le) hC.le)
        exact le_of_mul_le_mul_left (by linarith) r0
      have k₂ : ‖fderiv ℝ (chartGraph G) (c s) (-c s)‖ ≤ C*r :=
        (b₁ _).trans (mul_le_mul_of_nonneg_left (by rw [norm_neg]; exact nc s) hC.le)
      refine (norm_add_le _ _).trans ?_
      linarith
  have near : ∀ᶠ s in 𝓝[Icc 0 T] T, collarGraph D ρ d (c s) ∈ range (D.rectangle ρ) := by
    filter_upwards [self_mem_nhdsWithin] with s h using inR _ (mem h)
  have l0 : l ≠ 0 := abs_pos.mp (by linarith)
  have main := curve_slope T0' loc l0 start near (N := N) (by rw [cT']; exact hN) n
  rw [cT'] at main
  have b₁ : 2*C*r/|l| ≤ 4*C := by
    rw [div_le_iff₀ (by linarith)]
    have := mul_le_mul_of_nonneg_left l1 (by positivity : 0 ≤ 4*C)
    linarith
  have b₂ : (C*r+2*C*r/|l|)*T ≤ 5*C*T := by
    refine mul_le_mul_of_nonneg_right ?_ T0
    have := mul_le_mul_of_nonneg_left r1 hC.le
    linarith
  have b₃ : r*(T/2) ≤ y.1 := by
    rw [← sT]
    refine mul_le_mul_of_nonneg_left (le_trans ?_ (Real.mul_le_sin T0 T1)) r0.le
    have : 1/2 ≤ 2/Real.pi := by rw [div_le_div_iff₀ (by norm_num) Real.pi_pos]; linarith [Real.pi_le_four]
    nlinarith
  refine main.trans (b₂.trans ?_)
  rw [div_mul_eq_mul_div,le_div_iff₀ r0]
  have := mul_le_mul_of_nonneg_left (show r*T/4 ≤ ‖collarGraph D ρ d y‖-1 by linarith) (by positivity : 0 ≤ 20*C)
  linarith

end SteklovLean.Realization.Finite.StackOuter
