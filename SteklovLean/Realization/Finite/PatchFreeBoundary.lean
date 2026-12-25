module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Topology.Homotopy.Lifting
public import SteklovLean.Realization.Finite.EdgeNeumannCollar
public import SteklovLean.Realization.Finite.EdgeNeumannSheet
public import SteklovLean.Realization.Finite.EdgeNeumannTail

@[expose] public section

/-!
# Free boundary of the half bridges

A surface which contains a curve leaving a point `X` of the sphere in the direction `X` meets the sphere orthogonally there.
On the cores of a half bridge the angular curves do this, on its collars the arcs of constant radius, also at the corners.
-/

noncomputable section
open Set Filter Metric Topology Function
open scoped ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace SteklovLean.Realization.Finite.StackOuter
open AnnulusGraph ScaledHolder BridgeScale InitialError BridgeCurvature StackHalfBridge
local notation "Plane" => ℝ × ℝ

/-- The set contains a curve which leaves `X` in the direction of `X` or of `-X`. -/
def positionCurve (M : Set ExteriorAmbient) (X : ExteriorAmbient) : Prop :=
  ∃ (γ : ℝ → ExteriorAmbient) (l : ℝ), l ≠ 0 ∧ γ 0 = X ∧ HasDerivWithinAt γ (l • X) (Ici 0) 0 ∧ ∀ᶠ s in 𝓝[Ici 0] (0:ℝ), γ s ∈ M

theorem positionCurve.mono {M N : Set ExteriorAmbient} {X : ExteriorAmbient} (h : positionCurve M X) (s : M ⊆ N) :
    positionCurve N X := by
  obtain ⟨γ,l,a,b,c,d⟩ := h
  exact ⟨γ,l,a,b,c,d.mono fun _ h => s h⟩

theorem positionCurve.image {M : Set ExteriorAmbient} {X : ExteriorAmbient} (h : positionCurve M X)
    (L : ExteriorAmbient ≃ₗᵢ[ℝ] ExteriorAmbient) : positionCurve (L '' M) (L X) := by
  obtain ⟨γ,l,a,b,c,d⟩ := h
  refine ⟨fun s => L (γ s),l,a,congrArg L b,?_,d.mono fun _ h => mem_image_of_mem _ h⟩
  have := L.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt (0:ℝ) c
  rw [← L.map_smul]
  exact this

/-- **Orthogonality to the sphere.** -/
theorem positionCurve.orthogonal {M : Set ExteriorAmbient} {X N : ExteriorAmbient} (h : positionCurve M X)
    (n : normalAt M X N) : ⟪X,N⟫ = 0 := by
  obtain ⟨γ,l,l0,b,c,d⟩ := h
  have t : Tendsto γ (𝓝[Ici 0] 0) (𝓝[M] X) :=
    tendsto_nhdsWithin_iff.mpr ⟨by have := c.continuousWithinAt.tendsto; rwa [b] at this,d⟩
  have o := n.comp_tendsto t
  have O : (fun s : ℝ => γ s-X) =O[𝓝[Ici 0] 0] fun s : ℝ => s := by
    have := c.isBigO_sub
    simpa [b,Function.comp_def] using this
  have o' : (fun s : ℝ => ⟪γ s-X,N⟫) =o[𝓝[Ici 0] 0] fun s : ℝ => s := o.trans_isBigO O
  have D : HasDerivWithinAt (fun s => ⟪γ s-X,N⟫) ⟪l • X,N⟫ (Ici 0) 0 := by
    have := (c.sub_const X).inner ℝ (hasDerivWithinAt_const (0:ℝ) (Ici 0) N)
    simpa using this
  have D₀ : HasDerivWithinAt (fun s => ⟪γ s-X,N⟫) 0 (Ici 0) 0 := by
    rw [hasDerivWithinAt_iff_isLittleO]
    simpa [b] using o'
  have e := (uniqueDiffWithinAt_Ici (0:ℝ)).eq_deriv _ D D₀
  rw [real_inner_smul_left] at e
  exact (mul_eq_zero.mp e).resolve_left l0

/-- The Neumann condition along the disk of radius `r`, also at its rim. -/
def rimNeumann (h : Plane → ℝ) (r y : ℝ) : Prop :=
  ∃ G : Plane → ℝ, DifferentiableAt ℝ G (0,y) ∧ (∀ᶠ x in 𝓝 ((0,y) : Plane), x ∈ halfPlane → flatRadius x ≤ r → h x = G x) ∧
    fderiv ℝ G (0,y) (1,0) = 0

theorem flatRadius_edge (z : ℝ) : flatRadius (0,z) = |z| := by
  unfold flatRadius articlePregluingRadiusSq
  rw [show ((0:ℝ),z).1^2+((0:ℝ),z).2^2 = z^2 by simp,Real.sqrt_sq_eq_abs]

variable {D : StackHalfBridge} {ρ d : ℝ}

/-- The collar satisfies the condition up to its rim. -/
theorem collar_rim_neumann (hv : D.valid ρ) (hd : |d| = 1) (reg : heightsRegular D ρ)
    (n : ∀ y, D.a*(Real.cosh 1+1) < |y| → |y| < 4*ρ → edgeNeumann (D.collar ρ d) y) {y : ℝ}
    (h₁ : D.a*(Real.cosh 1+1) < |y|) (h₂ : |y| ≤ 4*ρ) : rimNeumann (D.collar ρ d) (4*ρ) y := by
  rcases h₂.lt_or_eq with h₂ | h₂
  · obtain ⟨G,sG,eG,dG⟩ := n y h₁ h₂
    exact ⟨G,sG.differentiableAt (by simp),(eventually_nhdsWithin_iff.mp eG).mono fun x h a _ => h a,dG⟩
  have hρ : 0 < ρ := lt_of_lt_of_le (mul_pos hv.2.1.1 (by positivity)) hv.2.1.2.2.2
  have m : ((0,y) : Plane) ∈ halfCollar ρ := by
    refine ⟨le_refl (0:ℝ),?_⟩
    rw [← flatRadius_sq,flatRadius_edge,h₂]
    constructor <;> nlinarith
  obtain ⟨hpl,ho⟩ := reg.2 d hd
  obtain ⟨Q,sQ,eQ⟩ := hpl _ m
  obtain ⟨O,sO,eO⟩ := ho.interpolation hρ (tailHeight D.χ D.a D.k D.c d D.B) Q m
  have e₃ := (interpolation_plateau_congr (tailHeight D.χ D.a D.k D.c d D.B) (D.outer d) eQ).trans eO
  have big : (3*ρ)^2 ≤ articlePregluingRadiusSq (0,y) := by
    rw [← flatRadius_sq,flatRadius_edge,h₂]; nlinarith
  have sK : ContDiffAt ℝ 6 (articlePregluingOuterInterpolation ρ Q O) (0,y) := by
    have hw : ContDiffAt ℝ 6 (articlePregluingRadialWeight (3*ρ) (4*ρ)) (0,y) :=
      articlePregluingRadialWeight_contDiff.contDiffAt.of_le (by simp)
    exact (hw.mul sQ).add ((contDiffAt_const.sub hw).mul (sO big).1)
  let K := articlePregluingOuterInterpolation ρ Q O
  have near : ∀ᶠ x in 𝓝 ((0,y) : Plane), 2*ρ < flatRadius x :=
    flatRadius_continuous.continuousAt.eventually_const_lt (by rw [flatRadius_edge,h₂]; linarith)
  have eK : ∀ᶠ x in 𝓝 ((0,y) : Plane), x ∈ halfPlane → flatRadius x ≤ 4*ρ → D.collar ρ d x = K x := by
    filter_upwards [near,eventually_nhdsWithin_iff.mp e₃] with x a b hx hx'
    have mx : x ∈ halfCollar ρ := by
      refine ⟨hx,?_⟩
      rw [← flatRadius_sq]
      exact ⟨pow_le_pow_left₀ hρ.le (by linarith) 2,pow_le_pow_left₀ (Real.sqrt_nonneg _) hx' 2⟩
    refine (b mx).trans ?_
    exact articlePregluingThreeStageInterpolation_eq_outer hρ _ _ _ _
      (by rw [← flatRadius_sq]; exact pow_le_pow_left₀ (by positivity) a.le 2)
  refine ⟨K,sK.differentiableAt (by norm_num),eK,?_⟩
  -- the condition at the points of smaller radius
  let ι := fun t : ℝ => ((0,t*y) : Plane)
  have cι : Continuous ι := by unfold ι; fun_prop
  have ι1 : ι 1 = (0,y) := by simp [ι]
  have c : ContinuousAt (fun t => fderiv ℝ K (ι t) (1,0)) 1 := by
    have h : ContinuousAt (fderiv ℝ K) (ι 1) := by
      rw [ι1]; exact (sK.fderiv_right (m := 0) (by norm_num)).continuousAt
    exact (h.comp (f := ι) cι.continuousAt).clm_apply continuousAt_const
  have ev₁ : ∀ᶠ x in 𝓝 (ι 1), DifferentiableAt ℝ K x := by
    rw [ι1]; exact (sK.eventually (by simp)).mono fun x hx => hx.differentiableAt (by simp)
  have ev₂ : ∀ᶠ x in 𝓝 (ι 1), ∀ᶠ z in 𝓝 x, z ∈ halfPlane → flatRadius z ≤ 4*ρ → D.collar ρ d z = K z := by
    rw [ι1]; exact eventually_eventually_nhds.mpr eK
  have ev₃ : ∀ᶠ t in 𝓝 (1:ℝ), D.a*(Real.cosh 1+1) < |t*y| := by
    have : ContinuousAt (fun t : ℝ => |t*y|) 1 := by fun_prop
    exact this.eventually_const_lt (by simpa using h₁)
  have z : ∀ᶠ t in 𝓝[<] (1:ℝ), fderiv ℝ K (ι t) (1,0) = 0 := by
    have pos : ∀ᶠ t in 𝓝 (1:ℝ), 0 < t := eventually_gt_nhds one_pos
    filter_upwards [(cι.continuousAt.eventually ev₁).filter_mono nhdsWithin_le_nhds,
      (cι.continuousAt.eventually ev₂).filter_mono nhdsWithin_le_nhds,ev₃.filter_mono nhdsWithin_le_nhds,
      pos.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with t a b c p (q : t < 1)
    have r : |t*y| < 4*ρ := by
      rw [abs_mul,abs_of_pos p,h₂]; nlinarith
    refine (n (t*y) c r).extension a ?_
    filter_upwards [b.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin,
      (flatRadius_continuous.continuousAt.eventually_lt_const (show flatRadius (0,t*y) < 4*ρ by rwa [flatRadius_edge])).filter_mono
        nhdsWithin_le_nhds] with x h h' h''
    exact h h' h''.le
  have := tendsto_nhds_unique (c.tendsto.mono_left nhdsWithin_le_nhds)
    (tendsto_const_nhds.congr' (z.mono fun _ h => h.symm))
  rwa [ι1] at this

/-- The position vector at the edge of a collar. -/
theorem collar_position (hv : D.valid ρ) (hs : 4*ρ < 1) (hd : |d| = 1) {y : ℝ} (h₁ : D.a*(Real.cosh 1+1) < |y|)
    (h₂ : |y| ≤ 4*ρ) (n : rimNeumann (D.collar ρ d) (4*ρ) y) :
    positionCurve (range (D.rectangle ρ)) (collarGraph D ρ d (0,y)) := by
  obtain ⟨G,sG,eG,dG⟩ := n
  have y0 : 0 < |y| := lt_trans (mul_pos hv.2.1.1 (by positivity)) h₁
  -- the arc of constant radius
  let γ := fun s : ℝ => (((abs y)*Real.sin s,y*Real.cos s) : Plane)
  have γ0 : γ 0 = (0,y) := by simp [γ]
  have rγ (s : ℝ) : flatRadius (γ s) = |y| := by
    unfold flatRadius articlePregluingRadiusSq
    rw [show (γ s).1^2+(γ s).2^2 = |y|^2 by
      change ((abs y)*Real.sin s)^2+(y*Real.cos s)^2 = _
      rw [mul_pow,mul_pow,sq_abs,← mul_add,Real.sin_sq_add_cos_sq,mul_one],Real.sqrt_sq y0.le]
  have dγ : HasDerivAt γ (|y|,0) 0 := by
    have := ((Real.hasDerivAt_sin 0).const_mul |y|).prodMk ((Real.hasDerivAt_cos 0).const_mul y)
    simpa using this
  have side : ∀ᶠ s in 𝓝[Ici 0] (0:ℝ), γ s ∈ halfPlane := by
    have : ∀ᶠ s in 𝓝 (0:ℝ), s < Real.pi := eventually_lt_nhds Real.pi_pos
    filter_upwards [self_mem_nhdsWithin,this.filter_mono nhdsWithin_le_nhds] with s (a : 0 ≤ s) b
    exact mul_nonneg y0.le (Real.sin_nonneg_of_nonneg_of_le_pi a b.le)
  let Y := articlePregluingVerticalGraphPoint G (0,y)
  have Y0 : Y.ofLp 0 = 0 := articlePregluingVerticalGraphPoint_coord0 G (0,y)
  have den : 0 < sphereChartDenom Y := by rw [sphereChartDenom,Y0]; positivity
  have e₀ : D.collar ρ d (0,y) = G (0,y) := eG.self_of_nhds (le_refl (0:ℝ)) (by rw [flatRadius_edge]; exact h₂)
  have val : ∀ᶠ s in 𝓝[Ici 0] (0:ℝ), chartGraph G (γ s) = collarGraph D ρ d (γ s) := by
    have lim : Tendsto γ (𝓝[Ici 0] 0) (𝓝 (0,y)) := by
      have := dγ.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Ici 0))
      rwa [γ0] at this
    filter_upwards [lim.eventually eG,side] with s a b
    unfold collarGraph chartGraph articlePregluingVerticalGraphPoint
    rw [a b (by rw [rγ]; exact h₂)]
  have X₀ : collarGraph D ρ d (0,y) = sphereChart Y := by
    unfold collarGraph chartGraph Y articlePregluingVerticalGraphPoint
    rw [e₀]
  refine ⟨fun s => collarGraph D ρ d (γ s),(abs y)*(sphereChartDenom Y)⁻¹,by positivity,by simp only [γ0],?_,?_⟩
  · obtain ⟨T,hT,cT⟩ := graphPoint_derivative sG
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
    rw [X₀]
    refine h.hasDerivWithinAt.congr_of_eventuallyEq (val.mono fun _ h => h.symm) ?_
    exact (val.self_of_nhdsWithin self_mem_Ici).symm
  · filter_upwards [side] with s h
    exact (collar_graph hv hs hd).2.1 _ ⟨h,by rw [rγ]; exact h₁.le,by rw [rγ]; exact h₂⟩

/-- The position vector at the edge of a core. -/
theorem core_position (hv : D.valid ρ) {x : Plane} (hx : x.2 = Real.pi/2 ∨ x.2 = -Real.pi/2)
    (hr : forcedFactor D.χ D.a D.k D.c x.1 x.2 < ρ) (h0 : forcedFactor D.χ D.a D.k D.c x.1 x.2 ≠ 0)
    (cc : ContinuousAt (coreChart D) x)
    (hB : DifferentiableAt ℝ (uncurry D.B) (0,D.a*Real.cosh x.1*Real.sin x.2))
    (hN : fderiv ℝ (uncurry D.B) (0,D.a*Real.cosh x.1*Real.sin x.2) (1,0) = 0) :
    positionCurve (range (D.rectangle ρ)) (coreChart D x) := by
  obtain ⟨σ,φ⟩ := x
  dsimp only at hx hr h0 hB hN
  have der := forced_angular_local D.χ D.a D.k D.c D.B σ φ hx hB hN
  let Y := forcedHalf D.χ D.a D.k D.c D.B σ φ
  have cφ : Real.cos φ = 0 := by rcases hx with rfl | rfl <;> simp [neg_div]
  have Y0 : Y.ofLp 0 = 0 := by
    change forcedHalf D.χ D.a D.k D.c D.B σ φ 0 = 0
    rw [forced_first,cφ,zero_mul]
  have den : 0 < sphereChartDenom Y := by rw [sphereChartDenom,Y0]; positivity
  obtain ⟨e,e1,eφ⟩ : ∃ e : ℝ, (e = 1 ∨ e = -1) ∧ φ = e*(Real.pi/2) := by
    rcases hx with h | h
    · exact ⟨1,.inl rfl,by rw [h,one_mul]⟩
    · exact ⟨-1,.inr rfl,by rw [h]; ring⟩
  have e0 : e ≠ 0 := by rcases e1 with h | h <;> rw [h] <;> norm_num
  have sφ : Real.sin φ ≠ 0 := by rcases hx with rfl | rfl <;> simp [neg_div]
  let ψ := fun s : ℝ => φ-e*s
  have dψ : HasDerivAt ψ (-e) 0 := by simpa using ((hasDerivAt_id' (0:ℝ)).const_mul e).const_sub φ
  have ψ0 : ψ 0 = φ := by simp [ψ]
  have h := (sphereChart_hasFDerivAt Y den.ne').comp_hasDerivAt φ der
  rw [map_smul,sphereChartDerivative_boundary_axis Y Y0,smul_smul] at h
  rw [← ψ0] at h
  have h' := HasDerivAt.scomp (0:ℝ) h dψ
  rw [smul_smul,ψ0] at h'
  refine ⟨fun s => coreChart D (σ,ψ s),_,?_,by simp only [ψ0],h'.hasDerivWithinAt,?_⟩
  · exact mul_ne_zero (neg_ne_zero.mpr e0) (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr sφ) h0) (inv_ne_zero den.ne'))
  · have strip : ((σ,φ) : Plane) ∈ halfStrip := by
      change |φ| ≤ Real.pi/2
      rw [eφ,abs_mul,show |e| = 1 by rcases e1 with h | h <;> simp [h],one_mul,abs_of_pos (by positivity)]
    have nh := core_nhds hv strip hr cc
    have lim : Tendsto (fun s => ((σ,ψ s) : Plane)) (𝓝[Ici 0] 0) (𝓝[halfStrip] (σ,φ)) := by
      have c : Continuous (fun s => ((σ,ψ s) : Plane)) := by unfold ψ; fun_prop
      refine tendsto_nhdsWithin_iff.mpr ⟨by
        have := c.continuousAt.tendsto (x := (0:ℝ))
        rw [ψ0] at this
        exact this.mono_left nhdsWithin_le_nhds,?_⟩
      have : ∀ᶠ s in 𝓝 (0:ℝ), s < Real.pi/2 := eventually_lt_nhds (by positivity)
      filter_upwards [self_mem_nhdsWithin,this.filter_mono nhdsWithin_le_nhds] with s (a : 0 ≤ s) b
      change |ψ s| ≤ _
      rw [show ψ s = e*(Real.pi/2-s) by unfold ψ; rw [eφ]; ring,abs_mul,
        show |e| = 1 by rcases e1 with h | h <;> simp [h],one_mul,abs_of_nonneg (by linarith)]
      linarith
    have t : Tendsto (coreChart D) (𝓝[halfStrip] (σ,φ)) (𝓝[range (D.rectangle ρ)] (coreChart D (σ,φ))) := nh.le
    exact (t.comp lim).eventually self_mem_nhdsWithin

end SteklovLean.Realization.Finite.StackOuter
