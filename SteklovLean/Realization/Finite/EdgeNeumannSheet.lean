module

public import Batteries.Tactic.OpenPrivate
public import SteklovLean.Realization.Finite.AnnulusGraphRadial
public import SteklovLean.Realization.Finite.EdgeNeumann
public import SteklovLean.Realization.Finite.FieldSheetPoint

@[expose] public section

/-!
# The Neumann condition of a sheet with free boundary

A sheet whose tangent plane at a point of the sphere contains the position vector is, in the chart of a half centre, the
graph of a height with vanishing first derivative. The Robin condition of the field gives the position vector.
-/

noncomputable section
open Set Filter Metric Topology Function
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace SteklovLean.Realization.Finite.StackOuter
open AnnulusGraph ScaledHolder BridgeScale InitialError BridgeCurvature StackHalfBridge
open FraserSargentProperEmbedding (HalfCylinder)
local notation "Plane" => ℝ × ℝ

theorem graphPoint_derivative {H : Plane → ℝ} {x : Plane} (s : DifferentiableAt ℝ H x) :
    ∃ D : Plane →L[ℝ] ExteriorAmbient, HasFDerivAt (articlePregluingVerticalGraphPoint H) D x ∧
      ∀ v, D v 0 = v.1 ∧ D v 1 = v.2 ∧ D v 2 = fderiv ℝ H x v := by
  have h : HasFDerivAt (fun y : Plane => (![y.1,y.2,H y] : Fin 3 → ℝ))
      (ContinuousLinearMap.pi ![ContinuousLinearMap.fst ℝ ℝ ℝ,ContinuousLinearMap.snd ℝ ℝ ℝ,fderiv ℝ H x]) x := by
    refine hasFDerivAt_pi.mpr fun i => ?_
    fin_cases i
    · exact hasFDerivAt_fst
    · exact hasFDerivAt_snd
    · exact s.hasFDerivAt
  have h' := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.toContinuousLinearMap.hasFDerivAt.comp x h
  refine ⟨_,h'.congr_of_eventuallyEq (.of_forall fun y => ?_),fun v => ⟨rfl,rfl,rfl⟩⟩
  ext i
  fin_cases i
  · exact articlePregluingVerticalGraphPoint_coord0 H y
  · exact articlePregluingVerticalGraphPoint_coord1 H y
  · exact articlePregluingVerticalGraphPoint_coord2 H y

/-- **Free boundary in the chart of a half centre.** -/
theorem graph_neumann_of_radial {H : Plane → ℝ} {I : Plane → Plane} {Φ : Plane → ExteriorAmbient}
    {L : ExteriorAmbient ≃ₗᵢ[ℝ] ExteriorAmbient} {y : ℝ} (sH : DifferentiableAt ℝ H (0,y))
    (sI : DifferentiableAt ℝ I (0,y)) (sΦ : DifferentiableAt ℝ Φ (I (0,y)))
    (e : ∀ᶠ z in 𝓝 ((0,y) : Plane), L (chartGraph H z) = Φ (I z)) {w : Plane} {l : ℝ} (l0 : l ≠ 0)
    (rad : fderiv ℝ Φ (I (0,y)) w = l • Φ (I (0,y))) : fderiv ℝ H (0,y) (1,0) = 0 := by
  let Y := articlePregluingVerticalGraphPoint H (0,y)
  have Y0 : Y.ofLp 0 = 0 := articlePregluingVerticalGraphPoint_coord0 H (0,y)
  have den : 0 < sphereChartDenom Y := by rw [sphereChartDenom,Y0]; positivity
  obtain ⟨D,hD,cD⟩ := graphPoint_derivative sH
  have d₁ := (L.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt).comp ((0,y) : Plane)
    ((sphereChart_hasFDerivAt Y den.ne').comp ((0,y) : Plane) hD)
  have d₂ := (sΦ.hasFDerivAt.comp ((0,y) : Plane) sI.hasFDerivAt).congr_of_eventuallyEq
    (show (⇑L.toContinuousLinearEquiv.toContinuousLinearMap ∘ sphereChart ∘ articlePregluingVerticalGraphPoint H)
      =ᶠ[𝓝 ((0,y) : Plane)] Φ ∘ I from e)
  have key (v : Plane) : L (sphereChartDerivative Y (D v)) = fderiv ℝ Φ (I (0,y)) (fderiv ℝ I (0,y) v) :=
    congrArg (fun T : Plane →L[ℝ] ExteriorAmbient => T v) (d₁.unique d₂)
  have injS (v : ExteriorAmbient) (h : sphereChartDerivative Y v = 0) : v = 0 := by
    have h' := sphereChartDerivative_inner Y v v den.ne'
    rw [h,inner_zero_left,eq_comm,div_eq_zero_iff] at h'
    exact inner_self_eq_zero.mp (h'.resolve_right (by positivity))
  have injI : Function.Injective (fderiv ℝ I (0,y)) := by
    refine (injective_iff_map_eq_zero _).mpr fun v hv => ?_
    have h := key v
    rw [hv,map_zero] at h
    have h' := injS _ (L.map_eq_zero_iff.mp h)
    obtain ⟨a,b,_⟩ := cD v
    rw [h'] at a b
    exact Prod.ext a.symm b.symm
  obtain ⟨v,hv⟩ := (LinearMap.injective_iff_surjective (f := (fderiv ℝ I (0,y)).toLinearMap)).mp injI w
  have hv' : fderiv ℝ I (0,y) v = w := hv
  have h := key v
  have p : Φ (I (0,y)) = L (sphereChart Y) := (e.self_of_nhds).symm
  have ax : sphereChart Y = sphereChartDenom Y • sphereChartDerivative Y sphereChartXAxis := by
    rw [sphereChartDerivative_boundary_axis Y Y0,smul_smul,mul_inv_cancel₀ den.ne',one_smul]
  rw [hv',rad,p,← L.map_smul] at h
  have h₁ := L.injective h
  rw [ax,smul_smul,← map_smul,← sub_eq_zero,← map_sub] at h₁
  have h₂ := sub_eq_zero.mp (injS _ h₁)
  obtain ⟨a,b,c⟩ := cD v
  rw [h₂] at a b c
  have a' : l*sphereChartDenom Y = v.1 := by simpa [sphereChartXAxis] using a
  have b' : 0 = v.2 := by simpa [sphereChartXAxis] using b
  have c' : 0 = fderiv ℝ H (0,y) v := by simpa [sphereChartXAxis] using c
  rw [show v = v.1 • ((1,0) : Plane) by ext <;> simp [← b'],map_smul,smul_eq_mul] at c'
  exact (mul_eq_zero.mp c'.symm).resolve_left (by rw [← a']; exact mul_ne_zero l0 den.ne')

/-- **The position vector is tangent to the auxiliary graph** of a height with the Robin condition. -/
theorem sheet_radial : ∃ ε : ℝ, 0 < ε ∧ ∀ {c θ : ℝ} {f : ℝ → ℝ}, 1/2 ≤ c → c < 1 → |f (Real.artanh c)| < ε →
    HasDerivWithinAt f (c*f (Real.artanh c)) (Ici (Real.artanh c)) (Real.artanh c) →
    ∃ l : ℝ, 1/4 ≤ l ∧ HasDerivWithinAt (fun t => auxSheet c (fun x => f x.1) (t,θ))
      (l • auxSheet c (fun x => f x.1) (Real.artanh c,θ)) (Ici (Real.artanh c)) (Real.artanh c) := by
  obtain ⟨ε,hε,hr⟩ := uniform_radial
  refine ⟨min ε (1/4),by positivity,?_⟩
  intro c θ f hl hc1 hh hd
  have hc : 0 < c := by linarith
  set a := Real.artanh c
  let p := fun x => annulusPosition c x θ
  let v := fun x => annulusNormal x θ
  have hp : ‖p a‖ = 1 := by
    have h : inner ℝ (p a) (p a) = 1 := annulus_boundary_norm_sq hc hc1 θ
    rw [real_inner_self_eq_norm_sq] at h
    nlinarith [norm_nonneg (p a)]
  have hn : ‖v a‖ = 1 := by
    have h : inner ℝ (v a) (v a) = 1 := annulusNormal_unit _ _
    rw [real_inner_self_eq_norm_sq] at h
    nlinarith [norm_nonneg (v a)]
  have he : annulusTimeVector c a θ = c • p a := by
    have h := congrArg (fun w : ExteriorAmbient => (-c) • w) (annulus_boundary_conormal hc hc1 θ)
    simpa [smul_smul,hc.ne',p,a] using h
  have ht : inner ℝ (p a) (v a) = 0 := by
    have h := annulusNormal_inner_time hc hc1 a θ
    rw [he,real_inner_smul_right] at h
    rw [real_inner_comm]
    exact (mul_eq_zero.mp h).resolve_left hc.ne'
  have hdp := annulus_time_derivative c a θ
  have hdv := normal_time hc hc1 a θ
  rw [he] at hdp hdv
  -- a two sided extension of the height
  let g : ℝ → ℝ := fun t => if a ≤ t then f t else f a+c*f a*(t-a)
  have ga : g a = f a := by simp [g]
  have dg : HasDerivAt g (c*g a) a := by
    rw [ga]
    have h₁ : HasDerivWithinAt g (c*f a) (Ici a) a :=
      hd.congr (fun t (h : a ≤ t) => if_pos h) ga
    have h₂ : HasDerivWithinAt g (c*f a) (Iic a) a := by
      have h : HasDerivAt (fun t => f a+c*f a*(t-a)) (c*f a) a := by
        simpa using (((hasDerivAt_id' a).sub_const a).const_mul (c*f a)).const_add (f a)
      refine h.hasDerivWithinAt.congr (fun t (h : t ≤ a) => ?_) (by simp [g])
      rcases h.lt_or_eq with h | h
      · exact if_neg (not_le.mpr h)
      · simp [g,h]
    simpa [Iic_union_Ici] using h₂.union h₁
  have hg := radial_graph (p := p) (v := v) (u := g) hp ht (hr _ _ _ hp hn ht (by rw [ga]; exact (lt_min_iff.mp hh).1))
    hdp hdv dg
  refine ⟨c*(1+curvature c a*g a),?_,?_⟩
  · have hk := curvature_le_two (t := a) hc hc1 (by rw [annulusRadius_boundary hc hc1]; exact hl)
    have hs : |curvature c a*g a| < 1/2 := by
      rw [ga,abs_mul]
      nlinarith [(lt_min_iff.mp hh).2,abs_nonneg (f a)]
    nlinarith [(abs_lt.mp hs).1]
  · have h := hg.hasDerivWithinAt (s := Ici a)
    rw [ga] at h ⊢
    refine h.congr (fun t (h : a ≤ t) => ?_) ?_
    · change endpoint (_,f t) = endpoint (_,g t)
      rw [show g t = f t from if_pos h]; rfl
    · change endpoint (_,f a) = endpoint (_,g a)
      rw [ga]; rfl

/-- **The position vector is tangent to a sheet** at the points of the sphere where the field has the Robin condition. -/
theorem sheet_position : ∃ ε : ℝ, 0 < ε ∧ ∀ {c : ℝ} {f : HalfCylinder (Real.artanh c) → ℝ} {q : HalfCylinder (Real.artanh c)},
    1/2 ≤ c → c < 1 → (q.1 : ℝ) = Real.artanh c → |f q| < ε →
      HasDerivWithinAt (fun t => f (cylinderPoint (Real.artanh c) (t,(cylinderLift q q).2))) (c*f q)
        (Ici (Real.artanh c)) (Real.artanh c) →
      ∀ {Φ : Plane → ExteriorAmbient}, DifferentiableAt ℝ Φ (cylinderLift q q) →
        (∀ᶠ z : ℝ × ℝ in 𝓝 (cylinderLift q q), ∀ h : Real.artanh c ≤ z.1,
          outerSheet c f (⟨z.1,h⟩,(z.2 : AddCircle (2*Real.pi))) = Φ z) →
        ∃ l : ℝ, 1/4 ≤ l ∧ fderiv ℝ Φ (cylinderLift q q) (1,0) = l • Φ (cylinderLift q q) := by
  obtain ⟨ε,hε,radial⟩ := sheet_radial
  refine ⟨ε,hε,?_⟩
  intro c f q hc hc1 hb hf rob Φ hΦ ext
  let a : ℝ := Real.artanh c
  let φ := (cylinderLift q q).2
  have base : cylinderLift q q = (a,φ) := Prod.ext hb rfl
  rw [base] at hΦ ext ⊢
  have fa : f (cylinderPoint a (a,φ)) = f q := by
    congr 1
    rw [cylinderPoint_eq (le_refl a)]
    exact Prod.ext (Subtype.ext hb.symm) (by have h := congrArg Prod.snd (cylinderLift_coe q q); exact h)
  obtain ⟨l,l0,dl⟩ := radial (c := c) (θ := φ) (f := fun t => f (cylinderPoint a (t,φ))) hc hc1 (by rw [fa]; exact hf)
    (by rw [fa]; exact rob)
  have dΦ : DifferentiableAt ℝ Φ (a,φ) := hΦ
  have line : HasDerivAt (fun t : ℝ => ((t,φ) : Plane)) (1,0) a := (hasDerivAt_id' a).prodMk (hasDerivAt_const a φ)
  have val : ∀ᶠ t in 𝓝[Ici a] a, auxSheet c (fun x => f (cylinderPoint a (x.1,φ))) (t,φ) = Φ (t,φ) := by
    have lim : Tendsto (fun t : ℝ => ((t,φ) : Plane)) (𝓝[Ici a] a) (𝓝 (a,φ)) :=
      line.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    filter_upwards [lim.eventually ext,self_mem_nhdsWithin] with t h (ht : a ≤ t)
    rw [← h ht,← cylinderPoint_eq (y := (t,φ)) ht]
    exact (outerSheet_lift f (fun x => f (cylinderPoint a (x.1,φ))) (x := (t,φ)) ht rfl).symm
  have v0 : auxSheet c (fun x => f (cylinderPoint a (x.1,φ))) (a,φ) = Φ (a,φ) := val.self_of_nhdsWithin self_mem_Ici
  have d₁ := (dΦ.hasFDerivAt.comp_hasDerivAt (f := fun t : ℝ => ((t,φ) : Plane)) a line).hasDerivWithinAt (s := Ici a)
  have d₂ := dl.congr_of_eventuallyEq (f₁ := Φ ∘ fun t : ℝ => ((t,φ) : Plane)) (val.mono fun _ h => h.symm) v0.symm
  refine ⟨l,l0,((uniqueDiffWithinAt_Ici a).eq_deriv _ d₁ d₂).trans ?_⟩
  exact congrArg (l • ·) v0

/-- **The height of a sheet over a half collar satisfies the Neumann condition** at the points of the sphere where the field
has the Robin condition. -/
theorem framed_neumann : ∃ ε : ℝ, 0 < ε ∧ ∀ {c : ℝ} {θ : Real.Angle} {L : ExteriorAmbient ≃ₗᵢ[ℝ] ExteriorAmbient} {ρ : ℝ}
    {f : HalfCylinder (Real.artanh c) → ℝ} {g : Plane → HalfCylinder (Real.artanh c)} {h : Plane → ℝ},
    1/2 ≤ c → c < 1 → framedGraph θ L ρ f g h → 0 < ρ → 4*ρ < 1 → ∀ {y : ℝ}, 3*ρ < |y| → |y| < 4*ρ →
      ((g (0,y)).1 : ℝ) = Real.artanh c → |f (g (0,y))| < ε →
      let φ := (cylinderLift (g (0,y)) (g (0,y))).2
      HasDerivWithinAt (fun t => f (cylinderPoint (Real.artanh c) (t,φ))) (c*f (g (0,y))) (Ici (Real.artanh c)) (Real.artanh c) →
      ∀ {Φ : Plane → ExteriorAmbient}, ContDiffAt ℝ 6 Φ (cylinderLift (g (0,y)) (g (0,y))) →
        (∀ᶠ z : ℝ × ℝ in 𝓝 (cylinderLift (g (0,y)) (g (0,y))), ∀ h : Real.artanh c ≤ z.1,
          outerSheet c f (⟨z.1,h⟩,(z.2 : AddCircle (2*Real.pi))) = Φ z) → edgeNeumann h y := by
  obtain ⟨ε,hε,position⟩ := sheet_position
  refine ⟨ε,hε,?_⟩
  intro c θ L ρ f g h hc hc1 G hρ hsmall y y₁ y₂ hb hf φ rob Φ hΦ ext
  have fy : physicalRadiusFlatDisplacement (0,y) = |y| := by
    refine (sq_eq_sq₀ (physicalRadiusFlatDisplacement_nonneg _) (abs_nonneg y)).mp
      ((physicalRadiusFlatDisplacement_sq _).trans ?_)
    simp
  have m : ((0,y) : Plane) ∈ halfAnnulus ρ := ⟨le_refl (0:ℝ),by rw [fy]; exact y₁.le,by rw [fy]; exact y₂.le⟩
  obtain ⟨H,I,sH,sI,eH,eI,eL,_⟩ := G.regular hρ hsmall m hΦ ext
  have nb : halfAnnulus ρ ∈ 𝓝[halfPlane] ((0,y) : Plane) := by
    have c : Continuous physicalRadiusFlatDisplacement := by
      have : physicalRadiusFlatDisplacement = fun x : Plane => Real.sqrt (physicalRadiusFlatDisplacement x^2) := by
        funext x; rw [Real.sqrt_sq (physicalRadiusFlatDisplacement_nonneg x)]
      rw [this]
      simp_rw [physicalRadiusFlatDisplacement_sq]
      fun_prop
    filter_upwards [self_mem_nhdsWithin,(c.continuousAt.eventually_const_lt (by rwa [fy])).filter_mono nhdsWithin_le_nhds,
      (c.continuousAt.eventually_lt_const (by rwa [fy])).filter_mono nhdsWithin_le_nhds] with x h h₁ h₂
    exact ⟨h,h₁.le,h₂.le⟩
  refine ⟨H,sH.of_le (by norm_num),eH.filter_mono (nhdsWithin_le_iff.mpr nb),?_⟩
  have I0 : I (0,y) = cylinderLift (g (0,y)) (g (0,y)) := (eI.self_of_nhdsWithin m).symm
  obtain ⟨l,l0,rad⟩ := position hc hc1 hb hf rob (hΦ.differentiableAt (by norm_num)) ext
  exact graph_neumann_of_radial (H := H) (I := I) (Φ := Φ) (L := L) (w := (1,0)) (sH.differentiableAt (by norm_num))
    (sI.differentiableAt (by norm_num)) (by rw [I0]; exact hΦ.differentiableAt (by norm_num)) eL (show 0 < l by linarith).ne'
    (by rw [I0]; exact rad)

end SteklovLean.Realization.Finite.StackOuter
