module

public import SteklovLean.Realization.Finite.ArticleStackingMiddlePhysical
public import SteklovLean.Realization.Finite.ArticleStackingNeumann

@[expose] public section

/-!
# The Neumann condition of the middle graph of a stacking, on an edge of fixed length

`mark_edge` is a statement at a mark of the annulus `4/5`, without parameters: a field with the Robin condition gives a
vertical height with the Neumann condition. `middleField_robin` is the Robin condition of the midpoint field. Hence
`middleGraph_neumann`: the recentred middle graph satisfies the Neumann condition on the whole edge on which it is given,
for all small parameters, as soon as its base points are smaller than a fixed number. `stack_middle_neumann` is the same
statement for the physical family of stackings.
-/

noncomputable section
open Set Filter Metric Topology Function
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
namespace SteklovLean.Realization.Finite
local notation "Plane" => ℝ × ℝ

namespace StackOuter

/-- The condition from the derivative along a curve which starts in the first direction. -/
theorem neumann_of_curve {G : Plane → ℝ} {γ : ℝ → Plane} {l : ℝ} (hl : l ≠ 0) (s : DifferentiableAt ℝ G (γ 0))
    (d : HasDerivWithinAt γ (l,0) (Ici 0) 0) (z : HasDerivWithinAt (fun t => G (γ t)) 0 (Ici 0) 0) :
    fderiv ℝ G (γ 0) (1,0) = 0 := by
  have h := s.hasFDerivAt.comp_hasDerivWithinAt (0 : ℝ) d
  have e := (uniqueDiffWithinAt_Ici (0:ℝ)).eq_deriv _ h z
  rw [show ((l,0) : Plane) = l • (1,0) by ext <;> simp,map_smul,smul_eq_mul] at e
  exact (mul_eq_zero.mp e).resolve_left hl

end StackOuter

namespace BridgeScale

variable {W : Plane → Plane} {δ : ℝ} {J : Type} [Fintype J]

/-- **At a mark, the Robin condition of a field is the Neumann condition of its vertical height.** -/
theorem mark_edge (hW : marksInverse W δ) : ∀ᶠ t : ℝ in 𝓝 0, (W (0,t)).1 = 0 ∧
    HasDerivAt (fun s : ℝ => markBase W (s,t)) 0 0 ∧
    ∀ F : Plane → ℝ, DifferentiableAt ℝ F (W (0,t)) →
      HasDerivAt (fun s : ℝ => F (s,(W (0,t)).2)) (4/5*F (W (0,t))) 0 →
      HasDerivAt (fun s : ℝ => stackGraphDenom (markBase W) (s,t)*stackGraphArea (markBase W) (s,t)*F (W (s,t))) 0 0 := by
  have hc : (0:ℝ) < 4/5 := by norm_num
  have hc1 : (4:ℝ)/5 < 1 := by norm_num
  obtain ⟨e,he,ht,h0,hs,hB,_,_,hg⟩ := articleActualAnnulus_verticalGraph_height_zero_jet (θ := 0) hc hc1
  have hg : ∀ y ∈ e.target, articleAnnulusVerticalParam (4/5) 0 (e.symm y) = (y,stackBaseHeight 0 e y) := hg
  have chart := marksInverse_chart hW he hg
  have base := stack_edge_base_neumann he ht h0 hs hg hB
  obtain ⟨sB,_,_⟩ := markBase_jet hW
  have line : Tendsto (fun y : ℝ => ((0,y) : Plane)) (𝓝 0) (𝓝 0) := (continuous_const.prodMk continuous_id).tendsto _
  let L := (articleAnnulusHalfCenterFrame (4/5) 0 0).symm
  have reg : ∀ᶠ φ in 𝓝 (0:ℝ), L (annulusPosition (4/5) stackTime φ) + sphereChartXAxis ≠ 0 := by
    have ha : Continuous (fun φ => annulusPosition (4/5) stackTime φ) := by
      suffices ContDiff ℝ ∞ (fun φ => annulusPosition (4/5) stackTime φ) from this.continuous
      apply (contDiff_piLp 2).mpr
      intro i
      fin_cases i <;> simp [annulusPosition,annulusCoordinates] <;> fun_prop
    apply ((L.continuous.comp ha).add continuous_const).continuousAt.eventually_ne
    change (articleAnnulusHalfCenterFrame (4/5) 0 0).symm (annulusPosition (4/5) stackTime 0) + sphereChartXAxis ≠ 0
    rw [articleAnnulusHalfCenterFrame_symm_center hc hc1]
    intro h
    have hh := congrArg (fun X : ExteriorAmbient => X.ofLp 0) h
    norm_num [sphereChartXAxis] at hh
  let P := articleHorizontalProjection (articleAnnulusVerticalParam (4/5) 0)
  have pts : ∀ᶠ q in 𝓝 ((stackTime,0) : Plane), W (P q) = (q.1-stackTime,q.2) ∧
      stackGraphDenom (markBase W) (P q) = sphereChartDenom (articleActualAnnulusChart (4/5) 0 0 q.1 q.2) := by
    filter_upwards [e.open_source.mem_nhds he,(e.continuousAt he).tendsto.eventually
      (show ∀ᶠ y in 𝓝 (e (stackTime,0)), _ from by rw [← h0,e.right_inv ht]; exact chart)] with q hq ha
    have h' := hg (e q) (e.map_source hq)
    rw [e.left_inv hq] at h' ha
    have eh : P q = e q := congrArg Prod.fst h'
    rw [eh]
    refine ⟨?_,?_⟩
    · have e₁ := congrArg Prod.fst ha.1
      have e₂ := congrArg Prod.snd ha.1
      dsimp only at e₁ e₂
      exact Prod.ext (by change _ = q.1-stackTime; rw [e₁]; ring) (by change _ = q.2; rw [e₂]; ring)
    · unfold stackGraphDenom
      rw [← ha.2,← h']
      congr 1
      ext i
      fin_cases i <;> rfl
  have W2 : Tendsto (fun t : ℝ => (W (0,t)).2) (𝓝 0) (𝓝 0) := by
    have h := hW.smooth.continuousAt.snd.tendsto.comp line
    rw [hW.zero] at h
    exact h
  have down : ∀ᶠ t : ℝ in 𝓝 0, |t| ≤ δ := (continuous_abs.continuousAt (x := (0:ℝ))).eventually_le_const (by simpa using hW.pos)
  filter_upwards [down,line.eventually chart,line.eventually (e.open_target.mem_nhds ht),W2.eventually reg,
    W2.eventually ((show ContinuousAt (fun φ : ℝ => ((stackTime,φ) : Plane)) 0 by fun_prop).tendsto.eventually
      (eventually_eventually_nhds.mpr pts)),eventually_eventually_nhds.mpr base,
    line.eventually (eventually_eventually_nhds.mpr (chart.mono fun _ h => h.2)),
    line.eventually ((sB.of_le (by simp : (2:WithTop ℕ∞) ≤ ∞)).eventually (by norm_num)),
    line.eventually ((hW.smooth.of_le (by simp : (1:WithTop ℕ∞) ≤ ∞)).eventually (by norm_num)),
    eventually_eventually_nhds.mpr (line.eventually (eventually_eventually_nhds.mpr (chart.mono fun _ h => h.2)))]
    with t td tc tt regular near base' eB bd wd eB'
  have w0 : (W (0,t)).1 = 0 := by
    have h := (hW.inverse 0 (0,t) (by rw [mem_closedBall_zero_iff]; simpa [Prod.norm_def] using td)).2.2
    exact le_antisymm (not_lt.mp fun q => lt_irrefl _ (h.2.mp q)) (h.1.mpr le_rfl)
  have dx : HasDerivAt (fun x : ℝ => ((x,t) : Plane)) (1,0) 0 := (hasDerivAt_id' _).prodMk (hasDerivAt_const _ _)
  have bn : ∀ᶠ z in 𝓝 t, fderiv ℝ (markBase W) (0,z) (1,0) = 0 := by
    filter_upwards [base',eB'] with z hz hz'
    rw [← (show stackBaseHeight 0 e =ᶠ[𝓝 (0,z)] markBase W from hz').fderiv_eq]
    exact hz
  have dB : DifferentiableAt ℝ (markBase W) (0,t) := bd.differentiableAt (by norm_num)
  have dB' : HasDerivAt (fun s : ℝ => markBase W (s,t)) 0 0 :=
    (dB.hasFDerivAt.comp_hasDerivAt (f := fun x : ℝ => ((x,t) : Plane)) 0 dx).congr_deriv bn.self_of_nhds
  refine ⟨w0,dB',fun F hF robin => ?_⟩
  let φ := (W (0,t)).2
  have ew : W (0,t) = (0,φ) := Prod.ext w0 rfl
  have ep : P (stackTime,φ) = (0,t) := by
    have h := congrArg Prod.fst (hg _ tt)
    rw [tc.1,w0,add_zero,zero_add] at h
    exact h
  let G : Plane → ℝ := fun y => stackGraphDenom (markBase W) y*F (W y)
  have dD : DifferentiableAt ℝ (stackGraphDenom (markBase W)) (0,t) := by
    have : ContDiff ℝ ∞ sphereChartDenom := sphereChartDenom_contDiff.of_le le_top
    exact ((this.differentiable (by simp)) _).comp (0,t)
      (articleVerticalProductCLM.differentiableAt.comp (0,t) (differentiableAt_id.prodMk dB))
  have dG₀ : DifferentiableAt ℝ G (0,t) := dD.mul (hF.comp (0,t) (wd.differentiableAt (by norm_num)))
  let f : Plane → ℝ := fun q => F (q.1-stackTime,q.2)
  have hf : HasDerivWithinAt (fun s => f (s,φ)) (4/5*f (stackTime,φ)) (Ici stackTime) stackTime := by
    have sh : HasDerivAt (fun s : ℝ => s-stackTime) 1 stackTime := (hasDerivAt_id' _).sub_const _
    have r : HasDerivAt (fun s : ℝ => F (s,φ)) (4/5*F (0,φ)) (stackTime-stackTime) := by
      rw [sub_self,← ew]; exact robin
    have h := (HasDerivAt.comp (h := fun s : ℝ => s-stackTime) stackTime r sh).hasDerivWithinAt (s := Ici stackTime)
    refine h.congr_deriv ?_
    change 4/5*F (0,φ)*1 = 4/5*F (stackTime-stackTime,φ)
    rw [sub_self,mul_one]
  have d := articleActualField_neumann_of_robin_at_boundary hc hc1 regular f hf G (by
    filter_upwards [near] with q hq _
    change stackGraphDenom (markBase W) (P q)*F (W (P q)) = _*F (q.1-stackTime,q.2)
    rw [hq.1,hq.2]) (by change DifferentiableAt ℝ G (P (stackTime,φ)); rw [ep]; exact dG₀)
  change HasDerivAt (fun x => G (x,(P (stackTime,φ)).2)) 0 0 at d
  rw [ep] at d
  refine ((d.mul (stack_area_neumann bd bn)).congr_deriv (by simp)).congr_of_eventuallyEq
    (Eventually.of_forall fun s => ?_)
  change stackGraphDenom (markBase W) (s,t)*stackGraphArea (markBase W) (s,t)*F (W (s,t)) =
    stackGraphDenom (markBase W) (s,t)*F (W (s,t))*stackGraphArea (markBase W) (s,t)
  ring

/-- **The Robin condition of the midpoint field.** -/
theorem middleField_robin (β : ℝ) (w ψ : J → ℝ) (φ : ℝ) (hψ : ∀ j, ψ j+φ ∈ Ioo (0:ℝ) (2*Real.pi)) :
    DifferentiableAt ℝ (fun x : Plane => middleField ((β,(w,ψ)),x)) (0,φ) ∧
      HasDerivAt (fun s : ℝ => middleField ((β,(w,ψ)),(s,φ))) (4/5*middleField ((β,(w,ψ)),(0,φ))) 0 := by
  have dif : DifferentiableAt ℝ (fun x : Plane => middleField ((β,(w,ψ)),x)) (0,φ) := by
    have h := (middleField_smooth β w (fun j => ψ j+φ) hψ).differentiableAt (by simp)
    let S : Plane → MiddleParam J × Plane := fun x => ((β,(w,fun j => ψ j+φ)),(x.1,x.2-φ))
    have S0 : S (0,φ) = ((β,(w,fun j => ψ j+φ)),0) := by simp [S]
    have dS : DifferentiableAt ℝ S (0,φ) := by unfold S; fun_prop
    rw [← S0] at h
    refine (h.comp (0,φ) dS).congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)
    simp [S,middleField,add_assoc]
  refine ⟨dif,?_⟩
  let v : J → AddCircle (2*Real.pi) := fun j => -(ψ j : AddCircle (2*Real.pi))
  have sep (j : J) : (φ : AddCircle (2*Real.pi)) ≠ v j := by
    intro h
    have z : ((ψ j+φ : ℝ) : AddCircle (2*Real.pi)) = 0 := by rw [AddCircle.coe_add,h]; simp [v]
    obtain ⟨n,hn⟩ := (AddCircle.coe_eq_zero_iff (2*Real.pi)).mp z
    obtain ⟨h₁,h₂⟩ := hψ j
    rw [← hn,zsmul_eq_mul] at h₁ h₂
    have pi := Real.two_pi_pos
    have n₁ : (0:ℝ) < n := (mul_pos_iff_of_pos_right pi).mp h₁
    have n₂ : (n:ℝ) < 1 := by nlinarith
    have n₃ : (0:ℤ) < n := by exact_mod_cast n₁
    have n₄ : n < (1:ℤ) := by exact_mod_cast n₂
    omega
  obtain ⟨F,_,eF,dF⟩ := stack_native_robin v w β φ sep
  have val {s : ℝ} (hs : 0 ≤ s) (h : ∀ h : stackTime ≤ ((stackTime+s,φ) : Plane).1, F (stackTime+s,φ) =
      β*upsilon (4/5) (stackNativePoint (stackTime+s,φ) h).1+
        ∑ j, w j*boundaryCylinderPoleFieldExtension (4/5) (v j) (stackNativePoint (stackTime+s,φ) h)) :
      middleField ((β,(w,ψ)),(s,φ)) = F (stackTime+s,φ) := by
    rw [h (le_add_of_nonneg_right hs)]
    unfold middleField
    dsimp only
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [collar_field_pole (θ := 0) (v := v j) (by simp [v]) (s,φ) hs (hψ j),zero_add]
    rfl
  have v0 := val (le_refl 0) (by rw [add_zero]; exact eF.self_of_nhds)
  have sh : HasDerivAt (fun s : ℝ => stackTime+s) 1 0 := (hasDerivAt_id' (0:ℝ)).const_add _
  have rob : HasDerivAt (fun s : ℝ => F (stackTime+s,φ)) (4/5*F (stackTime+0,φ)) 0 := by
    have dF' : HasDerivAt (fun t => F (t,φ)) (4/5*F (stackTime+0,φ)) (stackTime+0) := by rw [add_zero]; exact dF
    exact (HasDerivAt.comp (h := fun s : ℝ => stackTime+s) (0:ℝ) dF' sh).congr_deriv (mul_one _)
  have cont : ContinuousAt (fun s : ℝ => ((stackTime+s,φ) : Plane)) 0 := by fun_prop
  have near := cont.eventually (show ∀ᶠ q in 𝓝 ((stackTime+0,φ) : Plane), _ from by rw [add_zero]; exact eF)
  have one : HasDerivWithinAt (fun s : ℝ => middleField ((β,(w,ψ)),(s,φ))) (4/5*middleField ((β,(w,ψ)),(0,φ))) (Ici 0) 0 := by
    rw [v0]
    refine rob.hasDerivWithinAt.congr_of_eventuallyEq ?_ v0
    filter_upwards [near.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with s h hs
    exact val hs h
  have line : HasDerivAt (fun s : ℝ => ((s,φ) : Plane)) (1,0) 0 := (hasDerivAt_id' _).prodMk (hasDerivAt_const _ _)
  have two := dif.hasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => ((s,φ) : Plane)) (0:ℝ) line
  refine two.congr_deriv ?_
  rw [(uniqueDiffWithinAt_Ici (0:ℝ)).eq_deriv _ two.hasDerivWithinAt one]

/-- A property which holds near the points of a compact set of parameters holds uniformly. -/
theorem compact_param_near {P E : Type*} [NormedAddCommGroup P] [NormedAddCommGroup E] {K : Set P} (hK : IsCompact K)
    {p : P × E → Prop} (h : ∀ π ∈ K, ∀ᶠ z in 𝓝 (π,(0:E)), p z) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ π ∈ thickening ε K, ∀ x ∈ ball (0:E) ε, p (π,x) := by
  obtain ⟨ε,hε,sub⟩ := (hK.prod (isCompact_singleton (x := (0:E)))).exists_thickening_subset_open
    (isOpen_interior (s := {z | p z})) (by
      rintro ⟨π,x⟩ ⟨hπ,rfl⟩
      exact mem_interior_iff_mem_nhds.mpr (h π hπ))
  refine ⟨ε,hε,fun π hπ x hx => ?_⟩
  obtain ⟨π',h₁,h₂⟩ := mem_thickening_iff.mp hπ
  exact interior_subset (sub (mem_thickening_iff.mpr ⟨(π',0),⟨h₁,rfl⟩,by
    rw [Prod.dist_eq]; exact max_lt h₂ (mem_ball.mp hx)⟩))

/-- The recentred surface leaves the edge in the normal direction. -/
theorem moved_edge {b p φ : ℝ} {B H : Plane → ℝ} (d : HasDerivAt (fun s : ℝ => B (s,φ)+H (s,φ)) 0 0)
    (den : 0 < sphereChartDenom (articleVerticalProductCLM ((0,φ),B (0,φ)+H (0,φ))))
    (reg : articleHalfRecenteringQTranspose b p (sphereChart (articleVerticalProductCLM ((0,φ),B (0,φ)+H (0,φ))))+
      sphereChartXAxis ≠ 0) :
    ∃ c : ℝ, c ≠ 0 ∧ HasDerivAt (fun s : ℝ => stackMoved b p B H (s,φ)) ((c,0),0) 0 := by
  let L : Plane → ExteriorAmbient := articleVerticalGraphLift (fun x => B x+H x)
  let T := articleHalfRecenteringMap b p
  have x0 : (L (0,φ)).ofLp 0 = 0 := by simp [L,articleVerticalGraphLift,articleVerticalProductCLM]
  obtain ⟨c,hc,dc⟩ := articleHalfRecenteringMap_fderiv_preserves_edge_normal b p (L (0,φ)) x0 reg
  have dL : HasDerivAt (fun s : ℝ => L (s,φ)) (EuclideanSpace.single 0 1) 0 := by
    have dγ : HasDerivAt (fun s : ℝ => ((s,φ) : Plane)) (1,0) 0 := (hasDerivAt_id' _).prodMk (hasDerivAt_const _ _)
    apply (articleVerticalProductCLM.hasFDerivAt.comp_hasDerivAt 0 (dγ.prodMk d)).congr_deriv
    ext i
    fin_cases i <;> simp [articleVerticalProductCLM,EuclideanSpace.single]
  have dT : DifferentiableAt ℝ T (L (0,φ)) := by
    have h₁ : DifferentiableAt ℝ sphereChart (L (0,φ)) :=
      (sphereChart_contDiffAt_of_denom_ne _ den.ne').differentiableAt (by simp)
    have h₂ : DifferentiableAt ℝ (fun Z => articleHalfRecenteringQTranspose b p Z) (sphereChart (L (0,φ))) :=
      (articleHalfRecenteringQTransposeLinearIsometry b p).toContinuousLinearMap.differentiableAt
    have h₃ : DifferentiableAt ℝ sphereChartInverse (articleHalfRecenteringQTranspose b p (sphereChart (L (0,φ)))) :=
      (sphereChartInverse_contDiffAt_of_not_southPole _ reg).differentiableAt (by simp)
    exact h₃.comp (L (0,φ)) (h₂.comp (L (0,φ)) h₁)
  refine ⟨c,hc,?_⟩
  refine (articleHalfRecenteringProductCoordinatesCLM.hasFDerivAt.comp_hasDerivAt (0:ℝ)
    (dT.hasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => L (s,φ)) 0 dL)).congr_deriv ?_
  rw [dc]
  simp [articleHalfRecenteringProductCoordinatesCLM,EuclideanSpace.single]

/-- **The Neumann condition of the middle graph**, uniformly in the parameters. -/
theorem middleGraph_neumann (h : marksInverse W δ) {l u : ℝ} (hl : 0 < l) (hu : u < 2*Real.pi) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (b p β : ℝ) (w ψ : J → ℝ), |b| < ε → |p| < ε → |β| < ε → (∀ j, |w j| < ε) →
      (∀ j, ψ j ∈ Icc l u) → ∀ {r : ℝ} {X : Plane → Plane} {G : Plane → ℝ},
      (∀ y ∈ ball (0:Plane) r, ‖X y‖ < ε ∧ middleSurface W (((b,p),(β,(w,ψ))),X y) = (y,G y)) →
      (∀ y ∈ ball (0:Plane) r, DifferentiableAt ℝ G y) → ∀ t, |t| < r → fderiv ℝ G (0,t) (1,0) = 0 := by
  obtain ⟨ε₁,_,hε₁,_,uni⟩ := middleGraph_uniform (J := J) h hl hu 0 one_pos
  let K : Set (MiddleFrame J) := (fun ψ : J → ℝ => ((0,0),(0,(0,ψ)))) '' Set.pi univ fun _ => Icc l u
  have hK : IsCompact K := (isCompact_univ_pi fun _ => isCompact_Icc).image (by fun_prop)
  let L : MiddleFrame J × Plane → ExteriorAmbient := fun z =>
    articleVerticalProductCLM (z.2,markBase W z.2+middleHeight W (z.1.2,z.2))
  obtain ⟨hB,hv,_⟩ := markBase_jet h
  obtain ⟨ε₂,hε₂,regular⟩ := compact_param_near (E := Plane) hK (p := fun z => 0 < sphereChartDenom (L z) ∧
      articleHalfRecenteringQTranspose z.1.1.1 z.1.1.2 (sphereChart (L z))+sphereChartXAxis ≠ 0) (by
    rintro _ ⟨ψ,hψ,rfl⟩
    have cube (j : J) : ψ j ∈ Ioo (0:ℝ) (2*Real.pi) :=
      ⟨hl.trans_le (hψ j (mem_univ j)).1,(hψ j (mem_univ j)).2.trans_lt hu⟩
    let x : MiddleFrame J × Plane := (((0,0),(0,(0,ψ))),0)
    have h1 : ContinuousAt (fun z : MiddleFrame J × Plane => markBase W z.2) x :=
      ContinuousAt.comp (g := markBase W) hB.continuousAt continuousAt_snd
    have h2 : ContinuousAt (fun z : MiddleFrame J × Plane => middleHeight W (z.1.2,z.2)) x :=
      ContinuousAt.comp (g := middleHeight (J := J) W) (f := fun z : MiddleFrame J × Plane => (z.1.2,z.2))
        (middleHeight_smooth h 0 0 ψ cube).continuousAt (by fun_prop)
    have cL : ContinuousAt L x := articleVerticalProductCLM.continuous.continuousAt.comp
      (continuousAt_snd.prodMk (h1.add h2))
    have L0 : L x = 0 := by
      change articleVerticalProductCLM ((0:Plane),markBase W 0 + middleHeight W ((0,(0,ψ)),0)) = 0
      rw [hv,middleHeight_trivial,add_zero]
      exact map_zero _
    have d0 : 0 < sphereChartDenom (L x) := by rw [L0]; simp [sphereChartDenom]
    have cS : ContinuousAt (fun z => sphereChart (L z)) x :=
      ContinuousAt.comp (g := sphereChart) (sphereChart_contDiffAt_of_denom_ne _ d0.ne').continuousAt cL
    have cQ : ContinuousAt (fun z : MiddleFrame J × Plane =>
        articleHalfRecenteringQTranspose z.1.1.1 z.1.1.2 (sphereChart (L z))+sphereChartXAxis) x :=
      (ContinuousAt.comp (g := fun z : (ℝ × ℝ) × ExteriorAmbient => articleHalfRecenteringQTranspose z.1.1 z.1.2 z.2)
        (f := fun z : MiddleFrame J × Plane => (z.1.1,sphereChart (L z)))
        articleHalfRecenteringQTranspose_joint_contDiff.continuous.continuousAt
        (continuousAt_fst.fst.prodMk cS)).add continuousAt_const
    have q0 : articleHalfRecenteringQTranspose x.1.1.1 x.1.1.2 (sphereChart (L x))+sphereChartXAxis ≠ 0 := by
      rw [L0,sphereChart_zero]
      change articleHalfRecenteringQTranspose 0 0 sphereChartXAxis+_ ≠ 0
      rw [articleHalfRecenteringQTranspose_zero_parameters]
      intro e
      have h := congrArg (fun X : ExteriorAmbient => X.ofLp 0) e
      norm_num [sphereChartXAxis] at h
    exact ((sphereChartDenom_contDiff.continuous.continuousAt.comp cL).eventually_const_lt d0).and (cQ.eventually_ne q0))
  have m0 : 0 < min l (2*Real.pi-u) := lt_min hl (by linarith)
  have W2 : ∀ᶠ t : ℝ in 𝓝 0, |(W (0,t)).2| < min l (2*Real.pi-u) := by
    have line : ContinuousAt (fun y : ℝ => ((0,y) : Plane)) 0 := by fun_prop
    have c : ContinuousAt (fun t : ℝ => |(W (0,t)).2|) 0 :=
      (ContinuousAt.comp (g := W) (f := fun y : ℝ => ((0,y) : Plane)) h.smooth.continuousAt line).snd.abs
    refine c.eventually_lt_const ?_
    change |(W 0).2| < _
    rw [h.zero]
    simpa using m0
  obtain ⟨ε₃,hε₃,edge⟩ := Metric.eventually_nhds_iff.mp ((mark_edge h).and W2)
  refine ⟨min ε₁ (min ε₂ ε₃),by positivity,?_⟩
  intro b p β w ψ hb hp hβ hw hψ r X G hX hG t ht
  have l₁ : min ε₁ (min ε₂ ε₃) ≤ ε₁ := min_le_left _ _
  have l₂ : min ε₁ (min ε₂ ε₃) ≤ ε₂ := (min_le_right _ _).trans (min_le_left _ _)
  have l₃ : min ε₁ (min ε₂ ε₃) ≤ ε₃ := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨X₁,G₁,g₁⟩ := uni b p β w ψ (hb.trans_le l₁) (hp.trans_le l₁) (hβ.trans_le l₁) (fun j => (hw j).trans_le l₁) hψ
  have par : ((b,p),(β,(w,ψ))) ∈ thickening ε₂ K := by
    refine mem_thickening_iff.mpr ⟨((0,0),(0,(0,ψ))),⟨ψ,fun j _ => hψ j,rfl⟩,?_⟩
    have hw' : ‖w‖ < ε₂ := (pi_norm_lt_iff hε₂).mpr fun j => (hw j).trans_le l₂
    simp only [Prod.dist_eq,dist_zero_right,dist_self,Real.norm_eq_abs]
    exact max_lt (max_lt (hb.trans_le l₂) (hp.trans_le l₂)) (max_lt (hβ.trans_le l₂) (max_lt hw' hε₂))
  let S : Plane → Plane × ℝ := fun x => middleSurface W (((b,p),(β,(w,ψ))),x)
  have ym : ((0,t) : Plane) ∈ ball (0:Plane) r := by simpa [Prod.norm_def] using ht
  obtain ⟨sx,ex⟩ := hX _ ym
  let x := X (0,t)
  have ex : S x = ((0,t),G (0,t)) := ex
  obtain ⟨den,reg⟩ := regular _ par x (mem_ball_zero_iff.mpr (sx.trans_le l₂))
  have x1 : x.1 = 0 := by
    have side := (articleHalfRecenteringMap_preserves_edge_side_on_regular_chart b p _ den reg).2
    have e : (articleHalfRecenteringMap b p (L (((b,p),(β,(w,ψ))),x))).ofLp 0 = 0 := congrArg (fun z => z.1.1) ex
    have := side.mp e
    simpa [L,articleVerticalProductCLM] using this
  have x' : x = (0,x.2) := Prod.ext x1 rfl
  have x2 : dist x.2 0 < ε₃ := by
    rw [Real.dist_eq,sub_zero]
    exact ((norm_snd_le x).trans_lt sx).trans_le l₃
  obtain ⟨⟨w1,dB,fac⟩,w2⟩ := edge x2
  have ang (j : J) : ψ j+(W (0,x.2)).2 ∈ Ioo (0:ℝ) (2*Real.pi) := by
    obtain ⟨a₁,a₂⟩ := lt_min_iff.mp w2
    obtain ⟨b₁,b₂⟩ := hψ j
    exact ⟨by linarith [(abs_lt.mp a₁).1],by linarith [(abs_lt.mp a₂).2]⟩
  obtain ⟨df,rob⟩ := middleField_robin β w ψ _ ang
  have eW : W (0,x.2) = (0,(W (0,x.2)).2) := Prod.ext w1 rfl
  have dH := fac (fun q => middleField ((β,(w,ψ)),q)) (by rw [eW]; exact df) (by rw [← eW] at rob; exact rob)
  rw [x'] at den reg
  obtain ⟨c,hc,dS⟩ := moved_edge (b := b) (p := p) (B := markBase W) (H := fun y => middleHeight W ((β,(w,ψ)),y))
    ((dB.add dH).congr_deriv (add_zero 0)) den reg
  have dS : HasDerivAt (fun s : ℝ => S (s,x.2)) ((c,0),0) 0 := dS
  let γ : ℝ → Plane := fun s => (S (s,x.2)).1
  have g0 : γ 0 = (0,t) := by
    change (S (0,x.2)).1 = _
    rw [← x',ex]
  have dγ : HasDerivAt γ (c,0) 0 := (ContinuousLinearMap.fst ℝ Plane ℝ).hasFDerivAt.comp_hasDerivAt (0:ℝ) dS
  have d2 : HasDerivAt (fun s : ℝ => (S (s,x.2)).2) 0 0 :=
    (ContinuousLinearMap.snd ℝ Plane ℝ).hasFDerivAt.comp_hasDerivAt (0:ℝ) dS
  have val : ∀ᶠ s in 𝓝 (0:ℝ), G (γ s) = (S (s,x.2)).2 := by
    have c₁ : ∀ᶠ s in 𝓝 (0:ℝ), γ s ∈ ball (0:Plane) r :=
      dγ.continuousAt.eventually (by rw [g0]; exact isOpen_ball.mem_nhds ym)
    have c₂ : ∀ᶠ s in 𝓝 (0:ℝ), ((s,x.2) : Plane) ∈ ball (0:Plane) ε₁ := by
      have : ContinuousAt (fun s : ℝ => ((s,x.2) : Plane)) 0 := by fun_prop
      refine this.eventually (isOpen_ball.mem_nhds ?_)
      change ((0,x.2) : Plane) ∈ _
      rw [← x']
      exact mem_ball_zero_iff.mpr (sx.trans_le l₁)
    filter_upwards [c₁,c₂] with s h₁ h₂
    obtain ⟨a₁,a₂⟩ := hX _ h₁
    have a₂ : S (X (γ s)) = (γ s,G (γ s)) := a₂
    have i₁ := g₁.inverse (X (γ s)) (mem_ball_zero_iff.mpr (a₁.trans_le l₁))
    have i₂ := g₁.inverse (s,x.2) h₂
    change X₁ (S (X (γ s))).1 = _ at i₁
    rw [a₂] at i₁
    have e : X (γ s) = (s,x.2) := i₁.symm.trans i₂
    rw [e] at a₂
    exact (congrArg Prod.snd a₂).symm
  have fin := StackOuter.neumann_of_curve (G := G) (γ := γ) hc (by rw [g0]; exact hG _ ym) dγ.hasDerivWithinAt
    (d2.congr_of_eventuallyEq val).hasDerivWithinAt
  rwa [g0] at fin

/-- **The Neumann condition of the middle graphs of the physical stackings.** -/
theorem stack_middle_neumann (hW : marksInverse W δ) (N : ℕ → ℕ) (M : ℕ) {d : ℝ} (hd : 0 < d) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ τ : ℝ in 𝓝[>] 0,
      ∀ (w : (i : ℕ) → Fin (N i+1) → Real.Angle) (q : ℝ)
      (z : StackingNormalizedHeightInput N M), 0 < q → q ≤ 1 →
      ‖z.2.2‖ < |Real.log τ| → stackingPhaseMetricSeparated N M w z.2.1 d →
      stackingPhysicalNormalizedEndData N M w q τ |Real.log τ| z →
      let α := stackingPhysicalRadialGrowth (M+2) (fun r => q^(r-1))
        (stackingPhysicalHeightOffset N M w z) |Real.log τ|
      let a := stackingPhysicalAngle N M w z
      let s := stackingPhysicalWaist N M w q τ z
      let u := stackingSheetField (M+2) (stackingHeightSourceCount N) a s α
      ∀ i, 0 < i ∧ i < M+2 → ∀ j, ∀ (ψ : middlePoles (stackingHeightSourceCount N) i → ℝ) (X : Plane → Plane)
        (G : Plane → ℝ) (r : ℝ), (∀ l, ψ l ∈ Icc (min d 3) (2*Real.pi - min d 3)) →
        (∀ y ∈ ball (0:Plane) r, ‖X y‖ < ε ∧ middleSurface W (((stackMiddle a u i j,stackMiddleSlope a u i j),
          ((α i + α (i+1))/2,(middleWeight s i (M+2),ψ))),X y) = (y,G y)) →
        (∀ y ∈ ball (0:Plane) r, DifferentiableAt ℝ G y) → ∀ t, |t| < r → fderiv ℝ G (0,t) (1,0) = 0 := by
  have hd' : 0 < min d 3 := lt_min hd (by norm_num)
  have fam (i : Fin (M+2)) := middleGraph_neumann (J := middlePoles (stackingHeightSourceCount N) i.val) hW hd'
    (show 2*Real.pi - min d 3 < 2*Real.pi by linarith)
  choose η hη H using fam
  let ε := Finset.univ.inf' Finset.univ_nonempty η
  have hε : 0 < ε := (Finset.lt_inf'_iff _).mpr fun i _ => hη i
  obtain ⟨K,_,hK,_,small⟩ := stack_middle_graph_small hW N M hd hε
  refine ⟨ε,hε,?_⟩
  have lim : Tendsto (fun τ : ℝ => K*(τ*|Real.log τ|)) (𝓝[>] 0) (𝓝 0) := by
    have h := (Real.continuous_mul_log.tendsto 0).abs.const_mul K
    simp only [zero_mul,abs_zero,mul_zero] at h
    refine (h.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with τ hτ
    rw [abs_mul,abs_of_pos hτ]
  filter_upwards [small,lim.eventually_lt_const hε] with τ sm kε w q z hq hq1 hs sep data α a s u i hi j ψ X G r hψ hX hG
  have le : ε ≤ η ⟨i,hi.2⟩ := Finset.inf'_le _ (Finset.mem_univ _)
  obtain ⟨_,_,_,_,_,_,_,_,_,_,⟨⟨b₁,b₂,b₃,b₄⟩,_⟩,_⟩ := sm w q z hq hq1 hs sep data i hi j
  exact H ⟨i,hi.2⟩ _ _ _ _ ψ (b₁.trans_le le) (b₂.trans_le le) ((b₃.trans_lt kε).trans_le le)
    (fun l => ((b₄ l).trans_lt kε).trans_le le) hψ (fun y hy => ⟨(hX y hy).1.trans_le le,(hX y hy).2⟩) hG

end BridgeScale
end SteklovLean.Realization.Finite
