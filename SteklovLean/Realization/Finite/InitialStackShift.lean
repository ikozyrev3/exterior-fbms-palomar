module

public import SteklovLean.Realization.Finite.ArticleStackingMiddleSmooth

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# The horizontal change of the recentering at a half centre of the stacking

Over the critical annulus, the passage to the recentered frame moves the horizontal coordinate by a
smooth family of maps. The displacement has all jets of the size of the recentering, and it is
quadratic at the centre.
-/

noncomputable section
open Set Filter Metric Function
open scoped Topology ContDiff NNReal
namespace SteklovLean.Realization.Finite.InitialError
open BridgeScale ScaledHolder
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

/-- **Jets of a smooth family that vanishes for one parameter.** They are bounded by the distance of
the parameter to it. -/
theorem family_jets {P E F : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : P × E → F} {π₀ : P} (hf : ContDiffAt ℝ ∞ f (π₀,0))
    (h0 : ∀ᶠ y in 𝓝 (0:E), f (π₀,y) = 0) (n : ℕ) :
    ∃ r C : ℝ, 0 < r ∧ 0 ≤ C ∧ ∀ π : P, ‖π-π₀‖ < r → ∀ y : E, ‖y‖ < r →
      ContDiffAt ℝ n f (π,y) ∧ ∀ j ≤ n, ‖iteratedFDeriv ℝ j (fun y => f (π,y)) y‖ ≤ C*‖π-π₀‖ := by
  have lip (j : Fin (n+1)) : ∃ K : ℝ≥0, ∃ t ∈ 𝓝 ((π₀,0) : P × E),
      LipschitzOnWith K (iteratedFDeriv ℝ j f) t :=
    (hf.iteratedFDeriv_right (m := 1) (i := j) (by exact_mod_cast le_top)).exists_lipschitzOnWith
  choose K t ht hK using lip
  have sm : ∀ᶠ z in 𝓝 ((π₀,0) : P × E), ContDiffAt ℝ n f z :=
    (hf.of_le (by exact_mod_cast le_top : (n:WithTop ℕ∞) ≤ ∞)).eventually (by simp)
  obtain ⟨r₁,hr₁,s₁⟩ := Metric.mem_nhds_iff.mp (inter_mem (iInter_mem.mpr ht) sm)
  obtain ⟨r₂,hr₂,s₂⟩ := Metric.mem_nhds_iff.mp h0
  refine ⟨min r₁ r₂,∑ j, (K j : ℝ),lt_min hr₁ hr₂,Finset.sum_nonneg fun j _ => (K j).2,
    fun π hπ y hy => ?_⟩
  have mem {q : P} (h : ‖q-π₀‖ < r₁) : (q,y) ∈ ball ((π₀,0) : P × E) r₁ := by
    rw [mem_ball,Prod.dist_eq,dist_eq_norm,dist_zero_right]
    exact max_lt h (hy.trans_le (min_le_left _ _))
  have m₁ := s₁ (mem (hπ.trans_le (min_le_left _ _)))
  have m₂ := s₁ (mem (q := π₀) (by simpa using hr₁))
  refine ⟨m₁.2,fun j hj => ?_⟩
  let i : Fin (n+1) := ⟨j,by omega⟩
  let a : P × E := (π-π₀,0)
  let g : P × E → F := fun z => f (a+z)-f z
  have ea : a+(π₀,y) = (π,y) := by simp [a]
  have c₁ : ContDiffAt ℝ j (fun z => f (a+z)) (π₀,y) := by
    refine ContDiffAt.comp (g := f) (f := fun z => a+z) _ ?_ (by fun_prop)
    rw [ea]; exact ContDiffAt.of_le (n := n) m₁.2 (by exact_mod_cast hj)
  have c₂ : ContDiffAt ℝ j f (π₀,y) := ContDiffAt.of_le (n := n) m₂.2 (by exact_mod_cast hj)
  have e : (fun y => f (π,y)) =ᶠ[𝓝 y] fun y => g (π₀,y) := by
    filter_upwards [isOpen_ball.mem_nhds (show y ∈ ball (0:E) r₂ by
      rw [mem_ball_zero_iff]; exact hy.trans_le (min_le_right _ _))] with z hz
    have hz' : f (π₀,z) = 0 := s₂ hz
    simp [g,a,hz']
  rw [(Filter.EventuallyEq.iteratedFDeriv (𝕜 := ℝ) e j).self_of_nhds]
  refine (finite_slice_norm_le π₀ y j (c₁.sub c₂)).trans ?_
  have d : iteratedFDeriv ℝ j g (π₀,y) = iteratedFDeriv ℝ j f (π,y)-iteratedFDeriv ℝ j f (π₀,y) := by
    rw [← ea,← iteratedFDeriv_comp_add_left]
    exact iteratedFDeriv_sub_apply c₁ c₂
  change ‖iteratedFDeriv ℝ j g (π₀,y)‖ ≤ _
  rw [d]
  have h := (hK i).dist_le_mul _ (mem_iInter.mp m₁.1 i) _ (mem_iInter.mp m₂.1 i)
  rw [dist_eq_norm,Prod.dist_eq,dist_self,dist_eq_norm,max_eq_left (norm_nonneg _)] at h
  exact h.trans (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (f := fun j => (K j : ℝ)) (fun j _ => (K j).2) (Finset.mem_univ i))
    (norm_nonneg _))

/-- **Smooth inverse of a family of horizontal maps** that is the identity for one parameter. -/
theorem family_inverse {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {S : P × E → E} {π₀ : P} (hS : ContDiffAt ℝ ∞ S (π₀,0)) (h0 : ∀ᶠ y in 𝓝 (0:E), S (π₀,y) = y) :
    ∃ Φ : P × E → E, ContDiffAt ℝ ∞ Φ (π₀,0) ∧ Φ (π₀,0) = 0 ∧ (∀ᶠ y in 𝓝 (0:E), Φ (π₀,y) = y) ∧
      ∃ r : ℝ, 0 < r ∧ ∀ π : P, ‖π-π₀‖ < r → ∀ x : E, ‖x‖ < r → Φ (π,S (π,x)) = x := by
  let Ψ : P × E → P × E := fun z => (z.1,S z)
  have cΨ : ContDiffAt ℝ ∞ Ψ (π₀,0) := contDiffAt_fst.prodMk hS
  let D := fderiv ℝ Ψ (π₀,0)
  have dΨ : HasFDerivAt Ψ D (π₀,0) := (cΨ.differentiableAt (by simp)).hasFDerivAt
  have D1 (v : P × E) : (D v).1 = v.1 := by
    have h := (ContinuousLinearMap.fst ℝ P E).hasFDerivAt.comp (π₀,(0:E)) dΨ
    have h' : HasFDerivAt (fun z : P × E => z.1) (ContinuousLinearMap.fst ℝ P E) (π₀,(0:E)) :=
      hasFDerivAt_fst
    exact congrArg (fun L : P × E →L[ℝ] P => L v) (h.unique h')
  have D2 (v : E) : D (0,v) = (0,v) := by
    have h := dΨ.comp (0:E) (hasFDerivAt_prodMk_right (𝕜 := ℝ) π₀ (0:E))
    have h' : HasFDerivAt (fun x : E => (π₀,S (π₀,x)))
        ((0 : E →L[ℝ] P).prod (ContinuousLinearMap.id ℝ E)) 0 :=
      (hasFDerivAt_const π₀ (0:E)).prodMk ((hasFDerivAt_id (𝕜 := ℝ) (0:E)).congr_of_eventuallyEq h0)
    exact congrArg (fun L : E →L[ℝ] P × E => L v) (h.unique h')
  have inj : Function.Injective D := by
    apply (injective_iff_map_eq_zero D).mpr
    intro v hv
    have h1 : v.1 = 0 := by rw [← D1 v,hv]; rfl
    have e : v = (0,v.2) := Prod.ext h1 rfl
    rw [e,D2] at hv
    rw [e]
    exact hv
  let L : (P × E) ≃L[ℝ] (P × E) :=
    (LinearEquiv.ofInjectiveEndo D.toLinearMap inj).toContinuousLinearEquiv
  have dL : HasFDerivAt Ψ (L : (P × E) →L[ℝ] (P × E)) (π₀,0) := by
    convert dΨ using 1
    ext v <;> rfl
  let e := cΨ.toOpenPartialHomeomorph Ψ dL (by simp)
  have es : (π₀,(0:E)) ∈ e.source := cΨ.mem_toOpenPartialHomeomorph_source dL (by simp)
  have e0 : Ψ (π₀,0) = (π₀,0) := Prod.ext rfl h0.self_of_nhds
  have cs : ContDiffAt ℝ ∞ e.symm (π₀,0) := by
    have := cΨ.to_localInverse dL (by simp)
    rw [e0] at this
    exact this
  obtain ⟨r,hr,H⟩ := Metric.mem_nhds_iff.mp (e.open_source.mem_nhds es)
  have left (π : P) (hπ : ‖π-π₀‖ < r) (x : E) (hx : ‖x‖ < r) : (e.symm (π,S (π,x))).2 = x := by
    have m : (π,x) ∈ e.source := H (by
      rw [mem_ball,Prod.dist_eq,dist_eq_norm,dist_zero_right]; exact max_lt hπ hx)
    exact congrArg Prod.snd (e.left_inv m)
  have z : ‖π₀-π₀‖ < r := by simpa using hr
  have start : ∀ᶠ y in 𝓝 (0:E), (e.symm (π₀,y)).2 = y := by
    filter_upwards [h0,ball_mem_nhds (0:E) hr] with y h1 h2
    have := left π₀ z y (by simpa using h2)
    rwa [h1] at this
  exact ⟨fun z => (e.symm z).2,cs.snd,start.self_of_nhds,start,r,hr,left⟩

/-- The factor between a vertical and a normal height over the graph of `B`. -/
def verticalFactor (B : ℝ × ℝ → ℝ) (x : ℝ × ℝ) : ℝ := stackGraphDenom B x*stackGraphArea B x

theorem verticalFactor_pos (B : ℝ × ℝ → ℝ) {x : ℝ × ℝ} (h : 0 < stackGraphDenom B x) :
    0 < verticalFactor B x := by
  have : 0 < stackGraphArea B x := by unfold stackGraphArea; positivity
  exact mul_pos h this

private abbrev Plane := ℝ × ℝ

/-- **The horizontal change over the critical annulus.** Let `X` and `B` describe the annulus over the
horizontal coordinate of the recentered frame. Then `X` differs from the identity by a map whose jets
are at most `C max(|b|,|p|)` and whose value at the centre is at most `C max(|b|,|p|)²`, and the
factors between vertical and normal heights in the two frames differ by `C max(|b|,|p|)` in all
jets. -/
theorem stacking_shift {W : Plane → Plane} {δ : ℝ} (hW : marksInverse W δ) (n : ℕ) :
    ∃ δ' r₁ C ε : ℝ, 0 < δ' ∧ 0 < r₁ ∧ 0 ≤ C ∧ 0 < ε ∧ ∀ b p : ℝ, |b| < ε → |p| < ε →
      ∀ (X : Plane → Plane) (B : Plane → ℝ) (r : ℝ), 0 < r → r ≤ r₁ →
        (∀ y ∈ ball (0:Plane) r, ‖X y‖ < δ' ∧ stackMoved b p (markBase W) (fun _ => 0) (X y) = (y,B y)) →
        let M := max |b| |p|
        ‖X 0‖ ≤ C*M^2 ∧
        (∀ y ∈ ball (0:Plane) r, ContDiffAt ℝ n (fun y => X y-y) y ∧
          ∀ j ≤ n, ‖iteratedFDeriv ℝ j (fun y => X y-y) y‖ ≤ C*M) ∧
        ∀ y ∈ ball (0:Plane) r, 0 < verticalFactor (markBase W) (X y) ∧
          ContDiffAt ℝ n (fun y => verticalFactor B y/verticalFactor (markBase W) (X y)-1) y ∧
          ∀ j ≤ n, ‖iteratedFDeriv ℝ j
            (fun y => verticalFactor B y/verticalFactor (markBase W) (X y)-1) y‖ ≤ C*M := by
  let S := middleSurface (J := Fin 0) W
  let π (b p : ℝ) : MiddleFrame (Fin 0) := ((b,p),(0,(0,0)))
  have eS (b p : ℝ) (x : Plane) : S (π b p,x) = stackMoved b p (markBase W) (fun _ => 0) x := by
    change stackMoved b p (markBase W) (fun y => middleHeight W ((0,(0,0)),y)) x = _
    congr 1
    funext y
    exact middleHeight_trivial 0 y
  have np (b p : ℝ) : ‖π b p-π 0 0‖ = max |b| |p| := by
    simp only [π,Prod.mk_sub_mk,sub_zero,Prod.norm_def,norm_zero,Real.norm_eq_abs]
    simp
  obtain ⟨sB,B0,B1⟩ := markBase_jet hW
  obtain ⟨η,hη,sm⟩ := middleSurface_uniform_smooth (J := Fin 0) hW one_pos
    (show (1:ℝ) < 2*Real.pi by linarith [Real.pi_gt_three])
  have hS : ContDiffAt ℝ ∞ S (π 0 0,0) :=
    sm 0 0 0 0 0 (by simpa) (by simpa) (by simpa) (fun j => j.elim0) (fun j => j.elim0) 0 (by simpa)
  have triv : ∀ᶠ x in 𝓝 (0:Plane), S (π 0 0,x) = (x,markBase W x) := middleSurface_trivial hW 0
  obtain ⟨Φ,sΦ,Φ0,Φ1,ρ,hρ,inv⟩ := family_inverse (S := fun z => (S z).1) hS.fst
    (triv.mono fun x hx => congrArg Prod.fst hx)
  -- the displacement
  have sf : ContDiffAt ℝ ∞ (fun z : MiddleFrame (Fin 0) × Plane => Φ z-z.2) (π 0 0,0) :=
    sΦ.sub contDiffAt_snd
  obtain ⟨r₂,C₂,hr₂,hC₂,jet₂⟩ := family_jets sf (Φ1.mono fun y hy => sub_eq_zero.mpr hy) (n+1)
  -- the base in the moved frame, as a joint function
  let G : MiddleFrame (Fin 0) × Plane → ℝ := fun z => (S (z.1,Φ z)).2
  have sG : ContDiffAt ℝ ∞ G (π 0 0,0) := by
    have : ContDiffAt ℝ ∞ (fun z : MiddleFrame (Fin 0) × Plane => S (z.1,Φ z)) (π 0 0,0) :=
      ContDiffAt.comp (g := S) (f := fun z : MiddleFrame (Fin 0) × Plane => (z.1,Φ z)) _
        (by change ContDiffAt ℝ ∞ S (π 0 0,Φ (π 0 0,0)); rw [Φ0]; exact hS) (contDiffAt_fst.prodMk sΦ)
    exact this.snd
  have G1 : ∀ᶠ y in 𝓝 (0:Plane), G (π 0 0,y) = markBase W y := by
    filter_upwards [Φ1,triv] with y a b
    change (S (π 0 0,Φ (π 0 0,y))).2 = _
    rw [a,b]
  let dG := fderiv ℝ G
  have sdG : ContDiffAt ℝ ∞ dG (π 0 0,0) := sG.fderiv_right (by simp)
  let den : MiddleFrame (Fin 0) × Plane → ℝ := fun z =>
    sphereChartDenom (articleVerticalProductCLM (z.2,G z))
  let area : MiddleFrame (Fin 0) × Plane → ℝ := fun z =>
    Real.sqrt (1+(dG z (0,(1,0)))^2+(dG z (0,(0,1)))^2)
  have slice {q : MiddleFrame (Fin 0)} {y : Plane} (h : DifferentiableAt ℝ G (q,y)) (v : Plane) :
      fderiv ℝ (fun y => G (q,y)) y v = dG (q,y) (0,v) := by
    have := (HasFDerivAt.comp (g := G) y h.hasFDerivAt (hasFDerivAt_prodMk_right q y)).fderiv
    exact congrArg (fun A : Plane →L[ℝ] ℝ => A v) this
  have factor {q : MiddleFrame (Fin 0)} {y : Plane} (h : DifferentiableAt ℝ G (q,y)) :
      verticalFactor (fun y => G (q,y)) y = den (q,y)*area (q,y) := by
    unfold verticalFactor stackGraphDenom stackGraphArea
    rw [slice h,slice h]
  have sden : ContDiffAt ℝ ∞ den (π 0 0,0) :=
    ContDiffAt.comp (g := sphereChartDenom)
      (f := fun z : MiddleFrame (Fin 0) × Plane => articleVerticalProductCLM (z.2,G z)) _
      (sphereChartDenom_contDiff.contDiffAt.of_le le_top)
      (articleVerticalProductCLM.contDiff.contDiffAt.comp _ (contDiffAt_snd.prodMk sG))
  have sarea : ContDiffAt ℝ ∞ area (π 0 0,0) := by
    refine ContDiffAt.sqrt ?_ (by positivity)
    exact (contDiffAt_const.add ((sdG.clm_apply contDiffAt_const).pow 2)).add
      ((sdG.clm_apply contDiffAt_const).pow 2)
  have sfac : ContDiffAt ℝ ∞ (verticalFactor (markBase W)) 0 :=
    (stack_graph_factors_smooth sB B1).1.mul (stack_graph_factors_smooth sB B1).2.1
  have pos0 : 0 < verticalFactor (markBase W) 0 := by
    refine verticalFactor_pos _ ?_
    unfold stackGraphDenom
    rw [B0,show ((0:Plane),(0:ℝ)) = 0 from rfl,map_zero]
    simp [sphereChartDenom]
  let μ : MiddleFrame (Fin 0) × Plane → ℝ := fun z =>
    den z*area z/verticalFactor (markBase W) (Φ z)-1
  have sfacΦ : ContDiffAt ℝ ∞ (fun z => verticalFactor (markBase W) (Φ z)) (π 0 0,0) :=
    ContDiffAt.comp (g := verticalFactor (markBase W)) (f := Φ) _ (by rw [Φ0]; exact sfac) sΦ
  have sμ : ContDiffAt ℝ ∞ μ (π 0 0,0) :=
    ((sden.mul sarea).div sfacΦ (by rw [Φ0]; exact pos0.ne')).sub contDiffAt_const
  have posn : ∀ᶠ y in 𝓝 (0:Plane), 0 < verticalFactor (markBase W) y :=
    sfac.continuousAt.eventually_const_lt pos0
  have dn : ∀ᶠ z in 𝓝 ((π 0 0,0) : MiddleFrame (Fin 0) × Plane), DifferentiableAt ℝ G z :=
    ((sG.of_le (by simp : (1:WithTop ℕ∞) ≤ ∞)).eventually (by simp)).mono
      fun z hz => hz.differentiableAt_one
  have line : Tendsto (fun y : Plane => (π 0 0,y)) (𝓝 0) (𝓝 (π 0 0,0)) :=
    (continuous_const.prodMk continuous_id).tendsto _
  have μ0 : ∀ᶠ y in 𝓝 (0:Plane), μ (π 0 0,y) = 0 := by
    filter_upwards [Φ1,eventually_eventually_nhds.mpr G1,posn,line.eventually dn] with y a b c d
    change den _*area _/verticalFactor (markBase W) (Φ (π 0 0,y))-1 = 0
    rw [a,← factor d]
    have e : verticalFactor (fun y => G (π 0 0,y)) y = verticalFactor (markBase W) y := by
      unfold verticalFactor stackGraphDenom stackGraphArea
      rw [Filter.EventuallyEq.fderiv_eq (𝕜 := ℝ) b]
      beta_reduce
      rw [b.self_of_nhds]
    rw [e,div_self c.ne',sub_self]
  obtain ⟨r₃,C₃,hr₃,hC₃,jet₃⟩ := family_jets sμ μ0 n
  have posΦ : ∀ᶠ z in 𝓝 ((π 0 0,0) : MiddleFrame (Fin 0) × Plane),
      0 < verticalFactor (markBase W) (Φ z) :=
    sfacΦ.continuousAt.eventually_const_lt (by beta_reduce; rw [Φ0]; exact pos0)
  obtain ⟨r₄,hr₄,H₄⟩ := Metric.mem_nhds_iff.mp (posΦ.and dn)
  let R := min (min r₂ r₃) (min r₄ ρ)
  have hR : 0 < R := lt_min (lt_min hr₂ hr₃) (lt_min hr₄ hρ)
  have R2 : R ≤ r₂ := (min_le_left _ _).trans (min_le_left _ _)
  have R3 : R ≤ r₃ := (min_le_left _ _).trans (min_le_right _ _)
  have R4 : R ≤ r₄ := (min_le_right _ _).trans (min_le_left _ _)
  have Rρ : R ≤ ρ := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨ρ,R,C₂+C₃+1,min R 1,hρ,hR,by positivity,lt_min hR one_pos,fun b p hb hp X B r hr hrR g => ?_⟩
  intro M
  have M0 : 0 ≤ M := (abs_nonneg b).trans (le_max_left _ _)
  have MR : M < R := (max_lt hb hp).trans_le (min_le_left _ _)
  have M1 : M < 1 := (max_lt hb hp).trans_le (min_le_right _ _)
  let q := π b p
  have nq : ‖q-π 0 0‖ = M := np b p
  have eX (y : Plane) (hy : y ∈ ball (0:Plane) r) : Φ (q,y) = X y ∧ G (q,y) = B y := by
    obtain ⟨g1,g2⟩ := g y hy
    rw [← eS] at g2
    have h := inv q (by rw [nq]; exact MR.trans_le Rρ) (X y) g1
    have h' : Φ (q,y) = X y := by
      have e : (S (q,X y)).1 = y := congrArg Prod.fst g2
      beta_reduce at h
      rwa [e] at h
    refine ⟨h',?_⟩
    change (S (q,Φ (q,y))).2 = B y
    rw [h']; exact congrArg Prod.snd g2
  have small (y : Plane) (hy : y ∈ ball (0:Plane) r) : ‖y‖ < R :=
    (mem_ball_zero_iff.mp hy).trans_le hrR
  have near (y : Plane) (hy : y ∈ ball (0:Plane) r) : ∀ᶠ z in 𝓝 y, z ∈ ball (0:Plane) r :=
    isOpen_ball.mem_nhds hy
  have up₂ : C₂*M ≤ (C₂+C₃+1)*M := mul_le_mul_of_nonneg_right (by linarith) M0
  have up₃ : C₃*M ≤ (C₂+C₃+1)*M := mul_le_mul_of_nonneg_right (by linarith) M0
  have sl (y : Plane) : ContDiffAt ℝ n (fun y : Plane => (q,y)) y := by fun_prop
  refine ⟨?_,fun y hy => ?_,fun y hy => ?_⟩
  · let a := (S (q,0)).1
    have ha : ‖a‖ ≤ M^2 := by
      have e : S (q,0) = ((articleHalfRecenteringMap b p 0 0,articleHalfRecenteringMap b p 0 1),
          articleHalfRecenteringMap b p 0 2) := by
        rw [eS]
        have z : articleVerticalGraphLift (fun x => markBase W x+0) 0 = 0 := by
          change articleVerticalProductCLM ((0:Plane),markBase W 0+0) = 0
          rw [B0,add_zero]; exact map_zero _
        simp only [stackMoved,articleHalfRecenteringProductSurface]
        rw [z]
      have a1 : a.1 = 0 := by
        change (S (q,0)).1.1 = 0
        rw [e]
        change articleHalfRecenteringMap b p 0 0 = 0
        rw [articleHalfRecenteringMap_zero]; simp
      have a2 : a.2 = (articleHalfRecenteringMap b p (0 : ExteriorAmbient)).ofLp 1 := by
        change (S (q,0)).1.2 = _
        rw [e]
      rw [Prod.norm_def,a1,a2,norm_zero,Real.norm_eq_abs]
      exact max_le (sq_nonneg M) (articleHalfRecenteringMap_zero_tangential_shift_abs_le_sq b p M M0
        (le_max_left _ _) (le_max_right _ _))
    have ia : Φ (q,a) = 0 := inv q (by rw [nq]; exact MR.trans_le Rρ) 0 (by simpa)
    have o : (0:Plane) ∈ ball (0:Plane) r₂ := mem_ball_self hr₂
    have a₂ : a ∈ ball (0:Plane) r₂ := by
      rw [mem_ball_zero_iff]
      have : M^2 ≤ M := by nlinarith
      linarith
    have q₂ : ‖q-π 0 0‖ < r₂ := by rw [nq]; exact MR.trans_le R2
    have mv := (convex_ball (0:Plane) r₂).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
      (f := fun y => Φ (q,y)-y) (C := C₂*M)
      (fun z hz => by
        have h := (jet₂ q q₂ z (mem_ball_zero_iff.mp hz)).1
        have : ContDiffAt ℝ ((n+1 : ℕ) : WithTop ℕ∞) (fun y => Φ (q,y)-y) z :=
          ContDiffAt.comp (g := fun z : MiddleFrame (Fin 0) × Plane => Φ z-z.2)
            (f := fun y : Plane => (q,y)) z h (by fun_prop)
        exact this.differentiableAt (by exact_mod_cast (Nat.succ_ne_zero n)))
      (fun z hz => by
        have h := (jet₂ q q₂ z (mem_ball_zero_iff.mp hz)).2 1 (by omega)
        rwa [norm_iteratedFDeriv_one,nq] at h) a₂ o
    beta_reduce at mv
    rw [ia,(eX 0 (mem_ball_self hr)).1,sub_zero,zero_sub,sub_neg_eq_add,norm_neg] at mv
    have t := norm_sub_le (X 0+a) a
    rw [add_sub_cancel_right] at t
    have s1 : C₂*M*‖a‖ ≤ C₂*M^2 := by
      have : C₂*M*‖a‖ ≤ C₂*1*M^2 := by gcongr
      linarith
    nlinarith [sq_nonneg M]
  · obtain ⟨c,j⟩ := jet₂ q (by rw [nq]; exact MR.trans_le R2) y ((small y hy).trans_le R2)
    have e : (fun y => X y-y) =ᶠ[𝓝 y] fun y => Φ (q,y)-y := by
      filter_upwards [near y hy] with z hz; rw [(eX z hz).1]
    have c' : ContDiffAt ℝ n (fun y => Φ (q,y)-y) y :=
      ContDiffAt.comp (g := fun z : MiddleFrame (Fin 0) × Plane => Φ z-z.2)
        (f := fun y : Plane => (q,y)) y (c.of_le (by exact_mod_cast Nat.le_succ n)) (sl y)
    refine ⟨c'.congr_of_eventuallyEq e,fun i hi => ?_⟩
    rw [(Filter.EventuallyEq.iteratedFDeriv (𝕜 := ℝ) e i).self_of_nhds]
    have := j i (by omega)
    rw [nq] at this
    exact this.trans up₂
  · have mem (z : Plane) (hz : z ∈ ball (0:Plane) r) :
        0 < verticalFactor (markBase W) (Φ (q,z)) ∧ DifferentiableAt ℝ G (q,z) := H₄ (by
      rw [mem_ball,Prod.dist_eq,dist_eq_norm,dist_zero_right,nq]
      exact max_lt (MR.trans_le R4) ((small z hz).trans_le R4))
    obtain ⟨c,j⟩ := jet₃ q (by rw [nq]; exact MR.trans_le R3) y ((small y hy).trans_le R3)
    have e : (fun y => verticalFactor B y/verticalFactor (markBase W) (X y)-1) =ᶠ[𝓝 y]
        fun y => μ (q,y) := by
      filter_upwards [near y hy] with z hz
      have eB : B =ᶠ[𝓝 z] fun y => G (q,y) := by
        filter_upwards [near z hz] with w hw; exact (eX w hw).2.symm
      have : verticalFactor B z = verticalFactor (fun y => G (q,y)) z := by
        unfold verticalFactor stackGraphDenom stackGraphArea
        rw [Filter.EventuallyEq.fderiv_eq (𝕜 := ℝ) eB,eB.self_of_nhds]
      rw [this,factor (mem z hz).2,← (eX z hz).1]
    have p := (mem y hy).1
    rw [(eX y hy).1] at p
    refine ⟨p,(ContDiffAt.comp (g := μ) (f := fun y : Plane => (q,y)) y c (sl y)).congr_of_eventuallyEq e,
      fun i hi => ?_⟩
    rw [(Filter.EventuallyEq.iteratedFDeriv (𝕜 := ℝ) e i).self_of_nhds]
    have := j i hi
    rw [nq] at this
    exact this.trans up₃

end SteklovLean.Realization.Finite.InitialError
