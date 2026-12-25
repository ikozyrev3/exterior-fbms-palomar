module

public import SteklovLean.Realization.Finite.StackCollarNhds
public import SteklovLean.Realization.Flux.CutFlux

@[expose] public section

/-!
# The traces of the gap and of the base on a cut

The gap estimates of the construction are weighted Hölder estimates on rings. Here they give the height and the gradient on the
cut `{r = R}` for `2 √τ ≤ R ≤ 3 √τ`: `half_gap_trace` and `full_gap_trace`. The leading parts are those of `half_cap` and
`full_cap`. `ball_trace` gives the jets of the base inside the matching radius.
-/

noncomputable section
open Set Filter Topology Metric
open scoped RealInnerProductSpace ContDiff
set_option autoImplicit false
set_option maxSynthPendingDepth 3
namespace SteklovLean.Realization.Flux
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.BridgeTail
  SteklovLean.Realization.Finite.ScaledHolder SteklovLean.Realization.Finite.StackOuter
local notation "Plane" => ℝ × ℝ

/-- The point of the cut as a complex number. -/
abbrev cutPoint (R θ : ℝ) : ℂ := ⟨R*Real.cos θ,R*Real.sin θ⟩

/-- The complex coordinate of the plane. -/
abbrev toC : Plane ≃L[ℝ] ℂ := Complex.equivRealProdCLM.symm

theorem toC_apply (x : Plane) : toC x = ⟨x.1,x.2⟩ := by
  apply toC.symm.injective
  rw [ContinuousLinearEquiv.symm_apply_apply]
  rfl

theorem toC_cut (R θ : ℝ) : toC (R • cutNormal θ) = cutPoint R θ := by rw [toC_apply]; rfl

theorem cutPoint_norm {R : ℝ} (hR : 0 < R) (θ : ℝ) : ‖cutPoint R θ‖ = R := by
  rw [← abs_of_pos hR,← sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _),Complex.sq_norm,Complex.normSq_mk,abs_of_pos hR]
  linear_combination R^2*Real.sin_sq_add_cos_sq θ

theorem cutNormal_continuous : Continuous cutNormal := by unfold cutNormal; fun_prop

/-- **The jet on the cut from a ring**: near the cut the ring and the domain agree. -/
theorem ring_jet {f : Plane → ℝ} {D T : Set Plane} {I : Set ℝ} {R : ℝ} (hT : UniqueDiffOn ℝ T) (hf : ContDiffOn ℝ 1 f T)
    (h : ∀ θ ∈ I, R • cutNormal θ ∈ T ∧ T =ᶠ[𝓝 (R • cutNormal θ)] D) :
    ContinuousOn (fun θ => heightJet f D (R • cutNormal θ)) I ∧ ∀ θ ∈ I,
      DifferentiableWithinAt ℝ f D (R • cutNormal θ) ∧ UniqueDiffWithinAt ℝ D (R • cutNormal θ) ∧
        heightJet f D (R • cutNormal θ) = heightJet f T (R • cutNormal θ) := by
  have e (θ) (hθ : θ ∈ I) : heightJet f D (R • cutNormal θ) = heightJet f T (R • cutNormal θ) := by
    unfold heightJet
    rw [fderivWithin_congr_set (h θ hθ).2]
  have cn : ContinuousOn (fun θ => R • cutNormal θ) I := (cutNormal_continuous.const_smul R).continuousOn
  have m : MapsTo (fun θ => R • cutNormal θ) I T := fun θ hθ => (h θ hθ).1
  have cd := (hf.continuousOn_fderivWithin hT le_rfl).comp cn m
  refine ⟨ContinuousOn.congr ((hf.continuousOn.comp cn m).prodMk
    ((cd.clm_apply continuousOn_const).prodMk (cd.clm_apply continuousOn_const))) e,fun θ hθ => ⟨?_,?_,e θ hθ⟩⟩
  · exact (differentiableWithinAt_congr_set (h θ hθ).2).mp ((hf.differentiableOn one_ne_zero) _ (h θ hθ).1)
  · exact (uniqueDiffWithinAt_congr (nhdsWithin_eq_iff_eventuallyEq.mpr (h θ hθ).2)).mp (hT _ (h θ hθ).1)

/-- A plane function with bounded value and derivative. -/
theorem jet_norm_le {f : Plane → ℝ} {D : Set Plane} {x : Plane} {A B : ℝ} (h₀ : |f x| ≤ A) (h₁ : ‖fderivWithin ℝ f D x‖ ≤ B) :
    |(heightJet f D x).1| ≤ A ∧ ‖(heightJet f D x).2‖ ≤ B := by
  refine ⟨h₀,norm_prod_le_iff.mpr ⟨?_,?_⟩⟩
  · exact ((fderivWithin ℝ f D x).le_of_opNorm_le h₁ (1,0)).trans (by simp [Prod.norm_def])
  · exact ((fderivWithin ℝ f D x).le_of_opNorm_le h₁ (0,1)).trans (by simp [Prod.norm_def])

/-- The first jet from the weighted norm. -/
theorem first_jet {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Set E} (hs : UniqueDiffOn ℝ s) {k : ℕ}
    (hk : 1 ≤ k) {a r : ℝ} {u : E → ℝ} (h : MemScaledHolder s k a r u) {x : E} (hx : x ∈ s) :
    |u x| ≤ scaledHolderNorm s k a r u ∧ r*‖fderivWithin ℝ u s x‖ ≤ scaledHolderNorm s k a r u := by
  have h₀ := jet_le h (Nat.zero_le k) hx
  have h₁ := jet_le h hk hx
  rw [norm_iteratedFDerivWithin_zero,pow_zero,one_mul,Real.norm_eq_abs] at h₀
  rw [norm_iteratedFDerivWithin_one u (hs x hx),pow_one] at h₁
  exact ⟨h₀,h₁⟩

/-- The leading part of the half gap in the plane. -/
theorem half_principal_formula (a β : ℝ) (z : ℂ) : articleHalfGapPrincipal a β z =
    a*Real.log (2/a*‖z‖)-a*(z.re+Complex.arg z*z.im)+β*z.im := by
  have h₁ := Complex.norm_mul_cos_arg z
  have h₂ := Complex.norm_mul_sin_arg z
  unfold articleHalfGapPrincipal articleCatenoidLogTail articleBridgeHalfTailCorrection articleBridgeHalfA
  linear_combination (-a)*h₁-a*Complex.arg z*h₂

theorem cutPoint_polar (R θ : ℝ) : cutPoint R θ = R*(Real.cos θ+Real.sin θ*Complex.I) := by
  apply Complex.ext <;> simp [-Complex.ofReal_cos,-Complex.ofReal_sin]

theorem cutPoint_arg {R θ : ℝ} (hR : 0 < R) (h : θ ∈ halfAngles) : Complex.arg (cutPoint R θ) = θ := by
  rw [cutPoint_polar]
  exact_mod_cast Complex.arg_mul_cos_add_sin_mul_I hR ⟨by linarith [h.1,Real.pi_pos],by linarith [h.2,Real.pi_pos]⟩

theorem cutPoint_slit {R θ : ℝ} (hR : 0 < R) (h : θ ∈ halfAngles) : cutPoint R θ ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff_arg,cutPoint_arg hR h]
  refine ⟨by linarith [h.2,Real.pi_pos],fun e => ?_⟩
  have := cutPoint_norm hR θ
  rw [e,norm_zero] at this
  exact hR.ne this

/-- The derivative of `log |z|` and of the argument on the cut. -/
theorem log_arg_deriv {R θ : ℝ} (hR : 0 < R) (h : θ ∈ halfAngles) :
    ∃ G H : ℂ →L[ℝ] ℝ, HasFDerivAt (fun z : ℂ => Real.log ‖z‖) G (cutPoint R θ) ∧ HasFDerivAt Complex.arg H (cutPoint R θ) ∧
      G 1 = Real.cos θ/R ∧ G Complex.I = Real.sin θ/R ∧ H 1 = -Real.sin θ/R ∧ H Complex.I = Real.cos θ/R := by
  have d := ((Complex.hasStrictDerivAt_log (cutPoint_slit hR h)).hasDerivAt.hasFDerivAt.restrictScalars ℝ)
  have g := Complex.reCLM.hasFDerivAt.comp (cutPoint R θ) d
  have k := Complex.imCLM.hasFDerivAt.comp (cutPoint R θ) d
  have ns : Complex.normSq (cutPoint R θ) = R^2 := by rw [← Complex.sq_norm,cutPoint_norm hR]
  refine ⟨_,_,g.congr_of_eventuallyEq (.of_forall fun z => (Complex.log_re z).symm),
    k.congr_of_eventuallyEq (.of_forall fun z => (Complex.log_im z).symm),?_,?_,?_,?_⟩ <;>
    simp [Complex.inv_re,Complex.inv_im,ns] <;> field_simp

/-- The leading part of the half gap with its gradient on the cut. -/
theorem half_principal_deriv {a β R θ : ℝ} (ha : 0 < a) (hR : 0 < R) (h : θ ∈ halfAngles) :
    ∃ G : ℂ →L[ℝ] ℝ, HasFDerivAt (articleHalfGapPrincipal a β) G (cutPoint R θ) ∧
      (articleHalfGapPrincipal a β (cutPoint R θ),(G 1,G Complex.I)) = evenPart a R θ+oddPart β R θ := by
  obtain ⟨G,H,hG,hH,g₁,g₂,h₁,h₂⟩ := log_arg_deriv hR h
  have n0 : cutPoint R θ ≠ 0 := fun e => by
    have := cutPoint_norm hR θ
    rw [e,norm_zero] at this
    exact hR.ne this
  have re := Complex.reCLM.hasFDerivAt (x := cutPoint R θ)
  have im := Complex.imCLM.hasFDerivAt (x := cutPoint R θ)
  have D := (((hG.const_add (Real.log (2/a))).const_mul a).sub ((re.add (hH.mul im)).const_mul a)).add (im.const_mul β)
  refine ⟨_,D.congr_of_eventuallyEq ?_,?_⟩
  · filter_upwards [isOpen_ne.mem_nhds n0] with z hz
    rw [half_principal_formula,Real.log_mul (by positivity) (norm_ne_zero_iff.mpr hz)]
    rfl
  · have e : Real.log (2*R/a) = Real.log (2/a*R) := by congr 1; ring
    rw [half_principal_formula,cutPoint_norm hR,cutPoint_arg hR h]
    unfold evenPart oddPart articleBridgeHalfA
    rw [e]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simp
      ring
    · simp [g₁,h₁]
      field_simp
      linear_combination R*Real.sin_sq_add_cos_sq θ
    · simp [g₂,h₂]
      field_simp

/-- The half ring in the plane. -/
def planeRing (r : ℝ) : Set Plane := toC ⁻¹' complexHalfAnnulus r (2*r)

theorem planeRing_unique {r : ℝ} (hr : 0 < r) : UniqueDiffOn ℝ (planeRing r) :=
  toC.uniqueDiffOn_preimage_iff.mpr (complexHalfAnnulus_uniqueDiffOn hr (by linarith))

theorem planeRing_near {r R θ : ℝ} (hr : 0 < r) (h₁ : r < R) (h₂ : R < 2*r) (h : θ ∈ halfAngles) :
    R • cutNormal θ ∈ planeRing r ∧ planeRing r =ᶠ[𝓝 (R • cutNormal θ)] halfPlane := by
  have R0 := hr.trans h₁
  have n : ‖toC (R • cutNormal θ)‖ = R := by rw [toC_cut,cutPoint_norm R0]
  have c : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc h
  have mem (x : Plane) : x ∈ planeRing r ↔ (r ≤ ‖toC x‖ ∧ ‖toC x‖ ≤ 2*r) ∧ 0 ≤ x.1 := by
    unfold planeRing complexHalfAnnulus closedAnnulus
    rw [mem_preimage,toC_apply]
    rfl
  constructor
  · rw [mem,n]
    exact ⟨⟨h₁.le,h₂.le⟩,mul_nonneg R0.le c⟩
  · have o : IsOpen {x : Plane | r < ‖toC x‖ ∧ ‖toC x‖ < 2*r} :=
      (isOpen_lt continuous_const toC.continuous.norm).inter (isOpen_lt toC.continuous.norm continuous_const)
    filter_upwards [o.mem_nhds (show r < _ ∧ _ < 2*r by rw [n]; exact ⟨h₁,h₂⟩)] with x hx
    refine propext ((mem x).trans ⟨fun h => h.2,fun h => ⟨⟨hx.1.le,hx.2.le⟩,h⟩⟩)

/-- **The trace of the half gap on the cut.** -/
theorem half_gap_trace {K τ a β α R : ℝ} {v : ℂ → ℝ} (hK : 0 ≤ K) (hτ : 0 < τ) (ha : 0 < a) (hv : halfGapEstimate K τ a β α v)
    (hR₁ : 2*Real.sqrt τ ≤ R) (hR₂ : R ≤ 3*Real.sqrt τ) (hR₃ : R ≤ 1) :
    ContinuousOn (fun θ => heightJet (gapPlane v) halfPlane (R • cutNormal θ)) halfAngles ∧ ∀ θ ∈ halfAngles,
      DifferentiableWithinAt ℝ (gapPlane v) halfPlane (R • cutNormal θ) ∧
      ‖heightJet (gapPlane v) halfPlane (R • cutNormal θ)-(evenPart a R θ+oddPart β R θ)‖ ≤ K*a*|Real.log τ|^2*R := by
  have s0 := Real.sqrt_pos.mpr hτ
  set r := 2/3*R with hr
  have r0 : 0 < r := by linarith
  have R0 : 0 < R := by linarith
  obtain ⟨m,q⟩ := hv r ⟨by linarith,by linarith⟩
  set Q := fun z => v z-articleHalfGapPrincipal a β z with hQ
  have near {θ : ℝ} (h : θ ∈ halfAngles) := planeRing_near (R := R) r0 (by linarith) (by linarith) h
  have ud := planeRing_unique r0
  have udc := complexHalfAnnulus_uniqueDiffOn r0 (show r < 2*r by linarith)
  have principal : ContDiffOn ℝ 1 (articleHalfGapPrincipal a β) (complexHalfAnnulus r (2*r)) := by
    intro z hz
    have z0 : z ≠ 0 := norm_pos_iff.mp (r0.trans_le hz.1.1)
    have sl : z ∈ Complex.slitPlane := by
      rcases (show 0 ≤ z.re from hz.2).lt_or_eq with h | h
      · exact Or.inl h
      · exact Or.inr fun e => z0 (Complex.ext h.symm e)
    have l : ContDiffAt ℝ 1 Complex.log z := (Complex.contDiffAt_log sl).restrict_scalars ℝ
    have e : articleHalfGapPrincipal a β =ᶠ[𝓝 z] fun z => a*(Real.log (2/a)+(Complex.log z).re)-
        a*(z.re+(Complex.log z).im*z.im)+β*z.im := by
      filter_upwards [isOpen_ne.mem_nhds z0] with w hw
      rw [half_principal_formula,Real.log_mul (by positivity) (norm_ne_zero_iff.mpr hw),Complex.log_re,Complex.log_im]
    have l₁ : ContDiffAt ℝ 1 (fun z => (Complex.log z).re) z := Complex.reCLM.contDiff.contDiffAt.comp z l
    have l₂ : ContDiffAt ℝ 1 (fun z => (Complex.log z).im) z := Complex.imCLM.contDiff.contDiffAt.comp z l
    have l₃ : ContDiffAt ℝ 1 (fun z : ℂ => z.re) z := Complex.reCLM.contDiff.contDiffAt
    have l₄ : ContDiffAt ℝ 1 (fun z : ℂ => z.im) z := Complex.imCLM.contDiff.contDiffAt
    exact (ContDiffAt.congr_of_eventuallyEq (((contDiffAt_const.mul (contDiffAt_const.add l₁)).sub
      (contDiffAt_const.mul (l₃.add (l₂.mul l₄)))).add (contDiffAt_const.mul l₄)) e).contDiffWithinAt
  have smooth : ContDiffOn ℝ 1 (gapPlane v) (planeRing r) := by
    have h₁ : ContDiffOn ℝ 1 v (complexHalfAnnulus r (2*r)) :=
      ((m.2.2.2.1.of_le (by norm_num)).add principal).congr fun z _ => by simp [Q]
    refine (h₁.comp toC.contDiff.contDiffOn fun x hx => hx).congr fun x _ => ?_
    rw [Function.comp_apply,toC_apply]
    rfl
  obtain ⟨c,J⟩ := ring_jet ud smooth (I := halfAngles) (D := halfPlane) fun θ h => near h
  refine ⟨c,fun θ h => ⟨(J θ h).1,?_⟩⟩
  have hx := (near h).1
  have hz : cutPoint R θ ∈ complexHalfAnnulus r (2*r) := by
    have : toC (R • cutNormal θ) ∈ complexHalfAnnulus r (2*r) := hx
    rwa [toC_cut] at this
  obtain ⟨b₀,b₁⟩ := first_jet udc (by norm_num) m hz
  obtain ⟨G,hG,eG⟩ := half_principal_deriv (β := β) ha R0 h
  have dQ := ((m.2.2.2.1.differentiableOn (by norm_num)) _ hz).hasFDerivWithinAt
  have dv : HasFDerivWithinAt v (fderivWithin ℝ Q (complexHalfAnnulus r (2*r)) (cutPoint R θ)+G)
      (complexHalfAnnulus r (2*r)) (cutPoint R θ) :=
    (dQ.add hG.hasFDerivWithinAt).congr (fun z _ => by simp [Q]) (by simp [Q])
  have dg : HasFDerivWithinAt (gapPlane v) ((fderivWithin ℝ Q (complexHalfAnnulus r (2*r)) (cutPoint R θ)+G).comp
      (toC : Plane →L[ℝ] ℂ)) (planeRing r) (R • cutNormal θ) := by
    rw [← toC_cut] at dv
    refine (dv.comp (R • cutNormal θ) toC.hasFDerivAt.hasFDerivWithinAt fun x hx => hx).congr (fun x _ => ?_) ?_ <;>
      rw [Function.comp_apply,toC_apply] <;> rfl
  rw [(J θ h).2.2,← eG]
  unfold heightJet
  rw [dg.fderivWithin (ud _ hx)]
  have o₁ : toC (1,0) = 1 := by rw [toC_apply]; rfl
  have o₂ : toC (0,1) = Complex.I := by rw [toC_apply]; rfl
  have L2 : 0 ≤ K*a*|Real.log τ|^2 := by positivity
  have r1 : r ≤ 1 := by linarith
  have rR : r ≤ R := by linarith
  have B₀ : |Q (cutPoint R θ)| ≤ K*a*|Real.log τ|^2*R := by
    refine b₀.trans (q.trans (mul_le_mul_of_nonneg_left ?_ L2))
    nlinarith
  have B₁ : ‖fderivWithin ℝ Q (complexHalfAnnulus r (2*r)) (cutPoint R θ)‖ ≤ K*a*|Real.log τ|^2*R := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left rR L2)
    refine le_of_mul_le_mul_left ((b₁.trans q).trans (le_of_eq ?_)) r0
    ring
  refine norm_prod_le_iff.mpr ⟨B₀,norm_prod_le_iff.mpr ⟨?_,?_⟩⟩
  · have := (fderivWithin ℝ Q (complexHalfAnnulus r (2*r)) (cutPoint R θ)).le_of_opNorm_le B₁ 1
    simpa [o₁] using this
  · have := (fderivWithin ℝ Q (complexHalfAnnulus r (2*r)) (cutPoint R θ)).le_of_opNorm_le B₁ Complex.I
    simpa [o₂] using this

/-! ### Full centres -/

/-- The gradient as a vector of the Euclidean plane. -/
def planeGrad (f : Plane → ℝ) (D : Set Plane) (y : Plane) : EuclideanSpace ℝ (Fin 2) :=
  !₂[(heightJet f D y).2.1,(heightJet f D y).2.2]

theorem pair_norm_le {p : Plane} {A : ℝ} (h : ‖p‖ ≤ A) : ‖(!₂[p.1,p.2] : EuclideanSpace ℝ (Fin 2))‖ ≤ 2*A := by
  obtain ⟨h₁,h₂⟩ := norm_prod_le_iff.mp h
  have A0 := (norm_nonneg p).trans h
  rw [Real.norm_eq_abs] at h₁ h₂
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_two]
  simp only [Real.norm_eq_abs,PiLp.toLp_apply,Matrix.cons_val_zero,Matrix.cons_val_one]
  nlinarith [pow_le_pow_left₀ (abs_nonneg _) h₁ 2,pow_le_pow_left₀ (abs_nonneg _) h₂ 2]

theorem flat_cut {R : ℝ} (hR : 0 < R) (θ : ℝ) : physicalRadiusFlatDisplacement (R • cutNormal θ) = R := by
  have : (R • cutNormal θ).1^2+(R • cutNormal θ).2^2 = R^2 := by
    simp only [cutNormal,Prod.smul_mk,smul_eq_mul]
    linear_combination R^2*Real.sin_sq_add_cos_sq θ
  unfold physicalRadiusFlatDisplacement
  rw [this,Real.sqrt_sq hR.le]

/-- The leading part of the full gap with its gradient on the cut. -/
theorem full_principal_deriv {a b c R : ℝ} (ha : 0 < a) (hR : 0 < R) (θ : ℝ) :
    ∃ G : Plane →L[ℝ] ℝ, HasFDerivAt (fullGapPrincipal a b c) G (R • cutNormal θ) ∧
      G (1,0) = a/R*Real.cos θ+b ∧ G (0,1) = a/R*Real.sin θ+c := by
  set x := R • cutNormal θ with hx
  have x₁ : x.1 = R*Real.cos θ := rfl
  have x₂ : x.2 = R*Real.sin θ := rfl
  have sq : x.1^2+x.2^2 = R^2 := by
    rw [x₁,x₂]
    linear_combination R^2*Real.sin_sq_add_cos_sq θ
  have d₁ : HasFDerivAt (fun y : Plane => y.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) x := hasFDerivAt_fst
  have d₂ : HasFDerivAt (fun y : Plane => y.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) x := hasFDerivAt_snd
  have l := ((d₁.pow 2).add (d₂.pow 2)).log (by change x.1^2+x.2^2 ≠ 0; rw [sq]; positivity)
  have D := ((l.const_mul (a/2)).const_add (a*Real.log (2/a))).add ((d₁.const_mul b).add (d₂.const_mul c))
  refine ⟨_,D.congr_of_eventuallyEq ?_,?_,?_⟩
  · have o : IsOpen {y : Plane | 0 < y.1^2+y.2^2} := isOpen_lt continuous_const (by fun_prop)
    filter_upwards [o.mem_nhds (show 0 < x.1^2+x.2^2 by rw [sq]; positivity)] with y hy
    have hy : 0 < y.1^2+y.2^2 := hy
    unfold fullGapPrincipal articleCatenoidLogTail physicalRadiusFlatDisplacement
    rw [Real.log_mul (by positivity) (Real.sqrt_pos.mpr hy).ne',Real.log_sqrt hy.le]
    simp
    ring
  · change a/2*((x.1^2+x.2^2)⁻¹*((2•x.1^(2-1))*1+(2•x.2^(2-1))*0))+(b*1+c*0) = _
    rw [sq,x₁]
    simp
    field_simp
  · change a/2*((x.1^2+x.2^2)⁻¹*((2•x.1^(2-1))*0+(2•x.2^(2-1))*1))+(b*0+c*1) = _
    rw [sq,x₂]
    simp
    field_simp

theorem tangentRing_near {r R : ℝ} (hr : 0 < r) (h₁ : r < R) (h₂ : R < 2*r) (θ : ℝ) :
    R • cutNormal θ ∈ tangentRing r ∧ tangentRing r =ᶠ[𝓝 (R • cutNormal θ)] univ := by
  have n := flat_cut (hr.trans h₁) θ
  refine ⟨⟨by rw [n]; exact h₁.le,by rw [n]; exact h₂.le⟩,?_⟩
  have o : IsOpen {x : Plane | r < physicalRadiusFlatDisplacement x ∧ physicalRadiusFlatDisplacement x < 2*r} :=
    (isOpen_lt continuous_const physicalRadiusFlatDisplacement_continuous).inter
      (isOpen_lt physicalRadiusFlatDisplacement_continuous continuous_const)
  filter_upwards [o.mem_nhds (show r < _ ∧ _ < 2*r by rw [n]; exact ⟨h₁,h₂⟩)] with x hx
  exact propext ⟨fun _ => trivial,fun _ => ⟨hx.1.le,hx.2.le⟩⟩

/-- **The trace of the full gap on the cut.** -/
theorem full_gap_trace {K τ a b c α R : ℝ} {v : Plane → ℝ} (hK : 0 ≤ K) (hτ : 0 < τ) (ha : 0 < a)
    (hv : fullGapEstimate K τ a b c α v) (hR₁ : 2*Real.sqrt τ ≤ R) (hR₂ : R ≤ 3*Real.sqrt τ) :
    ContinuousOn (fun θ => planeGrad v univ (R • cutNormal θ)) fullAngles ∧ ∀ θ ∈ fullAngles,
      DifferentiableAt ℝ v (R • cutNormal θ) ∧
      ‖planeGrad v univ (R • cutNormal θ)-((a/R) • circleNormal θ+!₂[b,c])‖ ≤ 2*(K*a*|Real.log τ|^2*R) := by
  have s0 := Real.sqrt_pos.mpr hτ
  set r := 2/3*R with hr
  have r0 : 0 < r := by linarith
  have R0 : 0 < R := by linarith
  obtain ⟨m,q⟩ := hv r ⟨by linarith,by linarith⟩
  set Q := fun z => v z-fullGapPrincipal a b c z with hQ
  have near (θ : ℝ) := tangentRing_near (R := R) r0 (by linarith) (by linarith) θ
  have ud := tangentRing_uniqueDiffOn r0
  have principal : ContDiffOn ℝ 1 (fullGapPrincipal a b c) (tangentRing r) := by
    intro z hz
    have z0 : 0 < physicalRadiusFlatDisplacement z := r0.trans_le hz.1
    have z1 : 0 < z.1^2+z.2^2 := Real.sqrt_pos.mp z0
    have h₁ : ContDiffAt ℝ 1 physicalRadiusFlatDisplacement z :=
      ContDiffAt.sqrt (by fun_prop) z1.ne'
    have h₂ : ContDiffAt ℝ 1 (fun z => Real.log (2/a*physicalRadiusFlatDisplacement z)) z :=
      (contDiffAt_const.mul h₁).log (by positivity)
    have h₃ : ContDiffAt ℝ 1 (fun z : Plane => b*z.1+c*z.2) z := by fun_prop
    exact ((contDiffAt_const.mul h₂).add h₃).contDiffWithinAt
  have smooth : ContDiffOn ℝ 1 v (tangentRing r) :=
    ((m.2.2.2.1.of_le (by norm_num)).add principal).congr fun z _ => by simp [Q]
  obtain ⟨c',J⟩ := ring_jet ud smooth (I := fullAngles) (D := univ) fun θ _ => near θ
  refine ⟨?_,fun θ h => ⟨differentiableWithinAt_univ.mp (J θ h).1,?_⟩⟩
  · have g : Continuous fun p : ℝ × Plane => (!₂[p.2.1,p.2.2] : EuclideanSpace ℝ (Fin 2)) := by fun_prop
    exact g.comp_continuousOn c'
  have hx := (near θ).1
  obtain ⟨-,b₁⟩ := first_jet ud (by norm_num) m hx
  obtain ⟨G,hG,g₁,g₂⟩ := full_principal_deriv (b := b) (c := c) ha R0 θ
  have dQ := ((m.2.2.2.1.differentiableOn (by norm_num)) _ hx).hasFDerivWithinAt
  have dv : HasFDerivWithinAt v (fderivWithin ℝ Q (tangentRing r) (R • cutNormal θ)+G) (tangentRing r) (R • cutNormal θ) :=
    (dQ.add hG.hasFDerivWithinAt).congr (fun z _ => by simp [Q]) (by simp [Q])
  have L2 : 0 ≤ K*a*|Real.log τ|^2 := by positivity
  have B₁ : ‖fderivWithin ℝ Q (tangentRing r) (R • cutNormal θ)‖ ≤ K*a*|Real.log τ|^2*R := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (show r ≤ R by linarith) L2)
    refine le_of_mul_le_mul_left ((b₁.trans q).trans (le_of_eq ?_)) r0
    ring
  refine le_trans (le_of_eq ?_) (pair_norm_le (jet_norm_le le_rfl B₁).2)
  congr 1
  unfold planeGrad
  rw [(J θ h).2.2]
  unfold heightJet
  rw [dv.fderivWithin (ud _ hx)]
  ext i
  fin_cases i
  · simp [g₁,circleNormal]
  · simp [g₂,circleNormal]

/-! ### The base inside the matching radius -/

/-- **The jets of the base on a cut** of radius at most the matching radius `ρ`. -/
theorem ball_trace {P : Plane → ℝ} {k : ℕ} {α ρ M R : ℝ} {D : Set Plane} {I : Set ℝ} (hk : 1 ≤ k)
    (hP : MemScaledHolder (ball (0:Plane) ρ) k α ρ P) (hM : scaledHolderNorm (ball (0:Plane) ρ) k α ρ P ≤ M*ρ^2) (hR : 0 ≤ R)
    (hRρ : R ≤ ρ) (h : ∀ θ ∈ I, ContDiffAt ℝ 1 P (R • cutNormal θ) ∧ UniqueDiffWithinAt ℝ D (R • cutNormal θ)) :
    ContinuousOn (fun θ => heightJet P D (R • cutNormal θ)) I ∧ ∀ θ ∈ I,
      |(heightJet P D (R • cutNormal θ)).1| ≤ M*ρ^2 ∧ ‖(heightJet P D (R • cutNormal θ)).2‖ ≤ M*ρ := by
  have ρ0 := hP.2.2.1
  have e (θ) (hθ : θ ∈ I) : heightJet P D (R • cutNormal θ) =
      (P (R • cutNormal θ),(fderiv ℝ P (R • cutNormal θ) (1,0),fderiv ℝ P (R • cutNormal θ) (0,1))) := by
    unfold heightJet
    rw [fderivWithin_eq_fderiv (h θ hθ).2 ((h θ hθ).1.differentiableAt one_ne_zero)]
  have cd (θ) (hθ : θ ∈ I) : ContinuousAt (fderiv ℝ P) (R • cutNormal θ) :=
    ((h θ hθ).1.fderiv_right (m := 0) (by norm_num)).continuousAt
  have cn : Continuous fun θ => R • cutNormal θ := cutNormal_continuous.const_smul R
  constructor
  · refine ContinuousOn.congr (fun θ hθ => ContinuousAt.continuousWithinAt ?_) e
    have c₁ : ContinuousAt (fun θ => fderiv ℝ P (R • cutNormal θ)) θ :=
      ContinuousAt.comp (f := fun θ => R • cutNormal θ) (cd θ hθ) cn.continuousAt
    exact (ContinuousAt.comp (f := fun θ => R • cutNormal θ) (h θ hθ).1.continuousAt cn.continuousAt).prodMk
      ((c₁.clm_apply continuousAt_const).prodMk (c₁.clm_apply continuousAt_const))
  · intro θ hθ
    have cl : R • cutNormal θ ∈ closure (ball (0:Plane) ρ) := by
      rw [closure_ball _ ρ0.ne',mem_closedBall_zero_iff,norm_smul,Real.norm_eq_abs,abs_of_nonneg hR]
      nlinarith [cutNormal_norm θ,norm_nonneg (cutNormal θ)]
    have b (y) (hy : y ∈ ball (0:Plane) ρ) : |P y| ≤ M*ρ^2 ∧ ‖fderiv ℝ P y‖ ≤ M*ρ := by
      obtain ⟨b₀,b₁⟩ := first_jet isOpen_ball.uniqueDiffOn hk hP hy
      rw [fderivWithin_of_isOpen isOpen_ball hy] at b₁
      exact ⟨b₀.trans hM,le_of_mul_le_mul_left ((b₁.trans hM).trans (le_of_eq (by ring))) ρ0⟩
    have c₀ : |P (R • cutNormal θ)| ≤ M*ρ^2 := ContinuousWithinAt.closure_le (f := fun y => |P y|) (g := fun _ => M*ρ^2)
      cl (h θ hθ).1.continuousAt.abs.continuousWithinAt continuousWithinAt_const fun y hy => (b y hy).1
    have c₁ : ‖fderiv ℝ P (R • cutNormal θ)‖ ≤ M*ρ := ContinuousWithinAt.closure_le (f := fun y => ‖fderiv ℝ P y‖)
      (g := fun _ => M*ρ) cl (cd θ hθ).norm.continuousWithinAt continuousWithinAt_const fun y hy => (b y hy).2
    refine jet_norm_le c₀ ?_
    rwa [fderivWithin_eq_fderiv (h θ hθ).2 ((h θ hθ).1.differentiableAt one_ne_zero)]

end SteklovLean.Realization.Flux
