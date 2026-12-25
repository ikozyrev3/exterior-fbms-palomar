module

public import SteklovLean.Realization.Flux.EndNormal
public import SteklovLean.Realization.Flux.GlobalHeight

@[expose] public section

/-!
# The sheets of the pregluings on the ends

`sheet_form`: over the annulus `X_c` the normal graph of `f = Bt + C + O(e^{-t})` has the form of an end with `ρ = κ/2` and the growth
`μ = κ + B`, `κ = c √(1-c²)`.
-/

noncomputable section
open Set Filter Topology Metric Function
open scoped ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace SteklovLean.Realization.Flux.EndDecay
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.InitialError
  SteklovLean.Realization.Finite.StackOuter SteklovLean.Realization.Finite.FreeBoundary FraserSargentProperEmbedding
local notation "Plane" => ℝ × ℝ
local notation "E3" => ExteriorAmbient

theorem dec_linear_exp {α δ : ℝ} (hδ : 0 ≤ δ) (hδ1 : δ < 1) (hα : 0 < α) (hα1 : α ≤ 1) (k : ℕ) :
    dec α k δ fun x : Plane => x.1*Real.exp (-(1*x.1)) := by
  have L (x : Plane) : HasFDerivAt (fun x : Plane => x.1*Real.exp (-(1*x.1)))
      ((Real.exp (-(1*x.1))-x.1*Real.exp (-(1*x.1))) • ContinuousLinearMap.fst ℝ ℝ ℝ) x := by
    have a : HasDerivAt (fun t : ℝ => t*Real.exp (-(1*t))) (Real.exp (-(1*x.1))-x.1*Real.exp (-(1*x.1))) x.1 := by
      refine ((hasDerivAt_id x.1).mul (((hasDerivAt_id x.1).const_mul 1).neg.exp)).congr_deriv ?_
      simp
      ring
    exact a.comp_hasFDerivAt x (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
  have b : dec₀ α δ fun x : Plane => x.1*Real.exp (-(1*x.1)) := by
    have key (t : ℝ) (ht : 0 ≤ t) : t*Real.exp (-(1*t)) ≤ (1-δ)⁻¹*Real.exp (-(δ*t)) := by
      have e : Real.exp (-(δ*t)) = Real.exp ((1-δ)*t)*Real.exp (-(1*t)) := by rw [← Real.exp_add]; congr 1; ring
      have p : 0 < 1-δ := by linarith
      have l : t ≤ (1-δ)⁻¹*Real.exp ((1-δ)*t) := by
        rw [← div_eq_inv_mul,le_div_iff₀ p]
        linarith [Real.add_one_le_exp ((1-δ)*t)]
      rw [e,← mul_assoc]
      exact mul_le_mul_of_nonneg_right l (Real.exp_pos _).le
    have key₂ (t : ℝ) (ht : 0 ≤ t) : Real.exp (-(1*t)) ≤ Real.exp (-(δ*t)) := Real.exp_le_exp.mpr (by nlinarith)
    refine dec₀_of_deriv hδ hα hα1 (C := 1+(1-δ)⁻¹) (T := 0) (fun x _ => (L x).differentiableAt) (fun x hx => ?_) fun x hx => ?_
    · rw [Real.norm_of_nonneg (by positivity)]
      linarith [key x.1 hx,Real.exp_pos (-(δ*x.1))]
    · rw [(L x).fderiv,norm_smul]
      refine (mul_le_of_le_one_right (norm_nonneg _) (ContinuousLinearMap.norm_fst_le ℝ ℝ ℝ)).trans ((norm_sub_le _ _).trans ?_)
      rw [Real.norm_of_nonneg (Real.exp_pos _).le,Real.norm_of_nonneg (by positivity)]
      linarith [key x.1 hx,key₂ x.1 hx]
  induction k with
  | zero => exact b
  | succ k ih =>
    refine ⟨b,⟨0,fun x _ => (L x).differentiableAt⟩,?_⟩
    have a := ((dec_exp zero_le_one hα hα1 k).mono hδ1.le).sub ih
    refine (a.clm (ContinuousLinearMap.toSpanSingleton ℝ (ContinuousLinearMap.fst ℝ ℝ ℝ))).congr (T := 0) fun x _ => ?_
    rw [(L x).fderiv]
    rfl

/-- `1/(1+e^{-2t}) - 1`. -/
def sigm (x : Plane) : ℝ := (1+Real.exp (-(2*x.1)))⁻¹-1

theorem dec_sigm {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) (k : ℕ) : dec α k 2 sigm := by
  have s : ContDiffAt ℝ ∞ (fun y : ℝ => (1+y)⁻¹-1) 0 :=
    ((contDiffAt_const.add contDiffAt_id).inv (by simp)).sub contDiffAt_const
  exact (dec_exp two_pos.le hα hα1 k).smooth hα two_pos s (by simp)

theorem cosh_inv (t θ : ℝ) : (Real.cosh t)⁻¹ = 2*Real.exp (-(1*t))*(1+sigm (t,θ)) := by
  have p : 0 < 1+Real.exp (-(2*t)) := by positivity
  unfold sigm
  rw [Real.cosh_eq,add_sub_cancel]
  have e : Real.exp t+Real.exp (-t) = Real.exp t*(1+Real.exp (-(2*t))) := by
    rw [mul_add,← Real.exp_add]; ring_nf
  rw [e,one_mul,Real.exp_neg t]
  field_simp

theorem tanh_eq (t θ : ℝ) : Real.tanh t = 1-2*Real.exp (-(1*t))*(Real.exp (-(1*t))*(1+sigm (t,θ))) := by
  have p : 0 < 1+Real.exp (-(2*t)) := by positivity
  have e : Real.exp (-(1*t))*Real.exp (-(1*t)) = Real.exp (-(2*t)) := by rw [← Real.exp_add]; ring_nf
  have c := cosh_inv t θ
  rw [Real.tanh_eq_sinh_div_cosh,div_eq_mul_inv,c,Real.sinh_eq]
  have e' : Real.exp t*Real.exp (-(1*t)) = 1 := by rw [← Real.exp_add]; simp
  have f : (1+Real.exp (-(2*t)))*(1+sigm (t,θ)) = 1 := by
    unfold sigm
    simp only [add_sub_cancel]
    exact mul_inv_cancel₀ p.ne'
  have g : Real.exp (-t) = Real.exp (-(1*t)) := by rw [one_mul]
  rw [g]
  linear_combination (1+sigm (t,θ))*e'+f+(1+sigm (t,θ))*e

theorem sheet_form {α δ : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) (hδ : 0 < δ) (hδ1 : δ < 1) {k : ℕ} {c B C T : ℝ} (hc : 0 < c) (hc1 : c < 1)
    {f : Plane → ℝ} (per : ∀ s θ, T ≤ s → f (s,θ+2*Real.pi) = f (s,θ)) (df : dec α k 1 fun x => f x-(B*x.1+C)) :
    ∃ q p, endForm α δ k (neckScale c/2) (neckScale c+B) (Real.sqrt (1-c^2)-neckScale c*Real.artanh c+C) (AnnulusGraph.sheet c f) T q p := by
  have κ0 := neckScale_pos hc hc1
  have ex := dec_exp zero_le_one hα hα1 k
  -- `f e^{-t}` decays
  have da : dec α k δ fun x : Plane => f x*Real.exp (-(1*x.1)) := by
    have a₁ := (dec_linear_exp hδ.le hδ1 hα hα1 k).clm (B • ContinuousLinearMap.id ℝ ℝ)
    have a₂ := (ex.mono hδ1.le).clm (C • ContinuousLinearMap.id ℝ ℝ)
    have a₃ := (df.bilin ex (ContinuousLinearMap.mul ℝ ℝ)).mono (show δ ≤ 1+1 by linarith)
    refine ((a₁.add a₂).add a₃).congr (T := 0) fun x _ => ?_
    simp
    ring
  have ds : dec α k 0 fun x => 1+sigm x := (dec_const hα k 1).add ((dec_sigm hα hα1 k).mono two_pos.le)
  have db : dec α k δ fun x : Plane => f x*Real.exp (-(1*x.1))*(Real.exp (-(1*x.1))*(1+sigm x)) :=
    (da.bilin (ex.bilin ds (ContinuousLinearMap.mul ℝ ℝ)) (ContinuousLinearMap.mul ℝ ℝ)).mono (by linarith)
  let b : Plane → ℝ := fun x => f x*Real.exp (-(1*x.1))*(Real.exp (-(1*x.1))*(1+sigm x))
  have pb (s θ : ℝ) (hs : T ≤ s) : b (s,θ+2*Real.pi) = b (s,θ) := by simp only [b,sigm,per s θ hs]
  refine ⟨fun x => ((Real.exp (-(2*x.1))-4/neckScale c*b x : ℝ) : ℂ),fun x => (f x-(B*x.1+C))-2*b x,?_,?_,?_,?_,?_,?_⟩
  · intro x _
    obtain ⟨t,θ⟩ := x
    have e₁ : Real.exp t*Real.exp (-(1*t)) = 1 := by rw [← Real.exp_add]; simp
    have e₂ : Real.exp t*Real.exp (-(2*t)) = Real.exp (-(1*t)) := by rw [← Real.exp_add]; ring_nf
    have r : neckScale c*Real.cosh t-f (t,θ)*(Real.cosh t)⁻¹ =
        neckScale c/2*Real.exp t*(1+(Real.exp (-(2*t))-4/neckScale c*b (t,θ))) := by
      rw [cosh_inv t θ,Real.cosh_eq,show Real.exp (-t) = Real.exp (-(1*t)) by rw [one_mul]]
      have hb : b (t,θ) = f (t,θ)*Real.exp (-(1*t))*(Real.exp (-(1*t))*(1+sigm (t,θ))) := rfl
      rw [hb]
      clear_value b
      generalize Real.exp (-(1*t)) = E at e₁ e₂ ⊢
      generalize Real.exp (-(2*t)) = F at e₂ ⊢
      generalize Real.exp t = G at e₁ e₂ ⊢
      field_simp
      linear_combination -(neckScale c)*e₂+4*f (t,θ)*E*(1+sigm (t,θ))*e₁
    have h : hor (AnnulusGraph.sheet c f (t,θ)) = ((neckScale c*Real.cosh t-f (t,θ)*(Real.cosh t)⁻¹ : ℝ) : ℂ)*Complex.exp (θ*Complex.I) := by
      refine Complex.ext ?_ ?_
      · rw [Complex.re_ofReal_mul,Complex.exp_ofReal_mul_I_re]
        simp [hor,AnnulusGraph.sheet,AnnulusGraph.graph,annulusPosition,annulusCoordinates,annulusNormal,annulusRadius]
        ring
      · rw [Complex.im_ofReal_mul,Complex.exp_ofReal_mul_I_im]
        simp [hor,AnnulusGraph.sheet,AnnulusGraph.graph,annulusPosition,annulusCoordinates,annulusNormal,annulusRadius]
        ring
    rw [h,r,polar_eq]
    push_cast
    ring
  · intro x _
    obtain ⟨t,θ⟩ := x
    have h : AnnulusGraph.sheet c f (t,θ) 2 = annulusHeight c t+f (t,θ)*Real.tanh t := by
      simp [AnnulusGraph.sheet,AnnulusGraph.graph,annulusPosition,annulusCoordinates,annulusNormal]
    rw [h,tanh_eq t θ]
    simp only [annulusHeight,b]
    ring
  · intro s θ hs
    simp only [pb s θ hs]
  · intro s θ hs
    simp only [pb s θ hs,per s θ hs]
  · refine dec.ofReal ?_
    exact (((dec_exp two_pos.le hα hα1 k).mono (by linarith)).sub (db.clm ((4/neckScale c) • ContinuousLinearMap.id ℝ ℝ))).congr (T := 0) fun x _ => by simp [b]
  · exact ((df.mono hδ1.le).sub (db.clm ((2:ℝ) • ContinuousLinearMap.id ℝ ℝ))).congr (T := 0) fun x _ => by simp [b]

/-! ### The ends of a surface which contains the end of a sheet -/

/-- A normal vector of `M` is orthogonal to every map into `M`. -/
theorem normal_orthogonal {M : Set E3} {Φ : Plane → E3} {x : Plane} (d : DifferentiableAt ℝ Φ x) (m : ∀ᶠ y in 𝓝 x, Φ y ∈ M) {v : E3}
    (h : BridgeScale.normalAt M (Φ x) v) (e : Plane) : ⟪fderiv ℝ Φ x e,v⟫ = 0 := by
  have t : Tendsto Φ (𝓝 x) (𝓝[M] (Φ x)) := tendsto_nhdsWithin_iff.mpr ⟨d.continuousAt,m⟩
  have l : HasDerivAt (fun s : ℝ => x+s • e) e 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const e).const_add x
  have l0 : Tendsto (fun s : ℝ => x+s • e) (𝓝 0) (𝓝 x) := by simpa using l.continuousAt.tendsto
  have g : HasDerivAt (fun s : ℝ => Φ (x+s • e)) (fderiv ℝ Φ x e) 0 := by
    have d' : HasFDerivAt Φ (fderiv ℝ Φ x) (x+(0:ℝ) • e) := by simpa using d.hasFDerivAt
    exact d'.comp_hasDerivAt (0:ℝ) l
  have o : (fun s : ℝ => ⟪Φ (x+s • e)-Φ x,v⟫) =o[𝓝 0] fun s : ℝ => Φ (x+s • e)-Φ x := h.comp_tendsto (t.comp l0)
  have b : (fun s : ℝ => Φ (x+s • e)-Φ x) =O[𝓝 0] fun s : ℝ => s := by
    simpa using g.hasFDerivAt.isBigO_sub
  have g' : HasDerivAt (fun s : ℝ => ⟪Φ (x+s • e)-Φ x,v⟫) ⟪fderiv ℝ Φ x e,v⟫ 0 := by
    simpa using (g.sub_const (Φ x)).inner ℝ (hasDerivAt_const (0:ℝ) v)
  have z : HasDerivAt (fun s : ℝ => ⟪Φ (x+s • e)-Φ x,v⟫) 0 0 := by
    rw [hasDerivAt_iff_isLittleO]
    simpa using o.trans_isBigO b
  exact g'.unique z

theorem annulusNormal_norm (t θ : ℝ) : ‖annulusNormal t θ‖ = 1 := by
  have h := annulusNormal_unit t θ
  rw [real_inner_self_eq_norm_sq] at h
  nlinarith [norm_nonneg (annulusNormal t θ)]

theorem annulus_far {c : ℝ} (hc : 0 < c) (hc1 : c < 1) (K : ℝ) : ∃ T, ∀ x : Plane, T ≤ x.1 → K*(1+x.1) < ‖annulusPosition c x.1 x.2‖ := by
  have κ0 := neckScale_pos hc hc1
  have l : Tendsto (fun t : ℝ => t^2/Real.exp t) atTop (𝓝 0) := by
    simpa [Real.exp_neg,div_eq_mul_inv] using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2
  obtain ⟨T,h⟩ := eventually_atTop.mp ((l.eventually_lt_const (show 0 < neckScale c/(4*(|K|+1)) by positivity)).and (eventually_ge_atTop 1))
  refine ⟨T,fun x hx => ?_⟩
  obtain ⟨h₁,h₂⟩ := h x.1 hx
  have e0 := Real.exp_pos x.1
  rw [div_lt_iff₀ e0] at h₁
  have r : annulusRadius c x.1 ≤ ‖annulusPosition c x.1 x.2‖ := by
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [StackOuter.position_norm_sq]
    exact le_add_of_nonneg_right (sq_nonneg _)
  have ch : Real.exp x.1/2 ≤ Real.cosh x.1 := by rw [Real.cosh_eq]; linarith [Real.exp_pos (-x.1)]
  have r' : neckScale c*(Real.exp x.1/2) ≤ annulusRadius c x.1 := mul_le_mul_of_nonneg_left ch κ0.le
  have k0 : 0 < |K|+1 := by positivity
  have h₃ : 4*(|K|+1)*x.1^2 < neckScale c*Real.exp x.1 := by
    have := mul_lt_mul_of_pos_left h₁ (show 0 < 4*(|K|+1) by positivity)
    refine this.trans_eq ?_
    field_simp
  have h₄ : K*(1+x.1) ≤ (|K|+1)*(2*x.1^2) := by
    have a := le_abs_self K
    have b : 1+x.1 ≤ 2*x.1^2 := by nlinarith
    calc K*(1+x.1) ≤ (|K|+1)*(1+x.1) := by nlinarith
      _ ≤ _ := mul_le_mul_of_nonneg_left b k0.le
  linarith

/-- On an end the sheet is the Euclidean normal graph of its field. -/
theorem outer_eq {c T₁ K : ℝ} (hc : 0 < c) (hc1 : c < 1) {u : HalfCylinder (Real.artanh c) → ℝ} {f : Plane → ℝ} (hT : Real.artanh c ≤ T₁)
    (hf : ∀ x : Plane, T₁ ≤ x.1 → u (cylinderPoint (Real.artanh c) x) = f x) (gr : ∀ x : Plane, T₁ ≤ x.1 → |f x| ≤ K*(1+x.1)) :
    ∃ T, T₁ ≤ T ∧ ∀ x : Plane, T ≤ x.1 → outerSheet c u (cylinderPoint (Real.artanh c) x) = AnnulusGraph.sheet c f x := by
  obtain ⟨T₂,far⟩ := annulus_far hc hc1 (3+2*K)
  refine ⟨max (max T₁ 0) T₂,(le_max_left _ _).trans (le_max_left _ _),fun x hx => ?_⟩
  have h₁ : T₁ ≤ x.1 := ((le_max_left _ _).trans (le_max_left _ _)).trans hx
  have h₀ : 0 ≤ x.1 := ((le_max_right _ _).trans (le_max_left _ _)).trans hx
  have h₂ := far x ((le_max_right _ _).trans hx)
  have g := gr x h₁
  have e := cylinderPoint_eq (y := x) (hT.trans h₁)
  have P : annulusCylinderPosition c (cylinderPoint (Real.artanh c) x) = annulusPosition c x.1 x.2 := by
    rw [e]; exact annulusCylinderPosition_coe c _ _
  have N : articleAnnulusCylinderNormal c (cylinderPoint (Real.artanh c) x) = annulusNormal x.1 x.2 := by
    rw [e]; exact articleAnnulusCylinderNormal_coe _ _
  change AnnulusGraph.endpoint ((annulusCylinderPosition c (cylinderPoint (Real.artanh c) x),
    articleAnnulusCylinderNormal c (cylinderPoint (Real.artanh c) x)),u (cylinderPoint (Real.artanh c) x)) = _
  rw [P,N,hf x h₁,(AnnulusGraph.relative_flat (by rw [annulusNormal_norm,mul_one]; nlinarith)).1]
  rfl

/-- Far away the auxiliary graph is the Euclidean normal graph. -/
theorem graphOver_flat {M : Set E3} {ν : E3 → E3} (hν : unitNormalOn M ν) {η : ℝ} {W : Set (E3 × E3)} {β : (E3 × E3) × ℝ → E3 × E3}
    (hW : normalPhases M W) (fl : auxiliaryFlow η W β) {w : E3 → ℝ} {X : E3} (hX : X ∈ M) (far : 5 ≤ ‖X‖) (h₁ : |w X| < η)
    (h₂ : |w X| < 1/32) : graphOver β ν w X = X+w X • ν X := by
  have F₁ : auxiliaryFlow (1/32) articleSectionTwoAuxiliaryOuterPhaseDomain articleSectionTwoAuxiliaryAmbientStraightPhaseFlow :=
    ⟨by norm_num,articleSectionTwoAuxiliaryOuterPhaseDomain_isOpen,
      fun z _ => by simp [articleSectionTwoAuxiliaryAmbientStraightPhaseFlow],
      articleSectionTwoAuxiliaryAmbientStraightPhaseFlow_exact_on_outerDomain⟩
  have o : articleSectionTwoAuxiliaryAmbientOmega X = 1 :=
    articleSectionTwoAuxiliaryAmbientOmegaProfile_eq_one_of_three_le (by linarith)
  obtain ⟨n₁,n₂⟩ := hν.2 X hX
  have m := hW X hX (ν X) n₂ n₁
  unfold graphOver
  rw [o,inv_one,one_smul] at m ⊢
  have dom : (X,ν X) ∈ articleSectionTwoAuxiliaryOuterPhaseDomain := by
    refine ⟨show 13/4 < ‖X‖ by linarith,?_⟩
    change ‖ν X‖ < 3/2*‖X‖
    rw [n₁]
    linarith
  have := (fl.agree F₁ m dom h₁ h₂).self_of_nhds
  simp only at this
  rw [this]
  rfl

theorem endForm.mono {α δ : ℝ} {k : ℕ} {ρ μ ζ T T' : ℝ} {Φ : Plane → E3} {q : Plane → ℂ} {p : Plane → ℝ}
    (h : endForm α δ k ρ μ ζ Φ T q p) (hT : T ≤ T') : endForm α δ k ρ μ ζ Φ T' q p :=
  ⟨fun x hx => h.horizontal x (hT.trans hx),fun x hx => h.height x (hT.trans hx),fun s θ hs => h.perq s θ (hT.trans hs),
    fun s θ hs => h.perp s θ (hT.trans hs),h.decq,h.decp⟩


/-- The end of the graph of the height `w` over a sheet. -/
def endMap (c : ℝ) (u : HalfCylinder (Real.artanh c) → ℝ) (β : (E3 × E3) × ℝ → E3 × E3) (ν : E3 → E3) (w : E3 → ℝ) (x : Plane) : E3 :=
  graphOver β ν w (outerSheet c u (cylinderPoint (Real.artanh c) x))


theorem endForm.contDiffAt {α δ : ℝ} (hα : 0 < α) {k : ℕ} {ρ μ ζ : ℝ} {Φ : Plane → E3} {T : ℝ} {q : Plane → ℂ} {p : Plane → ℝ}
    (h : endForm α δ k ρ μ ζ Φ T q p) : ∃ T', ∀ x : Plane, T' ≤ x.1 → ContDiffAt ℝ k Φ x := by
  obtain ⟨T₁,c₁⟩ := h.decq.contDiffAt hα
  obtain ⟨T₂,c₂⟩ := h.decp.contDiffAt hα
  refine ⟨max (T+1) (max T₁ T₂),fun x hx => ?_⟩
  obtain ⟨h₀,h₁⟩ := max_le_iff.mp hx
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp h₁
  have p₁ : ContDiffAt ℝ k polar x := by
    have a₁ : ContDiff ℝ k fun x : Plane => (x.1 : ℂ) := Complex.ofRealCLM.contDiff.comp contDiff_fst
    have a₂ : ContDiff ℝ k fun x : Plane => (x.2 : ℂ) := Complex.ofRealCLM.contDiff.comp contDiff_snd
    exact (a₁.add (a₂.mul contDiff_const)).cexp.contDiffAt
  have a : ContDiffAt ℝ k (fun x : Plane => (ρ*polar x*(1+q x),μ*x.1+ζ+p x)) x :=
    ((contDiffAt_const.mul p₁).mul (contDiffAt_const.add (c₁ x h₁))).prodMk
      (((contDiffAt_const.mul contDiffAt_fst).add contDiffAt_const).add (c₂ x h₂))
  refine (liftL.contDiff.contDiffAt.comp x a).congr_of_eventuallyEq ?_
  filter_upwards [half_nhds h₀] with y hy
  change Φ y = lift _ _
  rw [← lift_hor (Φ y),h.horizontal y hy,h.height y hy]

theorem endForm.congr {α δ : ℝ} {k : ℕ} {ρ μ ζ T : ℝ} {Φ Φ' : Plane → E3} {q : Plane → ℂ} {p : Plane → ℝ}
    (h : endForm α δ k ρ μ ζ Φ T q p) (e : ∀ x : Plane, T ≤ x.1 → Φ' x = Φ x) : endForm α δ k ρ μ ζ Φ' T q p :=
  ⟨fun x hx => by rw [e x hx]; exact h.horizontal x hx,fun x hx => by rw [e x hx]; exact h.height x hx,h.perq,h.perp,h.decq,h.decp⟩

/-- **The form of an end** under a height with the form of the paper on the end. -/
theorem surface_form {α δ : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) (hδ : 0 < δ) (hδ1 : δ < 1) {k : ℕ} {c : ℝ} (hc : 0 < c) (hc1 : c < 1)
    {u : HalfCylinder (Real.artanh c) → ℝ} {f : Plane → ℝ} {B C K T₁ : ℝ} (hT : Real.artanh c ≤ T₁)
    (hf : ∀ x : Plane, T₁ ≤ x.1 → u (cylinderPoint (Real.artanh c) x) = f x) (gr : ∀ x : Plane, T₁ ≤ x.1 → |f x| ≤ K*(1+x.1))
    (per : ∀ s θ, T₁ ≤ s → f (s,θ+2*Real.pi) = f (s,θ)) (df : dec α (k+2) 1 fun x => f x-(B*x.1+C))
    {M : Set E3} (hM : ∀ x : Plane, T₁ ≤ x.1 → outerSheet c u (cylinderPoint (Real.artanh c) x) ∈ M) {ν : E3 → E3} (hν : unitNormalOn M ν)
    {η : ℝ} {W : Set (E3 × E3)} {β : (E3 × E3) × ℝ → E3 × E3} (hW : normalPhases M W) (fl : auxiliaryFlow η W β)
    {w : E3 → ℝ} (hw : ∀ X ∈ M, |w X| < η ∧ |w X| < 1/32) {w₀ : ℝ}
    (dw : dec α (k+1) δ fun x => w (outerSheet c u (cylinderPoint (Real.artanh c) x))-w₀) :
    ∃ (ζ T₂ : ℝ) (q : Plane → ℂ) (p : Plane → ℝ), endForm α δ (k+1) (neckScale c/2) (neckScale c+B) ζ (endMap c u β ν w) T₂ q p := by
  have κ0 := neckScale_pos hc hc1
  obtain ⟨T₂,hT₂,eq⟩ := outer_eq hc hc1 hT hf gr
  obtain ⟨T₃,far⟩ := annulus_far hc hc1 (5+K)
  obtain ⟨q,p,form₀⟩ := sheet_form hα hα1 hδ hδ1 hc hc1 per df
  obtain ⟨T₄,-,der⟩ := form₀.derivative
  let Φ := AnnulusGraph.sheet c f
  let Ta := max (max (T₂+1) T₃) (max T₄ 0)
  have a₂ : T₂+1 ≤ Ta := (le_max_left _ _).trans (le_max_left _ _)
  have a₃ : T₃ ≤ Ta := (le_max_right _ _).trans (le_max_left _ _)
  have a₄ : T₄ ≤ Ta := (le_max_left _ _).trans (le_max_right _ _)
  have a₀ : 0 ≤ Ta := (le_max_right _ _).trans (le_max_right _ _)
  have eq (x : Plane) (hx : T₂ ≤ x.1) : outerSheet c u (cylinderPoint (Real.artanh c) x) = Φ x := eq x hx
  have mem (x : Plane) (hx : T₂ ≤ x.1) : Φ x ∈ M := by
    rw [← eq x hx]
    exact hM x (hT₂.trans hx)
  have dΦ (x : Plane) (hx : Ta ≤ x.1) : DifferentiableAt ℝ Φ x := by
    obtain ⟨-,-,L,hL,-⟩ := der x (a₄.trans hx)
    exact hL.differentiableAt
  have form := form₀.mono (T' := Ta) (by linarith)
  have cN : ContinuousOn (ν ∘ Φ) {x : Plane | Ta ≤ x.1} :=
    hν.1.comp (fun x hx => (dΦ x hx).continuousAt.continuousWithinAt) fun x hx => mem x (by linarith [show Ta ≤ x.1 from hx])
  have hN (x : Plane) (hx : Ta ≤ x.1) : ‖(ν ∘ Φ) x‖ = 1 ∧ ∀ v, ⟪fderiv ℝ Φ x v,(ν ∘ Φ) x⟫ = 0 := by
    obtain ⟨n₁,n₂⟩ := hν.2 (Φ x) (mem x (by linarith))
    refine ⟨n₁,normal_orthogonal (dΦ x hx) ?_ n₂⟩
    filter_upwards [half_nhds (T := T₂) (a₂.trans hx)] with y hy using mem y hy
  have pΦ (s θ : ℝ) (hs : T₂ ≤ s) : Φ (s,θ+2*Real.pi) = Φ (s,θ) := by
    rw [← eq (s,θ+2*Real.pi) hs,← eq (s,θ) hs]
    unfold cylinderPoint
    rw [AddCircle.coe_add_period]
  have dw' : dec α (k+1) δ fun x => (w ∘ Φ) x-w₀ := dw.congr (T := T₂) fun x hx => by rw [eq x hx]; rfl
  obtain ⟨σ,-,T₅,q',p',hT₅,form'⟩ := form.normal_graph hα hα1 hδ hδ1.le (by positivity) cN hN dw' fun s θ hs => by
    simp only [comp_apply,pΦ s θ (by linarith)]
  have e (x : Plane) (hx' : Ta ≤ x.1) : endMap c u β ν w x = Φ x+(w ∘ Φ) x • (ν ∘ Φ) x := by
    have big : 5 ≤ ‖Φ x‖ := by
      have b := far x (a₃.trans hx')
      have b' := gr x (by linarith)
      have t : ‖annulusPosition c x.1 x.2‖ ≤ ‖Φ x‖+|f x| := by
        have : annulusPosition c x.1 x.2 = Φ x-f x • annulusNormal x.1 x.2 := by
          simp [Φ,AnnulusGraph.sheet,AnnulusGraph.graph]
        rw [this]
        refine (norm_sub_le _ _).trans_eq ?_
        rw [norm_smul,annulusNormal_norm,mul_one,Real.norm_eq_abs]
      nlinarith
    have m := mem x (by linarith)
    unfold endMap
    rw [eq x (by linarith)]
    exact graphOver_flat hν hW fl m big (hw _ m).1 (hw _ m).2
  exact ⟨_,T₅,q',p',form'.congr fun x hx => e x (hT₅.trans hx)⟩


end SteklovLean.Realization.Flux.EndDecay
