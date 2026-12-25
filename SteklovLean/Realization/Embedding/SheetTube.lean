module

public import SteklovLean.Realization.Embedding.FamilyTube
public import SteklovLean.Realization.Finite.ArticleTubeImmersion

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! The tube condition on an outer sheet, uniformly up to infinity. At the point `t₁` lengths are
divided by `λ(t₁)`. On a compact part this is a compact family. Far out the auxiliary metric is
Euclidean and the scaled map depends only on `(tanh t₁, sech t₁)`, again a compact family. -/
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace SteklovLean.Realization.Embedding
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.BridgeScale
open SteklovLean.Realization.Finite.AnnulusGraph

private abbrev Plane := ℝ × ℝ
private abbrev E := ExteriorAmbient

/-- The tube with the annulus parameter as parameter of the family. -/
def nearFamily (z : ℝ × (Plane × ℝ)) : E := endpoint (normalPhase z.1 z.2.1,z.2.2)

theorem nearFamily_regular {c t : ℝ} (hc : 0 < c) (hc1 : c < 1) (ht : Real.artanh c ≤ t) (θ : ℝ) :
    ContDiffAt ℝ 2 nearFamily (c,((t,θ),0)) ∧
      Function.Injective ((fderiv ℝ nearFamily (c,((t,θ),0))).comp (graphLift ℝ 0)) := by
  have sm : ContDiffAt ℝ 2 nearFamily (c,((t,θ),0)) :=
    (contDiffAt_snd.comp _ (parameterTube_local hc hc1 ht θ).1).of_le (by simp)
  refine ⟨sm,?_⟩
  obtain ⟨_,inj⟩ := tubeRegular_zero hc hc1 ht θ
  have h₁ : HasFDerivAt (fun z : Plane × ℝ => (c,z))
      ((0 : Plane × ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ (Plane × ℝ))) ((t,θ),0) :=
    (hasFDerivAt_const c _).prodMk (hasFDerivAt_id _)
  have h₂ : HasFDerivAt nearFamily (fderiv ℝ nearFamily (c,((t,θ),0))) (c,((t,θ),0)) :=
    (sm.differentiableAt (by simp)).hasFDerivAt
  have h₃ := (h₂.comp ((t,θ),(0:ℝ)) h₁).fderiv
  change fderiv ℝ (tubeMap c) ((t,θ),0) = _ at h₃
  rw [h₃] at inj
  intro x y h
  have := inj (a₁ := (x,(0:ℝ))) (a₂ := (y,(0:ℝ))) h
  exact congrArg Prod.fst this

/-- The scaled Euclidean tube far out; the parameter is `(tanh t₁, sech t₁)`. -/
def farFamily (z : Plane × (Plane × ℝ)) : E :=
  let A := Real.cosh z.2.1.1+z.1.1*Real.sinh z.2.1.1
  WithLp.toLp 2 ![(A-z.2.2*(z.1.2/A))*Real.cos z.2.1.2,(A-z.2.2*(z.1.2/A))*Real.sin z.2.1.2,
    z.1.2*z.2.1.1+z.2.2*((z.1.1*Real.cosh z.2.1.1+Real.sinh z.2.1.1)/A)]

theorem hasDerivAt_ambient {g : ℝ → E} {v : E} {x : ℝ}
    (h : ∀ i, HasDerivAt (fun s => (g s).ofLp i) (v.ofLp i) x) : HasDerivAt g v x :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt
    x (hasDerivAt_pi.mpr h)

theorem farFamily_regular {T σ : ℝ} (hT : T^2+σ^2 = 1) (θ : ℝ) :
    ContDiffAt ℝ 2 farFamily ((T,σ),((0,θ),0)) ∧
      Function.Injective ((fderiv ℝ farFamily ((T,σ),((0,θ),0))).comp (graphLift Plane 0)) := by
  let z₀ : Plane × (Plane × ℝ) := ((T,σ),((0,θ),0))
  have A0 : Real.cosh z₀.2.1.1+z₀.1.1*Real.sinh z₀.2.1.1 ≠ 0 := by simp [z₀]
  have sm : ContDiffAt ℝ 2 farFamily z₀ := by
    apply (contDiffAt_piLp 2).2
    intro i
    fin_cases i <;> simp [farFamily] <;> fun_prop (disch := exact A0)
  refine ⟨sm,?_⟩
  let D := fderiv ℝ farFamily z₀
  have hD : HasFDerivAt farFamily D z₀ := (sm.differentiableAt (by simp)).hasFDerivAt
  have dt : D (0,((1,0),0)) = WithLp.toLp 2 ![T*Real.cos θ,T*Real.sin θ,σ] := by
    have hp : HasDerivAt (fun s : ℝ => (((T,σ),((s,θ),0)) : Plane × (Plane × ℝ))) (0,((1,0),0)) 0 :=
      (hasDerivAt_const _ _).prodMk (((hasDerivAt_id' 0).prodMk
        (hasDerivAt_const _ _)).prodMk (hasDerivAt_const _ _))
    refine (hD.comp_hasDerivAt (f := fun s : ℝ => (((T,σ),((s,θ),0)) : Plane × (Plane × ℝ))) 0 hp).unique ?_
    have hA : HasDerivAt (fun s : ℝ => Real.cosh s+T*Real.sinh s) T 0 :=
      ((Real.hasDerivAt_cosh 0).add ((Real.hasDerivAt_sinh 0).const_mul T)).congr_deriv (by simp)
    refine hasDerivAt_ambient fun i => ?_
    fin_cases i
    · simpa [farFamily] using hA.mul_const (Real.cos θ)
    · simpa [farFamily] using hA.mul_const (Real.sin θ)
    · simpa [farFamily] using (hasDerivAt_id (0:ℝ)).const_mul σ
  have da : D (0,((0,1),0)) = WithLp.toLp 2 ![-Real.sin θ,Real.cos θ,0] := by
    have hp : HasDerivAt (fun s : ℝ => (((T,σ),((0,s),0)) : Plane × (Plane × ℝ))) (0,((0,1),0)) θ :=
      (hasDerivAt_const _ _).prodMk (((hasDerivAt_const _ _).prodMk
        (hasDerivAt_id' θ)).prodMk (hasDerivAt_const _ _))
    refine (hD.comp_hasDerivAt (f := fun s : ℝ => (((T,σ),((0,s),0)) : Plane × (Plane × ℝ))) θ hp).unique ?_
    refine hasDerivAt_ambient fun i => ?_
    fin_cases i
    · simpa [farFamily] using Real.hasDerivAt_cos θ
    · simpa [farFamily] using Real.hasDerivAt_sin θ
    · simpa [farFamily] using hasDerivAt_const θ (0:ℝ)
  refine (injective_iff_map_eq_zero _).mpr ?_
  rintro ⟨x,y⟩ h
  change D (0,((x,y),0)) = 0 at h
  rw [show ((0,((x,y),0)) : Plane × (Plane × ℝ)) = x • (0,((1,0),0))+y • (0,((0,1),0)) by ext <;> simp,
    map_add,map_smul,map_smul,dt,da] at h
  have e₀ := congrArg (fun v : E => v.ofLp 0) h
  have e₁ := congrArg (fun v : E => v.ofLp 1) h
  have e₂ := congrArg (fun v : E => v.ofLp 2) h
  simp at e₀ e₁ e₂
  have cs := Real.sin_sq_add_cos_sq θ
  have y0 : y = 0 := by linear_combination (-Real.sin θ)*e₀+Real.cos θ*e₁-y*cs
  have xT : x*T = 0 := by linear_combination Real.cos θ*e₀+Real.sin θ*e₁-x*T*cs
  have xσ : x*σ = 0 := by
    rcases e₂ with e | e <;> simp [e]
  have x0 : x = 0 := by linear_combination T*xT+σ*xσ-x*hT
  rw [x0,y0]; rfl

/-- A positive factor and a translation. -/
theorem tubeCondition.scale {κ s : ℝ} {P Q N M : E} (h : tubeCondition κ P Q N M) (hs : 0 < s)
    (p : E) : tubeCondition (κ/s) (p+s • P) (p+s • Q) N M := by
  unfold tubeCondition at h ⊢
  rw [add_sub_add_left_eq_sub,add_sub_add_left_eq_sub,← smul_sub,← smul_sub,norm_smul,
    Real.norm_of_nonneg hs.le,real_inner_smul_left,abs_mul,abs_of_pos hs]
  refine ⟨(mul_le_mul_of_nonneg_left h.1 hs.le).trans (le_of_eq (by field_simp)),
    h.2.trans (le_of_eq (by field_simp))⟩

theorem unitCross_smul {s : ℝ} (hs : 0 < s) (D : Plane →L[ℝ] E) : unitCross (s • D) = unitCross D := by
  have e : crossOf (s • D) = s^2 • crossOf D := by
    ext i
    fin_cases i <;> simp [crossOf,articleAmbientCross,cross_apply] <;> ring
  unfold unitCross
  rw [e,norm_smul,Real.norm_of_nonneg (by positivity),smul_smul,mul_inv,mul_assoc,mul_comm (‖crossOf D‖⁻¹),
    ← mul_assoc,inv_mul_cancel₀ (by positivity),one_mul]

/-- Far out the Euclidean normal graph is the scaled family. -/
theorem far_identity {c : ℝ} (t h θ v : ℝ) :
    annulusPosition c (t+h) θ+(annulusRadius c t*v) • annulusNormal (t+h) θ =
      EuclideanSpace.single 2 (annulusHeight c t)+annulusRadius c t •
        farFamily ((Real.tanh t,(Real.cosh t)⁻¹),((h,θ),v)) := by
  have C0 := Real.cosh_pos t
  have C1 := Real.cosh_pos (t+h)
  have eA : Real.cosh h+Real.tanh t*Real.sinh h = Real.cosh (t+h)/Real.cosh t := by
    rw [Real.cosh_add,Real.tanh_eq_sinh_div_cosh]; field_simp
  have eB : Real.tanh t*Real.cosh h+Real.sinh h = Real.sinh (t+h)/Real.cosh t := by
    rw [Real.sinh_add,Real.tanh_eq_sinh_div_cosh]; field_simp
  ext i
  fin_cases i
  · simp [farFamily,annulusPosition,annulusCoordinates,annulusNormal,annulusRadius,eA]
    field_simp; try ring
  · simp [farFamily,annulusPosition,annulusCoordinates,annulusNormal,annulusRadius,eA]
    field_simp; try ring
  · simp [farFamily,annulusPosition,annulusCoordinates,annulusNormal,annulusRadius,annulusHeight,eA,eB,
      Real.tanh_eq_sinh_div_cosh (t+h)]
    field_simp; try ring

theorem radius_near {c t h : ℝ} (hc : 0 < c) (hc1 : c < 1) (hh : |h| ≤ 1) :
    annulusRadius c t/3 ≤ annulusRadius c (t+h) := by
  have e : Real.exp (-|h|)*Real.cosh t ≤ Real.cosh (t+h) := by
    have h₁ : Real.exp t*Real.exp (-|h|) ≤ Real.exp (t+h) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith [neg_abs_le h])
    have h₂ : Real.exp (-t)*Real.exp (-|h|) ≤ Real.exp (-(t+h)) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith [le_abs_self h])
    rw [Real.cosh_eq,Real.cosh_eq]; linarith
  have e3 : 1/3 ≤ Real.exp (-|h|) := by
    have h₁ : Real.exp (-1) ≤ Real.exp (-|h|) := Real.exp_le_exp.mpr (by linarith)
    have h₂ : 1/3 ≤ Real.exp (-1) := by
      rw [Real.exp_neg,one_div]
      exact inv_anti₀ (Real.exp_pos _) (by linarith [Real.exp_one_lt_d9])
    linarith
  have n0 := neckScale_pos hc hc1
  have C0 := Real.cosh_pos t
  unfold annulusRadius
  have h₁ := mul_le_mul_of_nonneg_right e3 C0.le
  have h₂ := mul_le_mul_of_nonneg_left (h₁.trans e) n0.le
  linarith

theorem radius_le_position {c : ℝ} (t θ : ℝ) :
    annulusRadius c t ≤ ‖annulusPosition c t θ‖ := by
  refine abs_le_of_sq_le_sq' ?_ (norm_nonneg _) |>.2
  rw [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_three]
  simp only [annulusPosition,annulusCoordinates]
  simp
  nlinarith [Real.sin_sq_add_cos_sq θ,sq_nonneg (annulusHeight c t)]

/-- **The tube condition on an outer sheet.** `f` is the initial speed of the auxiliary geodesic; its
size, slope and second derivative are measured in the unit `λ(t₁)`. The constants depend on nothing;
the ends and the boundary `t = artanh c` are included. -/
theorem sheet_tube : ∃ δ m C : ℝ, 0 < δ ∧ 0 < m ∧ 0 < C ∧ ∀ {c : ℝ}, 1/2 ≤ c → c ≤ 4/5 →
    ∀ {t₁ θ₁ : ℝ}, Real.artanh c ≤ t₁ → |θ₁| ≤ Real.pi →
    ∀ {T : Set Plane} {f : Plane → ℝ} {l : Plane → Plane →L[ℝ] ℝ} {Λ : ℝ}, Convex ℝ T → 0 ≤ Λ →
      T ⊆ ball (t₁,θ₁) δ → (∀ x ∈ T, HasFDerivWithinAt f (l x) T x) →
      (∀ x ∈ T, |f x| < δ*annulusRadius c t₁) → (∀ x ∈ T, ‖l x‖ ≤ δ*annulusRadius c t₁) →
      (∀ x ∈ T, ∀ y ∈ T, ‖l x-l y‖ ≤ Λ*annulusRadius c t₁*‖x-y‖) →
      ∃ D : Plane → Plane →L[ℝ] E, (∀ x ∈ T, HasFDerivWithinAt (auxSheet c f) (D x) T x) ∧
        ∀ x ∈ T, ∀ y ∈ T, m*annulusRadius c t₁*‖x-y‖ ≤ ‖auxSheet c f x-auxSheet c f y‖ ∧
          tubeCondition (C*(1+Λ)/annulusRadius c t₁) (auxSheet c f x) (auxSheet c f y)
            (unitCross (D x)) (unitCross (D y)) := by
  -- the compact part
  let N : Set (ℝ × Plane) := (fun z : ℝ × (ℝ × ℝ) => (z.1,(Real.artanh z.1+z.2.1,z.2.2))) ''
    (Icc (1/2:ℝ) (4/5) ×ˢ (Icc (0:ℝ) 96 ×ˢ Icc (-Real.pi) Real.pi))
  have hN : IsCompact N := by
    refine (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).image_of_continuousOn ?_
    have hA : ContinuousOn (fun z : ℝ × (ℝ × ℝ) => Real.artanh z.1)
        (Icc (1/2:ℝ) (4/5) ×ˢ (Icc (0:ℝ) 96 ×ˢ Icc (-Real.pi) Real.pi)) := by
      intro z hz
      exact ((article_artanh_hasDerivAt (by linarith [hz.1.1]) (by linarith [hz.1.2])).continuousAt.comp
        (f := fun z : ℝ × (ℝ × ℝ) => z.1) continuous_fst.continuousAt).continuousWithinAt
    exact continuousOn_fst.prodMk ((hA.add (by fun_prop)).prodMk (by fun_prop))
  obtain ⟨δ₁,m₁,C₁,hδ₁,hm₁,hC₁,near⟩ := family_tube (Γ := nearFamily) hN (by
    rintro _ ⟨⟨c,h,θ⟩,⟨hc,hh,_⟩,rfl⟩
    exact nearFamily_regular (by linarith [hc.1]) (by linarith [hc.2])
      (le_add_of_nonneg_right hh.1) θ)
  -- the ends
  let R : Set (Plane × Plane) := {z : Plane | z.1^2+z.2^2 = 1} ×ˢ (({0} : Set ℝ) ×ˢ Icc (-Real.pi) Real.pi)
  have hR : IsCompact R := by
    refine IsCompact.prod ?_ (isCompact_singleton.prod isCompact_Icc)
    refine Metric.isCompact_of_isClosed_isBounded (isClosed_eq (by fun_prop) (by fun_prop))
      ((isBounded_iff_forall_norm_le).mpr ⟨1,fun z hz => ?_⟩)
    change z.1^2+z.2^2 = 1 at hz
    refine max_le ?_ ?_ <;> rw [Real.norm_eq_abs] <;> refine abs_le_one_iff_mul_self_le_one.mpr ?_ <;>
      nlinarith [sq_nonneg z.1,sq_nonneg z.2]
  obtain ⟨δ₂,m₂,C₂,hδ₂,hm₂,hC₂,far⟩ := family_tube (Γ := farFamily) hR (by
    rintro ⟨⟨T,σ⟩,⟨h,θ⟩⟩ ⟨hT,hh,_⟩
    obtain rfl : h = 0 := hh
    exact farFamily_regular hT θ)
  let δ := min (min (δ₁/12) δ₂) (1/24)
  have hδ : 0 < δ := by positivity
  have d₁ : δ ≤ δ₁/12 := (min_le_left _ _).trans (min_le_left _ _)
  have d₂ : δ ≤ δ₂ := (min_le_left _ _).trans (min_le_right _ _)
  have d₃ : δ ≤ 1/24 := min_le_right _ _
  refine ⟨δ,min (m₁/12) m₂,144*C₁+C₂,hδ,by positivity,by positivity,?_⟩
  intro c hc hc1 t₁ θ₁ ht hθ T f l Λ hT hΛ sub hd hf hl lip
  have c0 : 0 < c := by linarith
  have c1 : c < 1 := by linarith
  let r := annulusRadius c t₁
  have hr : 0 < r := annulusRadius_pos c0 c1 t₁
  have n4 := neckScale_window hc hc1
  have a0 : 0 ≤ Real.artanh c := Real.artanh_nonneg c0.le
  have θm : θ₁ ∈ Icc (-Real.pi) Real.pi := abs_le.mp hθ
  rcases le_or_gt r 12 with hr12 | hr12
  · have t48 : t₁ ≤ 96 := by
      have h₁ : 1/4*Real.cosh t₁ ≤ 12 :=
        (mul_le_mul_of_nonneg_right n4 (Real.cosh_pos _).le).trans hr12
      have h₂ := Real.add_one_le_exp t₁
      have h₃ := Real.exp_pos (-t₁)
      rw [Real.cosh_eq] at h₁
      linarith
    have mem : (c,(t₁,θ₁)) ∈ N := by
      refine ⟨(c,(t₁-Real.artanh c,θ₁)),⟨⟨hc,hc1⟩,⟨by linarith,by linarith⟩,θm⟩,?_⟩
      change (c,(Real.artanh c+(t₁-Real.artanh c),θ₁)) = _
      rw [add_sub_cancel]
    have rδ : δ*r ≤ δ₁ := by
      calc δ*r ≤ δ₁/12*12 := mul_le_mul d₁ hr12 hr.le (by positivity)
        _ = δ₁ := by ring
    obtain ⟨h₁,h₂⟩ := near _ mem hT (by positivity : 0 ≤ Λ*r)
      (sub.trans (ball_subset_ball (by linarith))) hd (fun x hx => (hf x hx).trans_le rδ)
      (fun x hx => (hl x hx).trans rδ) lip
    refine ⟨_,h₁,fun x hx y hy => ⟨?_,(h₂ x hx y hy).2.mono ?_⟩⟩
    · refine le_trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)) (h₂ x hx y hy).1
      calc min (m₁/12) m₂*r ≤ m₁/12*12 := mul_le_mul (min_le_left _ _) hr12 hr.le (by positivity)
        _ = m₁ := by ring
    · change _ ≤ (144*C₁+C₂)*(1+Λ)/r
      rw [le_div_iff₀ hr]
      have k₁ : (1+Λ*r)*r ≤ 144*(1+Λ) := by
        have : r*r ≤ 144 := by nlinarith
        have := mul_le_mul_of_nonneg_left this hΛ
        linarith
      have k₂ := mul_le_mul_of_nonneg_left k₁ hC₁.le
      have k₃ : 0 ≤ C₂*(1+Λ) := by positivity
      linarith
  · let q : Plane := (Real.tanh t₁,(Real.cosh t₁)⁻¹)
    let a : Plane := (t₁,0)
    let T' : Set Plane := (fun x => a+x) ⁻¹' T
    let u : Plane → ℝ := fun x => r⁻¹*f (a+x)
    have mem : (q,((0:ℝ),θ₁)) ∈ R := by
      refine ⟨?_,rfl,θm⟩
      change Real.tanh t₁^2+(Real.cosh t₁)⁻¹^2 = 1
      rw [Real.tanh_eq_sinh_div_cosh]
      have := Real.cosh_pos t₁
      field_simp
      linarith [Real.cosh_sq t₁]
    have back (x : Plane) : a+(x-a) = x := by abel
    have subT : T' ⊆ ball ((0:ℝ),θ₁) δ₂ := by
      intro x hx
      have h := mem_ball.mp (sub hx)
      refine mem_ball.mpr (lt_of_eq_of_lt ?_ (h.trans_le d₂))
      rw [dist_eq_norm,dist_eq_norm]
      congr 1
      ext <;> simp [a]
    have dT' (x) (hx : x ∈ T') : HasFDerivWithinAt u (r⁻¹ • l (a+x)) T' x := by
      have h₁ : HasFDerivWithinAt (fun x : Plane => a+x) (ContinuousLinearMap.id ℝ Plane) T' x :=
        (hasFDerivWithinAt_id x T').const_add a
      exact ((hd _ hx).comp x h₁ (mapsTo_preimage _ _)).const_mul r⁻¹
    have ri : 0 < r⁻¹ := inv_pos.mpr hr
    obtain ⟨h₁,h₂⟩ := far _ mem (hT.translate_preimage_right a) hΛ subT dT' (fun x hx => by
        change |r⁻¹*f (a+x)| < δ₂
        rw [abs_mul,abs_of_pos ri,inv_mul_lt_iff₀ hr]
        exact (hf _ hx).trans_le (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left d₂ hr.le))
      (fun x hx => by
        rw [norm_smul,Real.norm_of_nonneg ri.le,inv_mul_le_iff₀ hr]
        exact (hl _ hx).trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left d₂ hr.le))
      (fun x hx y hy => by
        refine (congrArg norm (smul_sub r⁻¹ (l (a+x)) (l (a+y))).symm).trans_le ?_
        rw [norm_smul,Real.norm_of_nonneg ri.le,inv_mul_le_iff₀ hr]
        have h := lip _ hx _ hy
        rw [add_sub_add_left_eq_sub] at h
        exact h.trans (le_of_eq (by change Λ*r*_ = _; ring)))
    let Φ : Plane → E := fun x => farFamily (q,(x,u x))
    let p : E := EuclideanSpace.single 2 (annulusHeight c t₁)
    have eq (x) (hx : x ∈ T) : auxSheet c f x = p+r • Φ (x-a) := by
      have hb := mem_ball.mp (sub hx)
      rw [Prod.dist_eq,max_lt_iff,Real.dist_eq] at hb
      have hx1 : |x.1-t₁| ≤ 1 := by linarith [hb.1]
      have h₃ := radius_near (t := t₁) c0 c1 hx1
      rw [add_sub_cancel] at h₃
      have h₄ := radius_le_position (c := c) x.1 x.2
      have h₅ := hf x hx
      have h₆ : δ*r ≤ 1/24*r := mul_le_mul_of_nonneg_right d₃ hr.le
      have hn : ‖annulusNormal x.1 x.2‖ = 1 := by
        have h := annulusNormal_unit x.1 x.2
        rw [real_inner_self_eq_norm_sq] at h
        nlinarith [norm_nonneg (annulusNormal x.1 x.2)]
      have flat := (relative_flat (p := annulusPosition c x.1 x.2) (v := annulusNormal x.1 x.2)
        (h := f x) (by
          rw [hn,mul_one]
          change r/3 ≤ _ at h₃
          change |f x| < δ*r at h₅
          linarith)).1
      change endpoint ((annulusPosition c x.1 x.2,annulusNormal x.1 x.2),f x) = _
      rw [flat]
      have h₇ := far_identity (c := c) t₁ (x.1-t₁) x.2 (r⁻¹*f x)
      rw [add_sub_cancel,show annulusRadius c t₁*(r⁻¹*f x) = f x by
        change r*_ = _; field_simp] at h₇
      rw [h₇]
      simp only [Φ,u,back]
      congr 4
      ext <;> simp [a]
    let D' : Plane → Plane →L[ℝ] E := fun x =>
      (fderiv ℝ farFamily (q,(x,u x))).comp (graphLift Plane (r⁻¹ • l (a+x)))
    have mT' (x) (hx : x ∈ T) : x-a ∈ T' := by change a+(x-a) ∈ T; rw [back]; exact hx
    refine ⟨fun x => r • D' (x-a),fun x hx => ?_,fun x hx y hy => ?_⟩
    · have h₃ : HasFDerivWithinAt (fun x : Plane => x-a) (ContinuousLinearMap.id ℝ Plane) T x :=
        (hasFDerivWithinAt_id x T).sub_const a
      have h₄ := (((h₁ (x-a) (mT' x hx)).comp x h₃ mT').const_smul r).const_add p
      exact h₄.congr eq (eq x hx)
    · obtain ⟨h₃,h₄⟩ := h₂ (x-a) (mT' x hx) (y-a) (mT' y hy)
      rw [sub_sub_sub_cancel_right] at h₃
      rw [eq x hx,eq y hy,unitCross_smul hr,unitCross_smul hr]
      refine ⟨?_,(h₄.scale hr p).mono ?_⟩
      · rw [add_sub_add_left_eq_sub,← smul_sub,norm_smul,Real.norm_of_nonneg hr.le]
        have h₅ := mul_le_mul_of_nonneg_left h₃ hr.le
        have h₆ : min (m₁/12) m₂*(r*‖x-y‖) ≤ m₂*(r*‖x-y‖) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
        change min (m₁/12) m₂*r*‖x-y‖ ≤ _
        linarith
      · change _ ≤ (144*C₁+C₂)*(1+Λ)/r
        gcongr
        linarith

end SteklovLean.Realization.Embedding
