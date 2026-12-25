module

public import SteklovLean.Realization.Flux.CurveFlux
public import SteklovLean.Realization.Flux.RingInverse

@[expose] public section

/-!
# The flux through a level curve is a flux through a circle

Let the horizontal projection `G` of a surface piece `Γ` be close to the identity, with the inverse `s`. Then `Γ ∘ s` is the same piece
over its horizontal coordinates, and the curve of the points of horizontal radius `R` is the circle `|y| = R` there.
`curve_is_circle`: the flux of `Γ` through this curve is the flux of `Γ ∘ s` through the circle. The angle changes by
`arctan` of the quotient of the angular and the radial component of `G`.
-/

noncomputable section
open Set Filter Topology Metric Function MeasureTheory
open scoped ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace SteklovLean.Realization.Flux
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.InitialError
  SteklovLean.Realization.Finite.StackOuter
local notation "Plane" => ℝ × ℝ
local notation "E3" => ExteriorAmbient
local notation "cross" => articleAmbientCross

/-- The unit tangent of the circle. -/
def cutTangent (φ : ℝ) : Plane := (-Real.sin φ,Real.cos φ)

def radialPart (P : Plane) (φ : ℝ) : ℝ := Real.cos φ*P.1+Real.sin φ*P.2
def angularPart (P : Plane) (φ : ℝ) : ℝ := -Real.sin φ*P.1+Real.cos φ*P.2

/-- The angle of the point `P` near the angle `φ`. -/
def turned (P : Plane) (φ : ℝ) : ℝ := φ+Real.arctan (angularPart P φ/radialPart P φ)

theorem turned_point {P : Plane} {φ R : ℝ} (hR : 0 < R) (hP : flatRadius P = R) (pos : 0 < radialPart P φ) :
    P = R • cutNormal (turned P φ) := by
  set u := angularPart P φ
  set v := radialPart P φ
  have sq : v^2+u^2 = R^2 := by
    have : R^2 = P.1^2+P.2^2 := by
      rw [← hP]
      exact Real.sq_sqrt (by unfold articlePregluingRadiusSq; positivity)
    rw [this]
    simp only [u,v,angularPart,radialPart]
    linear_combination (P.1^2+P.2^2)*Real.sin_sq_add_cos_sq φ
  have root : √(1+(u/v)^2) = R/v := by
    rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]
    field_simp
    linarith
  have c : Real.cos (Real.arctan (u/v)) = v/R := by rw [Real.cos_arctan,root,one_div_div]
  have s : Real.sin (Real.arctan (u/v)) = u/R := by rw [Real.sin_arctan,root]; field_simp
  refine Prod.ext ?_ ?_
  · change P.1 = R*Real.cos (φ+Real.arctan (u/v))
    rw [Real.cos_add,c,s]
    field_simp
    simp only [u,v,angularPart,radialPart]
    linear_combination (-P.1)*Real.sin_sq_add_cos_sq φ
  · change P.2 = R*Real.sin (φ+Real.arctan (u/v))
    rw [Real.sin_add,c,s]
    field_simp
    simp only [u,v,angularPart,radialPart]
    linear_combination (-P.2)*Real.sin_sq_add_cos_sq φ

theorem radialPart_near {x P : Plane} {r φ e : ℝ} (hx : x = r • cutNormal φ) (h : ‖P-x‖ ≤ e) : r-2*e ≤ radialPart P φ := by
  obtain ⟨h₁,h₂⟩ := plane_abs h
  have e₁ : P.1 = r*Real.cos φ+(P-x).1 := by rw [hx]; simp [cutNormal]
  have e₂ : P.2 = r*Real.sin φ+(P-x).2 := by rw [hx]; simp [cutNormal]
  have e0 : 0 ≤ e := (norm_nonneg _).trans h
  have b₁ : |Real.cos φ*(P-x).1| ≤ 1*e := by rw [abs_mul]; exact mul_le_mul (Real.abs_cos_le_one _) h₁ (abs_nonneg _) zero_le_one
  have b₂ : |Real.sin φ*(P-x).2| ≤ 1*e := by rw [abs_mul]; exact mul_le_mul (Real.abs_sin_le_one _) h₂ (abs_nonneg _) zero_le_one
  have key : radialPart P φ = r+Real.cos φ*(P-x).1+Real.sin φ*(P-x).2 := by
    unfold radialPart
    rw [e₁,e₂]
    linear_combination r*Real.sin_sq_add_cos_sq φ
  rw [key]
  linarith [(abs_le.mp b₁).1,(abs_le.mp b₂).1]

/-- **The flux through the level curve.** -/
theorem curve_is_circle {K : E3 → E3} (hK : killing K) {D : Set Plane} (uD : UniqueDiffOn ℝ D) {G s : Plane → Plane} {Γ : Plane → E3}
    {a b a' b' e p R : ℝ} (hp : 0 < p) (sub : D ∩ ring a' b' ⊆ D ∩ ring a b) (reg : ContDiffOn ℝ 1 Γ (D ∩ ring a b))
    (inj : ∀ x ∈ D ∩ ring a b, Injective (fderivWithin ℝ Γ D x)) (near : nearId G (D ∩ ring a b) e) (cs : Continuous s)
    (inv : ∀ y ∈ D ∩ ring a' b', s y ∈ D ∩ ring a b ∧ G (s y) = y) (back : ∀ x ∈ D ∩ ring a' b', s (G x) = x ∧ G x ∈ D)
    (hR : R ∈ Ioo a' b') (R0 : 0 < R) {c : ℝ → ℝ} (hc : ContDiff ℝ 2 c)
    (lev : ∀ φ ∈ Icc (-p) p, 2*e < c φ ∧ c φ • cutNormal φ ∈ D ∩ ring a' b' ∧ flatRadius (G (c φ • cutNormal φ)) = R) :
    curveFlux K Γ D c p = ∫ θ in turned (G (c (-p) • cutNormal (-p))) (-p)..turned (G (c p • cutNormal p)) p, cutDensity K (Γ ∘ s) D R θ := by
  set W := D ∩ ring a b
  set W' := D ∩ ring a' b'
  set I := Icc (-p) p
  have uI : UniqueDiffOn ℝ I := uniqueDiffOn_Icc (by linarith)
  have uW : UniqueDiffOn ℝ W := uD.inter (ring_open a b)
  have uW' : UniqueDiffOn ℝ W' := uD.inter (ring_open a' b')
  have nb {x : Plane} (hx : x ∈ W') : 𝓝[W'] x = 𝓝[D] x := ring_nhds hx.2
  have regF : ContDiffOn ℝ 1 (Γ ∘ s) W' := reg.comp (ring_inverse_smooth uD near cs inv) fun y hy => (inv y hy).1
  let x : ℝ → Plane := fun φ => c φ • cutNormal φ
  let x' : ℝ → Plane := fun φ => deriv c φ • cutNormal φ+c φ • cutTangent φ
  have dn (φ : ℝ) : HasDerivAt cutNormal (cutTangent φ) φ := (Real.hasDerivAt_cos φ).prodMk (Real.hasDerivAt_sin φ)
  have dx (φ : ℝ) : HasDerivAt x (x' φ) φ := by
    have := ((hc.differentiable (by norm_num)) φ).hasDerivAt.smul (dn φ)
    rwa [add_comm] at this
  have mx : ∀ φ ∈ I, x φ ∈ W' := fun φ hφ => (lev φ hφ).2.1
  let P : ℝ → Plane := fun φ => G (x φ)
  let A : ℝ → Plane →L[ℝ] Plane := fun φ => fderivWithin ℝ G W (x φ)
  have dG {φ : ℝ} (hφ : φ ∈ I) : HasFDerivWithinAt G (A φ) W (x φ) :=
    ((near.smooth.differentiableOn (by norm_num)) _ (sub (mx φ hφ))).hasFDerivWithinAt
  have dP {φ : ℝ} (hφ : φ ∈ I) : HasDerivWithinAt P (A φ (x' φ)) I φ :=
    (dG hφ).comp_hasDerivWithinAt φ (dx φ).hasDerivWithinAt fun t ht => sub (mx t ht)
  have cn : Continuous cutNormal := continuous_iff_continuousAt.mpr fun φ => (dn φ).continuousAt
  have ct : Continuous cutTangent := (Real.continuous_sin.neg).prodMk Real.continuous_cos
  have cx : Continuous x := hc.continuous.smul cn
  have cx' : Continuous x' := ((hc.continuous_deriv (by norm_num)).smul cn).add (hc.continuous.smul ct)
  have cA : ContinuousOn A I := (near.smooth.continuousOn_fderivWithin uW (by norm_num)).comp cx.continuousOn fun φ hφ => sub (mx φ hφ)
  have cP' : ContinuousOn (fun φ => A φ (x' φ)) I := cA.clm_apply cx'.continuousOn
  have cP : ContinuousOn P I := fun φ hφ => (dP hφ).continuousWithinAt
  have pos {φ : ℝ} (hφ : φ ∈ I) : 0 < radialPart (P φ) φ := by
    have h₁ : c φ-2*e ≤ radialPart (P φ) φ := radialPart_near (φ := φ) (r := c φ) rfl (near.value _ (sub (mx φ hφ)))
    linarith [(lev φ hφ).1]
  let ϑ : ℝ → ℝ := fun φ => turned (P φ) φ
  have eP {φ : ℝ} (hφ : φ ∈ I) : P φ = R • cutNormal (ϑ φ) := turned_point R0 (lev φ hφ).2.2 (pos hφ)
  have dθ₀ {φ : ℝ} (hφ : φ ∈ I) : ∃ q, HasDerivWithinAt ϑ q I φ := by
    have h₁ := (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ)).comp_hasDerivWithinAt φ (dP hφ)
    have h₂ := (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ)).comp_hasDerivWithinAt φ (dP hφ)
    have c₁ := (Real.hasDerivAt_cos φ).hasDerivWithinAt (s := I)
    have s₁ := (Real.hasDerivAt_sin φ).hasDerivWithinAt (s := I)
    have ang := (s₁.neg.mul h₁).add (c₁.mul h₂)
    have rad := (c₁.mul h₁).add (s₁.mul h₂)
    exact ⟨_,(hasDerivWithinAt_id φ I).add ((ang.div rad (pos hφ).ne').arctan)⟩
  let q : ℝ → ℝ := fun φ => ((A φ (x' φ)).1*(-Real.sin (ϑ φ))+(A φ (x' φ)).2*Real.cos (ϑ φ))/R
  have dθ {φ : ℝ} (hφ : φ ∈ I) : HasDerivWithinAt ϑ (q φ) I φ ∧ A φ (x' φ) = q φ • R • cutTangent (ϑ φ) := by
    obtain ⟨q₀,h₀⟩ := dθ₀ hφ
    have h₁ : HasDerivWithinAt P (R • q₀ • cutTangent (ϑ φ)) I φ :=
      (((dn (ϑ φ)).scomp_hasDerivWithinAt φ h₀).const_smul R).congr (fun t ht => eP ht) (eP hφ)
    have eq := (uI φ hφ).eq_deriv I (dP hφ) h₁
    have : q φ = q₀ := by
      simp only [q,eq,cutTangent,Prod.smul_mk,smul_eq_mul]
      field_simp
      linear_combination q₀*Real.sin_sq_add_cos_sq (ϑ φ)
    rw [this]
    exact ⟨h₀,by rw [eq,smul_comm]⟩
  have cθ : ContinuousOn ϑ I := fun φ hφ => (dθ hφ).1.continuousWithinAt
  have cq : ContinuousOn q I := by
    have hs := Real.continuous_sin.comp_continuousOn cθ
    have hcos := Real.continuous_cos.comp_continuousOn cθ
    exact ((cP'.fst.mul hs.neg).add (cP'.snd.mul hcos)).div_const R
  have mP {φ : ℝ} (hφ : φ ∈ I) : R • cutNormal (ϑ φ) ∈ W' := by
    rw [← eP hφ]
    refine ⟨(back _ (mx φ hφ)).2,?_⟩
    have : flatRadius (P φ) = R := (lev φ hφ).2.2
    exact ⟨by rw [this]; exact hR.1,by rw [this]; exact hR.2⟩
  -- the density of the new parametrization
  have injF {y : Plane} (hy : y ∈ W') : Injective (fderivWithin ℝ (Γ ∘ s) W' y) := by
    obtain ⟨m,-⟩ := inv y hy
    obtain ⟨G',d,n⟩ := near.deriv _ m
    obtain ⟨B,eB,-⟩ := near_equiv n
    rw [← eB] at d
    have ds := (ring_inverse_deriv cs inv hy d).mono (inter_subset_left : W' ⊆ D)
    have dΓ := ((reg.differentiableOn (by norm_num)) _ m).hasFDerivWithinAt
    rw [(dΓ.comp y ds fun z hz => (inv z hz).1).fderivWithin (uW' y hy)]
    have i := inj _ m
    rw [fderivWithin_of_mem_nhdsWithin (s := D) (t := W) (by rw [← ring_nhds (D := D) m.2]; exact self_mem_nhdsWithin) (uD _ m.1)
      ((reg.differentiableOn (by norm_num)) _ m)] at i
    exact i.comp B.symm.injective
  have cF : ContinuousOn (fun θ => cutDensity K (Γ ∘ s) W' R θ) {θ | R • cutNormal θ ∈ W'} := by
    have cy : ContinuousOn (fun θ => R • cutNormal θ) {θ | R • cutNormal θ ∈ W'} := (cn.const_smul R).continuousOn
    have cD := (regF.continuousOn_fderivWithin uW' le_rfl).comp cy fun θ hθ => hθ
    have cv : Continuous (cutVelocity R) := ct.const_smul R
    have cu : ContinuousOn (fun θ => unitCross (fderivWithin ℝ (Γ ∘ s) W' (R • cutNormal θ))) {θ | R • cutNormal θ ∈ W'} := by
      have k := crossOf_continuous.comp_continuousOn cD
      exact (k.norm.inv₀ fun θ hθ => norm_ne_zero_iff.mpr (crossOf_ne_zero (injF hθ))).smul k
    exact ((killing_continuous hK).comp_continuousOn (regF.continuousOn.comp cy fun θ hθ => hθ)).inner
      (cross_continuous.comp_continuousOn ((cD.clm_apply cv.continuousOn).prodMk cu))
  have eD {θ : ℝ} (hθ : R • cutNormal θ ∈ W') : cutDensity K (Γ ∘ s) W' R θ = cutDensity K (Γ ∘ s) D R θ := by
    unfold cutDensity
    rw [fderivWithin_congr_set' (R • cutNormal θ) ?_]
    exact (nhdsWithin_eq_iff_eventuallyEqSet.mp (nb hθ)).filter_mono nhdsWithin_le_nhds
  -- the pointwise identity
  have key {φ : ℝ} (hφ : φ ∈ I) : curveForm K Γ (fderivWithin ℝ Γ D) c φ = cutDensity K (Γ ∘ s) W' R (ϑ φ)*q φ := by
    have hx := mx φ hφ
    have hy := mP hφ
    have dF := ((regF.differentiableOn (by norm_num)) _ hy).hasFDerivWithinAt
    set F' := fderivWithin ℝ (Γ ∘ s) W' (R • cutNormal (ϑ φ)) with hF'
    have dG' : HasFDerivWithinAt G (A φ) (D ∩ ring a' b' ∩ G ⁻¹' W') (x φ) := (dG hφ).mono fun z hz => sub hz.1
    have hy' : G (x φ) = R • cutNormal (ϑ φ) := eP hφ
    rw [← hy'] at dF
    have comp := dF.comp (x φ) dG' fun z hz => hz.2
    have ev : D ∩ ring a' b' ∩ G ⁻¹' W' ∈ 𝓝[D] x φ := by
      rw [← nb hx]
      have cG : ContinuousWithinAt G W' (x φ) := ((dG hφ).mono sub).continuousWithinAt
      have r : ∀ᶠ z in 𝓝[W'] x φ, G z ∈ ring a' b' := cG ((ring_open a' b').mem_nhds (by rw [hy']; exact hy.2))
      filter_upwards [r,self_mem_nhdsWithin] with z hz hzW using ⟨hzW,(back z hzW).2,hz⟩
    have dΓ : HasFDerivWithinAt Γ (F'.comp (A φ)) D (x φ) := by
      refine (comp.mono_of_mem_nhdsWithin ev).congr_of_eventuallyEq ?_ ?_
      · filter_upwards [ev] with z hz
        change Γ z = Γ (s (G z))
        rw [(back z hz.1).1]
      · change Γ (x φ) = Γ (s (G (x φ)))
        rw [(back _ hx).1]
    have e₁ : fderivWithin ℝ Γ D (x φ) = F'.comp (A φ) := dΓ.fderivWithin (uD _ hx.1)
    obtain ⟨G',d,n⟩ := near.deriv _ (sub hx)
    obtain ⟨-,-,-,det⟩ := near_equiv n
    have eA : A φ = G' := d.fderivWithin (uW _ (sub hx))
    have e₂ : unitCross (F'.comp (A φ)) = unitCross F' := by
      rw [unitCross_comp _ (d := 1) (by simp) (by rw [one_mul,eA]; exact det),one_smul]
    have e₃ : Γ (x φ) = (Γ ∘ s) (R • cutNormal (ϑ φ)) := by
      rw [← hy']
      change Γ (x φ) = Γ (s (G (x φ)))
      rw [(back _ hx).1]
    change ⟪K (Γ (x φ)),cross (fderivWithin ℝ Γ D (x φ) (x' φ)) (unitCross (fderivWithin ℝ Γ D (x φ)))⟫ = _
    rw [e₁,e₂,ContinuousLinearMap.comp_apply,(dθ hφ).2,map_smul,cross_smul_left,real_inner_smul_right,mul_comm,e₃]
    rfl
  have uu : uIcc (-p) p = I := uIcc_of_le (by linarith)
  have im : ϑ '' I ⊆ {θ | R • cutNormal θ ∈ W'} := by rintro _ ⟨φ,hφ,rfl⟩; exact mP hφ
  have main : ∫ φ in (-p)..p, ((fun θ => cutDensity K (Γ ∘ s) W' R θ) ∘ ϑ) φ*q φ = ∫ θ in ϑ (-p)..ϑ p, cutDensity K (Γ ∘ s) W' R θ := by
    refine intervalIntegral.integral_comp_mul_deriv'' (by rw [uu]; exact cθ) (fun φ hφ => ?_) (by rw [uu]; exact cq)
      (by rw [uu]; exact cF.mono im)
    rw [min_eq_left (by linarith),max_eq_right (by linarith)] at hφ
    have hI : φ ∈ I := Ioo_subset_Icc_self hφ
    exact ((dθ hI).1.hasDerivAt (Icc_mem_nhds hφ.1 hφ.2)).hasDerivWithinAt
  have first : curveFlux K Γ D c p = ∫ φ in (-p)..p, ((fun θ => cutDensity K (Γ ∘ s) W' R θ) ∘ ϑ) φ*q φ := by
    refine intervalIntegral.integral_congr fun φ hφ => ?_
    rw [uu] at hφ
    exact key hφ
  rw [first,main]
  refine intervalIntegral.integral_congr fun θ hθ => ?_
  have cθ' : ContinuousOn ϑ (uIcc (-p) p) := by rw [uu]; exact cθ
  obtain ⟨φ,hφ,rfl⟩ := intermediate_value_uIcc cθ' hθ
  rw [uu] at hφ
  exact eD (mP hφ)

end SteklovLean.Realization.Flux
