module

public import SteklovLean.Realization.Flux.CapPairing
public import SteklovLean.Realization.Flux.NeckPairing

@[expose] public section

/-!
# The flux out of a waist core close to the catenoid

`core_flux`: let `Γ` be an immersion of `[-S,S] × J`, `J = [-π,π]` or `J = [-π/2,π/2]`, whose differential is `aδ`-close to
that of the catenoid `a cat`, with Killing fields `δ`-close to the unit vectors `e₁,e₂` (to `e₂` in the half case). If the mean
curvature is the source `Ψz/(ω a² cosh² σ)` with `|ω-1| ≤ δ`, then the flux out of the rectangle is `M z` with
`|M+Id| ≤ Cδ`. The matrix `M` depends on the surface but not on `z`, and `C` depends only on `χ` and `S`.
-/

noncomputable section
open Set Filter Topology Metric MeasureTheory intervalIntegral
open scoped RealInnerProductSpace ContDiff
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option backward.isDefEq.respectTransparency false
namespace SteklovLean.Realization.Flux
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.InitialError
  SteklovLean.Realization.Finite.BridgeCurvature
local notation "Plane" => ℝ × ℝ
local notation "E3" => ExteriorAmbient
local notation "cross" => articleAmbientCross

/-- The horizontal unit vectors. -/
def axis (i : Fin 2) : E3 := if i = 0 then vec3 1 0 0 else vec3 0 1 0

theorem axis_norm (i : Fin 2) : ‖axis i‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) one_pos.le,← real_inner_self_eq_norm_sq,inner_eq]
  fin_cases i <;> simp [axis]

theorem cat_tangents (s t : ℝ) : ‖catS s t‖ = Real.cosh s ∧ ‖catT s t‖ = Real.cosh s ∧
    ∀ i, ⟪axis i,cross (catS s t) (catT s t)⟫ = (Real.cosh s)^2*(-(mode i t/Real.cosh s)) := by
  have c := Real.cosh_pos s
  have h := Real.cosh_sq s
  have t1 := Real.sin_sq_add_cos_sq t
  refine ⟨?_,?_,fun i => ?_⟩
  · rw [← sq_eq_sq₀ (norm_nonneg _) c.le,← real_inner_self_eq_norm_sq,inner_eq]
    simp only [catS,vec]
    simp
    linear_combination (Real.sinh s)^2*t1-h
  · rw [← sq_eq_sq₀ (norm_nonneg _) c.le,← real_inner_self_eq_norm_sq,inner_eq]
    simp only [catT,vec]
    simp
    linear_combination (Real.cosh s)^2*t1
  · rw [cross_eq,inner_eq]
    fin_cases i <;> simp [axis,mode,catS,catT,vec] <;> field_simp

theorem cross_norm_le (u v : E3) : ‖cross u v‖ ≤ ‖u‖*‖v‖ := by
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  rw [cross_norm_sq,mul_pow]
  linarith [sq_nonneg ⟪u,v⟫]

theorem cross_sub_left (u u' v : E3) : cross (u-u') v = cross u v-cross u' v := by
  simp only [← crossL_apply,map_sub,ContinuousLinearMap.sub_apply]

theorem cross_sub_right (u v v' : E3) : cross u (v-v') = cross u v-cross u v' := by
  simp only [← crossL_apply,map_sub]

/-- Two triple products with close entries. -/
theorem triple_near {k k₀ u u₀ v v₀ : E3} {δ T : ℝ} (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) (hT : 1 ≤ T) (hk₀ : ‖k₀‖ ≤ 1) (hu₀ : ‖u₀‖ ≤ T)
    (hv₀ : ‖v₀‖ ≤ T) (hk : ‖k-k₀‖ ≤ δ) (hu : ‖u-u₀‖ ≤ δ) (hv : ‖v-v₀‖ ≤ δ) :
    |⟪k,cross u v⟫-⟪k₀,cross u₀ v₀⟫| ≤ 3*(T+1)^2*δ := by
  have e : ⟪k,cross u v⟫-⟪k₀,cross u₀ v₀⟫ = ⟪k-k₀,cross u v⟫+⟪k₀,cross (u-u₀) v⟫+⟪k₀,cross u₀ (v-v₀)⟫ := by
    rw [cross_sub_left,cross_sub_right,inner_sub_left,inner_sub_right,inner_sub_right]
    ring
  have nu : ‖u‖ ≤ T+1 := by
    have := norm_sub_norm_le u u₀
    linarith
  have nv : ‖v‖ ≤ T+1 := by
    have := norm_sub_norm_le v v₀
    linarith
  have T0 : 0 ≤ T+1 := by linarith
  have b₁ : |⟪k-k₀,cross u v⟫| ≤ δ*((T+1)*(T+1)) := (abs_real_inner_le_norm _ _).trans
    (mul_le_mul hk ((cross_norm_le _ _).trans (mul_le_mul nu nv (norm_nonneg _) T0)) (norm_nonneg _) hδ)
  have b₂ : |⟪k₀,cross (u-u₀) v⟫| ≤ 1*(δ*(T+1)) := (abs_real_inner_le_norm _ _).trans
    (mul_le_mul hk₀ ((cross_norm_le _ _).trans (mul_le_mul hu nv (norm_nonneg _) hδ)) (norm_nonneg _) one_pos.le)
  have b₃ : |⟪k₀,cross u₀ (v-v₀)⟫| ≤ 1*(T*δ) := (abs_real_inner_le_norm _ _).trans
    (mul_le_mul hk₀ ((cross_norm_le _ _).trans (mul_le_mul hu₀ hv (norm_nonneg _) (by linarith))) (norm_nonneg _) one_pos.le)
  rw [e]
  refine (abs_add_three _ _ _).trans ?_
  nlinarith [mul_nonneg hδ T0,mul_nonneg (mul_nonneg hδ T0) (by linarith : (0:ℝ) ≤ T)]

/-- A differential `aδ`-close to that of the catenoid `a cat`. -/
def catClose (D : Plane →L[ℝ] E3) (a δ : ℝ) (y : Plane) : Prop :=
  ‖D (1,0)-a • catS y.1 y.2‖ ≤ a*δ ∧ ‖D (0,1)-a • catT y.1 y.2‖ ≤ a*δ

/-- The weight of the flux density against the normalized source. -/
theorem weight_near {D : Plane →L[ℝ] E3} {a δ T o : ℝ} {y : Plane} {k : E3} (i : Fin 2) (ha : 0 < a) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1/2)
    (hT : Real.cosh y.1 ≤ T) (hD : catClose D a δ y) (hk : ‖k-axis i‖ ≤ δ) (ho : |o-1| ≤ δ) :
    |⟪k,crossOf D⟫/(o*(a*Real.cosh y.1)^2)-(-(mode i y.2/Real.cosh y.1))| ≤ (6*(T+1)^2+2)*δ := by
  obtain ⟨n₁,n₂,n₃⟩ := cat_tangents y.1 y.2
  have c1 := Real.one_le_cosh y.1
  have c0 := Real.cosh_pos y.1
  have scale (x x₀ : E3) (h : ‖x-a • x₀‖ ≤ a*δ) : ‖a⁻¹ • x-x₀‖ ≤ δ := by
    have : a⁻¹ • x-x₀ = a⁻¹ • (x-a • x₀) := by rw [smul_sub,inv_smul_smul₀ ha.ne']
    rw [this,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ha),inv_mul_le_iff₀ ha]
    exact h
  have near := triple_near hδ (by linarith) (c1.trans hT) (axis_norm i).le (n₁.le.trans hT) (n₂.le.trans hT) hk
    (scale _ _ hD.1) (scale _ _ hD.2)
  rw [cross_smul_left,cross_smul_right,inner_smul_right,inner_smul_right,n₃] at near
  change |a⁻¹*(a⁻¹*⟪k,crossOf D⟫)-_| ≤ _ at near
  obtain ⟨o₁,o₂⟩ := abs_le.mp ho
  have o0 : 0 < o := by linarith
  have mb : |mode i y.2/Real.cosh y.1| ≤ 1 := by
    rw [abs_div,abs_of_pos c0,div_le_one c0]
    refine le_trans ?_ c1
    unfold mode
    split_ifs
    · exact Real.abs_cos_le_one _
    · exact Real.abs_sin_le_one _
  generalize mode i y.2/Real.cosh y.1 = m at near mb ⊢
  generalize ⟪k,crossOf D⟫ = q at near ⊢
  have e : q/(o*(a*Real.cosh y.1)^2)-(-m) =
      (o*(Real.cosh y.1)^2)⁻¹*(a⁻¹*(a⁻¹*q)-(Real.cosh y.1)^2*(-m))+(o-1)*o⁻¹*m := by
    field_simp
    ring
  have i₁ : (o*(Real.cosh y.1)^2)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by positivity) two_pos]
    nlinarith [one_le_pow₀ c1 (n := 2)]
  have i₂ : o⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ o0 two_pos]
    linarith
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_mul,abs_of_pos (by positivity : 0 < (o*(Real.cosh y.1)^2)⁻¹),abs_of_pos (inv_pos.mpr o0)]
  have j₁ := mul_le_mul i₁ near (abs_nonneg _) two_pos.le
  have j₂ : |o-1| *o⁻¹*|m| ≤ δ*2*1 := mul_le_mul (mul_le_mul ho i₂ (inv_pos.mpr o0).le hδ) mb (abs_nonneg _) (by positivity)
  linarith

theorem unit_mul_norm {D : Plane →L[ℝ] E3} (k : E3) : ⟪k,unitCross D⟫*‖crossOf D‖ = ⟪k,crossOf D⟫ := by
  unfold unitCross
  rw [inner_smul_right]
  by_cases h : ‖crossOf D‖ = 0
  · rw [norm_eq_zero.mp h]; simp
  · field_simp

/-- A core of a corrected bridge: an immersion of the closed rectangle, of class `C²` inside, with differential `D`
continuous up to the boundary and close to that of `a cat`. -/
structure nearCore (Γ : Plane → E3) (D : Plane → Plane →L[ℝ] E3) (o : Plane → ℝ) (a δ S p : ℝ) : Prop where
  cont : ContinuousOn Γ (Icc (-S) S ×ˢ Icc (-p) p)
  contD : ContinuousOn D (Icc (-S) S ×ˢ Icc (-p) p)
  smooth : ∀ y ∈ Ioo (-S) S ×ˢ Ioo (-p) p, ContDiffAt ℝ 2 Γ y ∧ fderiv ℝ Γ y = D y
  inj : ∀ y ∈ Icc (-S) S ×ˢ Icc (-p) p, Function.Injective (D y)
  close : ∀ y ∈ Icc (-S) S ×ˢ Icc (-p) p, catClose (D y) a δ y
  contO : ContinuousOn o (Icc (-S) S ×ˢ Icc (-p) p)
  nearO : ∀ y ∈ Icc (-S) S ×ˢ Icc (-p) p, |o y-1| ≤ δ

/-- The flux density with the differential `D`. -/
def coreForm (K : E3 → E3) (Γ : Plane → E3) (D : Plane → Plane →L[ℝ] E3) (e y : Plane) : ℝ :=
  ⟪K (Γ y),cross (D y e) (unitCross (D y))⟫

theorem killing_continuous {K : E3 → E3} (h : killing K) : Continuous K := by
  obtain ⟨v,ax,h⟩ := h
  have : K = fun X => v+crossL ax X := funext h
  rw [this]
  fun_prop

theorem crossOf_continuousOn {D : Plane → Plane →L[ℝ] E3} {R : Set Plane} (h : ContinuousOn D R) :
    ContinuousOn (fun y => crossOf (D y)) R := crossOf_continuous.comp_continuousOn h

theorem nearCore.form {Γ : Plane → E3} {D : Plane → Plane →L[ℝ] E3} {o : Plane → ℝ} {a δ S p : ℝ} (h : nearCore Γ D o a δ S p)
    {K : E3 → E3} (hK : killing K) (e : Plane) : ContinuousOn (coreForm K Γ D e) (Icc (-S) S ×ˢ Icc (-p) p) := by
  have c := crossOf_continuousOn h.contD
  have u : ContinuousOn (fun y => unitCross (D y)) (Icc (-S) S ×ˢ Icc (-p) p) :=
    (c.norm.inv₀ fun y hy => norm_ne_zero_iff.mpr (crossOf_ne_zero (h.inj y hy))).smul c
  exact ((killing_continuous hK).comp_continuousOn h.cont).inner
    (cross_contDiff.continuous.comp_continuousOn ((h.contD.clm_apply continuousOn_const).prodMk u))

theorem nearCore.flux {Γ : Plane → E3} {D : Plane → Plane →L[ℝ] E3} {o : Plane → ℝ} {a δ S p : ℝ} (h : nearCore Γ D o a δ S p)
    (hS : 0 ≤ S) (hp : 0 ≤ p) {K : E3 → E3} (hK : killing K) :
    fluxOn K Γ (coreForm K Γ D (0,1)) (coreForm K Γ D (1,0)) (-S) (-p) S p where
  left := by linarith
  right := by linarith
  chart y hy := ⟨(h.smooth y hy).1,(h.smooth y hy).2 ▸ h.inj y ⟨Ioo_subset_Icc_self hy.1,Ioo_subset_Icc_self hy.2⟩⟩
  contP := h.form hK _
  contQ := h.form hK _
  eqP y hy := by unfold coreForm fluxForm; rw [(h.smooth y hy).2]
  eqQ y hy := by unfold coreForm fluxForm; rw [(h.smooth y hy).2]

/-- **The flux out of a core, general form**: the matrix is close to the model pairing. -/
theorem core_flux {ι : Type} [Fintype ι] (c : ι → Fin 2) {g : ι → Plane → ℝ} {S p G : ℝ} (hS : 0 ≤ S) (hp : 0 ≤ p)
    (hg : ∀ j, ContinuousOn (g j) (Icc (-S) S ×ˢ Icc (-p) p)) (hG : ∀ j, ∀ y ∈ Icc (-S) S ×ˢ Icc (-p) p, |g j y| ≤ G)
    (hG0 : 0 ≤ G) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Γ : Plane → E3} {D : Plane → Plane →L[ℝ] E3} {o : Plane → ℝ} {a δ : ℝ} {K : ι → E3 → E3},
      0 < a → 0 ≤ δ → δ ≤ 1/2 → nearCore Γ D o a δ S p → (∀ i, killing (K i)) →
      (∀ i, ∀ y ∈ Icc (-S) S ×ˢ Icc (-p) p, ‖K i (Γ y)-axis (c i)‖ ≤ δ) →
      ∃ M : ι → ι → ℝ,
        (∀ i j, |M i j-∫ y in Icc (-S) S ×ˢ Icc (-p) p, g j y*(-(mode (c i) y.2/Real.cosh y.1))| ≤ C*δ) ∧
        ∀ z : ι → ℝ, (∀ y ∈ Ioo (-S) S ×ˢ Ioo (-p) p,
            secondTrace (unitCross (fderiv ℝ Γ y)) Γ y*(o y*(a*Real.cosh y.1)^2) = ∑ j, z j*g j y) →
          ∀ i, rectFlux (coreForm (K i) Γ D (0,1)) (coreForm (K i) Γ D (1,0)) (-S) (-p) S p = ∑ j, M i j*z j := by
  let T := Real.cosh S
  refine ⟨G*(6*(T+1)^2+2)*((S-(-S))*(p-(-p)))+1,by
    have : 0 ≤ (S-(-S))*(p-(-p)) := mul_nonneg (by linarith) (by linarith)
    positivity,?_⟩
  intro Γ D o a δ K ha hδ hδ1 h hK nK
  have modeC (i : Fin 2) : Continuous (mode i) := by
    unfold mode
    split_ifs <;> fun_prop
  have o0 (y : Plane) (hy : y ∈ Icc (-S) S ×ˢ Icc (-p) p) : 0 < o y := by linarith [(abs_le.mp (h.nearO y hy)).1]
  have w0 (y : Plane) (hy : y ∈ Icc (-S) S ×ˢ Icc (-p) p) : 0 < o y*(a*Real.cosh y.1)^2 :=
    mul_pos (o0 y hy) (pow_pos (mul_pos ha (Real.cosh_pos _)) 2)
  obtain ⟨M,h₁,h₂⟩ := cap_pairing hK (fun i => h.flux hS hp (hK i)) (g := g) (m := fun i y => -(mode (c i) y.2/Real.cosh y.1))
    (q := fun i y => ⟪K i (Γ y),crossOf (D y)⟫/(o y*(a*Real.cosh y.1)^2)) (w := fun y => o y*(a*Real.cosh y.1)^2)
    (G := G) (ε := (6*(T+1)^2+2)*δ) hg
    (fun i => ((((modeC (c i)).comp continuous_snd).div (Real.continuous_cosh.comp continuous_fst)
      fun y => (Real.cosh_pos _).ne').neg).continuousOn)
    (fun i => ((((killing_continuous (hK i)).comp_continuousOn h.cont).inner (crossOf_continuousOn h.contD))).div
      (h.contO.mul (by fun_prop)) fun y hy => (w0 y hy).ne') hG
    (fun i y hy => by
      have hy' : y ∈ Icc (-S) S ×ˢ Icc (-p) p := ⟨Ioo_subset_Icc_self hy.1,Ioo_subset_Icc_self hy.2⟩
      rw [(h.smooth y hy).2,unit_mul_norm,mul_div_cancel₀ _ (w0 y hy').ne'])
    (fun i y hy => weight_near (c i) ha hδ hδ1 (by
      rw [Real.cosh_le_cosh,abs_of_nonneg hS]
      exact abs_le.mpr hy.1) (h.close y hy) (nK i y hy) (h.nearO y hy))
  refine ⟨M,fun i j => (h₁ i j).trans ?_,h₂⟩
  have : G*((6*(T+1)^2+2)*δ)*((S-(-S))*(p-(-p))) = G*(6*(T+1)^2+2)*((S-(-S))*(p-(-p)))*δ := by ring
  linarith

/-- **Full centres**: the matrix is `-Id₂+O(δ)`. -/
theorem full_core_flux {χ : ℝ → ℝ} (hc : Continuous χ) (hs : tsupport χ ⊆ Ioo (-1) 1) (hI : forceMass χ ≠ 0) {S : ℝ}
    (hS : 1 ≤ S) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Γ : Plane → E3} {D : Plane → Plane →L[ℝ] E3} {o : Plane → ℝ} {a δ : ℝ} {K : Fin 2 → E3 → E3},
      0 < a → 0 ≤ δ → δ ≤ 1/2 → nearCore Γ D o a δ S Real.pi → (∀ i, killing (K i)) →
      (∀ i, ∀ y ∈ Icc (-S) S ×ˢ Icc (-Real.pi) Real.pi, ‖K i (Γ y)-axis i‖ ≤ δ) →
      ∃ M : Fin 2 → Fin 2 → ℝ, (∀ i j, |M i j-(if i = j then -1 else 0)| ≤ C*δ) ∧
        ∀ z : Fin 2 → ℝ, (∀ y ∈ Ioo (-S) S ×ˢ Ioo (-Real.pi) Real.pi,
            secondTrace (unitCross (fderiv ℝ Γ y)) Γ y*(o y*(a*Real.cosh y.1)^2) =
              ∑ j, z j*(forceSource χ y.1*mode j y.2)) →
          ∀ i, rectFlux (coreForm (K i) Γ D (0,1)) (coreForm (K i) Γ D (1,0)) (-S) (-Real.pi) S Real.pi = ∑ j, M i j*z j := by
  have fc : Continuous (forceSource χ) := by
    unfold forceSource
    exact (hc.div Real.continuous_cosh fun x => (Real.cosh_pos x).ne').div_const _
  have modeC (i : Fin 2) : Continuous (mode i) := by
    unfold mode
    split_ifs <;> fun_prop
  have gc (j : Fin 2) : Continuous fun y : Plane => forceSource χ y.1*mode j y.2 :=
    (fc.comp continuous_fst).mul ((modeC j).comp continuous_snd)
  obtain ⟨G,hG⟩ := (isCompact_Icc (a := -S) (b := S)).exists_bound_of_continuousOn fc.continuousOn
  have G0 : 0 ≤ G := (norm_nonneg _).trans (hG 0 ⟨by linarith,by linarith⟩)
  have mb (i : Fin 2) (φ : ℝ) : |mode i φ| ≤ 1 := by
    unfold mode
    split_ifs
    · exact Real.abs_cos_le_one _
    · exact Real.abs_sin_le_one _
  obtain ⟨C,hC,main⟩ := core_flux (S := S) (p := Real.pi) (G := G) (fun i : Fin 2 => i)
    (g := fun j y => forceSource χ y.1*mode j y.2) (by linarith) Real.pi_pos.le (fun j => (gc j).continuousOn)
    (fun j y hy => by
      rw [abs_mul]
      exact (mul_le_mul (hG _ hy.1) (mb _ _) (abs_nonneg _) G0).trans_eq (mul_one _)) G0
  refine ⟨C,hC,fun ha h₀ h₁ h hK nK => ?_⟩
  obtain ⟨M,m₁,m₂⟩ := main ha h₀ h₁ h hK nK
  refine ⟨M,fun i j => ?_,m₂⟩
  have := m₁ i j
  rwa [full_neck_pairing hs hI hS i j] at this

/-- **Half centres**: the coefficient is `-1+O(δ)`. -/
theorem half_core_flux {χ : ℝ → ℝ} (hc : Continuous χ) (hs : tsupport χ ⊆ Ioo (-1) 1) (hI : forceMass χ ≠ 0) {S : ℝ}
    (hS : 1 ≤ S) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Γ : Plane → E3} {D : Plane → Plane →L[ℝ] E3} {o : Plane → ℝ} {a δ : ℝ} {K : E3 → E3},
      0 < a → 0 ≤ δ → δ ≤ 1/2 → nearCore Γ D o a δ S (Real.pi/2) → killing K →
      (∀ y ∈ Icc (-S) S ×ˢ Icc (-(Real.pi/2)) (Real.pi/2), ‖K (Γ y)-axis 1‖ ≤ δ) →
      ∃ M : ℝ, |M+1| ≤ C*δ ∧
        ∀ z : ℝ, (∀ y ∈ Ioo (-S) S ×ˢ Ioo (-(Real.pi/2)) (Real.pi/2),
            secondTrace (unitCross (fderiv ℝ Γ y)) Γ y*(o y*(a*Real.cosh y.1)^2) =
              z*(2*forceSource χ y.1*Real.sin y.2)) →
          rectFlux (coreForm K Γ D (0,1)) (coreForm K Γ D (1,0)) (-S) (-(Real.pi/2)) S (Real.pi/2) = M*z := by
  have fc : Continuous (forceSource χ) := by
    unfold forceSource
    exact (hc.div Real.continuous_cosh fun x => (Real.cosh_pos x).ne').div_const _
  obtain ⟨G,hG⟩ := (isCompact_Icc (a := -S) (b := S)).exists_bound_of_continuousOn fc.continuousOn
  have G0 : 0 ≤ G := (norm_nonneg _).trans (hG 0 ⟨by linarith,by linarith⟩)
  obtain ⟨C,hC,main⟩ := core_flux (S := S) (p := Real.pi/2) (G := 2*G) (fun _ : Unit => (1 : Fin 2))
    (g := fun _ y => 2*forceSource χ y.1*Real.sin y.2) (by linarith) (by positivity)
    (fun _ => (((fc.comp continuous_fst).const_mul 2).mul (Real.continuous_sin.comp continuous_snd)).continuousOn)
    (fun _ y hy => by
      rw [abs_mul,abs_mul,abs_two]
      exact (mul_le_mul (mul_le_mul_of_nonneg_left (hG _ hy.1) two_pos.le) (Real.abs_sin_le_one _) (abs_nonneg _)
        (by positivity)).trans_eq (mul_one _)) (by positivity)
  refine ⟨C,hC,fun ha h₀ h₁ h hK nK => ?_⟩
  obtain ⟨M,m₁,m₂⟩ := main (K := fun _ => _) ha h₀ h₁ h (fun _ => hK) (fun _ => nK)
  refine ⟨M () (),?_,fun z hz => ?_⟩
  · have e := half_neck_pairing hs hI hS
    have m1 (t : ℝ) : mode 1 t = Real.sin t := by simp [mode]
    have := m₁ () ()
    simp only [m1] at this
    rwa [e,sub_neg_eq_add] at this
  · have := m₂ (fun _ => z) (fun y hy => by rw [hz y hy]; simp) ()
    simpa using this

/-- The flux through the two ends `σ = ±S` of a piece, outwards. -/
def endFlux (K : E3 → E3) (Γ : Plane → E3) (D : Plane → Plane →L[ℝ] E3) (s₁ s₂ p : ℝ) : ℝ :=
  (∫ y in (-p)..p, coreForm K Γ D (0,1) (s₂,y))-∫ y in (-p)..p, coreForm K Γ D (0,1) (s₁,y)

/-- Over a full period the sides `φ = ±π` cancel. -/
theorem periodic_sides {K : E3 → E3} {Γ : Plane → E3} {D : Plane → Plane →L[ℝ] E3} {s₁ s₂ : ℝ} (hs : s₁ ≤ s₂)
    (h₁ : ∀ s ∈ Icc s₁ s₂, Γ (s,Real.pi) = Γ (s,-Real.pi)) (h₂ : ∀ s ∈ Icc s₁ s₂, D (s,Real.pi) = D (s,-Real.pi)) :
    rectFlux (coreForm K Γ D (0,1)) (coreForm K Γ D (1,0)) s₁ (-Real.pi) s₂ Real.pi = endFlux K Γ D s₁ s₂ Real.pi := by
  have e : ∫ x in s₁..s₂, coreForm K Γ D (1,0) (x,Real.pi) = ∫ x in s₁..s₂, coreForm K Γ D (1,0) (x,-Real.pi) :=
    integral_congr fun x hx => by
      rw [uIcc_of_le hs] at hx
      simp only [coreForm]
      rw [h₁ x hx,h₂ x hx]
  unfold rectFlux endFlux
  rw [e]
  ring

/-- **The spherical edges carry no flux.** On the sides `φ = ±p` the surface lies on the unit sphere and its tangent plane
contains the position vector; `K` is tangent to the sphere. -/
theorem spherical_sides {K : E3 → E3} {Γ : Plane → E3} {D : Plane → Plane →L[ℝ] E3} {s₁ s₂ p : ℝ} (hs : s₁ ≤ s₂)
    (hK : ∀ X, ⟪K X,X⟫ = 0) (h : ∀ s ∈ Icc s₁ s₂, ∀ φ, φ = p ∨ φ = -p →
      ‖Γ (s,φ)‖ = 1 ∧ ⟪Γ (s,φ),D (s,φ) (1,0)⟫ = 0 ∧ ∃ v, D (s,φ) v = Γ (s,φ)) :
    rectFlux (coreForm K Γ D (0,1)) (coreForm K Γ D (1,0)) s₁ (-p) s₂ p = endFlux K Γ D s₁ s₂ p := by
  have z (φ : ℝ) (hφ : φ = p ∨ φ = -p) : ∫ x in s₁..s₂, coreForm K Γ D (1,0) (x,φ) = 0 := by
    refine (integral_congr (g := fun _ => (0:ℝ)) fun x hx => ?_).trans (by simp)
    rw [uIcc_of_le hs] at hx
    obtain ⟨n,o,v,hv⟩ := h x hx φ hφ
    refine rim_flux_zero n o ?_ (hK _)
    rw [← hv]
    unfold unitCross
    rw [inner_smul_right,crossOf_orthogonal,mul_zero]
  unfold rectFlux endFlux
  rw [z p (.inl rfl),z (-p) (.inr rfl)]
  ring

end SteklovLean.Realization.Flux
