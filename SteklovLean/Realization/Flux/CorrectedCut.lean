module

public import SteklovLean.Realization.Flux.GlobalHeight
public import SteklovLean.Realization.Flux.LevelCurve

@[expose] public section

/-!
# The horizontal radius of the corrected graph

`flatMap κ U A`: a map `κ` from space to the plane with bounded first and Lipschitz derivatives; the horizontal coordinates at a
centre are such a map. `side_close`: in these coordinates the graph of a small height over a tail is `C¹`-close to the identity.
`radial_level`: hence its points of horizontal radius `R` form one curve `r = g(φ)` of class `C²`.
-/

noncomputable section
open Set Filter Topology Metric Function
open scoped ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace SteklovLean.Realization.Flux
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.InitialError
  SteklovLean.Realization.Finite.StackOuter SteklovLean.Realization.Finite.FreeBoundary
local notation "Plane" => ℝ × ℝ
local notation "E3" => ExteriorAmbient
local notation "Phase" => ExteriorAmbient × ExteriorAmbient
local notation "Ω" => articleSectionTwoAuxiliaryAmbientOmega

/-- **The auxiliary graph is `C¹`-close to the surface.** -/
theorem graph_near {C θ : ℝ} (hC : 0 < C) (hθ : 0 < θ) : ∃ c K : ℝ, 0 < c ∧ 0 < K ∧ ∀ {η : ℝ} {V : Set Phase} {β : Phase × ℝ → Phase},
    auxiliaryFlow η V β → ContDiffOn ℝ ∞ β (V ×ˢ ball (0 : ℝ) η) →
    ∀ {Φ : Plane → E3} {D : Set Plane} {y : Plane} {R s : ℝ} {u : Plane → ℝ} {u' : Plane →L[ℝ] ℝ}, 0 < R → R ≤ 1 →
      ContDiffAt ℝ 2 Φ y → graphScale Φ y R C → 1 ≤ ‖Φ y‖ → |s| = 1 → HasFDerivWithinAt u u' D y →
      (Φ y,(Ω (Φ y))⁻¹ • s • unitCross (fderiv ℝ Φ y)) ∈ V → (∀ v, |u' v| ≤ c*‖v‖) → |u y| < η → |u y| ≤ c*R →
      ‖auxiliaryChartGraph β Φ (fun z => s • unitCross (fderiv ℝ Φ z)) u y-Φ y‖ ≤ K*|u y| ∧ ∃ G' : Plane →L[ℝ] E3,
        HasFDerivWithinAt (auxiliaryChartGraph β Φ (fun z => s • unitCross (fderiv ℝ Φ z)) u) G' D y ∧
          ∀ v, ‖G' v-fderiv ℝ Φ y v‖ ≤ θ*‖v‖ := by
  obtain ⟨c₀,C₀,hc₀,hC₀,main⟩ := chart_graph_differential
  obtain ⟨c₁,K,hc₁,hK,flow⟩ := uniform_flow
  let N := C₀*(1+C^3+C)*C
  have hN : 0 < N := by positivity
  refine ⟨min (min c₀ c₁) (θ/N),K,by positivity,hK,?_⟩
  intro η V β fl smooth Φ D y R s u u' hR hR1 hΦ sc ext hs du hp bu hη hle
  set c := min (min c₀ c₁) (θ/N)
  have hc : 0 < c := by positivity
  have u1 : |u y| ≤ c := hle.trans (mul_le_of_le_one_right hc.le hR1)
  obtain ⟨-,j₁,j₂⟩ := rescaled_jet R hΦ
  have low (v : Plane) : 1/C*‖v‖ ≤ ‖fderiv ℝ Φ y v‖ := by
    have h := sc.lower v
    rw [j₁,norm_smul,Real.norm_eq_abs,abs_of_pos hR,div_mul_eq_mul_div,mul_div_assoc] at h
    rw [div_mul_eq_mul_div,one_mul]
    exact le_of_mul_le_mul_left h hR
  have up (v w : Plane) : ‖fderiv ℝ (fderiv ℝ Φ) y v w‖ ≤ C/R*(‖v‖*‖w‖) := by
    have h := sc.second v w
    rw [j₂,norm_smul,norm_smul,Real.norm_eq_abs,abs_of_pos hR] at h
    rw [div_mul_eq_mul_div,le_div_iff₀ hR]
    refine le_of_mul_le_mul_left ?_ hR
    linarith
  have inj : Injective (fderiv ℝ Φ y) := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have h := low v
    rw [hv,norm_zero] at h
    exact norm_le_zero_iff.mp (nonpos_of_mul_nonpos_right h (by positivity))
  obtain ⟨n₁,n₂,n₃⟩ := chart_normal hΦ inj
  have eK : C/R/(1/C)^2 = C^3/R := by field_simp
  have dn := (n₁.differentiableAt one_ne_zero).hasFDerivAt.const_smul s
  have unit : ∀ᶠ z in 𝓝 y, ‖s • unitCross (fderiv ℝ Φ z)‖ = 1 :=
    n₂.mono fun z hz => by rw [norm_smul,Real.norm_eq_abs,hs,hz,one_mul]
  have orth : ∀ᶠ z in 𝓝 y, ∀ v, ⟪s • unitCross (fderiv ℝ Φ z),fderiv ℝ Φ z v⟫ = 0 :=
    n₃.mono fun z hz v => by rw [real_inner_smul_left,hz v,mul_zero]
  have nd := normal_derivative_le (m := 1/C) (B := C/R) (by positivity) hΦ low up dn unit orth
  rw [eK] at nd
  constructor
  · have O0 : 0 < (Ω (Φ y))⁻¹ := inv_pos.mpr (articleSectionTwoAuxiliaryAmbientOmega_pos _)
    have f := (flow fl _ hp ext (by
      change ‖(Ω (Φ y))⁻¹ • s • unitCross (fderiv ℝ Φ y)‖ ≤ 3
      rw [norm_smul,unit.self_of_nhds,mul_one,Real.norm_of_nonneg O0.le]
      exact inverse_multiplier_le ext) (u y) hη (u1.trans ((min_le_left _ _).trans (min_le_right _ _)))).2
    exact (norm_fst_le _).trans f
  · obtain ⟨G',dG,est⟩ := main fl smooth (hΦ.differentiableAt (by norm_num)).hasFDerivAt.hasFDerivWithinAt
      dn.hasFDerivWithinAt du ext unit.self_of_nhds hp (show 0 ≤ C^3/R by positivity) (show 0 ≤ c*C by positivity) nd
      (fun v => (bu v).trans (by
        have h := mul_le_mul_of_nonneg_left (low v) (show 0 ≤ c*C by positivity)
        calc c*‖v‖ = c*C*(1/C*‖v‖) := by field_simp
          _ ≤ _ := h)) hη (u1.trans ((min_le_left _ _).trans (min_le_left _ _)))
    refine ⟨G',dG,fun v => (est v).trans ?_⟩
    have h₁ : |u y| * (1+C^3/R)+c*C ≤ c*(1+C^3+C) := by
      have : |u y| * (C^3/R) ≤ c*C^3 := by
        calc |u y| * (C^3/R) ≤ c*R*(C^3/R) := mul_le_mul_of_nonneg_right hle (by positivity)
          _ = c*C^3 := by field_simp
      linarith
    have h₂ : c*N ≤ θ := (le_div_iff₀ hN).mp (min_le_right _ _)
    calc C₀*(|u y| * (1+C^3/R)+c*C)*‖fderiv ℝ Φ y v‖ ≤ C₀*(c*(1+C^3+C))*(C*‖v‖) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h₁ hC₀.le) (graphScale_upper hR hΦ sc v) (norm_nonneg _) (by positivity)
      _ = c*N*‖v‖ := by simp only [N]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h₂ (norm_nonneg _)

/-- A map to the plane with bounded and Lipschitz derivative on a convex set. -/
structure flatMap (κ : E3 → Plane) (U : Set E3) (A : ℝ) : Prop where
  convex : Convex ℝ U
  smooth : ∀ X ∈ U, ContDiffAt ℝ 2 κ X
  bound : ∀ X ∈ U, ‖fderiv ℝ κ X‖ ≤ A
  lip : ∀ X ∈ U, ∀ Y ∈ U, ‖fderiv ℝ κ X-fderiv ℝ κ Y‖ ≤ A*‖X-Y‖

/-- The map `G` is `C²` on `W` and `C¹`-close to the identity. -/
structure nearId (G : Plane → Plane) (W : Set Plane) (e : ℝ) : Prop where
  smooth : ContDiffOn ℝ 2 G W
  value : ∀ x ∈ W, ‖G x-x‖ ≤ e
  deriv : ∀ x ∈ W, ∃ G' : Plane →L[ℝ] Plane, HasFDerivWithinAt G G' W x ∧ ∀ v, ‖G' v-v‖ ≤ 1/8*‖v‖

/-- **The corrected tails in horizontal coordinates**, with the regularity of the corrected graphs. -/
theorem side_close {C A : ℝ} (hC : 0 < C) (hA : 1 ≤ A) : ∃ c K : ℝ, 0 < c ∧ 0 < K ∧
    ∀ {M : Set E3} {ν : E3 → E3} {r w : E3 → ℝ} {μ η : ℝ} {V : Set Phase} {β : Phase × ℝ → Phase},
      (∀ X ∈ M, 1 ≤ ‖X‖) → normalPhases M V → auxiliaryFlow η V β → ContDiffOn ℝ ∞ β (V ×ˢ ball (0 : ℝ) η) →
      heightOn M r μ w → μ < η →
    ∀ {Φ : ℝ → Plane → E3} {D : Set Plane} {r₀ R' : ℝ}, UniqueDiffOn ℝ D → 0 < r₀ → r₀ ≤ 1 → R' ≤ 1 → μ*(1+2*C) ≤ c*r₀ →
      sideCharted M r Φ D (D ∩ ring r₀ R') C → ∀ {d s : ℝ}, d = 1 ∨ d = -1 → |s| = 1 →
      (∀ x ∈ D ∩ ring r₀ R', ν (Φ d x) = s • unitCross (fderivWithin ℝ (Φ d) D x)) →
      ContDiffOn ℝ 2 (graphOver β ν w ∘ Φ d) (D ∩ ring r₀ R') ∧
      (∀ x ∈ D ∩ ring r₀ R', Injective (fderivWithin ℝ (graphOver β ν w ∘ Φ d) D x)) ∧
      ∀ {κ : E3 → Plane} {U : Set E3}, flatMap κ U A →
        (∀ x ∈ D ∩ ring r₀ R', closedBall (Φ d x) (1/100) ⊆ U ∧ κ (Φ d x) = x) →
        nearId (κ ∘ graphOver β ν w ∘ Φ d) (D ∩ ring r₀ R') (K*μ) := by
  obtain ⟨c₁,hc₁,regular⟩ := side_regular hC
  obtain ⟨c₂,K,hc₂,hK,near⟩ := graph_near hC (show 0 < 1/(16*A) by positivity)
  let m := min (1/(16*(A*K*C))) (1/(100*K))
  have hm : 0 < m := by positivity
  refine ⟨min (min c₁ c₂) m,A*K,by positivity,by positivity,?_⟩
  intro M ν r w μ η V β ext hV fl sm hw hη Φ D r₀ R' uD h₀ h₁ hR' hμ side d s hd hs sgn
  have dd : d*d = 1 := by rcases hd with rfl | rfl <;> norm_num
  have hd' : |d| = 1 := by rcases hd with rfl | rfl <;> simp
  have hs' : |s*d| = 1 := by rw [abs_mul,hs,hd',one_mul]
  have es : s*d*d = s := by rw [mul_assoc,dd,mul_one]
  have hμ' {c : ℝ} (h : min (min c₁ c₂) m ≤ c) : μ*(1+2*C) ≤ c*r₀ := hμ.trans (mul_le_mul_of_nonneg_right h h₀.le)
  have oO := ring_open r₀ R'
  have rad (x : Plane) (hx : x ∈ ring r₀ R') : 0 < flatRadius x ∧ flatRadius x ≤ 1 := ⟨h₀.trans hx.1,hx.2.le.trans hR'⟩
  have s₁ := hw.sides hC hη ext hV oO side (fun x hx => hx.1.le) hc₁.le (hμ' ((min_le_left _ _).trans (min_le_left _ _))) hs'
  have s₂ := hw.sides hC hη ext hV oO side (fun x hx => hx.1.le) hc₂.le (hμ' ((min_le_left _ _).trans (min_le_right _ _))) hs'
  obtain ⟨-,reg,inj⟩ := regular fl sm uD oO hs' rad s₁ d hd
  simp only [es] at reg inj
  set W := D ∩ ring r₀ R' with hW
  set Γ := graphOver β ν w ∘ Φ d with hΓ
  have eΓ : ∀ z ∈ W, auxiliaryChartGraph β (Φ d) (fun z => s • unitCross (fderivWithin ℝ (Φ d) D z)) (fun x => w (Φ d x)) z = Γ z :=
    fun z hz => by simp only [hΓ,comp_apply,graphOver,sgn z hz]; rfl
  have nbh {x : Plane} (hx : x ∈ W) : 𝓝[W] x = 𝓝[D] x := nhdsWithin_inter_of_mem' (nhdsWithin_le_nhds (oO.mem_nhds hx.2))
  have gD {x : Plane} (hx : x ∈ W) : auxiliaryChartGraph β (Φ d) (fun z => s • unitCross (fderivWithin ℝ (Φ d) D z))
      (fun x => w (Φ d x)) =ᶠ[𝓝[D] x] Γ := by
    rw [← nbh hx]; filter_upwards [self_mem_nhdsWithin] with z hz using eΓ z hz
  have regΓ : ContDiffOn ℝ 2 Γ W := reg.congr fun z hz => (eΓ z hz).symm
  refine ⟨regΓ,fun x hx => by rw [← (gD hx).fderivWithin_eq (eΓ x hx)]; exact inj x hx,fun {κ U} hκ pl => ?_⟩
  have pt (x : Plane) (hx : x ∈ W) : Γ x ∈ U ∧ ‖κ (Γ x)-x‖ ≤ A*K*μ ∧
      ∃ G' : Plane →L[ℝ] Plane, HasFDerivWithinAt (κ ∘ Γ) G' W x ∧ ∀ v, ‖G' v-v‖ ≤ 1/8*‖v‖ := by
    obtain ⟨-,-,Ψ,cΨ,e,sc,ch⟩ := side d hd x hx
    obtain ⟨-,-,ph⟩ : True ∧ True ∧ (Ψ x,(Ω (Ψ x))⁻¹ • s • unitCross (fderiv ℝ Ψ x)) ∈ V := ⟨trivial,trivial,chart_phase hV ch hs⟩
    obtain ⟨t₁,t₂,t₃⟩ := s₂.small d hd x hx
    have e₀ : Φ d x = Ψ x := e.self_of_nhdsWithin hx.1
    have hv := s₂.height d hd x hx
    have dv : HasFDerivWithinAt (fun x => w (Φ d x)) (fderivWithin ℝ (fun x => w (Φ d x)) D x) D x :=
      ((hv.differentiableWithinAt (by norm_num)).mono_of_mem_nhdsWithin
        (by rw [← nbh hx]; exact self_mem_nhdsWithin)).hasFDerivWithinAt
    obtain ⟨n₁,G',n₂,n₃⟩ := near fl sm (rad x hx.2).1 (rad x hx.2).2 (cΨ.of_le (by norm_num)) sc (ext _ (chart_point ch)) hs dv ph t₃ t₁ t₂
    have germ : Γ =ᶠ[𝓝[D] x] auxiliaryChartGraph β Ψ (fun z => s • unitCross (fderiv ℝ Ψ z)) (fun x => w (Φ d x)) := by
      refine (gD hx).symm.trans ?_
      filter_upwards [eventually_eventually_nhdsWithin.mpr e,self_mem_nhdsWithin,
        (cΨ.eventually (by simp)).filter_mono nhdsWithin_le_nhds] with z hz hzD cz
      have hz' : Φ d =ᶠ[𝓝[D] z] Ψ := hz
      have e₁ : Φ d z = Ψ z := hz'.self_of_nhdsWithin hzD
      have e₂ : fderivWithin ℝ (Φ d) D z = fderiv ℝ Ψ z := by
        rw [hz'.fderivWithin_eq e₁]
        exact (cz.differentiableAt (by norm_num)).fderivWithin (uD z hzD)
      simp only [auxiliaryChartGraph,e₁,e₂]
    have dΓ : HasFDerivWithinAt Γ G' W x := (n₂.congr_of_eventuallyEq germ (germ.self_of_nhdsWithin hx.1)).mono inter_subset_left
    have μb : |w (Φ d x)| ≤ μ := by rw [e₀]; exact hw.bound _ (chart_point ch)
    have μ0 : 0 ≤ μ := (abs_nonneg _).trans μb
    have μm : μ ≤ m := by
      have h := hμ' (min_le_right (min c₁ c₂) m)
      have : μ ≤ μ*(1+2*C) := le_mul_of_one_le_right μ0 (by linarith)
      exact this.trans (h.trans (mul_le_of_le_one_right hm.le h₁))
    have dist₁ : ‖Γ x-Φ d x‖ ≤ K*μ := by
      rw [germ.self_of_nhdsWithin hx.1,e₀]
      exact n₁.trans (mul_le_mul_of_nonneg_left μb hK.le)
    have small₁ : K*μ ≤ 1/100 := by
      have := mul_le_mul_of_nonneg_left (μm.trans (min_le_right _ _)) hK.le
      calc K*μ ≤ K*(1/(100*K)) := this
        _ = 1/100 := by field_simp
    have small₂ : A*(K*μ)*C ≤ 1/16 := by
      have := mul_le_mul_of_nonneg_left (μm.trans (min_le_left _ _)) (show 0 ≤ A*K*C by positivity)
      calc A*(K*μ)*C = A*K*C*μ := by ring
        _ ≤ A*K*C*(1/(16*(A*K*C))) := this
        _ = 1/16 := by field_simp
    obtain ⟨ball,eκ⟩ := pl x hx
    have mΦ : Φ d x ∈ U := ball (mem_closedBall_self (by norm_num))
    have mΓ : Γ x ∈ U := ball (mem_closedBall_iff_norm.mpr (dist₁.trans small₁))
    have dκ {X : E3} (h : X ∈ U) : HasFDerivAt κ (fderiv ℝ κ X) X := ((hκ.smooth X h).differentiableAt (by norm_num)).hasFDerivAt
    refine ⟨mΓ,?_,(fderiv ℝ κ (Γ x)).comp G',(dκ mΓ).comp_hasFDerivWithinAt x dΓ,fun v => ?_⟩
    · have h := hκ.convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (fun X h => (dκ h).differentiableAt) hκ.bound mΦ mΓ
      rw [eκ] at h
      calc _ ≤ A*‖Γ x-Φ d x‖ := h
        _ ≤ A*(K*μ) := mul_le_mul_of_nonneg_left dist₁ (by linarith)
        _ = _ := by ring
    · have dΦ : HasFDerivWithinAt (Φ d) (fderiv ℝ Ψ x) W x :=
        (((cΨ.differentiableAt (by norm_num)).hasFDerivAt.hasFDerivWithinAt).congr_of_eventuallyEq e e₀).mono inter_subset_left
      have id₁ : HasFDerivWithinAt (κ ∘ Φ d) ((fderiv ℝ κ (Φ d x)).comp (fderiv ℝ Ψ x)) W x := (dκ mΦ).comp_hasFDerivWithinAt x dΦ
      have id₂ : HasFDerivWithinAt (κ ∘ Φ d) (ContinuousLinearMap.id ℝ Plane) W x :=
        (hasFDerivWithinAt_id x W).congr (fun z hz => (pl z hz).2) eκ
      have eq := DFunLike.congr_fun ((uD.inter oO x hx).eq id₁ id₂) v
      change fderiv ℝ κ (Φ d x) (fderiv ℝ Ψ x v) = v at eq
      have split : (fderiv ℝ κ (Γ x)).comp G' v-v = fderiv ℝ κ (Γ x) (G' v-fderiv ℝ Ψ x v)+
          (fderiv ℝ κ (Γ x)-fderiv ℝ κ (Φ d x)) (fderiv ℝ Ψ x v) := by
        rw [sub_apply,eq,map_sub]
        change fderiv ℝ κ (Γ x) (G' v)-v = _
        abel
      have b₁ : ‖fderiv ℝ κ (Γ x) (G' v-fderiv ℝ Ψ x v)‖ ≤ A*(1/(16*A)*‖v‖) :=
        ((fderiv ℝ κ (Γ x)).le_opNorm _).trans (mul_le_mul (hκ.bound _ mΓ) (n₃ v) (norm_nonneg _) (by linarith))
      have b₂ : ‖(fderiv ℝ κ (Γ x)-fderiv ℝ κ (Φ d x)) (fderiv ℝ Ψ x v)‖ ≤ A*(K*μ)*(C*‖v‖) :=
        (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul
          ((hκ.lip _ mΓ _ mΦ).trans (mul_le_mul_of_nonneg_left dist₁ (by linarith)))
          (graphScale_upper (rad x hx.2).1 (cΨ.of_le (by norm_num)) sc v) (norm_nonneg _) (by positivity))
      rw [split]
      refine (norm_add_le _ _).trans ((add_le_add b₁ b₂).trans ?_)
      have e₁ : A*(1/(16*A)*‖v‖) = 1/16*‖v‖ := by field_simp
      have e₂ := mul_le_mul_of_nonneg_right small₂ (norm_nonneg v)
      rw [e₁]
      linarith
  refine ⟨fun x hx => ?_,fun x hx => (pt x hx).2.1,fun x hx => (pt x hx).2.2⟩
  exact (hκ.smooth _ (pt x hx).1).comp_contDiffWithinAt x (regΓ x hx)

/-! ### The level curve -/

theorem plane_abs {v : Plane} {e : ℝ} (h : ‖v‖ ≤ e) : |v.1| ≤ e ∧ |v.2| ≤ e := ⟨(norm_fst_le v).trans h,(norm_snd_le v).trans h⟩

/-- **The points of horizontal radius `R`.** -/
theorem radial_level {G : Plane → Plane} {W : Set Plane} {I : Set ℝ} {a b e R : ℝ} (uI : UniqueDiffOn ℝ I) (h : nearId G W e)
    (mem : ∀ φ ∈ I, ∀ r ∈ Ioo a b, r • cutNormal φ ∈ W) (he : 0 ≤ e) (ha : 16*e ≤ a) (ha0 : 0 < a) (h₁ : a < R-2*e) (h₂ : R+2*e < b) :
    ∃ g : ℝ → ℝ, ContDiffOn ℝ 2 g I ∧ ∀ φ ∈ I, g φ ∈ Icc (R-2*e) (R+2*e) ∧
      ∀ r ∈ Ioo a b, flatRadius (G (r • cutNormal φ)) = R ↔ r = g φ := by
  let P : Plane → Plane := fun y => y.2 • cutNormal y.1
  have sP : ContDiff ℝ 2 P := by
    unfold P cutNormal
    exact contDiff_snd.smul ((Real.contDiff_cos.comp contDiff_fst).prodMk (Real.contDiff_sin.comp contDiff_fst))
  have mP : MapsTo P (I ×ˢ Ioo a b) W := fun y hy => mem _ hy.1 _ hy.2
  let q : Plane → ℝ := fun y => (G (P y)).1^2+(G (P y)).2^2
  have uS : UniqueDiffOn ℝ (I ×ˢ Ioo a b) := uI.prod isOpen_Ioo.uniqueDiffOn
  have sG : ContDiffOn ℝ 2 (G ∘ P) (I ×ˢ Ioo a b) := h.smooth.comp sP.contDiffOn mP
  have hsq : ContDiffOn ℝ 2 q (I ×ˢ Ioo a b) := (sG.fst.pow 2).add (sG.snd.pow 2)
  have cs (φ : ℝ) : |Real.cos φ| ≤ 1 ∧ |Real.sin φ| ≤ 1 := ⟨Real.abs_cos_le_one φ,Real.abs_sin_le_one φ⟩
  have cs' (φ : ℝ) : |Real.cos φ|+|Real.sin φ| ≤ 3/2 := by
    have := Real.sin_sq_add_cos_sq φ
    rw [← sq_abs (Real.sin φ),← sq_abs (Real.cos φ)] at this
    nlinarith [sq_nonneg (|Real.cos φ|-|Real.sin φ|),abs_nonneg (Real.cos φ),abs_nonneg (Real.sin φ)]
  have lin (φ x y t : ℝ) (hx : |x| ≤ t) (hy : |y| ≤ t) : |Real.cos φ*x+Real.sin φ*y| ≤ 3/2*t := by
    have t0 := (abs_nonneg x).trans hx
    calc _ ≤ |Real.cos φ| * |x|+|Real.sin φ| * |y| := by rw [← abs_mul,← abs_mul]; exact abs_add_le _ _
      _ ≤ |Real.cos φ| * t+|Real.sin φ| * t :=
        add_le_add (mul_le_mul_of_nonneg_left hx (abs_nonneg _)) (mul_le_mul_of_nonneg_left hy (abs_nonneg _))
      _ = (|Real.cos φ|+|Real.sin φ|)*t := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (cs' φ) t0
  have val {φ r : ℝ} (hφ : φ ∈ I) (hr : r ∈ Ioo a b) : |q (φ,r)-r^2| ≤ 3*r*e+2*e^2 := by
    have r0 : 0 < r := ha0.trans hr.1
    set x := G (P (φ,r))-P (φ,r) with hx
    obtain ⟨b₁,b₂⟩ := plane_abs (h.value _ (mem φ hφ r hr))
    change |x.1| ≤ e at b₁
    change |x.2| ≤ e at b₂
    have e₁ : (G (P (φ,r))).1 = r*Real.cos φ+x.1 := by simp [hx,P,cutNormal]
    have e₂ : (G (P (φ,r))).2 = r*Real.sin φ+x.2 := by simp [hx,P,cutNormal]
    have l := lin φ _ _ _ b₁ b₂
    have key : q (φ,r)-r^2 = 2*r*(Real.cos φ*x.1+Real.sin φ*x.2)+(x.1^2+x.2^2) := by
      simp only [q,e₁,e₂]
      linear_combination r^2*Real.sin_sq_add_cos_sq φ
    have q₁ : x.1^2 ≤ e^2 := sq_le_sq' (abs_le.mp b₁).1 (abs_le.mp b₁).2
    have q₂ : x.2^2 ≤ e^2 := sq_le_sq' (abs_le.mp b₂).1 (abs_le.mp b₂).2
    obtain ⟨l₁,l₂⟩ := abs_le.mp l
    have m₁ := mul_le_mul_of_nonneg_left l₁ (show 0 ≤ 2*r by linarith)
    have m₂ := mul_le_mul_of_nonneg_left l₂ (show 0 ≤ 2*r by linarith)
    rw [key,abs_le]
    constructor <;> nlinarith [sq_nonneg x.1,sq_nonneg x.2,sq_nonneg e]
  have R0 : 0 < R := by linarith
  have pos : ∀ y ∈ I ×ˢ Ioo a b, 0 < fderivWithin ℝ q (I ×ˢ Ioo a b) y (0,1) := fun y hy => by
    obtain ⟨φ,r⟩ := y
    have hr : r ∈ Ioo a b := hy.2
    have r0 : 0 < r := ha0.trans hr.1
    obtain ⟨G',dG,nG⟩ := h.deriv _ (mP hy)
    have dP := (sP.contDiffAt (x := (φ,r))).differentiableAt (by norm_num) |>.hasFDerivAt
    have dP₂ : fderiv ℝ P (φ,r) (0,1) = cutNormal φ := by
      have l : HasDerivAt (fun t : ℝ => ((φ,t) : Plane)) (0,1) r := (hasDerivAt_const _ _).prodMk (hasDerivAt_id' _)
      have k : HasDerivAt (fun t : ℝ => t • cutNormal φ) ((1:ℝ) • cutNormal φ) r := (hasDerivAt_id' r).smul_const _
      rw [one_smul] at k
      exact (HasFDerivAt.comp_hasDerivAt r dP l).unique k
    have dGP := dG.comp (φ,r) dP.hasFDerivWithinAt mP
    have dq := (((hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ)).comp_hasFDerivWithinAt (φ,r) dGP).pow 2).add
      (((hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ)).comp_hasFDerivWithinAt (φ,r) dGP).pow 2)
    have e₀ : fderivWithin ℝ q (I ×ˢ Ioo a b) (φ,r) = _ := HasFDerivWithinAt.fderivWithin dq (uS _ hy)
    have n1 : ‖cutNormal φ‖ ≤ 1 := max_le (cs φ).1 (cs φ).2
    obtain ⟨b₁,b₂⟩ := plane_abs (h.value _ (mP hy))
    obtain ⟨c₁,c₂⟩ := plane_abs ((nG (cutNormal φ)).trans (mul_le_mul_of_nonneg_left n1 (by norm_num)))
    set x := G (P (φ,r))-P (φ,r) with hx
    set z := G' (cutNormal φ)-cutNormal φ with hz
    have e₁ : (G (P (φ,r))).1 = r*Real.cos φ+x.1 := by simp [hx,P,cutNormal]
    have e₂ : (G (P (φ,r))).2 = r*Real.sin φ+x.2 := by simp [hx,P,cutNormal]
    have e₃ : (G' (cutNormal φ)).1 = Real.cos φ+z.1 := by simp [hz,cutNormal]
    have e₄ : (G' (cutNormal φ)).2 = Real.sin φ+z.2 := by simp [hz,cutNormal]
    have key : fderivWithin ℝ q (I ×ˢ Ioo a b) (φ,r) (0,1) =
        2*((r*Real.cos φ+x.1)*(Real.cos φ+z.1)+(r*Real.sin φ+x.2)*(Real.sin φ+z.2)) := by
      rw [e₀]
      simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,ContinuousLinearMap.comp_apply,dP₂,comp_apply,
        ContinuousLinearMap.coe_fst',ContinuousLinearMap.coe_snd',e₁,e₂,e₃,e₄,smul_eq_mul]
      norm_num
      ring
    rw [key]
    have l₁ := (abs_le.mp (lin φ _ _ _ c₁ c₂)).1
    have l₂ := (abs_le.mp (lin φ _ _ _ b₁ b₂)).1
    have p₁ : |x.1*z.1| ≤ e*(1/8) := by
      rw [abs_mul]; exact mul_le_mul b₁ (c₁.trans (by norm_num)) (abs_nonneg _) he
    have p₂ : |x.2*z.2| ≤ e*(1/8) := by
      rw [abs_mul]; exact mul_le_mul b₂ (c₂.trans (by norm_num)) (abs_nonneg _) he
    have k₁ := mul_le_mul_of_nonneg_left l₁ r0.le
    have ident : (r*Real.cos φ+x.1)*(Real.cos φ+z.1)+(r*Real.sin φ+x.2)*(Real.sin φ+z.2) =
        r+r*(Real.cos φ*z.1+Real.sin φ*z.2)+(Real.cos φ*x.1+Real.sin φ*x.2)+(x.1*z.1+x.2*z.2) := by
      linear_combination r*Real.sin_sq_add_cos_sq φ
    rw [ident]
    have er : 16*e ≤ r := ha.trans hr.1.le
    linarith [(abs_le.mp p₁).1,(abs_le.mp p₂).1]
  have vals : ∀ φ ∈ I, q (φ,R-2*e) ≤ R^2 ∧ R^2 ≤ q (φ,R+2*e) := fun φ hφ => by
    have v₁ := abs_le.mp (val hφ (r := R-2*e) ⟨h₁,by linarith⟩)
    have v₂ := abs_le.mp (val hφ (r := R+2*e) ⟨by linarith,h₂⟩)
    constructor <;> nlinarith
  obtain ⟨g,cg,hg⟩ := level_graph uI (c := R^2) hsq pos h₁ (by linarith : R-2*e ≤ R+2*e) h₂ vals
  refine ⟨g,cg,fun φ hφ => ⟨(hg φ hφ).1,fun r hr => ?_⟩⟩
  rw [← (hg φ hφ).2 r hr]
  have p : 0 ≤ q (φ,r) := by positivity
  change √(q (φ,r)) = R ↔ _
  rw [Real.sqrt_eq_iff_mul_self_eq p R0.le,← sq]

end SteklovLean.Realization.Flux
