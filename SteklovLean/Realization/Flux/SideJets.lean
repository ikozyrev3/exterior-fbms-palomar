module

public import SteklovLean.Realization.Flux.RingInverse

@[expose] public section

/-!
# First derivatives of the corrected tails

`graph_near_linear`: the derivative of the auxiliary graph of a height with `|u| ≤ q R`, `|Du| ≤ q` differs from the derivative of
the surface by `O(q)`. `side_jets`: on the tails, over the radii larger than `r₀`, the corrected surface differs from the original one by
`O(μ)` in the values and by `O(μ/r₀)` in the first derivatives, in any coordinates of space with bounded derivatives.
`side_base`: the first derivatives of the original tails have the Lipschitz constant `O(1/r₀)`.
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

theorem graph_near_linear {C : ℝ} (hC : 0 < C) : ∃ c K : ℝ, 0 < c ∧ 0 < K ∧ ∀ {η : ℝ} {V : Set Phase} {β : Phase × ℝ → Phase},
    auxiliaryFlow η V β → ContDiffOn ℝ ∞ β (V ×ˢ ball (0 : ℝ) η) →
    ∀ {Φ : Plane → E3} {D : Set Plane} {y : Plane} {R s q : ℝ} {u : Plane → ℝ} {u' : Plane →L[ℝ] ℝ}, 0 < R → R ≤ 1 → 0 ≤ q → q ≤ c →
      ContDiffAt ℝ 2 Φ y → graphScale Φ y R C → 1 ≤ ‖Φ y‖ → |s| = 1 → HasFDerivWithinAt u u' D y →
      (Φ y,(Ω (Φ y))⁻¹ • s • unitCross (fderiv ℝ Φ y)) ∈ V → (∀ v, |u' v| ≤ q*‖v‖) → |u y| < η → |u y| ≤ q*R →
      ‖auxiliaryChartGraph β Φ (fun z => s • unitCross (fderiv ℝ Φ z)) u y-Φ y‖ ≤ K*|u y| ∧ ∃ G' : Plane →L[ℝ] E3,
        HasFDerivWithinAt (auxiliaryChartGraph β Φ (fun z => s • unitCross (fderiv ℝ Φ z)) u) G' D y ∧
          ∀ v, ‖G' v-fderiv ℝ Φ y v‖ ≤ K*q*‖v‖ := by
  obtain ⟨c₀,C₀,hc₀,hC₀,main⟩ := chart_graph_differential
  obtain ⟨c₁,K,hc₁,hK,flow⟩ := uniform_flow
  let N := C₀*(1+C^3+C)*C
  have hN : 0 < N := by positivity
  refine ⟨min c₀ c₁,max K N,by positivity,by positivity,?_⟩
  intro η V β fl smooth Φ D y R s q u u' hR hR1 hq hqc hΦ sc ext hs du hp bu hη hle
  have u1 : |u y| ≤ min c₀ c₁ := (hle.trans (mul_le_of_le_one_right hq hR1)).trans hqc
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
      exact inverse_multiplier_le ext) (u y) hη (u1.trans (min_le_right _ _))).2
    exact ((norm_fst_le _).trans f).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))
  · obtain ⟨G',dG,est⟩ := main fl smooth (hΦ.differentiableAt (by norm_num)).hasFDerivAt.hasFDerivWithinAt
      dn.hasFDerivWithinAt du ext unit.self_of_nhds hp (show 0 ≤ C^3/R by positivity) (show 0 ≤ q*C by positivity) nd
      (fun v => (bu v).trans (by
        have h := mul_le_mul_of_nonneg_left (low v) (show 0 ≤ q*C by positivity)
        calc q*‖v‖ = q*C*(1/C*‖v‖) := by field_simp
          _ ≤ _ := h)) hη (u1.trans (min_le_left _ _))
    refine ⟨G',dG,fun v => (est v).trans ?_⟩
    have h₁ : |u y| * (1+C^3/R)+q*C ≤ q*(1+C^3+C) := by
      have h₂ : |u y| * (C^3/R) ≤ q*C^3 := by
        calc |u y| * (C^3/R) ≤ q*R*(C^3/R) := mul_le_mul_of_nonneg_right hle (by positivity)
          _ = q*C^3 := by field_simp
      have h₃ : |u y| ≤ q := hle.trans (mul_le_of_le_one_right hq hR1)
      linarith
    calc C₀*(|u y| * (1+C^3/R)+q*C)*‖fderiv ℝ Φ y v‖ ≤ C₀*(q*(1+C^3+C))*(C*‖v‖) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h₁ hC₀.le) (graphScale_upper hR hΦ sc v) (norm_nonneg _) (by positivity)
      _ = N*q*‖v‖ := by simp only [N]; ring
      _ ≤ _ := by gcongr; exact le_max_right _ _

/-- Coordinates of space with a bounded and Lipschitz derivative on a convex set. -/
structure spaceMap (κ : E3 → E3) (U : Set E3) (A : ℝ) : Prop where
  convex : Convex ℝ U
  smooth : ∀ X ∈ U, ContDiffAt ℝ 2 κ X
  bound : ∀ X ∈ U, ‖fderiv ℝ κ X‖ ≤ A
  lip : ∀ X ∈ U, ∀ Y ∈ U, ‖fderiv ℝ κ X-fderiv ℝ κ Y‖ ≤ A*‖X-Y‖

/-- **The first derivatives of the original tails.** -/
theorem side_base {M : Set E3} {r : E3 → ℝ} {Φ : ℝ → Plane → E3} {D : Set Plane} {r₀ R' C : ℝ} (hC : 0 < C) (uD : UniqueDiffOn ℝ D)
    (h₀ : 0 < r₀) (side : sideCharted M r Φ D (D ∩ ring r₀ R') C) {d : ℝ} (hd : d = 1 ∨ d = -1) :
    (∀ x ∈ D ∩ ring r₀ R', HasFDerivWithinAt (Φ d) (fderivWithin ℝ (Φ d) D x) (D ∩ ring r₀ R') x ∧
      ‖fderivWithin ℝ (Φ d) D x‖ ≤ C) ∧
    ∀ x y, segment ℝ x y ⊆ D ∩ ring r₀ R' → ‖fderivWithin ℝ (Φ d) D x-fderivWithin ℝ (Φ d) D y‖ ≤ C/r₀*‖x-y‖ := by
  have pt (x : Plane) (hx : x ∈ D ∩ ring r₀ R') : HasFDerivWithinAt (Φ d) (fderivWithin ℝ (Φ d) D x) (D ∩ ring r₀ R') x ∧
      ‖fderivWithin ℝ (Φ d) D x‖ ≤ C ∧ ∃ B : Plane →L[ℝ] Plane →L[ℝ] E3, HasFDerivWithinAt (fderivWithin ℝ (Φ d) D) B (D ∩ ring r₀ R') x ∧ ‖B‖ ≤ C/r₀ := by
    obtain ⟨r1,-,Ψ,cΨ,e,sc,-⟩ := side d hd x hx
    have cΨ2 : ContDiffAt ℝ 2 Ψ x := cΨ.of_le (by norm_num)
    have dΨ := (cΨ.differentiableAt (by norm_num)).hasFDerivAt
    have dΦ : HasFDerivWithinAt (Φ d) (fderiv ℝ Ψ x) D x := dΨ.hasFDerivWithinAt.congr_of_eventuallyEq e (e.self_of_nhdsWithin hx.1)
    have e₁ : fderivWithin ℝ (Φ d) D x = fderiv ℝ Ψ x := dΦ.fderivWithin (uD x hx.1)
    refine ⟨by rw [e₁]; exact dΦ.mono inter_subset_left,by
      rw [e₁]; exact ContinuousLinearMap.opNorm_le_bound _ hC.le (graphScale_upper r1 cΨ2 sc),fderiv ℝ (fderiv ℝ Ψ) x,?_,?_⟩
    · have d₂ : HasFDerivAt (fderiv ℝ Ψ) (fderiv ℝ (fderiv ℝ Ψ) x) x :=
        ((cΨ2.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
      refine (d₂.hasFDerivWithinAt.congr_of_eventuallyEq (s := D) ?_ e₁).mono inter_subset_left
      filter_upwards [eventually_eventually_nhdsWithin.mpr e,self_mem_nhdsWithin,
        (cΨ.eventually (by simp)).filter_mono nhdsWithin_le_nhds] with z hz hzD cz
      have hz' : Φ d =ᶠ[𝓝[D] z] Ψ := hz
      rw [hz'.fderivWithin_eq (hz'.self_of_nhdsWithin hzD)]
      exact (cz.differentiableAt (by norm_num)).fderivWithin (uD z hzD)
    · obtain ⟨-,-,j₂⟩ := rescaled_jet (flatRadius x) cΨ2
      have up (v w : Plane) : ‖fderiv ℝ (fderiv ℝ Ψ) x v w‖ ≤ C/r₀*‖v‖*‖w‖ := by
        have h := sc.second v w
        rw [j₂,norm_smul,norm_smul,Real.norm_eq_abs,abs_of_pos r1] at h
        have k : ‖fderiv ℝ (fderiv ℝ Ψ) x v w‖ ≤ C/flatRadius x*(‖v‖*‖w‖) := by
          rw [div_mul_eq_mul_div,le_div_iff₀ r1]
          refine le_of_mul_le_mul_left ?_ r1
          linarith
        rw [mul_assoc]
        exact k.trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hC.le h₀ hx.2.1.le) (by positivity))
      exact ContinuousLinearMap.opNorm_le_bound₂ _ (by positivity) up
  refine ⟨fun x hx => ⟨(pt x hx).1,(pt x hx).2.1⟩,fun x y hs => ?_⟩
  choose! B dB nB using fun x hx => (pt x hx).2.2
  exact (convex_segment x y).norm_image_sub_le_of_norm_hasFDerivWithin_le (𝕜 := ℝ) (fun z hz => (dB z (hs hz)).mono hs)
    (fun z hz => nB z (hs hz)) (right_mem_segment ℝ x y) (left_mem_segment ℝ x y)

/-- **The corrected tails in coordinates of space.** -/
theorem side_jets {C A : ℝ} (hC : 0 < C) (hA : 1 ≤ A) : ∃ c K : ℝ, 0 < c ∧ 0 < K ∧
    ∀ {M : Set E3} {ν : E3 → E3} {r w : E3 → ℝ} {μ η : ℝ} {V : Set Phase} {β : Phase × ℝ → Phase},
      (∀ X ∈ M, 1 ≤ ‖X‖) → normalPhases M V → auxiliaryFlow η V β → ContDiffOn ℝ ∞ β (V ×ˢ ball (0 : ℝ) η) →
      heightOn M r μ w → μ < η →
    ∀ {Φ : ℝ → Plane → E3} {D : Set Plane} {r₀ R' : ℝ}, UniqueDiffOn ℝ D → 0 < r₀ → r₀ ≤ 1 → R' ≤ 1 → μ*(1+2*C) ≤ c*r₀ →
      sideCharted M r Φ D (D ∩ ring r₀ R') C → ∀ {d s : ℝ}, d = 1 ∨ d = -1 → |s| = 1 →
      (∀ x ∈ D ∩ ring r₀ R', ν (Φ d x) = s • unitCross (fderivWithin ℝ (Φ d) D x)) →
      ∀ {κ : E3 → E3} {U : Set E3}, spaceMap κ U A → (∀ x ∈ D ∩ ring r₀ R', closedBall (Φ d x) (1/100) ⊆ U) →
        (∀ x ∈ D ∩ ring r₀ R', graphOver β ν w (Φ d x) ∈ U ∧ ‖graphOver β ν w (Φ d x)-Φ d x‖ ≤ K*μ ∧
          ‖κ (graphOver β ν w (Φ d x))-κ (Φ d x)‖ ≤ K*μ ∧ ∃ T' B' : Plane →L[ℝ] E3,
            HasFDerivWithinAt (κ ∘ graphOver β ν w ∘ Φ d) T' (D ∩ ring r₀ R') x ∧ HasFDerivWithinAt (κ ∘ Φ d) B' (D ∩ ring r₀ R') x ∧
              ‖T'-B'‖ ≤ K*(μ/r₀) ∧ ‖B'‖ ≤ K) ∧
        ∀ x y, segment ℝ x y ⊆ D ∩ ring r₀ R' →
          ‖fderivWithin ℝ (κ ∘ Φ d) (D ∩ ring r₀ R') x-fderivWithin ℝ (κ ∘ Φ d) (D ∩ ring r₀ R') y‖ ≤ K/r₀*‖x-y‖ := by
  obtain ⟨c₂,K,hc₂,hK,near⟩ := graph_near_linear hC
  let m := 1/(100*K)
  have hm : 0 < m := by positivity
  let N := max (max K (A*K)) (max (A*(K*(1+2*C))+A*K*C) (A*C+A*C*C))
  have N₀ : K ≤ N := (le_max_left _ _).trans (le_max_left _ _)
  have N₁ : A*K ≤ N := (le_max_right _ _).trans (le_max_left _ _)
  have N₂ : A*(K*(1+2*C))+A*K*C ≤ N := (le_max_left _ _).trans (le_max_right _ _)
  have N₃ : A*C+A*C*C ≤ N := (le_max_right _ _).trans (le_max_right _ _)
  have N0 : 0 < N := hK.trans_le N₀
  refine ⟨min c₂ m,N,by positivity,N0,?_⟩
  intro M ν r w μ η V β ext hV fl sm hw hη Φ D r₀ R' uD h₀ h₁ hR' hμ side d s hd hs sgn κ U hκ pl
  have dd : d*d = 1 := by rcases hd with rfl | rfl <;> norm_num
  have hd' : |d| = 1 := by rcases hd with rfl | rfl <;> simp
  have hs' : |s*d| = 1 := by rw [abs_mul,hs,hd',one_mul]
  have es : s*d*d = s := by rw [mul_assoc,dd,mul_one]
  have oO := ring_open r₀ R'
  have rad (x : Plane) (hx : x ∈ ring r₀ R') : 0 < flatRadius x ∧ flatRadius x ≤ 1 := ⟨h₀.trans hx.1,hx.2.le.trans hR'⟩
  obtain ⟨base,lipB⟩ := side_base hC uD h₀ side hd
  set W := D ∩ ring r₀ R' with hW
  have uW : UniqueDiffOn ℝ W := uD.inter oO
  set Γ := graphOver β ν w ∘ Φ d with hΓ
  have dκ {X : E3} (h : X ∈ U) : HasFDerivAt κ (fderiv ℝ κ X) X := ((hκ.smooth X h).differentiableAt (by norm_num)).hasFDerivAt
  have mΦ {x : Plane} (hx : x ∈ W) : Φ d x ∈ U := pl x hx (mem_closedBall_self (by norm_num))
  have dB {x : Plane} (hx : x ∈ W) : HasFDerivWithinAt (κ ∘ Φ d) ((fderiv ℝ κ (Φ d x)).comp (fderivWithin ℝ (Φ d) D x)) W x :=
    (dκ (mΦ hx)).comp_hasFDerivWithinAt x (base x hx).1
  have nB {x : Plane} (hx : x ∈ W) : ‖(fderiv ℝ κ (Φ d x)).comp (fderivWithin ℝ (Φ d) D x)‖ ≤ A*C :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul (hκ.bound _ (mΦ hx)) (base x hx).2 (norm_nonneg _) (by linarith))
  constructor
  · intro x hx
    obtain ⟨-,-,Ψ,cΨ,e,sc,ch⟩ := side d hd x hx
    have μb : |w (Φ d x)| ≤ μ := by rw [e.self_of_nhdsWithin hx.1]; exact hw.bound _ (chart_point ch)
    have μ0 : 0 ≤ μ := (abs_nonneg _).trans μb
    let q := μ*(1+2*C)/r₀
    have q0 : 0 ≤ q := by positivity
    have qc : q ≤ min c₂ m := (div_le_iff₀ h₀).mpr hμ
    have s₂ := hw.sides hC hη ext hV oO side (fun x hx => hx.1.le) q0 (by simp only [q]; rw [div_mul_cancel₀ _ h₀.ne']) hs'
    have eΓ : ∀ z ∈ W, auxiliaryChartGraph β (Φ d) (fun z => s • unitCross (fderivWithin ℝ (Φ d) D z)) (fun x => w (Φ d x)) z = Γ z :=
      fun z hz => by simp only [hΓ,comp_apply,graphOver,sgn z hz]; rfl
    have nbh : 𝓝[W] x = 𝓝[D] x := ring_nhds hx.2
    have gD : auxiliaryChartGraph β (Φ d) (fun z => s • unitCross (fderivWithin ℝ (Φ d) D z)) (fun x => w (Φ d x)) =ᶠ[𝓝[D] x] Γ := by
      rw [← nbh]; filter_upwards [self_mem_nhdsWithin] with z hz using eΓ z hz
    have ph : (Ψ x,(Ω (Ψ x))⁻¹ • s • unitCross (fderiv ℝ Ψ x)) ∈ V := chart_phase hV ch hs
    obtain ⟨t₁,t₂,t₃⟩ := s₂.small d hd x hx
    have e₀ : Φ d x = Ψ x := e.self_of_nhdsWithin hx.1
    have hv := s₂.height d hd x hx
    have dv : HasFDerivWithinAt (fun x => w (Φ d x)) (fderivWithin ℝ (fun x => w (Φ d x)) D x) D x :=
      ((hv.differentiableWithinAt (by norm_num)).mono_of_mem_nhdsWithin
        (by rw [← nbh]; exact self_mem_nhdsWithin)).hasFDerivWithinAt
    obtain ⟨n₁,G',n₂,n₃⟩ := near fl sm (rad x hx.2).1 (rad x hx.2).2 q0 (qc.trans (min_le_left _ _)) (cΨ.of_le (by norm_num)) sc
      (ext _ (chart_point ch)) hs dv ph t₃ t₁ t₂
    have germ : Γ =ᶠ[𝓝[D] x] auxiliaryChartGraph β Ψ (fun z => s • unitCross (fderiv ℝ Ψ z)) (fun x => w (Φ d x)) := by
      refine gD.symm.trans ?_
      filter_upwards [eventually_eventually_nhdsWithin.mpr e,self_mem_nhdsWithin,
        (cΨ.eventually (by simp)).filter_mono nhdsWithin_le_nhds] with z hz hzD cz
      have hz' : Φ d =ᶠ[𝓝[D] z] Ψ := hz
      have e₁ : Φ d z = Ψ z := hz'.self_of_nhdsWithin hzD
      have e₂ : fderivWithin ℝ (Φ d) D z = fderiv ℝ Ψ z := by
        rw [hz'.fderivWithin_eq e₁]
        exact (cz.differentiableAt (by norm_num)).fderivWithin (uD z hzD)
      simp only [auxiliaryChartGraph,e₁,e₂]
    have dΓ : HasFDerivWithinAt Γ G' W x := (n₂.congr_of_eventuallyEq germ (germ.self_of_nhdsWithin hx.1)).mono inter_subset_left
    have eΦ : fderivWithin ℝ (Φ d) D x = fderiv ℝ Ψ x := by
      rw [e.fderivWithin_eq e₀]
      exact (cΨ.differentiableAt (by norm_num)).fderivWithin (uD x hx.1)
    have dist₁ : ‖Γ x-Φ d x‖ ≤ K*μ := by
      rw [germ.self_of_nhdsWithin hx.1,e₀]
      exact n₁.trans (mul_le_mul_of_nonneg_left μb hK.le)
    have small₁ : K*μ ≤ 1/100 := by
      have h := hμ.trans (mul_le_mul_of_nonneg_right (min_le_right c₂ m) h₀.le)
      have h' : μ ≤ m := (le_mul_of_one_le_right μ0 (by linarith)).trans (h.trans (mul_le_of_le_one_right hm.le h₁))
      calc K*μ ≤ K*(1/(100*K)) := mul_le_mul_of_nonneg_left h' hK.le
        _ = 1/100 := by field_simp
    have mΓ : Γ x ∈ U := pl x hx (mem_closedBall_iff_norm.mpr (dist₁.trans small₁))
    refine ⟨mΓ,dist₁.trans (mul_le_mul_of_nonneg_right N₀ μ0),?_,(fderiv ℝ κ (Γ x)).comp G',_,(dκ mΓ).comp_hasFDerivWithinAt x dΓ,
      dB hx,?_,(nB hx).trans ((le_add_of_nonneg_right (by positivity)).trans N₃)⟩
    · have h := hκ.convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (fun X h => (dκ h).differentiableAt) hκ.bound (mΦ hx) mΓ
      calc _ ≤ A*‖Γ x-Φ d x‖ := h
        _ ≤ A*(K*μ) := mul_le_mul_of_nonneg_left dist₁ (by linarith)
        _ = A*K*μ := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right N₁ μ0
    · have split : (fderiv ℝ κ (Γ x)).comp G'-(fderiv ℝ κ (Φ d x)).comp (fderivWithin ℝ (Φ d) D x) =
          (fderiv ℝ κ (Γ x)).comp (G'-fderivWithin ℝ (Φ d) D x)+
          (fderiv ℝ κ (Γ x)-fderiv ℝ κ (Φ d x)).comp (fderivWithin ℝ (Φ d) D x) := by
        rw [ContinuousLinearMap.comp_sub,ContinuousLinearMap.sub_comp]; abel
      have g₁ : ‖G'-fderivWithin ℝ (Φ d) D x‖ ≤ K*q := by
        rw [eΦ]
        exact ContinuousLinearMap.opNorm_le_bound _ (by positivity) n₃
      have b₁ := (ContinuousLinearMap.opNorm_comp_le (fderiv ℝ κ (Γ x)) (G'-fderivWithin ℝ (Φ d) D x)).trans
        (mul_le_mul (hκ.bound _ mΓ) g₁ (norm_nonneg _) (by linarith))
      have b₂ := (ContinuousLinearMap.opNorm_comp_le (fderiv ℝ κ (Γ x)-fderiv ℝ κ (Φ d x)) (fderivWithin ℝ (Φ d) D x)).trans
        (mul_le_mul ((hκ.lip _ mΓ _ (mΦ hx)).trans (mul_le_mul_of_nonneg_left dist₁ (by linarith))) (base x hx).2 (norm_nonneg _)
          (by positivity))
      have μr : μ ≤ μ/r₀ := (le_div_iff₀ h₀).mpr (mul_le_of_le_one_right μ0 h₁)
      rw [split]
      calc _ ≤ A*(K*q)+A*(K*μ)*C := (norm_add_le _ _).trans (add_le_add b₁ b₂)
        _ ≤ A*(K*q)+A*(K*(μ/r₀))*C := by gcongr
        _ = (A*(K*(1+2*C))+A*K*C)*(μ/r₀) := by simp only [q]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right N₂ (by positivity)
  · intro x y hs
    have mx := hs (left_mem_segment ℝ x y)
    have my := hs (right_mem_segment ℝ x y)
    have l := lipB x y hs
    have dΦ : ‖Φ d x-Φ d y‖ ≤ C*‖x-y‖ :=
      (convex_segment x y).norm_image_sub_le_of_norm_hasFDerivWithin_le (𝕜 := ℝ) (fun z hz => ((base z (hs hz)).1).mono hs)
        (fun z hz => (base z (hs hz)).2) (right_mem_segment ℝ x y) (left_mem_segment ℝ x y)
    rw [(dB mx).fderivWithin (uW x mx),(dB my).fderivWithin (uW y my)]
    have split : (fderiv ℝ κ (Φ d x)).comp (fderivWithin ℝ (Φ d) D x)-(fderiv ℝ κ (Φ d y)).comp (fderivWithin ℝ (Φ d) D y) =
        (fderiv ℝ κ (Φ d x)).comp (fderivWithin ℝ (Φ d) D x-fderivWithin ℝ (Φ d) D y)+
        (fderiv ℝ κ (Φ d x)-fderiv ℝ κ (Φ d y)).comp (fderivWithin ℝ (Φ d) D y) := by
      rw [ContinuousLinearMap.comp_sub,ContinuousLinearMap.sub_comp]; abel
    have b₁ := (ContinuousLinearMap.opNorm_comp_le (fderiv ℝ κ (Φ d x)) (fderivWithin ℝ (Φ d) D x-fderivWithin ℝ (Φ d) D y)).trans
      (mul_le_mul (hκ.bound _ (mΦ mx)) l (norm_nonneg _) (by linarith))
    have b₂ := (ContinuousLinearMap.opNorm_comp_le (fderiv ℝ κ (Φ d x)-fderiv ℝ κ (Φ d y)) (fderivWithin ℝ (Φ d) D y)).trans
      (mul_le_mul ((hκ.lip _ (mΦ mx) _ (mΦ my)).trans (mul_le_mul_of_nonneg_left dΦ (by linarith))) (base y my).2 (norm_nonneg _)
        (by positivity))
    have one : 1 ≤ 1/r₀ := (one_le_div₀ h₀).mpr h₁
    rw [split]
    calc _ ≤ A*(C/r₀*‖x-y‖)+A*(C*‖x-y‖)*C := (norm_add_le _ _).trans (add_le_add b₁ b₂)
      _ = A*(C/r₀*‖x-y‖)+A*C*C*‖x-y‖*1 := by ring
      _ ≤ A*(C/r₀*‖x-y‖)+A*C*C*‖x-y‖*(1/r₀) := by gcongr
      _ = (A*C+A*C*C)/r₀*‖x-y‖ := by ring
      _ ≤ _ := by gcongr

end SteklovLean.Realization.Flux
