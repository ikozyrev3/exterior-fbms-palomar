module

public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import SteklovLean.Realization.Finite.GenusZeroMatchingHolder
public import SteklovLean.Realization.Finite.InitialHalfData
public import SteklovLean.Realization.Finite.WideRing

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# The half gap of the doubling on the wide annulus

The vertical half gap at the half centres is defined on the annulus `ρ/8 ≤ |x| ≤ 16ρ`, `ρ = √τ`, and
has size `O(τ |log τ|)` in the scaled `C^{4,α}` norm there, uniformly on the force ball.
-/

noncomputable section
open Set Filter Metric Function
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite.InitialError
open BridgeScale ScaledHolder ForceBallField
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
private abbrev Plane := ℝ × ℝ

/-- The numerical size of the gap on one dyadic ring of the wide annulus. -/
theorem wide_size {τ a β r P E l : ℝ} (ht : 0 < τ) (hP : 0 ≤ P) (hE : 0 ≤ E) (hl : 1 ≤ l)
    (hlt : l*τ ≤ 1) (hp : 0 < a) (ha : a ≤ 2*τ) (hb : |β| ≤ 2*a) (hr : 0 < r) (hr1 : r ≤ 1)
    (hr2 : r^2 ≤ 64*τ) {m : ℝ} (hm : m ≤ 10*l) :
    P*(a*(1+m)+|β| *r)+a*(E*l^2*r^2) ≤ (26*P+128*E)*(τ*l) := by
  have h₁ : a*(1+m) ≤ 22*(τ*l) := by
    calc a*(1+m) ≤ a*(11*l) := mul_le_mul_of_nonneg_left (by linarith) hp.le
      _ ≤ 2*τ*(11*l) := mul_le_mul_of_nonneg_right ha (by positivity)
      _ = _ := by ring
  have h₂ : |β| *r ≤ 4*(τ*l) := by
    calc |β| *r ≤ 2*a*1 := mul_le_mul hb hr1 hr.le (by positivity)
      _ ≤ 4*(τ*1) := by linarith
      _ ≤ 4*(τ*l) := by gcongr
  have h₃ : a*(E*l^2*r^2) ≤ 128*E*(τ*l) := by
    calc a*(E*l^2*r^2) ≤ 2*τ*(E*l^2*(64*τ)) := by gcongr
      _ = 128*E*(τ*l)*(l*τ) := by ring
      _ ≤ 128*E*(τ*l)*1 := mul_le_mul_of_nonneg_left hlt (by positivity)
      _ = _ := mul_one _
  have h₄ := mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) hP
  linarith

variable {U V : Type} [Fintype U] [Fintype V]

/-- The vertical half gap at the half centre `j` has size `C τ |log τ|` in `C^{4,α}` on `ρ/8 < |x| < 16ρ`, for
every middle graph `B` of the critical annulus in the chart of the mark. -/
def wideHalfGap {d : ℝ} (A : FiniteDoublingData (realizationCriticalParameter d) U V) (τ α r₀ C : ℝ) (j : V) : Prop :=
  let c := realizationCriticalParameter d
  let ρ := Real.sqrt τ
  let θ := Real.Angle.toReal (A.boundaryAngle j)
  ∃ W : Plane → Plane, (∀ x : Plane, ‖x‖ ≤ 32*ρ → 0 ≤ x.1 →
      nativeBoundaryHorizontal c θ (W x) = x ∧ ‖W x‖ ≤ 4*‖x‖ ∧ 0 ≤ (W x).1) ∧
    ∀ B : Plane → ℝ, (∀ x ∈ ball (0:Plane) r₀, ∃ w : Plane, ‖w‖ ≤ 4*‖x‖ ∧
        nativeBoundaryHorizontal c θ w = x ∧ nativeBoundaryChartHeight c θ w = B x) →
      let u := fun ξ : ℂ => heightGraphAreaDensity (pull B) ξ*
        finiteDoublingVerticalHalfGapPullback θ τ d A (W (ξ.re,ξ.im))
      let v := fun x : EuclideanSpace ℝ (Fin 2) => u (complexPlaneIsometry.symm x)
      MemScaledHolder (AuxGraph.domain true ρ) 4 α ρ v ∧
      scaledHolderNorm (AuxGraph.domain true ρ) 4 α ρ v ≤ C*(τ*|Real.log τ|)

/-- The expansion of the half gap at the half centre `j` on the dyadic annuli `ρ/8 ≤ r ≤ 8ρ`, together with the bounds of
the waist and of the force. -/
def halfGapTail {d : ℝ} (A : FiniteDoublingData (realizationCriticalParameter d) U V) (τ α R δ C : ℝ) (j : V) : Prop :=
  let c := realizationCriticalParameter d
  let ρ := Real.sqrt τ
  let θ := Real.Angle.toReal (A.boundaryAngle j)
  let a := τ*A.boundaryWeight j
  let β := a*finiteDoublingBoundaryForce d A j/c
  let W := fun x : Plane => invFunOn
    (fun w => w+(c⁻¹ • nativeBoundaryHorizontal c θ w-w)) (ball 0 R) (c⁻¹ • x)
  let Q := fun ξ : ℂ => finiteDoublingVerticalHalfGapPullback θ τ d A (W (ξ.re,ξ.im)) -
    articleCatenoidLogTail a ‖ξ‖ - a*articleBridgeHalfTailCorrection 1 ‖ξ‖ (Complex.arg ξ) - β*ξ.im
  0 < a ∧ a ≤ 2*τ ∧ |finiteDoublingBoundaryForce d A j| ≤ 1 ∧ |Real.log (2/a)| ≤ 4*|Real.log τ|+Real.log 8 ∧
  (∀ x ∈ closedBall (0:Plane) δ, 0 ≤ x.1 → nativeBoundaryHorizontal c θ (W x) = x ∧ ‖W x‖ ≤ 4*‖x‖ ∧ 0 ≤ (W x).1) ∧
  ∀ r : ℝ, ρ/8 ≤ r → r ≤ 8*ρ → MemScaledHolder (complexHalfAnnulus r (2*r)) 4 α r Q ∧
    scaledHolderNorm (complexHalfAnnulus r (2*r)) 4 α r Q ≤ a*(C*(4+2*Real.log 20)*|Real.log τ|^2*r^2)

/-- **The half gap on the wide annulus**, from its expansion on the dyadic annuli. -/
theorem wide_half_core {G α r₀ R δ C : ℝ} (hg : 0 < G) (hα : 0 < α) (hα1 : α < 1) (hr₀ : 0 < r₀) (hδ : 0 < δ)
    (hC : 0 < C) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ u₀ : ℝ, u₀ ≤ -G →
      let τ := finiteDoublingWaistScale u₀ d
      ∀ (A : FiniteDoublingData (realizationCriticalParameter d) U V) (j : V),
        halfGapTail A τ α R δ C j → wideHalfGap A τ α r₀ C' j := by
  obtain ⟨t,E,ht,hE,harea⟩ := doubling_halfGap_area_window hα hα1 hC
  obtain ⟨P,hP,princ⟩ := articleHalfGapPrincipal_holder 4 hα hα1
  let E' := E*(4+2*Real.log 20)
  have l20 : 0 ≤ Real.log 20 := Real.log_nonneg (by norm_num)
  have hE' : 0 < E' := by unfold E'; positivity
  let C' := 26*P+128*E'
  have hC' : 0 < C' := by unfold C'; positivity
  refine ⟨8^5*(7*C'),by positivity,?_⟩
  have hsmall : 0 < min (r₀/64) (min (t/64) (min (δ/128) (1/64))) := by positivity
  have hlt : ∀ᶠ t : ℝ in 𝓝[>] 0, |Real.log t| *t ≤ 1 := by
    have : Tendsto (fun t => Real.log t*t) (𝓝[>] 0) (𝓝 0) := by
      simpa using tendsto_log_mul_rpow_nhdsGT_zero (r := 1) one_pos
    filter_upwards [this.abs.eventually_lt_const (show |(0:ℝ)| < 1 by simp),self_mem_nhdsWithin]
      with t h h0
    rw [abs_mul,abs_of_pos (show 0 < t from h0)] at h
    exact h.le
  filter_upwards [harea,waist_eventually_small hg hsmall,
    self_mem_nhdsWithin,(eventually_lt_nhds (by norm_num : (0:ℝ) < 1/2)).filter_mono nhdsWithin_le_nhds,
    waist_eventually hg (Real.tendsto_log_nhdsGT_zero.eventually_le_atBot (-1)),waist_eventually hg hlt]
    with d ha hρ hd hd1 small hlt u₀ hvar τ A j tail
  change 0 < d at hd
  replace hρ := hρ _ hvar
  unfold wideHalfGap
  intro c ρ θ
  have hτ : 0 < τ := finiteDoublingWaistScale_pos _ _
  have hρ0 : 0 < ρ := Real.sqrt_pos.mpr hτ
  have ρ2 : ρ^2 = τ := Real.sq_sqrt hτ.le
  have hl1 : Real.log τ ≤ -1 := small _ hvar
  have hs : 1 ≤ |Real.log τ| := by linarith only [hl1,neg_le_abs (Real.log τ)]
  have hlτ : |Real.log τ| *τ ≤ 1 := hlt _ hvar
  let a := τ*A.boundaryWeight j
  let β := a*finiteDoublingBoundaryForce d A j/c
  let W := fun x : Plane => invFunOn
    (fun w => w+(c⁻¹ • nativeBoundaryHorizontal c θ w-w)) (ball 0 R) (c⁻¹ • x)
  let V := fun ξ : ℂ => finiteDoublingVerticalHalfGapPullback θ τ d A (W (ξ.re,ξ.im))
  obtain ⟨G,_,_,hgraph,hu⟩ := ha
  have hρ' : ρ ≤ r₀/64 ∧ ρ ≤ t/64 ∧ ρ ≤ δ/128 ∧ ρ ≤ 1/64 := by simpa only [le_min_iff] using hρ
  obtain ⟨s₁,s₂,s₃,s₄⟩ := hρ'
  obtain ⟨ha,ha2,hforce,hlog,hmap,hest⟩ := tail
  change 0 < a at ha
  change a ≤ 2*τ at ha2
  have hc : 1/2 ≤ c := realizationCriticalParameter_ge_half hd1.le
  have hb : |β| ≤ 2*a := by
    unfold β
    rw [abs_div,abs_mul,abs_of_pos ha,abs_of_pos (by linarith only [hc] : 0 < c)]
    apply (div_le_iff₀ (by linarith only [hc] : 0 < c)).mpr
    linarith only [mul_le_mul_of_nonneg_left hforce ha.le,mul_le_mul_of_nonneg_left hc ha.le]
  refine ⟨W,fun x hx h0 => hmap x (by rw [mem_closedBall_zero_iff]; linarith) h0,?_⟩
  intro B hB u v
  have eq (ξ : ℂ) (hξ : ‖ξ‖ < 32*ρ) : pull B ξ = G ξ := by
    have hx : ‖((ξ.re,ξ.im) : Plane)‖ ≤ ‖ξ‖ := sup_le ξ
    obtain ⟨w,hw,he,hh⟩ := hB (ξ.re,ξ.im) (by rw [mem_ball_zero_iff]; linarith only [hx,hξ,s₁,hρ0])
    exact hh.symm.trans ((hgraph ξ (by linarith only [hξ,s₂,ht])).2 (A.boundaryAngle j) w hw he).symm
  have log8 : Real.log 8 ≤ 5/2 := by
    rw [show (8:ℝ) = 2^3 by norm_num,Real.log_pow]
    have := Real.log_two_lt_d9
    push_cast; linarith
  refine BridgeTail.wide_domain true (k := 4) (A := C'*(τ*|Real.log τ|)) hα hα1 hρ0
    (by positivity) (fun r hr => ?_) |>.imp id fun n => n.trans (le_of_eq (by push_cast; ring))
  have hr0 : 0 < r := (by positivity : 0 < ρ/8).trans_le hr.1
  have hr1 : r ≤ 1 := by linarith only [hr.2,s₄]
  have hlo : articleInitialErrorMatchingRadius τ / 20 ≤ r := by
    have : articleInitialErrorMatchingRadius τ = 5/2*ρ := by
      simp [articleInitialErrorMatchingRadius,articleInitialErrorRho,ρ]
    rw [this]; linarith only [hr.1]
  have hx := hu τ a β r 20 V hτ hs ha hlog hb (by norm_num) hlo hr0 hr1
    (by linarith only [hr.2,s₂,hρ0])
  obtain ⟨hmem,hbound⟩ := hest r hr.1 hr.2
  simp only [articleHalfGapPrincipal,← sub_sub] at hx
  obtain ⟨hmem',hbound'⟩ := hx hmem hbound
  simp only [sub_sub] at hmem' hbound'
  obtain ⟨mp,np⟩ := princ a β r ha hr0 hr1
  have hS := complexHalfAnnulus_uniqueDiffOn hr0 (by linarith only [hr0] : r < 2*r)
  have ms := hmem'.add mp hS
  have ns := (scaledHolderNorm_add_le hS hmem' mp).trans (add_le_add hbound' np)
  have ep : EqOn u (fun z => heightGraphAreaDensity G z*V z-
      (articleCatenoidLogTail a ‖z‖+a*articleBridgeHalfTailCorrection 1 ‖z‖ (Complex.arg z)+β*z.im)+
        articleHalfGapPrincipal a β z) (complexHalfAnnulus r (2*r)) := by
    intro ξ hξ
    have e : fderiv ℝ (pull B) ξ = fderiv ℝ G ξ := by
      have he : pull B =ᶠ[𝓝 ξ] G := by
        filter_upwards [(continuous_norm.continuousAt (x := ξ)).eventually_lt_const
          (show ‖ξ‖ < 32*ρ by linarith only [hξ.1.2,hr.2,hρ0])] with z hz1
        exact eq z hz1
      exact he.fderiv_eq
    simp only [u,articleHalfGapPrincipal]
    unfold heightGraphAreaDensity
    rw [e]
    simp only [V]; ring
  change MemScaledHolder (complexHalfAnnulus r (2*r)) 4 α r u ∧
    scaledHolderNorm (complexHalfAnnulus r (2*r)) 4 α r u ≤ _
  refine ⟨ms.congr ep.symm,?_⟩
  unfold scaledHolderNorm
  rw [eScaledHolderNorm_congr _ _ _ _ ep]
  refine ns.trans ?_
  have hm : |Real.log (2/a*r)| ≤ 10*|Real.log τ| := by
    have hr3 : |Real.log r| ≤ |Real.log τ|/2+Real.log 8 := by
      rw [abs_of_nonpos (Real.log_nonpos hr0.le hr1),abs_of_nonpos (by linarith only [hl1])]
      have := Real.log_le_log (by positivity) hr.1
      rw [Real.log_div hρ0.ne' (by norm_num),Real.log_sqrt hτ.le] at this
      linarith only [this]
    rw [Real.log_mul (by positivity) hr0.ne']
    linarith only [abs_add_le (Real.log (2/a)) (Real.log r),hr3,hlog,log8,hs]
  have hr2 : r^2 ≤ 64*τ := by
    have := pow_le_pow_left₀ hr0.le hr.2 2
    rwa [mul_pow,ρ2,show (8:ℝ)^2 = 64 by norm_num] at this
  have := wide_size (E := E') hτ hP.le hE'.le hs hlτ ha ha2 hb hr0 hr1 hr2 hm
  refine le_trans (le_of_eq ?_) this
  simp only [E']; ring

/-- **The half gap of the doubling on the wide annulus**, uniformly on the force ball. -/
theorem wide_half_gap (γ b : ℕ) [NeZero γ] [NeZero b] {α r₀ : ℝ} (hα : 0 < α) (hα1 : α < 1)
    (hr₀ : 0 < r₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ F : IndependentDoublingForces γ b, ‖F‖ ≤ d^2 →
      ∀ z : AdmissibleCriticalDoublingCoordinates γ b d, z.val = input γ b (branchRadius γ b) d F →
      ∀ j : ZMod b, wideHalfGap (referenceData γ b d z) (referenceWaist γ b d) α r₀ C j := by
  obtain ⟨_,R,δ,C,_,rfl,_,hδ,hC,_,H⟩ :=
    forceBall_articleHalfGap_scaled_holder_with_limit γ b hα hα1
  obtain ⟨_,_,_,rfl,_,_,_,hscale⟩ := forceBall_boundaryWaist_log_scale γ b
  obtain ⟨_,rfl,_,hw⟩ := matched_window_height γ b
  have gp := half_pos (doublingSourceGamma_pos γ b)
  obtain ⟨C',hC',core⟩ := wide_half_core (U := ZMod γ) (V := ZMod b) (R := R) gp hα hα1 hr₀ hδ
    (show 0 < 4*C by positivity)
  refine ⟨C',hC',?_⟩
  have hsmall : 0 < min (δ/128) (1/64) := by positivity
  filter_upwards [H,core,reference_weights γ b,reference_log γ b,hscale,hw _ 1 hsmall one_pos,
    self_mem_nhdsWithin,(eventually_lt_nhds (by norm_num : (0:ℝ) < 1/2)).filter_mono nhdsWithin_le_nhds,
    waist_eventually gp (Real.tendsto_log_nhdsGT_zero.eventually_le_atBot (-1))]
    with d h core hW hlogs sc win hd hd1 small F hF z hz j
  change 0 < d at hd
  obtain ⟨y,hy,_,hfull⟩ := h F hF
  obtain ⟨y',hy',_,_,_,_,_,_,_,_,_,_,hweights⟩ := sc F hF
  obtain ⟨w,hw',_,hρ,_,_,hvar,_⟩ := win F hF
  have ey : y = z := Subtype.ext (hy.trans hz.symm)
  have ey' : y' = z := Subtype.ext (hy'.trans hz.symm)
  have ew : w = z := Subtype.ext (hw'.trans hz.symm)
  subst y y' w
  unfold waist at hfull hweights
  unfold scale at hweights
  have hlogF := hlogs F hF
  unfold waist at hlogF
  rw [← hz] at hfull hweights hlogF
  simp only [reference_boundaryWaist,reference_boundaryForce,reference_halfGap] at hfull hweights
  have hwt := (hW F hF z hz).2
  refine core _ hvar _ j ?_
  change halfGapTail (referenceData γ b d z) (referenceWaist γ b d) α R δ (4*C) j
  unfold halfGapTail
  intro c ρ θ a β W Q
  let τ := referenceWaist γ b d
  have hτ : 0 < τ := finiteDoublingWaistScale_pos _ _
  have hρ0 : 0 < ρ := Real.sqrt_pos.mpr hτ
  have hl1 : Real.log τ ≤ -1 := small _ hvar
  have hs : 1 ≤ |Real.log τ| := by linarith only [hl1,neg_le_abs (Real.log τ)]
  obtain ⟨s₃,s₄⟩ := le_min_iff.mp hρ
  change ρ ≤ _ at s₃ s₄
  obtain ⟨ha,hforce,hmap,hest⟩ := hfull j
  change 0 < a at ha
  refine ⟨ha,?_,hforce.trans (pow_le_one₀ hd.le (by linarith only [hd1])),
    (hweights j).2.2.1.trans (by linarith only [hlogF,abs_nonneg (Real.log τ)]),hmap,fun r h₁ h₂ => ?_⟩
  · have := mul_le_mul_of_nonneg_left (hwt j).2 hτ.le
    change τ*_ ≤ _; linarith only [this]
  have hr0 : 0 < r := (by positivity : 0 < ρ/8).trans_le h₁
  have hlo : articleInitialErrorMatchingRadius τ / 20 ≤ r := by
    have : articleInitialErrorMatchingRadius τ = 5/2*ρ := by
      simp [articleInitialErrorMatchingRadius,articleInitialErrorRho,ρ,τ]
    rw [this]; linarith only [h₁,hρ0]
  obtain ⟨hmem,hbound⟩ := hest r hr0 (by linarith only [h₂,s₃,hρ0,hδ])
  refine ⟨hmem,hbound.trans ?_⟩
  have h := articleMatchingRadius_log_loss hτ hs (by norm_num : (1:ℝ) ≤ 20) hlo (by linarith only [h₂,s₄])
  have h₀ : 0 ≤ a*C*r^2 := by positivity
  have l20 : 0 ≤ Real.log 20 := Real.log_nonneg (by norm_num)
  have h₁ : 0 ≤ (4+2*Real.log 20)*|Real.log τ|^2 := by positivity
  change a*(C*(1+|Real.log τ|)*r^2*(1+|Real.log r|)) ≤ a*(4*C*(4+2*Real.log 20)*|Real.log τ|^2*r^2)
  linarith only [mul_le_mul_of_nonneg_right h h₀,mul_nonneg h₁ h₀]

/-- **The half gap of the genus zero doubling on the wide annulus.** -/
theorem genusZero_wide_gap (b : ℕ) [NeZero b] {α r₀ : ℝ} (hα : 0 < α) (hα1 : α < 1) (hr₀ : 0 < r₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ j : ZMod b,
      wideHalfGap (genusZeroNativeData b d) (genusZeroWaist b d) α r₀ C j := by
  obtain ⟨R,δ,C,_,hδ,hC,H⟩ := genusZero_articleHalfGap_matching_window b hα hα1
  have gp := genusZeroGamma_pos b
  obtain ⟨C',hC',core⟩ := wide_half_core (U := Fin 0) (V := ZMod b) (R := R) gp hα hα1 hr₀ hδ hC
  refine ⟨C',hC',?_⟩
  filter_upwards [H 1 one_pos 20 1 (by norm_num) one_pos,core] with d h core j
  refine core _ le_rfl _ j ?_
  unfold halfGapTail
  intro c ρ θ a β W Q
  let τ := genusZeroWaist b d
  have hτ : 0 < τ := genusZeroWaist_pos b d
  have hρ0 : 0 < ρ := Real.sqrt_pos.mpr hτ
  obtain ⟨_,_,hs,_,hlow,_,h⟩ := h
  obtain ⟨h0,hmap,hest⟩ := h j
  have ea : a = τ := mul_one _
  have eR : articleInitialErrorMatchingRadius τ = 5/2*ρ := by
    simp [articleInitialErrorMatchingRadius,articleInitialErrorRho,ρ,τ]; rfl
  have eQ : Q = fun ξ : ℂ => finiteDoublingVerticalHalfGapPullback θ τ d (genusZeroNativeData b d) (W (ξ.re,ξ.im)) -
      articleCatenoidLogTail τ ‖ξ‖ - τ*articleBridgeHalfTailCorrection 1 ‖ξ‖ (Complex.arg ξ) := by
    ext ξ
    simp only [Q,β,ea,h0,mul_zero,zero_div,zero_mul,sub_zero]
    rfl
  have l2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have l28 : Real.log 2 ≤ Real.log 8 := Real.log_le_log (by norm_num) (by norm_num)
  refine ⟨ea ▸ hτ,by change a ≤ 2*τ; rw [ea]; linarith,by rw [h0,abs_zero]; exact zero_le_one,?_,hmap,fun r h₁ h₂ => ?_⟩
  · change |Real.log (2/a)| ≤ 4*|Real.log τ|+Real.log 8
    rw [ea,Real.log_div (by norm_num) hτ.ne']
    have := abs_sub (Real.log 2) (Real.log τ)
    rw [abs_of_nonneg l2] at this
    linarith [abs_nonneg (Real.log τ)]
  · change 20*articleInitialErrorMatchingRadius τ ≤ _ at hlow
    rw [eQ,ea]
    refine hest r ?_ (le_trans ?_ hlow)
    · change articleInitialErrorMatchingRadius τ/20 ≤ r
      rw [eR]; linarith
    · rw [eR]; linarith

end SteklovLean.Realization.Finite.InitialError
