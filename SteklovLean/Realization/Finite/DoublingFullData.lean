module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Topology.Homotopy.Lifting
public import SteklovLean.Realization.Finite.DoublingFullCollar
public import SteklovLean.Realization.Finite.InitialFullDone

@[expose] public section

/-!
# The source data of the full bridges of a doubling

The estimates on the bridge and on the two matching annuli are the ring data of the collars (`full_collar_rings`). For
the constructed family they hold uniformly on the force ball with the bound `C τ² |log τ|²` (`matched_full_rings`).
-/

noncomputable section
open Set Filter Metric Topology Function
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace SteklovLean.Realization.Finite.StackOuter
open AnnulusGraph BridgeScale InitialError BridgeCurvature ForceBallField
local notation "Plane" => ℝ × ℝ

theorem ringBound_weaken {half : Bool} {α R D D' : ℝ} {f : ℂ → ℝ} (h : BridgeTail.RingBound half α R D f)
    (hR : 0 < R) (hD : D ≤ D') : BridgeTail.RingBound half α R D' f := by
  intro x hx
  obtain ⟨h₁,h₂⟩ := h x hx
  exact ⟨h₁.trans hD,fun y hy => (h₂ y hy).trans
    (mul_le_mul_of_nonneg_right hD (Real.rpow_nonneg (div_nonneg dist_nonneg hR.le) _))⟩

theorem bridgeError_weaken {half : Bool} {χ : ℝ → ℝ} {a k b c α τ S ε D D' : ℝ} {B : Plane → ℝ} (ha : 0 < a)
    (hε : 0 < ε) (h : bridgeError half χ a k b c α τ S ε D B) (hD : D ≤ D') :
    bridgeError half χ a k b c α τ S ε D' B := by
  obtain ⟨h₁,h₂,h₃⟩ := h
  refine ⟨fun x hx hx' => ?_,fun s hs => ?_,h₃⟩
  · obtain ⟨g₁,g₂,g₃⟩ := h₁ x hx hx'
    exact ⟨g₁,fun y hy => ⟨(g₂ y hy).1,(g₂ y hy).2.trans hD⟩,fun y hy z hz => (g₃ y hy z hz).trans
      (mul_le_mul_of_nonneg_right hD (Real.rpow_nonneg dist_nonneg _))⟩
  · obtain ⟨f,f₁,f₂⟩ := h₂ s hs
    exact ⟨f,f₁,fun R r₁ r₂ => ⟨(f₂ R r₁ r₂).1,ringBound_weaken (f₂ R r₁ r₂).2 ((div_pos ha hε).trans_le r₁) hD⟩⟩

variable {T : FullBridge} {ρ d : ℝ}

/-- The estimates of the bridge and of the two matching annuli are the ring data of one side. -/
theorem full_collar_rings (hv : T.valid ρ) (ht : T.tailed ρ) (hd : |d| = 1) {τ α S ε E : ℝ} (hρ : ρ = Real.sqrt τ)
    (hε : 0 < ε) (hε1 : ε ≤ 1/16)
    (err : bridgeError false T.χ T.a T.k T.b T.c α τ S ε E (uncurry T.B))
    (inn : ∃ g : ℂ → ℝ, BridgeTail.ringJet false ρ g ∧
      BridgeTail.RingBound false α ρ E (fun x => ρ^2*BridgeTail.graphCurv false g x) ∧
      ∀ x ∈ BridgeTail.ringP false ρ, ‖x‖ ≤ 3*ρ → T.f d (x.re,x.im) = g x)
    (out : ∃ g : ℂ → ℝ, BridgeTail.ringJet false ρ g ∧
      BridgeTail.RingBound false α ρ E (fun x => ρ^2*BridgeTail.graphCurv false g x) ∧
      ∀ x ∈ BridgeTail.ringP false ρ, 2*ρ ≤ ‖x‖ → T.f d (x.re,x.im) = g x) :
    T.a*(Real.cosh 1+1) < T.a/ε ∧ FullCollarRings T ρ d (T.a/ε) α E := by
  obtain ⟨⟨c1,c2,c3,c4,c5⟩,⟨d1,d2,d3,d4⟩,_⟩ := id hv
  have hρ0 : 0 < ρ := lt_of_lt_of_le (by positivity) d4
  have ch : Real.cosh 1 ≤ 3 := by
    rw [Real.cosh_eq]
    have h₁ := Real.exp_one_lt_d9
    have h₂ : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
    linarith
  have lo : T.a*(Real.cosh 1+1) < T.a/ε := by
    rw [lt_div_iff₀ hε]
    have h₁ : (Real.cosh 1+1)*ε ≤ 4*(1/16) := mul_le_mul (by linarith) hε1 hε.le (by norm_num)
    calc T.a*(Real.cosh 1+1)*ε = T.a*((Real.cosh 1+1)*ε) := by ring
      _ ≤ T.a*(4*(1/16)) := mul_le_mul_of_nonneg_left h₁ d1.le
      _ < T.a := by linarith
  have pr (y : Plane) : ((planeC y).re,(planeC y).im) = y := by rw [planeC_apply]
  refine ⟨lo,?_,?_,?_⟩
  · obtain ⟨f,h₁,h₂⟩ := err.2.1 d hd
    refine ⟨f,fun y k₁ k₂ => ?_,fun R k₁ k₂ => h₂ R k₁ (by rwa [← hρ])⟩
    have r0 : 0 < flatRadius y := lt_of_lt_of_le (by positivity) k₁
    have en := planeC_norm y
    obtain ⟨σ,s₁,s₂,s₃,_,_,s₄⟩ := h₁ (planeC y) (by rwa [en]) (by rw [en,← hρ]; linarith) (fun h => by simp at h)
    have eray : y = fullRay (flatRadius y) ((planeC y).arg : Real.Angle) := by
      unfold fullRay
      rw [Real.Angle.cos_coe,Real.Angle.sin_coe,← en,Complex.norm_mul_cos_arg,Complex.norm_mul_sin_arg,pr]
    have ang : fullAngle y = ((planeC y).arg : Real.Angle) := by
      have := fullAngle_ray r0 ((planeC y).arg : Real.Angle)
      rwa [← eray] at this
    obtain ⟨u₁,u₂,_⟩ := fullCut_spec c1 c2 c3 c4 c5 d1 d2 d3 (lo.le.trans k₁) hd ((planeC y).arg : Real.Angle)
    have eσ : fullCut T.χ T.a T.k T.b T.c d (flatRadius y) ((planeC y).arg : Real.Angle) = σ :=
      s₃ _ (by linarith) (by rw [en,← fullRadius_coe]; exact u₂)
    have e := congrArg (fun X : ExteriorAmbient => X 2) (ht d hd y (lo.le.trans k₁) k₂)
    change articlePregluingVerticalGraphPoint (T.f d) y 2 = _ at e
    rw [articlePregluingVerticalGraphPoint_coord2,ang,eσ] at e
    rw [e]
    refine Eq.trans ?_ s₄
    exact congrArg (fun X : ExteriorAmbient => X 2) (fullLift_eq T.χ T.a T.k T.b T.c σ (planeC y).arg T.B)
  · obtain ⟨g,h₁,h₂,h₃⟩ := inn
    refine ⟨g,h₁,h₂,fun y hy k => ?_⟩
    have := h₃ (planeC y) hy (by rwa [planeC_norm])
    rwa [pr] at this
  · obtain ⟨g,h₁,h₂,h₃⟩ := out
    refine ⟨g,h₁,h₂,fun y hy k => ?_⟩
    have := h₃ (planeC y) hy (by rwa [planeC_norm])
    rwa [pr] at this

/-- The data of a full bridge used for the source: validity, the smallness of the waist against `√τ`, the bridge
estimate, and the ring estimates on the two sides. -/
def fullRings (T : FullBridge) (τ α S ε E : ℝ) : Prop :=
  T.valid (Real.sqrt τ) ∧ 4*(T.a*Real.cosh (S+1)) ≤ Real.sqrt τ ∧ 2*(T.a/ε) ≤ Real.sqrt τ ∧
    T.a*(Real.cosh 1+1) < T.a/ε ∧ bridgeError false T.χ T.a T.k T.b T.c α τ S ε E (uncurry T.B) ∧
    ∀ i : Fin 2, FullCollarRings T (Real.sqrt τ) (sheetSign i) (T.a/ε) α E

/-- **The full bridges of the doubling**, uniformly on the force ball. -/
theorem matched_full_rings (γ b : ℕ) [NeZero γ] [NeZero b] {χ : ℝ → ℝ}
    (hc : ContDiff ℝ ∞ χ) (he : ∀ x, χ (-x) = χ x) (hs : tsupport χ ⊆ Ioo (-1) 1) (hn : ∀ x, 0 ≤ χ x)
    (hm : 0 < forceMass χ) {α K : ℝ} (hK : 0 < K) (ha : 0 < α) (ha1 : α < 1) :
    ∃ S ε C : ℝ, 0 < S ∧ (0 < ε ∧ ε ≤ 1/16) ∧ 0 < C ∧ ∀ᶠ d : ℝ in 𝓝[>] 0,
      ∀ F : IndependentDoublingForces γ b, ‖F‖ ≤ d^2 →
      ∀ z : AdmissibleCriticalDoublingCoordinates γ b d, z.val = input γ b (branchRadius γ b) d F →
      let A := referenceData γ b d z
      let τ := referenceWaist γ b d
      ∀ (hu : 0 < realizationCriticalParameter d) (hu1 : realizationCriticalParameter d < 1) (h : fullGraphs A τ d),
        h.ordered → ∀ (i : ZMod γ) (B gap : Plane → ℝ), fullMatchedData A τ d α K i B gap →
        fullRings (fullModel h hu hu1 i B gap χ) τ α S ε (C*(τ^2*|Real.log τ|^2)) ∧
        range (h.cylinder hu hu1 i B gap χ) = (fun X => centrePoint A (.inl i)+fullAxesAt A hu hu1 i X) ''
          (fullModel h hu hu1 i B gap χ).patch (Real.sqrt τ) := by
  obtain ⟨S,ε,C₁,cs,br⟩ := doubling_bridges γ b hc he hs hn hm hK one_pos ha ha1
  obtain ⟨hS,⟨hε,hε1⟩,hC₁⟩ := cs false
  obtain ⟨C₂,hC₂,inner⟩ := doubling_inner γ b hc he hs hn hm hK one_pos ha ha1
  obtain ⟨C₃,hC₃,outer⟩ := doubling_full_outer γ b hc he hs hn hm (K₀ := K) ha ha1
  obtain ⟨_,_,win⟩ := matched_normal_window γ b one_pos one_pos
  have gp := half_pos (doublingSourceGamma_pos γ b)
  let Q := K*(4*Real.cosh (S false+1)+2/ε false)
  have hQ : 0 < Q := by unfold Q; positivity
  refine ⟨S false,ε false,C₁ false+C₂+C₃,hS,⟨hε,hε1⟩,by positivity,?_⟩
  filter_upwards [br,inner,outer,win,waist_eventually gp (full_model_valid (U := ZMod γ) (V := ZMod b) hK),
    waist_eventually_small gp (show 0 < 1/Q by positivity)]
    with d br inner outer win val small F hF z hz A τ hu hu1 h ho i B gap hB
  obtain ⟨hv,_⟩ := win F hF z hz
  have ht : 0 < τ := finiteDoublingWaistScale_pos _ _
  have hρ : 0 < Real.sqrt τ := Real.sqrt_pos.mpr ht
  let T := fullModel h hu hu1 i B gap χ
  have sm₁ : Real.sqrt τ ≤ 1/Q := small _ hv
  obtain ⟨V,eP⟩ := val _ hv hu hu1 h ho i α B gap hB χ hc he hs hn hm
  have B0 : 0 ≤ τ^2*|Real.log τ|^2 := by positivity
  have hap : 0 < T.a := hB.1
  have haτ : T.a ≤ K*τ := hB.2.1
  have sq : Q*τ ≤ Real.sqrt τ := by
    rw [le_div_iff₀ hQ] at sm₁
    calc Q*τ = Real.sqrt τ*Q*Real.sqrt τ := by
          have : τ = Real.sqrt τ*Real.sqrt τ := (Real.mul_self_sqrt ht.le).symm
          nth_rewrite 1 [this]; ring
      _ ≤ 1*Real.sqrt τ := mul_le_mul_of_nonneg_right sm₁ hρ.le
      _ = _ := one_mul _
  have w₁ : T.a*(4*Real.cosh (S false+1)+2/ε false) ≤ Real.sqrt τ := by
    refine le_trans ?_ sq
    calc _ ≤ K*τ*(4*Real.cosh (S false+1)+2/ε false) := mul_le_mul_of_nonneg_right haτ (by positivity)
      _ = Q*τ := by unfold Q; ring
  have p₁ : 0 ≤ T.a*(2/ε false) := by positivity
  have p₂ : 0 ≤ T.a*(4*Real.cosh (S false+1)) := by positivity
  have er : bridgeError false T.χ T.a T.k T.b T.c α τ (S false) (ε false) ((C₁ false+C₂+C₃)*(τ^2*|Real.log τ|^2))
      (uncurry T.B) :=
    bridgeError_weaken hap hε ((br F hF z hz).1 i B gap hB) (mul_le_mul_of_nonneg_right (by linarith) B0)
  have rings (j : Fin 2) : T.a*(Real.cosh 1+1) < T.a/ε false ∧
      FullCollarRings T (Real.sqrt τ) (sheetSign j) (T.a/ε false) α ((C₁ false+C₂+C₃)*(τ^2*|Real.log τ|^2)) := by
    obtain ⟨g₁,s₁,b₁,e₁⟩ := (inner F hF z hz).1 i B gap hB (sheetSign j) (sheetSign_abs j) (h.outer hu hu1 i)
    obtain ⟨g₂,s₂,b₂,e₂⟩ := outer F hF z hz hu hu1 h i B gap hB (sheetSign j) (sheetSign_abs j)
    exact full_collar_rings V (full_model_tailed h hu hu1 i B gap χ V) (sheetSign_abs j) rfl hε hε1 er
      ⟨g₁,s₁,ringBound_weaken b₁ hρ (mul_le_mul_of_nonneg_right (by linarith) B0),e₁⟩
      ⟨g₂,s₂,ringBound_weaken b₂ hρ (mul_le_mul_of_nonneg_right (by linarith) B0),fun x hx h => e₂ x hx h _ _ _ _ _⟩
  refine ⟨⟨V,by linarith,?_,(rings 0).1,er,fun j => (rings j).2⟩,eP⟩
  rw [show 2*(T.a/ε false) = T.a*(2/ε false) by ring]
  linarith

end SteklovLean.Realization.Finite.StackOuter
