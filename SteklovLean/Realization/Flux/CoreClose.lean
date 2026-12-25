module

public import SteklovLean.Realization.Finite.ScaledSurfaceChart
public import SteklovLean.Realization.Flux.CoreFlux

@[expose] public section

/-!
# The cores of the constructed bridges are `O(τ)`-close to catenoids

`coreNear half χ a k b c S δ B`: on `|σ| ≤ S`, `|φ| ≤ 4` the bridge is of class `C³`, its differential is `aδ`-close to that of
`a cat` and its distance from the centre is at most `δ`. This holds with `δ = Cτ` for the bridges of the doubling, uniformly on
the force ball, and of the stacking, for every fixed `S`.
-/

noncomputable section
open Set Filter Topology Metric Function
open scoped ContDiff
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace SteklovLean.Realization.Flux
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.InitialError
  SteklovLean.Realization.Finite.BridgeCurvature SteklovLean.Realization.Finite.ScaledHolder
  SteklovLean.Realization.Finite.BridgeTail SteklovLean.Realization.Finite.ForceBallField
local notation "Plane" => ℝ × ℝ
local notation "E3" => ExteriorAmbient

/-- The core `|σ| ≤ S` of a bridge is `δ`-close to the catenoid `a cat`. -/
def coreNear (half : Bool) (χ : ℝ → ℝ) (a k b c S δ : ℝ) (B : Plane → ℝ) : Prop :=
  let Y := forcedBridge half χ a k b c B
  ∀ x : Plane, |x.1| ≤ S → |x.2| ≤ 4 →
    ContDiffAt ℝ 3 Y x ∧ catClose (fderiv ℝ Y x) a δ x ∧ ‖Y x-bridgeCentre half‖ ≤ δ ∧
      FreeBoundary.chartScale Y x (a*Real.cosh x.1) 5

theorem coreNear.mono {half : Bool} {χ : ℝ → ℝ} {a k b c S δ δ' : ℝ} {B : Plane → ℝ} (h : coreNear half χ a k b c S δ B)
    (ha : 0 ≤ a) (hd : δ ≤ δ') : coreNear half χ a k b c S δ' B := fun x h₁ h₂ => by
  obtain ⟨s,⟨d₁,d₂⟩,n,sc⟩ := h x h₁ h₂
  have := mul_le_mul_of_nonneg_left hd ha
  exact ⟨s,⟨d₁.trans this,d₂.trans this⟩,n.trans hd,sc⟩

/-- The jets of order zero and one from the scaled norm on a unit patch. -/
theorem close_of_holder {Y : Plane → E3} {e : E3} {α a r C : ℝ} {x : Plane} (hr : 0 < r)
    (h : MemScaledHolder (ball x 1) 4 α 1 (fun x => r⁻¹ • (Y x-(e+a • cat x.1 x.2))))
    (hn : scaledHolderNorm (ball x 1) 4 α 1 (fun x => r⁻¹ • (Y x-(e+a • cat x.1 x.2))) ≤ C) :
    ContDiffAt ℝ 3 Y x ∧ ‖Y x-(e+a • cat x.1 x.2)‖ ≤ r*C ∧
      ‖fderiv ℝ Y x-a • fderiv ℝ (fun y : Plane => cat y.1 y.2) x‖ ≤ r*C := by
  let V := fun x : Plane => r⁻¹ • (Y x-(e+a • cat x.1 x.2))
  have hx : x ∈ ball x 1 := mem_ball_self one_pos
  have cs : ContDiff ℝ ∞ fun x : Plane => cat x.1 x.2 := cat_smooth
  have eq : Y = fun x => r • V x+(e+a • cat x.1 x.2) := by
    funext x
    simp only [V]
    rw [smul_inv_smul₀ hr.ne',sub_add_cancel]
  have hV : ContDiffAt ℝ 3 V x := ((h.2.2.2.1 x hx).contDiffAt (isOpen_ball.mem_nhds hx)).of_le (by norm_num)
  have nr : ‖r‖ = r := by rw [Real.norm_eq_abs,abs_of_pos hr]
  have j₀ := jet_le h (j := 0) (by norm_num) hx
  have j₁ := jet_le h (j := 1) (by norm_num) hx
  rw [iteratedFDerivWithin_of_isOpen _ isOpen_ball hx,norm_iteratedFDeriv_zero] at j₀
  rw [iteratedFDerivWithin_of_isOpen _ isOpen_ball hx,norm_iteratedFDeriv_one] at j₁
  simp only [one_pow,one_mul] at j₀ j₁
  have dV : HasFDerivAt V (fderiv ℝ V x) x := (hV.differentiableAt (by norm_num)).hasFDerivAt
  have dc : HasFDerivAt (fun y : Plane => cat y.1 y.2) (fderiv ℝ (fun y : Plane => cat y.1 y.2) x) x :=
    ((cs.differentiable (by simp)) x).hasFDerivAt
  have dY : HasFDerivAt Y (r • fderiv ℝ V x+a • fderiv ℝ (fun y : Plane => cat y.1 y.2) x) x := by
    conv => arg 1; rw [eq]
    exact (dV.const_smul r).add ((dc.const_smul a).const_add e)
  refine ⟨?_,?_,?_⟩
  · rw [eq]
    exact (hV.const_smul r).add (contDiffAt_const.add ((cs.contDiffAt.of_le (by simp)).const_smul a))
  · have : Y x-(e+a • cat x.1 x.2) = r • V x := by simp only [V]; rw [smul_inv_smul₀ hr.ne']
    rw [this,norm_smul,nr]
    exact mul_le_mul_of_nonneg_left (j₀.trans hn) hr.le
  · rw [dY.fderiv,add_sub_cancel_right,norm_smul,nr]
    exact mul_le_mul_of_nonneg_left (j₁.trans hn) hr.le

theorem cat_size (x : Plane) {S : ℝ} (hS : 0 ≤ S) (h : |x.1| ≤ S) : ‖cat x.1 x.2‖ ≤ Real.cosh S+S := by
  have c := Real.cosh_pos x.1
  have hc : Real.cosh x.1 ≤ Real.cosh S := by rw [Real.cosh_le_cosh,abs_of_nonneg hS]; exact h
  have e : ‖cat x.1 x.2‖^2 = (Real.cosh x.1)^2+x.1^2 := by
    rw [← real_inner_self_eq_norm_sq]
    unfold cat
    rw [vec_inner]
    linear_combination (Real.cosh x.1)^2*Real.sin_sq_add_cos_sq x.2
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  rw [e]
  have h₁ := pow_le_pow_left₀ c.le hc 2
  have h₂ : x.1^2 ≤ S^2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h 2
  nlinarith [mul_nonneg (Real.cosh_pos S).le hS]

/-- **The core of a bridge with a middle graph known on the matching disk.** -/
theorem forced_core_near {χ : ℝ → ℝ} (hc : ContDiff ℝ ∞ χ) (half : Bool) {α K r₀ S : ℝ} (ha : 0 < α) (ha1 : α < 1) (hK : 1 ≤ K)
    (hr₀ : 0 < r₀) (hS : 0 ≤ S) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ (a b c k t η : ℝ) (B B' : Plane → ℝ), 0 < a → a ≤ K*τ → |b|+|c| ≤ K*a →
      EqOn B B' (closedBall 0 (4*Real.sqrt τ)) → MiddleGraph half α K r₀ k t η B' →
      coreNear half χ a k b c S (C*τ) B := by
  have K0 : 0 < K := by linarith
  obtain ⟨ε,C₁,hε,hC₁,core⟩ := forced_core hc half (S := S) ha ha1 K0 hr₀ K0
  let T := Real.cosh (S+1)
  have hT : 1 ≤ T := Real.one_le_cosh _
  have hT' : Real.cosh S ≤ T := by
    rw [Real.cosh_le_cosh,abs_of_nonneg hS,abs_of_nonneg (by linarith)]; linarith
  let C := C₁*K*T+K*(T*(C₁*ε)+(Real.cosh S+S))
  have hC : 0 < C := by unfold C; positivity
  refine ⟨C,hC,?_⟩
  filter_upwards [root_log_small (show 0 < min 1 (min (min (ε/K) (1/(16*(T*C₁*K)))) (1/(K*T))) by positivity),self_mem_nhdsWithin] with τ ⟨sκ,_,_⟩ ht
  change 0 < τ at ht
  simp only [le_min_iff] at sκ
  obtain ⟨s₁,⟨s₂,s₄⟩,s₃⟩ := sκ
  intro a b c k t η B B' hp hat hbc eB mid x h₁ h₂
  have s0 : 0 < Real.sqrt τ := Real.sqrt_pos.mpr ht
  have ss := Real.mul_self_sqrt ht.le
  have τs : τ ≤ Real.sqrt τ := by nlinarith
  have aε : a ≤ ε := by
    have := (le_div_iff₀ K0).mp s₂
    nlinarith
  have aT : a*T ≤ 4*Real.sqrt τ := by
    have h := (le_div_iff₀ (by positivity : 0 < K*T)).mp s₃
    calc a*T ≤ K*τ*T := mul_le_mul_of_nonneg_right hat (by linarith)
      _ = Real.sqrt τ*(K*T)*Real.sqrt τ := by linear_combination -(K*T)*ss
      _ ≤ 1*Real.sqrt τ := mul_le_mul_of_nonneg_right h s0.le
      _ ≤ _ := by linarith
  have eq (y : Plane) (hy : y ∈ ball x 1) : forcedBridge half χ a k b c B y = forcedBridge half χ a k b c B' y := by
    have h₃ : |y.1| ≤ S+1 := by
      have h₄ : |y.1-x.1| ≤ dist y x := by
        rw [← Real.dist_eq]; exact le_max_left _ _
      have h₅ := abs_sub_abs_le_abs_sub y.1 x.1
      have h₆ : dist y x < 1 := hy
      linarith
    have h₄ : Real.cosh y.1 ≤ T := by
      rw [Real.cosh_le_cosh,abs_of_nonneg (by linarith : 0 ≤ S+1)]; exact h₃
    unfold forcedBridge
    rw [rawPoint_congr' half y (eB (mem_closedBall_zero_iff.mpr ((foot_norm hp y).trans
      ((mul_le_mul_of_nonneg_left h₄ hp.le).trans aT))))]
  have ev : forcedBridge half χ a k b c B =ᶠ[𝓝 x] forcedBridge half χ a k b c B' :=
    eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self one_pos)) eq
  obtain ⟨⟨m₁,m₂⟩,-,-⟩ := core B' k t η a b c mid hp aε hbc x h₁ h₂
  have ch : Real.cosh x.1 ≤ T := (Real.cosh_le_cosh.mpr (h₁.trans (le_abs_self S))).trans hT'
  have cp := Real.cosh_pos x.1
  obtain ⟨n₁,n₂,n₃⟩ := close_of_holder (mul_pos hp cp) m₁ m₂
  have bd : a*Real.cosh x.1*(C₁*a) ≤ a*(C*τ) := by
    have h₃ : Real.cosh x.1*(C₁*a) ≤ T*(C₁*(K*τ)) := by gcongr
    have h₄ : T*(C₁*(K*τ)) ≤ C*τ := by
      have : 0 ≤ K*(T*(C₁*ε)+(Real.cosh S+S))*τ := by positivity
      calc T*(C₁*(K*τ)) = C₁*K*T*τ := by ring
        _ ≤ C₁*K*T*τ+K*(T*(C₁*ε)+(Real.cosh S+S))*τ := by linarith
        _ = _ := by unfold C; ring
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (h₃.trans h₄) hp.le
  have near : nearCatenoid (forcedBridge half χ a k b c B') a x := by
    refine nearCatenoid_of_holder (mul_pos hp cp) (by positivity) ?_ m₁ m₂
    have h₃ : a*(16*(T*C₁)) ≤ 1 := by
      have h := (le_div_iff₀ (by positivity : 0 < 16*(T*C₁*K))).mp s₄
      calc a*(16*(T*C₁)) ≤ K*Real.sqrt τ*(16*(T*C₁)) := by
            have := hat.trans (mul_le_mul_of_nonneg_left τs K0.le)
            gcongr
        _ = Real.sqrt τ*(16*(T*C₁*K)) := by ring
        _ ≤ 1 := h
    have h₄ : Real.cosh x.1*(C₁*a) ≤ T*(C₁*a) := by gcongr
    have h₅ : T*(C₁*a) ≤ 1/16 := by linarith
    calc a*Real.cosh x.1*(C₁*a) = a*(Real.cosh x.1*(C₁*a)) := by ring
      _ ≤ a*(1/16) := mul_le_mul_of_nonneg_left (h₄.trans h₅) hp.le
      _ = a/16 := by ring
  refine ⟨n₁.congr_of_eventuallyEq ev,?_,?_,nearCatenoid.chartScale hp (near.congr eq) (mem_ball_self one_pos)⟩
  · rw [ev.fderiv_eq]
    obtain ⟨c₁,c₂⟩ := cat_frame x
    have app (v : Plane) (hv : ‖v‖ ≤ 1) : ‖fderiv ℝ (forcedBridge half χ a k b c B') x v-
        a • fderiv ℝ (fun y : Plane => cat y.1 y.2) x v‖ ≤ a*(C*τ) :=
      ((ContinuousLinearMap.le_of_opNorm_le _ n₃ v).trans
        (mul_le_of_le_one_right ((norm_nonneg _).trans n₃) hv)).trans bd
    have a₁ := app (1,0) (by simp)
    have a₂ := app (0,1) (by simp)
    rw [c₁] at a₁
    rw [c₂] at a₂
    exact ⟨a₁,a₂⟩
  · rw [ev.self_of_nhds]
    have e : forcedBridge half χ a k b c B' x-bridgeCentre half =
        (forcedBridge half χ a k b c B' x-(bridgeCentre half+a • cat x.1 x.2))+a • cat x.1 x.2 := by abel
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hp]
    have i₁ : a*Real.cosh x.1*(C₁*a) ≤ K*τ*(T*(C₁*ε)) := by
      calc a*Real.cosh x.1*(C₁*a) = a*(Real.cosh x.1*(C₁*a)) := by ring
        _ ≤ K*τ*(T*(C₁*ε)) := by gcongr
    have i₂ : a*‖cat x.1 x.2‖ ≤ K*τ*(Real.cosh S+S) := by
      have := cat_size x hS h₁
      gcongr
    have i₃ : 0 ≤ C₁*K*T*τ := by positivity
    calc _ ≤ K*τ*(T*(C₁*ε))+K*τ*(Real.cosh S+S) := add_le_add (n₂.trans i₁) i₂
      _ ≤ C₁*K*T*τ+K*(T*(C₁*ε)+(Real.cosh S+S))*τ := by linarith
      _ = C*τ := by unfold C; ring

/-- **The bridges of the doubling**, uniformly on the force ball. -/
theorem doubling_core_near (γ b : ℕ) [NeZero γ] [NeZero b] {χ : ℝ → ℝ} (hc : ContDiff ℝ ∞ χ) {α K L S : ℝ} (ha : 0 < α)
    (ha1 : α < 1) (hS : 0 ≤ S) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ F : IndependentDoublingForces γ b, ‖F‖ ≤ d^2 →
      ∀ z : AdmissibleCriticalDoublingCoordinates γ b d, z.val = input γ b (branchRadius γ b) d F →
      let u := realizationCriticalParameter d
      let A := referenceData γ b d z
      let τ := referenceWaist γ b d
      (∀ (i : ZMod γ) (B gap : Plane → ℝ), fullMatchedData A τ d α K i B gap →
        let a := τ*A.fullWeight i
        let l := annulusRadius u (A.fullPole i).val.1
        coreNear false χ a (articleBridgeMiddleGraphTraceFreeCoefficient (curry B))
          (a/l*finiteDoublingFullRadialForce d A i) (a/l*finiteDoublingFullAngularForce d A i) S (C*τ) B) ∧
      ∀ (j : ZMod b) (B : ℝ → ℝ → ℝ) (v : ℂ → ℝ), forcedHalfData A τ d α L j B v →
        let a := τ*A.boundaryWeight j
        coreNear true χ a (articleBridgeMiddleGraphTraceFreeCoefficient B) 0 (a*finiteDoublingBoundaryForce d A j/u)
          S (C*τ) (uncurry B) := by
  obtain ⟨e₁,r₁,K₁,he₁,hr₁,hK₁,full⟩ := doubling_full_data (ZMod γ) (ZMod b) ha ha1
  obtain ⟨e₂,r₂,K₂,he₂,hr₂,hK₂,half⟩ := doubling_half_data ha ha1
  let N := max 1 (max (max K₁ K) (max K₂ L))
  have N1 : 1 ≤ N := le_max_left _ _
  have n1 : K₁ ≤ N := (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
  have n2 : K ≤ N := (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
  have n3 : K₂ ≤ N := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have n4 : L ≤ N := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  obtain ⟨C₁,s₃,bf⟩ := forced_core_near hc false ha ha1 N1 hr₁ hS
  obtain ⟨C₂,t₃,bh⟩ := forced_core_near hc true ha ha1 N1 hr₂ hS
  obtain ⟨_,_,win⟩ := matched_normal_window γ b one_pos one_pos
  have gp := half_pos (doublingSourceGamma_pos γ b)
  refine ⟨max C₁ C₂,by positivity,?_⟩
  filter_upwards [full,win,matched_centres γ b,waist_eventually gp bf,
    waist_eventually gp bh,waist_eventually gp (root_log_small (lt_min he₁ he₂)),self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0:ℝ) < 1/2)).filter_mono nhdsWithin_le_nhds]
    with d full win cen bf bh small hd hd1 F hF z hz u A τ
  have ht : 0 < τ := finiteDoublingWaistScale_pos _ _
  have hρ : 0 < Real.sqrt τ := Real.sqrt_pos.mpr ht
  obtain ⟨hv,_,_,_,hp,_,_,_,_,_,_,hsep,_⟩ := win F hF z hz
  have sm := le_min_iff.mp (small _ hv).1
  constructor
  · intro i B gap hdata a l
    obtain ⟨B',k,eB,mid,_⟩ := full τ ht sm.1 A hp (cen F hF z hz) hsep K i B gap hdata
    obtain ⟨hp',haτ,hβ,_⟩ := hdata
    have ek := traceFree_eq (B := curry B) (by positivity) eB mid
    rw [ek]
    exact (bf _ hv a _ _ k 0 0 B B' hp' (haτ.trans (mul_le_mul_of_nonneg_right n2 ht.le))
      (hβ.trans (mul_le_mul_of_nonneg_right n2 hp'.le)) eB (middleGraph_weaken n1 le_rfl mid)).mono hp'.le
      (mul_le_mul_of_nonneg_right (le_max_left _ _) ht.le)
  · intro j B v hdata a
    obtain ⟨B',k,eB,mid,_⟩ := half d hd hd1.le τ ht sm.2 A hp L j B v hdata
    obtain ⟨hp',hτa,haτ,hβ,_⟩ := hdata
    have ek := traceFree_eq (by positivity) eB mid
    rw [ek]
    exact (bh _ hv a _ _ k 0 0 (uncurry B) B' hp' (haτ.trans (mul_le_mul_of_nonneg_right n4 ht.le))
      (by rw [abs_zero,zero_add]; exact hβ.trans (mul_le_mul_of_nonneg_right n4 hp'.le))
      eB (middleGraph_weaken n3 le_rfl mid)).mono hp'.le (mul_le_mul_of_nonneg_right (le_max_right _ _) ht.le)

/-- **The half bridges of the stacking.** -/
theorem stacking_core_near {χ : ℝ → ℝ} (hc : ContDiff ℝ ∞ χ) {β A r S : ℝ} (hr : 0 < r) (hβ : 0 < β) (hβ1 : β < 1)
    (hS : 0 ≤ S) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ (a c : ℝ) (B : ℝ → ℝ → ℝ) (v : ℂ → ℝ),
      halfInnerData A r τ a c β B v → ∀ outer : ℝ → Plane → ℝ,
      let D := halfBridgeOf χ a c B v outer
      coreNear true D.χ D.a D.k 0 D.c S (C*τ) (uncurry D.B) := by
  let N := max 1 A
  have n1 : 1 ≤ N := le_max_left _ _
  have n2 : A ≤ N := le_max_right _ _
  obtain ⟨C,hC,main⟩ := forced_core_near hc true hβ hβ1 n1 hr hS
  refine ⟨C,hC,?_⟩
  filter_upwards [main,self_mem_nhdsWithin] with τ main ht
  change 0 < τ at ht
  intro a c B v ⟨⟨k,t,mid⟩,ha,h1,h2,h3,_,_⟩ outer D
  have mid := mid β hβ hβ1
  have ek : D.k = k := traceFree_eq (ρ := 1) one_pos (fun _ _ => rfl) mid
  rw [ek]
  exact main a 0 c k t _ (uncurry B) (uncurry B) ha (h2.trans (mul_le_mul_of_nonneg_right n2 ht.le))
    (by rw [abs_zero,zero_add]; exact h3.trans (mul_le_mul_of_nonneg_right n2 ha.le))
    (fun _ _ => rfl) (middleGraph_weaken n2 le_rfl mid)

end SteklovLean.Realization.Flux
