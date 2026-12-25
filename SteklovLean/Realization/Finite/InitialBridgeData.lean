module

public import SteklovLean.Realization.Finite.ArticleStackingHalfBridges
public import SteklovLean.Realization.Finite.InitialDoublingInner
public import SteklovLean.Realization.Finite.InitialForcedBridge

@[expose] public section

/-!
# The initial error on the bridges of the doubling and of the stacking

`forced_bridge_curvature` applied to the matched data of the two constructions. The middle graph of the
data is only known to agree with a smooth middle graph on `|x| ≤ 4√τ`; all points of the bridge with
`|σ| ≤ S + 1` or with horizontal radius at most `3√τ` see only this part.
-/

noncomputable section
open Set Filter Metric Function
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite.InitialError
open ScaledHolder BridgeScale BridgeTail BridgeCurvature AnnulusGraph ForceBallField
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
local notation "Plane" => ℝ × ℝ

/-- The normalized curvature `r² H` of the bridge with waist `a`, gradient `(b,c)` and middle graph `B`
is at most `D` in the scaled `C^{0,α}` norms, from the waist up to the radius `3√τ`: on unit patches of
the parameters `(σ,φ)` for `|σ| ≤ S`, where the bridge is `C¹` close to the catenoid, and on each tail as the graph of one function `F` over the rings
of radius `a/ε ≤ R ≤ √τ`. The two parts cover the bridge. -/
def bridgeError (half : Bool) (χ : ℝ → ℝ) (a k b c α τ S ε D : ℝ) (B : Plane → ℝ) : Prop :=
  let Y := forcedBridge half χ a k b c B
  (∀ x₀ : Plane, |x₀.1| ≤ S → |x₀.2| ≤ 4 →
    let r := a*Real.cosh x₀.1
    nearCatenoid Y a x₀ ∧ (∀ x ∈ ball x₀ 1, 0 < patchGram Y x ∧ |r^2*meanTrace Y x| ≤ D) ∧
    ∀ x ∈ ball x₀ 1, ∀ y ∈ ball x₀ 1,
      |r^2*meanTrace Y x-r^2*meanTrace Y y| ≤ D*dist x y^α) ∧
  (∀ sign : ℝ, |sign| = 1 → ∃ F : ℂ → ℝ,
    (∀ x : ℂ, a/ε ≤ ‖x‖ → ‖x‖ ≤ 3*Real.sqrt τ → (half = true → 0 ≤ x.re) →
      tailOver half χ a k b c sign B x (F x)) ∧
    ∀ R, a/ε ≤ R → R ≤ Real.sqrt τ → ringJet half R F ∧
      RingBound half α R D (fun x => R^2*graphCurv half F x)) ∧
  ∀ σ φ : ℝ, (half = true → |φ| ≤ Real.pi/2) → S < |σ| →
    2*(a/ε) ≤ forcedRadius half χ a k b c φ σ

theorem rawPoint_congr' (half : Bool) {a k : ℝ} {B B' : Plane → ℝ} (x : Plane)
    (h : B (a • foot 1 x) = B' (a • foot 1 x)) :
    rawPoint half a k (fun u v => B (u,v)) x.1 x.2 =
      rawPoint half a k (fun u v => B' (u,v)) x.1 x.2 := by
  have e : fullBridge a k B x = fullBridge a k B' x := by rw [fullBridge_eq,fullBridge_eq,h]
  cases half
  · exact e
  · simp only [rawPoint,ite_true]
    rw [halfBridge_raw,halfBridge_raw,e]

/-- The jet only depends on the germ of the map. -/
theorem jet_germ {f g : Plane → ExteriorAmbient} {p : Plane} (n : ExteriorAmbient)
    (h : f =ᶠ[𝓝 p] g) : jet n f p.1 p.2 1 = jet n g p.1 p.2 1 := by
  have h₁ : (fun s => f (s,p.2)) =ᶠ[𝓝 p.1] fun s => g (s,p.2) :=
    ((Continuous.prodMk_left p.2).continuousAt (x := p.1)).eventually h
  have h₂ : (fun s => f (p.1,s)) =ᶠ[𝓝 p.2] fun s => g (p.1,s) :=
    ((Continuous.prodMk_right p.1).continuousAt (x := p.2)).eventually h
  have h₃ : (fun s => deriv (fun y => f (s,y)) p.2) =ᶠ[𝓝 p.1] fun s => deriv (fun y => g (s,y)) p.2 := by
    have := ((Continuous.prodMk_left p.2).continuousAt (x := p.1)).eventually h.eventually_nhds
    filter_upwards [this] with s hs
    exact Filter.EventuallyEq.deriv_eq
      (((Continuous.prodMk_right s).continuousAt (x := p.2)).eventually hs)
  simp only [jet,surfaceJet]
  rw [h₁.deriv_eq,h₂.deriv_eq,h₁.deriv.deriv_eq,h₂.deriv.deriv_eq,h₃.deriv_eq]

theorem foot_norm {a : ℝ} (ha : 0 < a) (x : Plane) : ‖a • foot 1 x‖ ≤ a*Real.cosh x.1 := by
  have hp := Real.cosh_pos x.1
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos ha]
  refine mul_le_mul_of_nonneg_left ?_ ha.le
  simp only [foot,one_mul,Prod.norm_def,Real.norm_eq_abs,abs_mul,abs_of_pos hp]
  exact max_le (mul_le_of_le_one_right hp.le (Real.abs_cos_le_one _))
    (mul_le_of_le_one_right hp.le (Real.abs_sin_le_one _))

/-- The estimate for a middle graph known only on the matching disk. -/
theorem forced_bridge_error {χ : ℝ → ℝ} (hc : ContDiff ℝ ∞ χ) (he : ∀ x, χ (-x) = χ x)
    (hs : tsupport χ ⊆ Ioo (-1) 1) (hn : ∀ x, 0 ≤ χ x) (hm : 0 < forceMass χ) (half : Bool)
    {α K r₀ : ℝ} (ha : 0 < α) (ha1 : α < 1) (hK : 1 ≤ K) (hr₀ : 0 < r₀) :
    ∃ S ε C : ℝ, 0 < S ∧ (0 < ε ∧ ε ≤ 1/16) ∧ 0 < C ∧ ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ (a b c k t : ℝ) (B B' : Plane → ℝ),
      0 < a → τ ≤ K*a → a ≤ K*τ → |b|+|c| ≤ K*a →
      EqOn B B' (closedBall 0 (4*Real.sqrt τ)) →
      MiddleGraph half α K r₀ k t (K*(τ*|Real.log τ|)^2) B' →
      bridgeError half χ a k b c α τ S ε (C*(τ^2*|Real.log τ|^2)) B := by
  obtain ⟨S,ε,C,hS,hε,hC,main⟩ := forced_bridge_curvature hc he hs hn hm half ha ha1 hK hr₀
  have K0 : 0 < K := by linarith
  refine ⟨S,ε,C,hS,hε,hC,?_⟩
  let T := K*Real.cosh (S+1)*(20+4*K)
  have ch := Real.one_le_cosh (S+1)
  have hT : 0 < T := by unfold T; positivity
  filter_upwards [main,root_log_small (show 0 < 1/T by positivity),self_mem_nhdsWithin]
    with τ main ⟨sκ,_,_⟩ ht
  change 0 < τ at ht
  intro a b c k t B B' hp hta hat hbc eB mid
  let s := Real.sqrt τ
  have s0 : 0 < s := Real.sqrt_pos.mpr ht
  have ss : s*s = τ := Real.mul_self_sqrt ht.le
  have sT : s*T ≤ 1 := (le_div_iff₀ hT).mp sκ
  have aT : a*(Real.cosh (S+1)*(20+4*K)) ≤ s := by
    calc a*(Real.cosh (S+1)*(20+4*K)) ≤ K*τ*(Real.cosh (S+1)*(20+4*K)) :=
          mul_le_mul_of_nonneg_right hat (by positivity)
      _ = s*T*s := by rw [← ss]; simp only [T]; ring
      _ ≤ 1*s := mul_le_mul_of_nonneg_right sT s0.le
      _ = s := one_mul s
  have s1 : s ≤ 1 := by
    have : 1 ≤ T := by
      have h₁ : 1 ≤ K*Real.cosh (S+1) := one_le_mul_of_one_le_of_one_le hK ch
      exact one_le_mul_of_one_le_of_one_le h₁ (by linarith)
    exact (le_mul_of_one_le_right s0.le this).trans sT
  have a₁ : a*Real.cosh (S+1) ≤ s := by
    refine le_trans ?_ aT
    rw [← mul_assoc]
    exact le_mul_of_one_le_right (by positivity) (by linarith)
  have a₂ : a*(20+4*K) ≤ s := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hp.le) aT
    exact le_mul_of_one_le_left (by positivity) ch
  have aK : 0 < a*K := mul_pos hp K0
  obtain ⟨m₁,m₂,m₃⟩ := main a b c k t B' hp hta hat hbc mid
  -- points of the bridge which only see the matching disk
  have see (x : Plane) (h : a*Real.cosh x.1 ≤ 4*s) :
      rawPoint half a k (fun u v => B (u,v)) x.1 x.2 =
        rawPoint half a k (fun u v => B' (u,v)) x.1 x.2 :=
    rawPoint_congr' half x (eB (mem_closedBall_zero_iff.mpr ((foot_norm hp x).trans h)))
  refine ⟨fun x₀ h₁ h₂ => ?_,fun sign hsg => ?_,m₃⟩
  · have eq (x : Plane) (hx : x ∈ ball x₀ 1) :
        forcedBridge half χ a k b c B x = forcedBridge half χ a k b c B' x := by
      have h₃ : |x.1| ≤ S+1 := by
        have h₄ : |x.1-x₀.1| ≤ dist x x₀ := by
          rw [← Real.dist_eq]; exact le_max_left _ _
        have h₅ := abs_sub_abs_le_abs_sub x.1 x₀.1
        have h₆ : dist x x₀ < 1 := hx
        linarith
      have h₄ : Real.cosh x.1 ≤ Real.cosh (S+1) := by
        rw [Real.cosh_le_cosh,abs_of_pos (by linarith : 0 < S+1)]; exact h₃
      unfold forcedBridge
      rw [see x ((mul_le_mul_of_nonneg_left h₄ hp.le).trans (by linarith))]
    have ev (x : Plane) (hx : x ∈ ball x₀ 1) :
        forcedBridge half χ a k b c B =ᶠ[𝓝 x] forcedBridge half χ a k b c B' :=
      eventually_of_mem (isOpen_ball.mem_nhds hx) eq
    have tr (x : Plane) (hx : x ∈ ball x₀ 1) : meanTrace (forcedBridge half χ a k b c B) x =
        meanTrace (forcedBridge half χ a k b c B') x := by
      unfold meanTrace; rw [jet_germ _ (ev x hx)]
    have gr (x : Plane) (hx : x ∈ ball x₀ 1) : patchGram (forcedBridge half χ a k b c B) x =
        patchGram (forcedBridge half χ a k b c B') x := by
      unfold patchGram; rw [jet_germ _ (ev x hx)]
    obtain ⟨g₀,g₁,g₂⟩ := m₁ x₀ h₁ h₂
    exact ⟨g₀.congr eq,fun x hx => by rw [tr x hx,gr x hx]; exact g₁ x hx,
      fun x hx y hy => by rw [tr x hx,tr y hy]; exact g₂ x hx y hy⟩
  · obtain ⟨F,g₁,g₂⟩ := m₂ sign hsg
    refine ⟨F,fun x h₁ h₂ h₃ => ?_,g₂⟩
    obtain ⟨σ,q₁,q₂,q₃,q₄⟩ := g₁ x h₁ (h₂.trans (by linarith)) h₃
    have hφ : half = true → |x.arg| ≤ Real.pi/2 := fun h => Complex.abs_arg_le_pi_div_two_iff.mpr (h₃ h)
    have hk := (mid.coeff hr₀).1
    have low := forced_radius_lower hc he hs hn hm half (k := k) (b := b) (c := c) hp (by
      have := mul_le_mul_of_nonneg_left hk hp.le
      linarith) (by linarith) σ x.arg hφ
    rw [q₂] at low
    refine ⟨σ,q₁,q₂,q₃,?_⟩
    rw [see (σ,x.arg) (by change a*Real.cosh σ ≤ 4*s; change ‖x‖ ≤ 3*s at h₂; linarith)]
    exact q₄

/-- **The bridges of the doubling.** For the matched data of the doubling, uniformly for forces
`|F| ≤ d²`, the normalized curvature of every full and every half bridge is at most `C τ²|log τ|²`
between the waist and the radius `3√τ`. -/
theorem doubling_bridges (γ b : ℕ) [NeZero γ] [NeZero b] {χ : ℝ → ℝ}
    (hc : ContDiff ℝ ∞ χ) (he : ∀ x, χ (-x) = χ x)
    (hs : tsupport χ ⊆ Ioo (-1) 1) (hn : ∀ x, 0 ≤ χ x) (hm : 0 < forceMass χ) {α K L : ℝ}
    (_hK : 0 < K) (_hL : 0 < L) (ha : 0 < α) (ha1 : α < 1) :
    ∃ S ε C : Bool → ℝ, (∀ h, 0 < S h ∧ (0 < ε h ∧ ε h ≤ 1/16) ∧ 0 < C h) ∧
      ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ F : IndependentDoublingForces γ b, ‖F‖ ≤ d^2 →
      ∀ z : AdmissibleCriticalDoublingCoordinates γ b d, z.val = input γ b (branchRadius γ b) d F →
      let u := realizationCriticalParameter d
      let A := referenceData γ b d z
      let τ := referenceWaist γ b d
      (∀ (i : ZMod γ) (B gap : Plane → ℝ), fullMatchedData A τ d α K i B gap →
        let a := τ*A.fullWeight i
        let l := annulusRadius u (A.fullPole i).val.1
        bridgeError false χ a (articleBridgeMiddleGraphTraceFreeCoefficient (curry B))
          (a/l*finiteDoublingFullRadialForce d A i) (a/l*finiteDoublingFullAngularForce d A i)
          α τ (S false) (ε false) (C false*(τ^2*|Real.log τ|^2)) B) ∧
      ∀ (j : ZMod b) (B : ℝ → ℝ → ℝ) (v : ℂ → ℝ), forcedHalfData A τ d α L j B v →
        let a := τ*A.boundaryWeight j
        bridgeError true χ a (articleBridgeMiddleGraphTraceFreeCoefficient B)
          0 (a*finiteDoublingBoundaryForce d A j/u)
          α τ (S true) (ε true) (C true*(τ^2*|Real.log τ|^2)) (uncurry B) := by
  obtain ⟨e₁,r₁,K₁,he₁,hr₁,hK₁,full⟩ := doubling_full_data (ZMod γ) (ZMod b) ha ha1
  obtain ⟨e₂,r₂,K₂,he₂,hr₂,hK₂,half⟩ := doubling_half_data ha ha1
  let N := max 2 (max (max K₁ K) (max K₂ L))
  have n0 : 2 ≤ N := le_max_left _ _
  have n1 : K₁ ≤ N := (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
  have n2 : K ≤ N := (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
  have n3 : K₂ ≤ N := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have n4 : L ≤ N := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have N1 : 1 ≤ N := by linarith
  have N0 : 0 < N := by linarith
  obtain ⟨S₁,ε₁,C₁,s₁,s₂,s₃,bf⟩ := forced_bridge_error hc he hs hn hm false ha ha1 N1 hr₁
  obtain ⟨S₂,ε₂,C₂,t₁,t₂,t₃,bh⟩ := forced_bridge_error hc he hs hn hm true ha ha1 N1 hr₂
  obtain ⟨_,_,win⟩ := matched_normal_window γ b one_pos one_pos
  have gp := half_pos (doublingSourceGamma_pos γ b)
  refine ⟨fun h => cond h S₂ S₁,fun h => cond h ε₂ ε₁,fun h => cond h C₂ C₁,?_,?_⟩
  · rintro (_ | _)
    · exact ⟨s₁,s₂,s₃⟩
    · exact ⟨t₁,t₂,t₃⟩
  filter_upwards [full,win,matched_centres γ b,reference_weights γ b,waist_eventually gp bf,
    waist_eventually gp bh,waist_eventually gp (root_log_small (lt_min he₁ he₂)),self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0:ℝ) < 1/2)).filter_mono nhdsWithin_le_nhds]
    with d full win cen wt bf bh small hd hd1 F hF z hz u A τ
  have ht : 0 < τ := finiteDoublingWaistScale_pos _ _
  have hρ : 0 < Real.sqrt τ := Real.sqrt_pos.mpr ht
  obtain ⟨hv,_,_,_,hp,_,_,_,_,_,_,hsep,_⟩ := win F hF z hz
  have sm := le_min_iff.mp (small _ hv).1
  have η0 : 0 ≤ N*(τ*|Real.log τ|)^2 := by positivity
  constructor
  · intro i B gap hdata a l
    obtain ⟨B',k,eB,mid,_⟩ := full τ ht sm.1 A hp (cen F hF z hz) hsep K i B gap hdata
    obtain ⟨hp',haτ,hβ,_⟩ := hdata
    have ek := traceFree_eq (B := curry B) (by positivity) eB mid
    rw [ek]
    have hτa : τ ≤ N*a := by
      have h₁ := mul_le_mul_of_nonneg_left ((wt F hF z hz).1 i).1 ht.le
      have h₂ := mul_le_mul_of_nonneg_right n0 hp'.le
      change _ ≤ N*a at h₂
      change _ ≤ a at h₁
      linarith
    exact bf _ hv a _ _ k 0 B B' hp' hτa (haτ.trans (mul_le_mul_of_nonneg_right n2 ht.le))
      (hβ.trans (mul_le_mul_of_nonneg_right n2 hp'.le)) eB (middleGraph_weaken n1 η0 mid)
  · intro j B v hdata a
    obtain ⟨B',k,eB,mid,_⟩ := half d hd hd1.le τ ht sm.2 A hp L j B v hdata
    obtain ⟨hp',hτa,haτ,hβ,_⟩ := hdata
    have ek := traceFree_eq (by positivity) eB mid
    rw [ek]
    exact bh _ hv a _ _ k 0 (uncurry B) B' hp' (hτa.trans (mul_le_mul_of_nonneg_right n4 hp'.le))
      (haτ.trans (mul_le_mul_of_nonneg_right n4 ht.le))
      (by rw [abs_zero,zero_add]; exact hβ.trans (mul_le_mul_of_nonneg_right n4 hp'.le))
      eB (middleGraph_weaken n3 η0 mid)

/-- **The half bridges of the stacking.** -/
theorem stacking_bridges {χ : ℝ → ℝ} (hc : ContDiff ℝ ∞ χ) (he : ∀ x, χ (-x) = χ x)
    (hs : tsupport χ ⊆ Ioo (-1) 1) (hn : ∀ x, 0 ≤ χ x) (hm : 0 < forceMass χ) {β A r : ℝ}
    (hr : 0 < r) (hβ : 0 < β) (hβ1 : β < 1) :
    ∃ S ε C : ℝ, 0 < S ∧ (0 < ε ∧ ε ≤ 1/16) ∧ 0 < C ∧ ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ (a c : ℝ) (B : ℝ → ℝ → ℝ) (v : ℂ → ℝ),
      halfInnerData A r τ a c β B v → ∀ outer : ℝ → Plane → ℝ,
      let D := halfBridgeOf χ a c B v outer
      bridgeError true D.χ D.a D.k 0 D.c β τ S ε (C*(τ^2*|Real.log τ|^2)) (uncurry D.B) := by
  let N := max 1 A
  have n1 : 1 ≤ N := le_max_left _ _
  have n2 : A ≤ N := le_max_right _ _
  obtain ⟨S,ε,C,hS,hε,hC,main⟩ := forced_bridge_error hc he hs hn hm true hβ hβ1 n1 hr
  refine ⟨S,ε,C,hS,hε,hC,?_⟩
  filter_upwards [main,self_mem_nhdsWithin] with τ main ht
  change 0 < τ at ht
  intro a c B v ⟨⟨k,t,mid⟩,ha,h1,h2,h3,_,_⟩ outer D
  have hρ : 0 < Real.sqrt τ := Real.sqrt_pos.mpr ht
  have mid := mid β hβ hβ1
  have ek : D.k = k := traceFree_eq (ρ := 1) one_pos (fun _ _ => rfl) mid
  rw [ek]
  exact main a 0 c k t (uncurry B) (uncurry B) ha (h1.trans (mul_le_mul_of_nonneg_right n2 ha.le))
    (h2.trans (mul_le_mul_of_nonneg_right n2 ht.le))
    (by rw [abs_zero,zero_add]; exact h3.trans (mul_le_mul_of_nonneg_right n2 ha.le))
    (fun _ _ => rfl) (middleGraph_weaken n2 (mul_le_mul_of_nonneg_right n2 (sq_nonneg _)) mid)

end SteklovLean.Realization.Finite.InitialError
