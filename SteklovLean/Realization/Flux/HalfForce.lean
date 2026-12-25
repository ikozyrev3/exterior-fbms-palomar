module

public import SteklovLean.Realization.Flux.DoublingForce

/-! This module is a part of a module of the full development: only the declarations needed for the main theorem are kept.
A name mentioned in a comment below and not declared in this repository belongs to the full development. -/
@[expose] public section

/-!
# The force at a half centre in a general surface

`placed_half_force`: the force of one placed half bridge is `P z` with `|P + 1| ≤ C(e + μ/a)`, from the data of the bridge and its
position in the surface. `window_half_near`: the closeness to the catenoid and the Neumann condition of the middle graph for the half
bridges of a doubling. `genusZero_forces`: **lem:pairing for the doublings of genus zero**.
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
  SteklovLean.Realization.Finite.StackOuter SteklovLean.Realization.Finite.FreeBoundary SteklovLean.Realization.Finite.ForceBallField
  SteklovLean.Realization.Finite.AnnulusGraph
local notation "Plane" => ℝ × ℝ
local notation "E3" => ExteriorAmbient
local notation "Phase" => ExteriorAmbient × ExteriorAmbient

/-- **One placed half bridge.** The number `e` is the error of the pairing on the core. -/
theorem placed_half_force {ε S cp Cp : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1/16) (hS : 1 < S) (lS : 2/ε < Real.cosh S-1/2) (hcp : 0 < cp)
    (hCp : 0 < Cp) : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ {T : StackHalfBridge} {τ α S₂ E δ e c₀ : ℝ}, halfRings T τ α S₂ ε E → 0 < τ → Real.sqrt τ ≤ 1/400 → 0 ≤ e →
      heightsRegular T (Real.sqrt τ) → T.a*(Real.cosh S+1) < Real.sqrt τ → coreNear true T.χ T.a T.k 0 T.c S δ (uncurry T.B) →
      middleNeumann (uncurry T.B) (T.a*Real.cosh S) →
    ∀ {M : Set E3} {L : E3 ≃ₗᵢ[ℝ] E3}, halfPlaced T (Real.sqrt τ) L M → (∀ X ∈ M, 1 ≤ ‖X‖) → freeBoundary M →
      (∀ X ∈ M, ‖X‖ = 1 → sphereCurve M X) →
      (∀ (μ η : ℝ) (W : Set Phase) (β : Phase × ℝ → Phase) (s : ℝ) (u : Plane → ℝ), 0 ≤ μ → μ ≤ cp*T.a →
        coreHeight true S μ (coreChart T) 0 L η W β s u → heightNeumann S u →
        halfPairs c₀ T.χ S T.a (Cp*(e+μ/T.a)) (coreChart T) L β s u) →
    ∀ {R : E3 → ℝ}, halfScaled T (Real.sqrt τ) L R →
    ∀ {ν : E3 → E3}, unitNormalOn M ν → ∀ {η : ℝ} {W : Set Phase} {β : Phase × ℝ → Phase}, normalPhases M W →
      auxiliaryFlow η W β → ContDiffOn ℝ ∞ β (W ×ˢ ball (0 : ℝ) η) →
    ∀ {μ : ℝ} {w : E3 → ℝ}, heightOn M R μ w → μ < η → μ ≤ c*T.a → ∀ ϱ : ℝ, Real.sqrt τ ≤ ϱ → ϱ < 4*Real.sqrt τ →
      halfForce c₀ M β ν R w T (Real.sqrt τ) L S (2*(T.a/ε)) (4*Real.sqrt τ) (C*(e+μ/T.a)) ϱ := by
  obtain ⟨Ct,hCt,tails⟩ := half_tails
  let N := max 5 Ct
  have N5 : 5 ≤ N := le_max_left _ _
  have Nt : Ct ≤ N := le_max_right _ _
  have N1 : 1 ≤ N := by linarith
  obtain ⟨c₂,hc₂,force₂⟩ := half_force_of N1
  refine ⟨min (cp/N) (c₂/(1+2*N)),N*Cp,by positivity,by positivity,?_⟩
  intro T τ α S₂ E δ e c₀ rg t0 ρ1 he0 reg ins near nB M L pl out fr crv pair R fs ν hν η W β hW fl sm μ w hw hη hμ ϱ hϱ hϱ'
  have a0 : 0 < T.a := rg.1.2.1.1
  have ρ0 : 0 < Real.sqrt τ := Real.sqrt_pos.mpr t0
  have c2 : μ*N ≤ cp*T.a := by
    have h := hμ.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) a0.le)
    calc μ*N ≤ cp/N*T.a*N := mul_le_mul_of_nonneg_right h (by linarith)
      _ = cp*T.a := by field_simp
  have c4 : μ*(1+2*N) ≤ c₂*T.a := by
    have h := hμ.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) a0.le)
    calc μ*(1+2*N) ≤ c₂/(1+2*N)*T.a*(1+2*N) := mul_le_mul_of_nonneg_right h (by linarith)
      _ = c₂*T.a := by field_simp
  have q : 0 < T.a/ε := div_pos a0 hε
  have aε : T.a ≤ 2*(T.a/ε) := by
    have : T.a ≤ T.a/ε := (le_div_iff₀ hε).mpr (mul_le_of_le_one_right a0.le (by linarith))
    linarith
  obtain ⟨core,sc⟩ := half_core_charts rg.1 pl ins fs near
  obtain ⟨side,sph⟩ := tails rg ρ0 ρ1 hε reg pl out fs le_rfl le_rfl
  have μ0 : 0 ≤ μ := (abs_nonneg _).trans (hw.bound _ (chart_point (core _ (origin_strip (by linarith))).1))
  refine (force₂ (E := Cp*(e+N*μ/T.a)) (c₀ := c₀) rg.1 hS (by linarith [rg.2.2.2.1]) (by
      rw [show 2*(T.a/ε) = T.a*(2/ε) by ring]
      exact mul_lt_mul_of_pos_left lS a0) (by linarith) hϱ hϱ' ρ1 le_rfl hν out hW fl sm hw hη
    c4 fr crv (core.mono (by norm_num) N5) sc
    (side.mono hCt Nt) sph nB fun s' u h0 hh hneu => pair _ η W β s' u h0 (by linarith) hh hneu).mono ?_
  have q : 0 ≤ μ/T.a := by positivity
  calc Cp*(e+N*μ/T.a) ≤ Cp*(N*(e+μ/T.a)) := by
        refine mul_le_mul_of_nonneg_left ?_ hCp.le
        rw [mul_div_assoc]
        nlinarith
    _ = _ := by ring

/-- **The half bridges of a doubling** near the centre. -/
theorem window_half_near {χ : ℝ → ℝ} (hc : ContDiff ℝ ∞ χ) {α K S : ℝ} (ha : 0 < α) (ha1 : α < 1) (hK : 0 < K) (hS : 0 ≤ S) :
    ∃ D : ℝ, ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ d : ℝ, 0 < d → d ≤ 1/2 → ∀ {U V : Type} [Fintype U] [Fintype V]
      (A : FiniteDoublingData (realizationCriticalParameter d) U V),
      (∀ i, Real.artanh (realizationCriticalParameter d)+1 ≤ ((A.fullPole i).1.1 : ℝ)) →
      ∀ (j : V) (B : ℝ → ℝ → ℝ) (v : ℂ → ℝ), forcedHalfData A τ d α K j B v →
        let a := τ*A.boundaryWeight j
        coreNear true χ a (articleBridgeMiddleGraphTraceFreeCoefficient B) 0
          (a*finiteDoublingBoundaryForce d A j/realizationCriticalParameter d) S (D*τ) (uncurry B) ∧
        middleNeumann (uncurry B) (a*Real.cosh S) ∧ a*(Real.cosh S+1) < Real.sqrt τ := by
  obtain ⟨e,r₀,K',he,hr₀,hK',data⟩ := doubling_half_data ha ha1
  obtain ⟨e',he',neu⟩ := markedGraph_neumann
  let N := max 1 (max K' K)
  have n1 : K' ≤ N := (le_max_left _ _).trans (le_max_right _ _)
  have n2 : K ≤ N := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨D,_,core⟩ := forced_core_near hc true ha ha1 (le_max_left 1 _ : 1 ≤ N) hr₀ hS
  have cS := Real.cosh_pos S
  refine ⟨D,?_⟩
  filter_upwards [core,root_log_small (lt_min (lt_min he he') (show 0 < 1/(2*(K*(Real.cosh S+1))) by positivity)),
    self_mem_nhdsWithin] with τ core root ht d hd hd1 U V _ _ A hp j B v hdata a
  change 0 < τ at ht
  have ρ0 : 0 < Real.sqrt τ := Real.sqrt_pos.mpr ht
  obtain ⟨r₁,r₃⟩ := le_min_iff.mp root.1
  obtain ⟨r₁,r₂⟩ := le_min_iff.mp r₁
  obtain ⟨B',k',eB,mid,_⟩ := data d hd hd1 τ ht r₁ A hp K j B v hdata
  have ek : articleBridgeMiddleGraphTraceFreeCoefficient B = k' := traceFree_eq (by positivity) eB mid
  have a0 : 0 < a := hdata.1
  have ins := core_inside ht hK hdata.2.2.1 r₃
  refine ⟨?_,fun t ht' => ?_,ins⟩
  · rw [ek]
    exact core a 0 _ k' 0 0 (uncurry B) B' a0 (hdata.2.2.1.trans (mul_le_mul_of_nonneg_right n2 ht.le))
      (by rw [abs_zero,zero_add]; exact hdata.2.2.2.1.trans (mul_le_mul_of_nonneg_right n2 a0.le)) eB
      (middleGraph_weaken n1 le_rfl mid)
  · have lt : |t| < 4*Real.sqrt τ := by
      have : a*(Real.cosh S+1) < Real.sqrt τ := ins
      linarith
    have nt : ‖((0,t) : Plane)‖ = |t| := by simp [Prod.norm_def]
    have mk := hdata.2.2.2.2.2.2.2.2.2.2.1.1.2
    obtain ⟨_,_,_,_,sB⟩ := mk (0,t) (by rw [nt]; exact lt.le)
    exact ⟨sB.differentiableAt (by simp),neu d hd hd1 _ ρ0 r₂ mk t lt⟩


end SteklovLean.Realization.Flux
