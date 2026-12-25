module

public import SteklovLean.Realization.Flux.DoublingFlux
public import SteklovLean.Realization.Flux.ForceMap

/-! This module is a part of a module of the full development: only the declarations needed for the main theorem are kept.
A name mentioned in a comment below and not declared in this repository belongs to the full development. -/
@[expose] public section

/-! # prop:forcemap and lem:pairing for given constants of the doublings

`doubling_force_map`, `genusZero_force_map`, `doubling_pairing` and `genusZero_pairing` of the full development state their estimates for constants
`r`, `K`, `L`, `δ` which they choose themselves. For the common family the same estimates are needed for the constants of one
construction. The proofs are the same. -/

noncomputable section
open Set Filter Topology Metric Function
open scoped ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace SteklovLean.Realization.Assembly
open SteklovLean.Realization.Flux
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.InitialError
  SteklovLean.Realization.Finite.StackOuter SteklovLean.Realization.Finite.FreeBoundary SteklovLean.Realization.Finite.ForceBallField
  SteklovLean.Realization.Finite.AnnulusGraph
local notation "E3" => ExteriorAmbient
local notation "Phase" => ExteriorAmbient × ExteriorAmbient

/-- The estimate of prop:forcemap for every doubling with `γ ≥ 1`, for given constants; the proof is that of `doubling_force_map`. -/
theorem doubling_force_family (γ b : ℕ) [NeZero γ] [NeZero b] {χ : ℝ → ℝ}
    (hc : ContDiff ℝ ∞ χ) (he : ∀ x, χ (-x) = χ x) (hs : tsupport χ ⊆ Ioo (-1) 1) (hn : ∀ x, 0 ≤ χ x)
    (hm : 0 < forceMass χ) {α : ℝ} (ha : 0 < α) (ha1 : α < 1)
    {r K L δ : ℝ} (hr : 0 < r) (hK : 0 < K) (hL : 0 < L) (hδ : 0 < δ) (hδ1 : 2*δ ≤ 1/8192) :
      ∀ (C₀ : ℝ) (N : ℕ), 0 < C₀ → ∃ C : ℝ, 0 < C ∧
        ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ F : IndependentDoublingForces γ b, ‖F‖ ≤ d^2 → ∀ z h a B gap P v hu hu1 s R,
          doublingCase γ b χ α r K L δ d F z h a B gap P v hu hu1 s R →
          let l := realizationCriticalParameter d
          let A := ForceBallField.referenceData γ b d z
          let τ := ForceBallField.referenceWaist γ b d
          let D := forcedHalfInputs A τ d α P v χ
          let M := doublingSurface A τ d fun e => range (mixedBridge (fun i => h.cylinder hu hu1 i (B i) (gap i) χ) (D.patch a) e)
          let Λ := d⁻¹+|Real.log τ|
          independentFiniteDoublingForces d A = F ∧
          ∀ {ν : E3 → E3}, unitNormalOn M ν → ∀ {η : ℝ} {W : Set Phase} {β : Phase × ℝ → Phase}, normalPhases M W →
            auxiliaryFlow η W β → ContDiffOn ℝ ∞ β (W ×ˢ ball (0 : ℝ) η) → C₀*Λ^N*τ^2 < η →
          ∀ {w : E3 → ℝ}, heightOn M R (C₀*Λ^N*τ^2) w →
          ∀ ϱ : ℝ, 2*Real.sqrt τ < ϱ → ϱ ≤ articleInitialErrorMatchingRadius τ →
            (∀ i, fullActualNear (annulusRadius l (A.fullPole i).val.1) β ν w (fullModel h hu hu1 i (B i) (gap i) χ)
              (centrePoint A (.inl i)) (fullAxesAt A hu hu1 i) (Real.sqrt τ) ϱ
              ![finiteDoublingFullRadialForce d A i,finiteDoublingFullAngularForce d A i] (C*(Λ^(10+12+2*N)*Real.sqrt τ))) ∧
            ∀ j, halfActualNear l β ν w (D.chartBridge a j) (halfFrame l (A.boundaryAngle j)) (Real.sqrt τ) ϱ
              (finiteDoublingBoundaryForce d A j) (C*(Λ^(10+12+2*N)*Real.sqrt τ)) := by
    intro C₀ N hC₀
    obtain ⟨N₀,hN₀,tails⟩ := doubling_tails γ b hc he hs hn hm hr hK hL hδ hδ1 ha ha1
    obtain ⟨Cf,hCf,flux⟩ := matched_cap_fluxes γ b hK hL
    obtain ⟨c₁,E₁,hc₁,hE₁,full⟩ := full_actual hN₀
    obtain ⟨c₂,E₂,hc₂,hE₂,half⟩ := half_actual hN₀
    let Er := Real.exp (Real.artanh (Real.sqrt (1/2))+2)
    have hEr : 0 < Er := Real.exp_pos _
    let m := K+L+4+Er
    have hm0 : 0 < m := by positivity
    obtain ⟨C,hC,table⟩ := force_table hm0 hCf (show 0 < (E₁+E₂)*C₀ by positivity) 10 N
    obtain ⟨κ,hκ,num⟩ := correction_small (lt_min hc₁ hc₂) hC₀
    have gp := half_pos (doublingSourceGamma_pos γ b)
    obtain ⟨_,_,win⟩ := matched_normal_window γ b one_pos one_pos
    obtain ⟨_,_,_,rfl,_,_,_,pole⟩ := forceBall_boundaryWaist_log_scale γ b
    refine ⟨C,hC,?_⟩
    filter_upwards [tails,flux,reference_weights γ b,win,doubling_small gp hκ N,pole,self_mem_nhdsWithin,
      (eventually_lt_nhds (by norm_num : (0:ℝ) < 1/2)).filter_mono nhdsWithin_le_nhds]
      with d tails flux wt win sm pole hd hd1 F hF z h a B gap P v hu hu1 s R hcase l A τ D M Λ
    change 0 < d at hd
    obtain ⟨sf,tf,th⟩ := tails F hF z h a B gap P v hu hu1 s R hcase
    obtain ⟨hz,-,hB,hP,-⟩ := hcase
    obtain ⟨z₂,h₂,res,-⟩ := pole F hF
    have e₂ : z₂ = z := Subtype.ext (h₂.trans hz.symm)
    subst z₂
    refine ⟨reference_forces res,?_⟩
    intro ν hν η W β hW fl hβ hη w hw ϱ hϱ hϱ'
    obtain ⟨hv,-,-,-,p₁,p₂,-⟩ := win F hF z hz
    obtain ⟨Λ1,small⟩ := sm _ hv
    change 1 ≤ Λ at Λ1
    have t0 : 0 < τ := finiteDoublingWaistScale_pos _ d
    have s0 : 0 < Real.sqrt τ := Real.sqrt_pos.mpr t0
    have t1 : τ ≤ 1 := by
      have := sf.small
      nlinarith [Real.sq_sqrt t0.le]
    have dinv : 0 < d⁻¹ := inv_pos.mpr hd
    have Λ0 : 0 ≤ Λ^N := pow_nonneg (by linarith) N
    have μ0 : 0 ≤ C₀*Λ^N*τ^2 := by positivity
    have size := num N t0 t1 small
    have hϱ'' : ϱ ≤ 5/2*Real.sqrt τ := hϱ'
    have R3 : ϱ < 3*Real.sqrt τ := by linarith
    have R0 : 0 < ϱ := by linarith
    have lΛ : |Real.log τ| ≤ Λ := by change _ ≤ d⁻¹+_; linarith
    have cs : Cf*|Real.log τ|^2 ≤ Cf*Λ^12 := by
      have := error_mono (S := 1) (S' := 1) (by norm_num : 2 ≤ 12) hCf.le le_rfl (abs_nonneg (Real.log τ)) lΛ Λ1 zero_le_one le_rfl
      simpa using this
    have ee {E : ℝ} (hE : E ≤ E₁+E₂) : E*(C₀*Λ^N*τ^2) ≤ (E₁+E₂)*C₀*Λ^N*τ^2 := by
      calc _ ≤ (E₁+E₂)*(C₀*Λ^N*τ^2) := mul_le_mul_of_nonneg_right hE μ0
        _ = _ := by ring
    obtain ⟨f₁,f₂⟩ := flux F hF z hz r α χ ϱ hϱ hϱ'
    have Λ10 : 1 ≤ Λ^10 := one_le_pow₀ Λ1
    have err {a₀ : ℝ} (h0 : 0 < a₀) : a₀^2*ϱ+a₀^4/ϱ^3 ≤ a₀^2*ϱ+a₀^4/ϱ^3+τ*a₀^2/ϱ+τ^2*ϱ^2 := by
      have : 0 ≤ τ*a₀^2/ϱ := by positivity
      have : 0 ≤ τ^2*ϱ^2 := by positivity
      linarith
    constructor
    · intro i
      have a0 : 0 < (fullModel h hu hu1 i (B i) (gap i) χ).a := (hB i).1
      have w₁ : 1/2 ≤ A.fullWeight i := ((wt F hF z hz).1 i).1
      have aw : τ ≤ m*(fullModel h hu hu1 i (B i) (gap i) χ).a := by
        change τ ≤ m*(τ*A.fullWeight i)
        have q : τ*(1/2) ≤ τ*A.fullWeight i := mul_le_mul_of_nonneg_left w₁ t0.le
        have : 2*(τ*A.fullWeight i) ≤ m*(τ*A.fullWeight i) := mul_le_mul_of_nonneg_right (by unfold m; linarith) (by linarith)
        linarith
      have aK : (fullModel h hu hu1 i (B i) (gap i) χ).a ≤ m*τ :=
        (hB i).2.1.trans (mul_le_mul_of_nonneg_right (by unfold m; linarith) t0.le)
      have lam0 : 0 < annulusRadius l (A.fullPole i).val.1 := annulusRadius_pos hu hu1 _
      have lamΛ : annulusRadius l (A.fullPole i).val.1 ≤ m*Λ^10 := by
        have b₁ := (finiteDoublingAnnulus_scale_bound_of_end_window hd hd1 one_pos le_rfl
          (show Real.artanh (Real.sqrt ((1-d)/2)) ≤ ((A.fullPole i).val.1 : ℝ) from (le_add_of_nonneg_right zero_le_one).trans (p₁ i))
          (by
            have := p₂ i
            unfold realizationCriticalHeight at this
            rw [one_div] at this
            exact this)).2.1
        refine b₁.trans (mul_le_mul (by unfold m; linarith) (pow_le_pow_left₀ dinv.le ?_ 10) (by positivity) hm0.le)
        change _ ≤ d⁻¹+_
        linarith [abs_nonneg (Real.log τ)]
      obtain ⟨P₁,P₂⟩ := prefactor lam0 lamΛ a0 four_pi.1
      have out := full (T := fullModel h hu hu1 i (B i) (gap i) χ) a0 s0 (by linarith [sf.small]) hν sf.out hW fl hβ hw hη μ0
        (size.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) s0.le)) (tf i) hϱ R3 lam0 rfl rfl
        (e := Cf*|Real.log τ|^12*((fullModel h hu hu1 i (B i) (gap i) χ).a^2*ϱ+(fullModel h hu hu1 i (B i) (gap i) χ).a^4/ϱ^3))
        (cs := Cf*|Real.log τ|^2)
        fun k hk => f₁ h hu hu1 B gap hB i k hk
      refine ⟨out.1,fun r₁ hr₁ g₁ g₂ l₁ l₂ q => (out.2 r₁ hr₁ g₁ g₂ l₁ l₂ q).trans ?_⟩
      exact table Λ1 t0 t1 a0 aw aK hϱ hϱ'' P₁ P₂
        (error_mono (by norm_num) hCf.le le_rfl (abs_nonneg _) lΛ Λ1 (by positivity) (err a0)) (by positivity) cs (by positivity)
        (ee (by linarith))
    · intro j
      have a0 : 0 < (D.chartBridge a j).a := (hP j).1
      have aw : τ ≤ m*(D.chartBridge a j).a := (hP j).2.1.trans (mul_le_mul_of_nonneg_right (by unfold m; linarith) a0.le)
      have aK : (D.chartBridge a j).a ≤ m*τ := (hP j).2.2.1.trans (mul_le_mul_of_nonneg_right (by unfold m; linarith) t0.le)
      have lΛ' : l ≤ m*Λ^10 := by
        have : (1:ℝ) ≤ m := by unfold m; linarith
        exact hu1.le.trans (one_le_mul_of_one_le_of_one_le this Λ10)
      obtain ⟨P₁,P₂⟩ := prefactor hu lΛ' a0 four_pi.2
      obtain ⟨b₁,b₂⟩ := f₂ a P v hP j
      have t := th j
      have out := half t.valid sf.small t.low s0 hν sf.out hW fl hβ hw hη μ0
        (size.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) s0.le)) sf.free sf.curve t.side t.edge hϱ R3
        (F := finiteDoublingBoundaryForce d A j) hu rfl b₁ b₂
      refine ⟨out.1,fun r₁ hr₁ g₁ g₂ l₁ l₂ => (out.2 r₁ hr₁ g₁ g₂ l₁ l₂).trans ?_⟩
      exact table Λ1 t0 t1 a0 aw aK hϱ hϱ'' P₁ P₂
        (error_mono (by norm_num) hCf.le le_rfl (abs_nonneg _) lΛ Λ1 (by positivity) (err a0)) (by positivity) cs (by positivity)
        (ee (by linarith))


end SteklovLean.Realization.Assembly
