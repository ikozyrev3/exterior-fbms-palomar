module

public import SteklovLean.Realization.Assembly.StackFamily
public import SteklovLean.Realization.Flux.FluxBalance

/-! This module is a part of a module of the full development: only the declarations needed for the main theorem are kept.
A name mentioned in a comment below and not declared in this repository belongs to the full development. -/
@[expose] public section

/-! # The pairing of the stackings on small annuli

`stacking_forces` and `stacking_last_source` of the full development state `0 < ε` for the number `ε` that gives the inner radius `2 a / ε` of the tails. Their proofs take `ε ≤ 1/16`. For the assembly of thm:existence this bound is needed, because the source of the solution
vanishes only outside the radius `a (cosh 1 + 1)`. The proofs of the first two theorems here are the same; only the bound is added to the statements. -/
noncomputable section
open Set Filter Topology Metric Function MeasureTheory
open scoped ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace SteklovLean.Realization.Assembly
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.InitialError
open SteklovLean.Realization.Finite.StackOuter SteklovLean.Realization.Finite.FreeBoundary SteklovLean.Realization.Finite.ForceBallField SteklovLean.Realization.Finite.AnnulusGraph
open SteklovLean.Realization.Embedding SteklovLean.Realization.Flux SteklovLean.Realization.Flux.EndDecay
local notation "Plane" => ℝ × ℝ
local notation "Phase" => ExteriorAmbient × ExteriorAmbient
local notation "E3" => ExteriorAmbient

/-- **lem:pairing for the stackings**, for every small global Neumann height, with `ε ≤ 1/16`. -/
theorem stacking_forces_small (n : ℕ → ℕ) (m : ℕ) {q C d A r₀ δ₀ β A₁ δ : ℝ} {W : Plane → Plane} {χ : ℝ → ℝ}
    (hq : 0 < q) (hq1 : q ≤ 1) (hC : 0 < C) (hd : 0 < d) (hA : 0 < A) (hr₀ : 0 < r₀) (hβ : 0 < β) (hβ1 : β < 1)
    (hW : marksInverse W δ₀)
    (hc : ContDiff ℝ ∞ χ) (he : ∀ x, χ (-x) = χ x) (hs : tsupport χ ⊆ Ioo (-1) 1) (hn : ∀ x, 0 ≤ χ x) (hm : 0 < forceMass χ) :
    ∃ S ε c C' : ℝ, (1 < S ∧ 0 < ε ∧ ε ≤ 1/16) ∧ 0 < c ∧ 0 < C' ∧
    ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ (v : (i : ℕ) → Fin (n i+1) → Real.Angle) (y : StackingNormalizedHeightInput n m),
      ‖y.2.2‖ < C → stackingPhaseMetricSeparated n m v y.2.1 d →
      stackingPhysicalNormalizedEndData n m v q τ |Real.log τ| y →
      let α := stackingPhysicalRadialGrowth (m+2) (fun r => q^(r-1))
        (stackingPhysicalHeightOffset n m v y) |Real.log τ|
      let a := stackingPhysicalAngle n m v y
      let s := stackingPhysicalWaist n m v q τ y
      let u := stackingSheetField (m+2) (stackingHeightSourceCount n) a s α
      let o := stackMiddle a u
      let p := stackMiddleSlope a u
      let ρ := Real.sqrt τ
      ∀ (E : (i : ℕ) → Fin (stackingHeightSourceCount n i) → ℝ → ℝ → ℝ)
        (O : (i : ℕ) → Fin (stackingHeightSourceCount n i) → ℝ → Plane → ℝ),
        let D := fun i j => halfBridgeOf χ (s i j) (stackGapSlope (m+2) a s α i j) (E i j)
          (stackGap W (m+2) a s α i j) (O i j)
        (∀ i ∈ Finset.Ioo 0 (m+2), ∀ j, (D i j).valid ρ ∧
          (D i j).patchHeights ρ (stackingHalfGapHeight α i + A*τ) ∧ (D i j).hasNormal ρ) →
        (∀ i ∈ Finset.Ioo 0 (m+2), ∀ j,
          (stackMiddleGraph W (m+2) r₀ a s α (o i j) (p i j) i j (E i j) ∧
            halfInnerData A r₀ τ (s i j) (stackGapSlope (m+2) a s α i j) β (E i j)
              (stackGap W (m+2) a s α i j) ∧
            InitialError.halfOuterData A₁ τ β (E i j) (stackGap W (m+2) a s α i j) (O i j)) ∧
          ∃ g₁ g₂ : Plane → stackCylinder,
            stackSheetGraph (a i j) (o i j) (p i j) ρ (u i) (stackBase a (m+2) ρ i) g₁ (O i j (-1)) ∧
            stackSheetGraph (a i j) (o i j) (p i j) ρ (u (i+1)) (stackBase a (m+2) ρ (i+1)) g₂ (O i j 1)) →
        ∀ (sc : (i : ℕ) → Fin (stackingHeightSourceCount n i) → E3 → ℝ) (R : E3 → ℝ),
          (∀ i ∈ Finset.Ioo 0 (m+2), ∀ j, (D i j).placedScale ρ (a i j) (o i j) (p i j) (sc i j)) →
          stackingScale a o p (m+2) ρ δ u D sc R →
          let M := stackSurface a o p (m+2) ρ u D
          (∀ X ∈ M, 1 ≤ ‖X‖) →
          ∀ {ν : E3 → E3}, unitNormalOn M ν → ∀ {η : ℝ} {Z : Set Phase} {b : Phase × ℝ → Phase}, normalPhases M Z →
            auxiliaryFlow η Z b → ContDiffOn ℝ ∞ b (Z ×ˢ ball (0 : ℝ) η) →
          ∀ {μ : ℝ} {w : E3 → ℝ}, heightOn M R μ w → μ < η → ∀ ϱ : ℝ, ρ ≤ ϱ → ϱ < 4*ρ →
            ∀ i ∈ Finset.Ioo 0 (m+2), ∀ j, μ ≤ c*s i j →
              halfForce (4/5) M b ν R w (D i j) ρ (stackFrame (a i j) (o i j) (p i j)) S (2*(s i j/ε)) (4*ρ)
                (C'*(τ*|Real.log τ|+μ/s i j)) ϱ := by
  obtain ⟨S₂,ε,K,hS₂,⟨hε,hε1⟩,hK,rings⟩ := stacking_half_rings (A₁ := A₁) hA hr₀ hβ hβ1 hc he hs hn hm
  obtain ⟨S,hS,lS⟩ := long_core hε
  obtain ⟨A₂,hA₂,slope⟩ := stack_slope_linear n m hd
  obtain ⟨A₃,hA₃,fac⟩ := stackFactor_log n m
  let A' := A+A₂+A₃
  have AA : A ≤ A' := by unfold A'; linarith
  have hA' : 0 < A' := hA.trans_le AA
  have cS := Real.cosh_pos S
  obtain ⟨cp,Cp,hcp,hCp,pair⟩ := stacking_core_pairing hc hs hm.ne' (A := A') hA' hr₀ hr₀ hβ hβ1 hS.le
  obtain ⟨c,C',hc',hC',main⟩ := placed_half_force hε hε1 hS lS hcp hCp
  obtain ⟨D₀,_,place⟩ := stacking_half_placement hc (A := A) (S := S) hA hr₀ hr₀ hβ hβ1 (by linarith)
  have hrt : Tendsto Real.sqrt (𝓝[>] 0) (𝓝 0) := by
    simpa using (Real.continuous_sqrt.tendsto 0).mono_left nhdsWithin_le_nhds
  have h : Tendsto (fun τ : ℝ => τ) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  refine ⟨S,ε,c,C',⟨hS,hε,hε1⟩,hc',hC',?_⟩
  filter_upwards [rings,slope,pair,place,self_mem_nhdsWithin,
    h.eventually_lt_const (show 0 < min (d/3) (Real.exp (-1)) by positivity),h.eventually_lt_const zero_lt_one,
    Real.tendsto_log_nhdsGT_zero.eventually_le_atBot (-C),
    stack_sheet_setting n m hq hq1 hC hd hA (show (0:ℝ) < 1/4 by norm_num),stack_patches_disjoint n m hq hq1 hC hd hA,
    stacking_data_free n m (A₁ := A₁) hq hq1 hC hd hA hr₀ hβ hβ1 hW hc he hs hn hm,
    stacking_data_curve n m (W := W) (A₁ := A₁) hq hq1 hC hd hA hr₀ hβ hβ1 hc he hs hn hm,
    hrt.eventually_lt_const (show (0:ℝ) < min (1/400) (1/(2*(A*(Real.cosh S+1)))) by positivity)]
    with τ rings slope pair place ht t1 t2 hlog set disj free curve small v y hY sep data α a s u o p ρ E O D V T sc R hsc hR M out
      ν hν η Z b hZ fl sm μ w hw hη ϱ hϱ hϱ' i hi j hμ
  have τ0 : 0 < τ := ht
  have ρ0 : 0 < ρ := Real.sqrt_pos.mpr τ0
  obtain ⟨small₁,small₂⟩ := lt_min_iff.mp small
  have hY' : ‖y.2.2‖ < |Real.log τ| := by linarith [neg_le_abs (Real.log τ)]
  have ℓ1 : 1 ≤ |Real.log τ| := by
    have := Real.log_lt_log τ0 (t1.trans_le (min_le_right _ _))
    rw [Real.log_exp] at this
    rw [abs_of_neg (by linarith)]
    linarith
  have V₁ : ∀ i ∈ Finset.Ioo 0 (m+2), ∀ j, (D i j).valid ρ := fun i hi j => (V i hi j).1
  have V₂ : ∀ i ∈ Finset.Ioo 0 (m+2), ∀ j, (D i j).patchHeights ρ (stackingHalfGapHeight α i + A*τ) :=
    fun i hi j => (V i hi j).2.1
  have sets := set v y hY sep data D V₁ V₂ fun i hi j => (T i hi j).2
  have pd := disj v y hY sep data D V₂
  obtain ⟨⟨⟨_,_,_,_,_,_,neu⟩,inner,outer⟩,-⟩ := T i hi j
  obtain ⟨reg,rg,-⟩ := rings _ _ _ _ _ inner outer (V i hi j).1 (V i hi j).2.2
  have hi' := Finset.mem_Ioo.mp hi
  have b₁ := ((stack_middle_bound hq hq1 τ0 t2 hY' sep (by linarith [t1.trans_le (min_le_left _ _)]) data) i hi' j).1
  have b₂ := slope v q y hq hq1 hY' sep data i hi' j
  have b₃ := b₁.trans (fac τ τ0 ℓ1)
  have b₄ : A₂*τ ≤ A₂*(τ*|Real.log τ|) := mul_le_mul_of_nonneg_left (le_mul_of_one_le_right τ0.le ℓ1) hA₂.le
  have x0 : 0 ≤ τ*|Real.log τ| := by positivity
  have hop : |o i j|+|p i j| ≤ A'*(τ*|Real.log τ|) := by
    change _ ≤ (A+A₂+A₃)*(τ*|Real.log τ|)
    have : 0 ≤ A*(τ*|Real.log τ|) := by positivity
    have := add_le_add b₃ (b₂.trans b₄)
    linarith
  have neu' : ∀ t, |t| < r₀ → DifferentiableAt ℝ (uncurry (E i j)) (0,t) ∧ fderiv ℝ (uncurry (E i j)) (0,t) (1,0) = 0 := fun t ht' => by
    obtain ⟨k,t₀,mg⟩ := inner.1
    refine ⟨((mg β hβ hβ1).smooth.contDiffAt (isOpen_ball.mem_nhds ?_)).differentiableAt (by simp),neu t ht'⟩
    rw [mem_ball_zero_iff]
    simpa [Prod.norm_def] using ht'
  have hsm : halfSmall χ (s i j) (D i j).k (D i j).c := by
    have hv := (V i hi j).1
    exact ⟨hv.1,hv.2.1.1,hv.2.1.2.1,hv.2.1.2.2.1⟩
  obtain ⟨near,nB,-⟩ := place _ _ _ _ inner (O i j) hsm neu'
  have ins : s i j*(Real.cosh S+1) < Real.sqrt τ := core_inside τ0 hA inner.2.2.2.1 small₂.le
  obtain ⟨pl,hsc'⟩ := stack_half_placed ρ0 (by linarith : ρ ≤ 1/120) sets pd hi j
  exact main (T := D i j) (c₀ := 4/5) rg τ0 small₁.le x0 reg ins near nB pl out (free v y hY sep data E O V T) (curve v y hY sep data E O V T)
    (pair _ _ _ _ (halfInnerData_mono inner τ0 AA) (O i j) hsm neu' (a i j) (o i j) (p i j) hop)
    (hsc' (hsc i hi j) fun X hX => hR.2.1 i hi j X hX) hν hZ fl sm hw hη hμ ϱ hϱ hϱ'

section family
variable {gamma B m : ℕ} {v : (i : ℕ) → Fin (stackingPhaseCountExcess gamma B i+1) → Real.Angle} {χ : ℝ → ℝ} {W : Plane → Plane}
  {q C d A A₁ r₀ β δ K : ℝ}

/-- **The last source**, for one family of stackings, with `ε ≤ 1/16`. -/
theorem stacking_last_source_small {δ₀ : ℝ} (hW : marksInverse W δ₀)
    (hc : ContDiff ℝ ∞ χ) (he : ∀ x, χ (-x) = χ x) (hs : tsupport χ ⊆ Ioo (-1) 1) (hn : ∀ x, 0 ≤ χ x) (hm : 0 < forceMass χ)
    (hq : 0 < q) (hq1 : q ≤ 1) (hC : 0 < C) (hd : 0 < d) (hA : 0 < A)
    (hr₀ : 0 < r₀) (hβ : 0 < β) (hβ1 : β < 1) (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1/8) :
    let n := stackingPhaseCountExcess gamma B
    ∃ S ε : ℝ, (1 < S ∧ 0 < ε ∧ ε ≤ 1/16) ∧
    ∀ {α' δ' : ℝ}, 0 < α' → α' < 1 → 0 < δ' → δ' < 1 → ∀ (C₀ : ℝ) (N : ℕ), 0 < C₀ → ∃ C₁ : ℝ, 0 < C₁ ∧
    ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ y E O sc R, stackCase gamma B m v χ W q C d A A₁ r₀ β δ K τ y E O sc R →
      let α := stackingPhysicalRadialGrowth (m+2) (fun r => q^(r-1)) (stackingPhysicalHeightOffset n m v y) |Real.log τ|
      let a := stackingPhysicalAngle n m v y
      let s := stackingPhysicalWaist n m v q τ y
      let u := stackingSheetField (m+2) (stackingHeightSourceCount n) a s α
      let o := stackMiddle a u
      let p := stackMiddleSlope a u
      let ρ := Real.sqrt τ
      let D := stackBridge n m v q τ y W χ E O
      let M := stackSurface a o p (m+2) ρ u D
      let Λ := |Real.log τ|
      stackingScaleEnds a o p (m+2) ρ δ K u R →
      ∀ {ν : E3 → E3}, unitNormalOn M ν → ∀ {η : ℝ} {Z : Set Phase} {b : Phase × ℝ → Phase}, normalPhases M Z →
        auxiliaryFlow η Z b → ContDiffOn ℝ ∞ b (Z ×ˢ ball (0 : ℝ) η) → C₀*Λ^N*τ^2 < η →
      ∀ {w : E3 → ℝ}, heightOn M R (C₀*Λ^N*τ^2) w →
        (∀ k ∈ Finset.Icc 1 (m+2), ∃ w₀ B' T, endHeight α' δ' B' T w₀
          (fun x => w (outerSheet (4/5) (u k) (cylinderPoint (Real.artanh (4/5)) x)))) →
      (∀ i ∈ Finset.Ioo 0 (m+2), ∀ j, halfPairing (4/5) M b ν R w (D i j) (stackFrame (a i j) (o i j) (p i j)) S ε ρ (C₁*(Λ^(N+1)*τ))) ∧
      ∀ Q : E3 → ℝ, sourceEq M b ν R w Q →
        (∀ k ∈ Finset.Icc 1 (m+2), ∀ x ∈ stackCut a o p (m+2) ρ k (u k), Q (outerSheet (4/5) (u k) x) = 0) →
      ∀ z : (i : ℕ) → Fin (stackingHeightSourceCount n i) → ℝ,
        (∀ i ∈ Finset.Ioo 0 (m+2), ∀ j, halfSource ν Q (D i j) ρ (stackFrame (a i j) (o i j) (p i j)) S (2*(s i j/ε)) (4*ρ) (z i j)) →
      ∀ i₀ ∈ Finset.Ioo 0 (m+2), ∀ j₀, (∀ i ∈ Finset.Ioo 0 (m+2), ∀ j, (⟨i,j⟩ : Σ i, Fin (stackingHeightSourceCount n i)) ≠ ⟨i₀,j₀⟩ → z i j = 0) →
        z i₀ j₀ = 0 := by
  intro n
  obtain ⟨S,ε,c,C',h₁,hc',hC',main⟩ := stacking_forces_small n m (δ := δ) (A₁ := A₁) hq hq1 hC hd hA hr₀ hβ hβ1 hW hc he hs hn hm
  refine ⟨S,ε,h₁,fun {α' δ'} hα hα1 hδ hδ1 C₀ N hC₀ => ?_⟩
  obtain ⟨κ,hκ,num⟩ := star_size hA hC₀ hc' hC'
  obtain ⟨Nt,hNt,tails⟩ := stacking_tails gamma B m v (δ := δ) (A₁ := A₁) (C₀ := K) hq hq1 hC hd hA hr₀ hβ hβ1 hW hc he hs hn hm
  obtain ⟨c₃,K₀,hc₃,hK₀,cut⟩ := half_corrected hNt
  refine ⟨C'*(1+C₀*A),by positivity,?_⟩
  filter_upwards [main,stack_small hκ (N+1),tails,
    stacking_balance (v := v) (A₁ := A₁) (K := K) hW hc he hs hn hm hq hq1 hC hd hA hr₀ hβ hβ1 hδ₀ hδ₁ hα hα1 hδ hδ1 N hC₀,
    stack_small (show 0 < min (c₃/(1+2*Nt)) (1/(4*K₀))/C₀ by positivity) N,stacking_waist_small (S := 1) hA h₁.2.1,
    (eventually_lt_nhds (show (0:ℝ) < 1 by norm_num)).filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin]
    with τ main sm tails bal sm₂ waist hτ ht y E O sc R hcase α a s u o p ρ D M Λ hRe ν hν η Z b hZ fl hb hη w hw dw
  have t0 : 0 < τ := ht
  have ρ0 : 0 < ρ := Real.sqrt_pos.mpr t0
  have τρ : τ ≤ ρ := by
    have h : ρ*ρ = τ := Real.mul_self_sqrt t0.le
    have h' : ρ ≤ 1 := Real.sqrt_le_one.mpr hτ.le
    nlinarith
  obtain ⟨sf,th⟩ := tails y E O sc R hcase
  have bal := bal y E O sc R hcase hRe hν hZ fl hb hη hw dw
  obtain ⟨⟨hY,sep,data⟩,V,T,P,s₁,s₂⟩ := hcase
  have Λ1 := sm.1
  have μ0 : 0 ≤ C₀*Λ^N*τ^2 := by positivity
  have μ₁ := (height_le N hC₀ t0 sm₂.2).trans (mul_le_mul_of_nonneg_left τρ (by positivity))
  have m₁ : C₀*Λ^N*τ^2*(1+2*Nt) ≤ c₃*ρ := by
    have := mul_le_mul_of_nonneg_right (μ₁.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) ρ0.le)) (show 0 ≤ 1+2*Nt by linarith)
    calc C₀*Λ^N*τ^2*(1+2*Nt) ≤ c₃/(1+2*Nt)*ρ*(1+2*Nt) := this
      _ = _ := by field_simp
  have m₂ : 4*(K₀*(C₀*Λ^N*τ^2)) ≤ ρ := by
    have := mul_le_mul_of_nonneg_left (μ₁.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) ρ0.le)) (show 0 ≤ 4*K₀ by positivity)
    calc 4*(K₀*(C₀*Λ^N*τ^2)) = 4*K₀*(C₀*Λ^N*τ^2) := by ring
      _ ≤ 4*K₀*(1/(4*K₀)*ρ) := this
      _ = ρ := by field_simp
  let I := Icc (-(Real.pi/2)) (Real.pi/2)
  have small (i) (hi : i ∈ Finset.Ioo 0 (m+2)) (j) : 2*(s i j/ε) ≤ ρ ∧ 0 < s i j ∧ s i j ≤ ρ := by
    have inner := (T i hi j).1.2.1
    have w' := waist (s i j) inner.2.2.2.1
    have a0 : 0 < s i j := inner.2.1
    exact ⟨w'.2,a0,by linarith [w'.1,le_mul_of_one_le_right a0.le (Real.one_le_cosh (1+1))]⟩
  -- the pairing at one bridge
  have pair (i) (hi : i ∈ Finset.Ioo 0 (m+2)) (j) :
      halfPairing (4/5) M b ν R w (D i j) (stackFrame (a i j) (o i j) (p i j)) S ε ρ (C'*(1+C₀*A)*(Λ^(N+1)*τ)) := by
    have inner := (T i hi j).1.2.1
    obtain ⟨n₁,n₂,n₃⟩ := num N Λ1 t0 inner.2.1 inner.2.2.1 (mul_comm τ Λ).le sm.2
    exact halfPairing_of n₃ fun R₁ h₁ h₂ =>
      (main v y hY sep data E O V T sc R s₁ s₂ P.2.2.2.1 hν hZ fl hb hw hη R₁ h₁ h₂ i hi j n₁).mono n₂
  -- the curves
  have curves (i) (hi : i ∈ Finset.Ioo 0 (m+2)) (j) (e : ℝ) (hd : e = 1 ∨ e = -1) : ∃ g,
      levelCurve I (halfTailRadius b ν w (D i j) ρ (stackFrame (a i j) (o i j) (p i j)) e) (2*(s i j/ε)) (4*ρ) (2*ρ) g ∧
        ∀ φ ∈ I, g φ ∈ Ioo ρ (4*ρ) := by
    have t := th i hi j
    have sl := small i hi j
    obtain ⟨g,hg⟩ := (cut t.valid sf.small ρ0 (by linarith) le_rfl t.low hν sf.out hZ fl hb hw hη m₁ sf.free sf.curve t.side t.edge hd).1
      (2*ρ) (by linarith) (by linarith)
    obtain ⟨P',-,ex,-⟩ := (pair i hi j (2*ρ) (by linarith) (by linarith)).1
    obtain ⟨g',hg'⟩ := ex (by change 2*ρ+s i j ≤ 4*ρ; linarith) e hd
    refine ⟨g',hg',fun φ hφ => ?_⟩
    have mg := (hg.2 φ hφ).1
    have := ((hg'.2 φ hφ).2 (g φ) ⟨sl.1.trans_lt mg.1,mg.2⟩).mp (((hg.2 φ hφ).2 _ mg).mpr rfl)
    rw [← this]; exact mg
  let c : (i : ℕ) → Fin (stackingHeightSourceCount n i) → ℝ → ℝ → ℝ := fun i j e =>
    open Classical in if h : i ∈ Finset.Ioo 0 (m+2) ∧ (e = 1 ∨ e = -1) then (curves i h.1 j e h.2).choose else 0
  have hcv (i) (hi : i ∈ Finset.Ioo 0 (m+2)) (j) (e : ℝ) (hd : e = 1 ∨ e = -1) :
      levelCurve I (halfTailRadius b ν w (D i j) ρ (stackFrame (a i j) (o i j) (p i j)) e) (2*(s i j/ε)) (4*ρ) (2*ρ) (c i j e) ∧
        ∀ φ ∈ I, c i j e φ ∈ Ioo ρ (4*ρ) := by
    have e' : c i j e = (curves i hi j e hd).choose := dite_eq_left (⟨hi,hd⟩ : i ∈ Finset.Ioo 0 (m+2) ∧ (e = 1 ∨ e = -1))
    rw [e']; exact (curves i hi j e hd).choose_spec
  refine ⟨pair,fun Q eq q0 z src i₀ hi₀ j₀ others => ?_⟩
  have total := bal Q eq q0 (fun i hi j e hd x hx => (src i hi j).2 e hd x ⟨hx.1,(small i hi j).1.trans_lt hx.2.1,hx.2.2⟩) c
    fun i hi j e hd => ⟨(hcv i hi j e hd).1.1,(hcv i hi j e hd).2⟩
  have iff (i) (hi : i ∈ Finset.Ioo 0 (m+2)) (j) := (pair i hi j (2*ρ) (by linarith) (by linarith)).2 Q eq (z i j) (src i hi j) _ _
    (hcv i hi j 1 (.inl rfl)).1 (hcv i hi j (-1) (.inr rfl)).1
  let F := fun (i : ℕ) (j : Fin (stackingHeightSourceCount n i)) (e : ℝ) => curveFlux (rotationField (4/5))
    (graphOver b ν w ∘ fun x => 0+stackFrame (a i j) (o i j) (p i j) (collarGraph (D i j) ρ e x)) halfPlane (c i j e) (Real.pi/2)
  have zero (i) (hi : i ∈ Finset.Ioo 0 (m+2)) (j)
      (ne : (⟨i,j⟩ : Σ i, Fin (stackingHeightSourceCount n i)) ≠ ⟨i₀,j₀⟩) : F i j 1+F i j (-1) = 0 :=
    (iff i hi j).mpr (others i hi j ne)
  have h₁ : ∑ i ∈ Finset.Ioo 0 (m+2), ∑ j, (F i j 1+F i j (-1)) = ∑ j, (F i₀ j 1+F i₀ j (-1)) :=
    Finset.sum_eq_single_of_mem i₀ hi₀ fun i hi ne => Finset.sum_eq_zero fun j _ => zero i hi j fun h => ne (congrArg Sigma.fst h)
  have h₂ : ∑ j, (F i₀ j 1+F i₀ j (-1)) = F i₀ j₀ 1+F i₀ j₀ (-1) :=
    Finset.sum_eq_single_of_mem j₀ (Finset.mem_univ _) fun j _ ne => zero i₀ hi₀ j fun h => ne (eq_of_heq (Sigma.mk.inj h).2)
  exact (iff i₀ hi₀ j₀).mp ((h₁.trans h₂).symm.trans total)
end family

section member
variable {gamma B m : ℕ} {v : (i : ℕ) → Fin (stackingPhaseCountExcess gamma B i+1) → Real.Angle} {β : ℝ}
  {P : StackingParameters (stackingPhaseCountExcess gamma B) m}


/-- lem:pairing and the axial flux for every member of the family, with `ε ≤ 1/16`; `S` and `ε` do not depend on the size of the height. -/
theorem stacking_member_pairing_small (hP : P.Admissible) (hβ : 0 < β) (hβ1 : β < 1) :
    ∃ S ε : ℝ, (1 < S ∧ 0 < ε ∧ ε ≤ 1/16) ∧ ∀ {α' δ' : ℝ}, 0 < α' → α' < 1 → 0 < δ' → δ' < 1 → ∀ (C₀ : ℝ) (N : ℕ), 0 < C₀ →
      ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ f y E O sc R, StackingMember gamma B m v β P τ f y E O sc R →
        casePairing gamma B m v P.χ P.W P.q τ y E O R α' δ' C₀ N S ε C₁ := by
  obtain ⟨⟨hq,hq1⟩,-,⟨hδ,hδ1⟩,hW,hr₀,hA,-,hC,hd,⟨hc,he,hs,hn,hm⟩,-⟩ := hP
  obtain ⟨S,ε,h,G⟩ := stacking_last_source_small (gamma := gamma) (B := B) (m := m) (v := v) (A₁ := P.A₁) (K := P.K)
    hW hc he hs hn hm hq hq1.le hC hd hA hr₀ hβ hβ1 hδ hδ1
  refine ⟨S,ε,h,fun {α' δ'} h₁ h₂ h₃ h₄ C₀ N hC₀ => ?_⟩
  obtain ⟨C₁,hC₁,G⟩ := G h₁ h₂ h₃ h₄ C₀ N hC₀
  refine ⟨C₁,hC₁,?_⟩
  filter_upwards [G] with τ G f y E O sc R M
  exact G y E O sc R M.2.2.1 M.2.2.2.1
end member


end SteklovLean.Realization.Assembly
