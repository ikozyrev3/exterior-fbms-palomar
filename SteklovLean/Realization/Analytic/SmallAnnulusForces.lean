module

public import SteklovLean.Realization.Finite.DoublingAngle
public import SteklovLean.Realization.Flux.DoublingForce
public import SteklovLean.Realization.Flux.Pairing

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace SteklovLean.Realization.Assembly
end SteklovLean.Realization.Assembly

/-! This module is a part of a module of the full development: only the declarations needed for the main theorem are kept.
A name mentioned in a comment below and not declared in this repository belongs to the full development. -/
@[expose] public section

/-! **lem:pairing for the doublings with small annuli.** The theorem `matched_forces` and the theorem `doubling_pairing_family` of the full development give the forces of the bridges for a source which vanishes outside the radius `2 a / ε`, with some `ε > 0`.
Their proofs take `ε ≤ 1/16`. For the assembly of thm:existence this bound is needed, because the source of the solution vanishes only outside the radius `a (cosh 1 + 1)`. The proofs here are the same; only the bound is added to the conclusion. -/

noncomputable section
open Set Filter Topology Metric Function
open scoped ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace Steklov.Realization.Analytic
open SteklovLean.Realization.Assembly SteklovLean.Realization.Flux
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.InitialError
  SteklovLean.Realization.Finite.StackOuter SteklovLean.Realization.Finite.FreeBoundary SteklovLean.Realization.Finite.ForceBallField
  SteklovLean.Realization.Finite.AnnulusGraph
local notation "Plane" => ℝ × ℝ
local notation "E3" => ExteriorAmbient
local notation "Phase" => ExteriorAmbient × ExteriorAmbient

/-- The forces of all bridges of a doubling with `γ ≥ 1` (as `matched_forces`), with `ε, ε' ≤ 1/16`. -/
theorem matched_forces_small (γ b : ℕ) [NeZero γ] [NeZero b] {χ : ℝ → ℝ}
    (hc : ContDiff ℝ ∞ χ) (he : ∀ x, χ (-x) = χ x) (hs : tsupport χ ⊆ Ioo (-1) 1) (hn : ∀ x, 0 ≤ χ x)
    (hm : 0 < forceMass χ) {α r K L δ : ℝ} (hr : 0 < r) (hK : 0 < K) (hL : 0 < L) (hδ : 0 < δ)
    (hδ1 : 2*δ ≤ 1/8192) (ha : 0 < α) (ha1 : α < 1) :
    ∃ S ε S' ε' c C : ℝ, (1 < S ∧ 0 < ε ∧ ε ≤ 1/16) ∧ (1 < S' ∧ 0 < ε' ∧ ε' ≤ 1/16) ∧ 0 < c ∧ 0 < C ∧
      ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ F : IndependentDoublingForces γ b, ‖F‖ ≤ d^2 →
      ∀ z : AdmissibleCriticalDoublingCoordinates γ b d, z.val = input γ b (branchRadius γ b) d F →
        let l := realizationCriticalParameter d
        let A := ForceBallField.referenceData γ b d z
        let τ := ForceBallField.referenceWaist γ b d
        ∀ (h : fullGraphs A τ d) (a : collarAtlas A τ d r) (B gap : ZMod γ → ℝ × ℝ → ℝ)
          (P : ZMod b → ℝ → ℝ → ℝ) (v : ZMod b → ℂ → ℝ),
          h.ordered → (∀ i, fullMatchedData A τ d α K i (B i) (gap i)) →
          (∀ j, forcedHalfData A τ d α L j (P j) (v j)) →
          ∀ (hu : 0 < l) (hu1 : l < 1),
            let G := fun i => h.cylinder hu hu1 i (B i) (gap i) χ
            let D := forcedHalfInputs A τ d α P v χ
            let Q := fun e => range (mixedBridge G (D.patch a) e)
            let M := doublingSurface A τ d Q
            D.valid a L → (∀ i, h.attached hu hu1 i (G i)) →
            (∀ j, startEdge (D.patch a j) = a.arc 0 j ∧ endEdge (D.patch a j) = a.arc 1 j) →
            mixedAttachment A τ d G (D.patch a) →
            ∀ (s : ZMod γ ⊕ ZMod b → E3 → ℝ) (R : E3 → ℝ),
              (∀ i, fullBridgeScale h hu hu1 i (B i) (gap i) χ (range (G i)) (s (.inl i))) →
              (∀ j, halfBridgeScale D a j (s (.inr j))) → doublingScale A τ d δ Q s R → centresApart A δ →
            ∀ {ν : E3 → E3}, unitNormalOn M ν → ∀ {η : ℝ} {W : Set Phase} {β : Phase × ℝ → Phase}, normalPhases M W →
              auxiliaryFlow η W β → ContDiffOn ℝ ∞ β (W ×ˢ ball (0 : ℝ) η) →
            ∀ {μ : ℝ} {w : E3 → ℝ}, heightOn M R μ w → μ < η → ∀ ϱ : ℝ, Real.sqrt τ ≤ ϱ → ϱ < 4*Real.sqrt τ →
              (∀ i, let T := fullModel h hu hu1 i (B i) (gap i) χ
                μ ≤ c*T.a → fullForce M β ν R w T (centrePoint A (.inl i)) (fullAxesAt A hu hu1 i) S (2*(T.a/ε)) (4*Real.sqrt τ)
                  (C*(τ+μ/T.a)) ϱ) ∧
              ∀ j, let T := D.chartBridge a j
                μ ≤ c*T.a → halfForce l M β ν R w T (Real.sqrt τ) (halfFrame l (A.boundaryAngle j)) S' (2*(T.a/ε')) (4*Real.sqrt τ)
                  (C*(τ+μ/T.a)) ϱ := by
  have gp := half_pos (doublingSourceGamma_pos γ b)
  obtain ⟨L₁,hL₁,set⟩ := matched_sheet_setting γ b
  obtain ⟨S₂,ε₂,C₂,hS₂,⟨hε₂,hε₂1⟩,_,half⟩ := matched_half_rings γ b hc he hs hn hm hL ha ha1 hr
  obtain ⟨S₁,ε₁,C₁,hS₁,⟨hε₁,hε₁1⟩,_,full⟩ := matched_full_rings γ b hc he hs hn hm hK ha ha1
  obtain ⟨S,hS,lS⟩ := long_core hε₁
  obtain ⟨S',hS',lS'⟩ := long_core hε₂
  obtain ⟨Cf,cf,pf⟩ : ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ _ := by
    obtain ⟨c,C,h₁,h₂,h₃⟩ := doubling_full_core_pairing γ b hc hs hm.ne' ha ha1 hK hS.le
    exact ⟨C,c,h₂,h₁,h₃⟩
  obtain ⟨hCf,hcf,pf⟩ := pf
  obtain ⟨ch,Ch,hch,hCh,ph⟩ := doubling_half_core_pairing γ b hc hs hm.ne' ha ha1 hL hS'.le
  obtain ⟨D₁,_,near₁⟩ := doubling_core_near γ b hc (K := K) (L := L) (S := S) ha ha1 (by linarith)
  obtain ⟨D₂,_,near₂⟩ := doubling_core_near γ b hc (K := K) (L := L) (S := S') ha ha1 (by linarith)
  obtain ⟨Ct,hCt,tails⟩ := half_tails
  let N := max 32 (max 5 Ct)
  have N32 : 32 ≤ N := le_max_left _ _
  have N5 : 5 ≤ N := (le_max_left _ _).trans (le_max_right _ _)
  have Nt : Ct ≤ N := (le_max_right _ _).trans (le_max_right _ _)
  have N1 : 1 ≤ N := by linarith
  obtain ⟨c₁,hc₁,force₁⟩ := full_force_of N1
  obtain ⟨c₂,hc₂,force₂⟩ := half_force_of N1
  obtain ⟨_,_,slope⟩ := matched_slope γ b hc he hs hn hm hr hK hL hδ hδ1 ha ha1
  obtain ⟨e',he',neu⟩ := markedGraph_neumann
  let κ := K+L
  let c := min (min (cf/N) (ch/N)) (min (c₁/(1+2*N)) (c₂/(1+2*N)))
  let q := 1/(2*(κ*(Real.cosh S+Real.cosh S'+1)))
  have hκ : 0 < κ := by positivity
  have cS := Real.cosh_pos S
  have cS' := Real.cosh_pos S'
  obtain ⟨_,_,win⟩ := matched_normal_window γ b (δ := min q e') (κ := 1) (by positivity) one_pos
  obtain ⟨_,_,_,rfl,_,_,_,pole⟩ := forceBall_boundaryWaist_log_scale γ b
  refine ⟨S,ε₁,S',ε₂,c,N*(Cf+Ch),⟨hS,hε₁,hε₁1⟩,⟨hS',hε₂,hε₂1⟩,by positivity,by positivity,?_⟩
  filter_upwards [set,half,full,win,slope,pf,ph,near₁,near₂,matched_free_boundary γ b hc he hs hn hm hr hK hL hδ ha ha1,
    matched_curvature_exists γ b hc he hs hn hm hr hK hL hδ ha ha1,
    window_curve (U := ZMod γ) (V := ZMod b) (S := S₂) gp hL₁ hS₂.le hε₂ hε₂1,matched_sheet_exterior γ b,
    matched_fullShellControl γ b (by norm_num : (0:ℝ) < 1/2),pole,
    criticalHeight_atTop.eventually (eventually_ge_atTop 24),
    waist_eventually gp (full_cylinders_far (U := ZMod γ) (V := ZMod b) K hK),self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0:ℝ) < 1/2)).filter_mono nhdsWithin_le_nhds]
    with d set half full win slope pf ph near₁ near₂ free cur curve ext ctl pole hhi cyl hd hd1 F hF z hz l A τ h a B gap P v
      ho hB hP hu hu1 G D Q M hD hg hq hatt s R hs₁ hs₂ hR apart
  change 0 < d at hd
  obtain ⟨hv,_,_,_,hp,hh,small,_⟩ := win F hF z hz
  obtain ⟨hmass,_,Nc,set⟩ := set F hF z hz
  obtain ⟨z₂,h₂,_,ext⟩ := ext F hF
  obtain ⟨z₃,h₃,_,ctl⟩ := ctl F hF
  obtain ⟨z₄,h₄,_,_,_,hhigh,_⟩ := pole F hF
  have e₂ : z₂ = z := Subtype.ext (h₂.trans hz.symm)
  have e₃ : z₃ = z := Subtype.ext (h₃.trans hz.symm)
  have e₄ : z₄ = z := Subtype.ext (h₄.trans hz.symm)
  subst z₂ z₃ z₄
  have out := (slope F hF z hz h a B gap P v ho hB hP hu hu1 hD hg hq hatt apart s R hR).1
  have fr := free F hF z hz h a B gap P v ho hB hP hu hu1 hD hg hq hatt apart
  have br := (cur F hF z hz h a B gap P v ho hB hP hu hu1 hD hg hq hatt apart).1
  have t0 : 0 < τ := finiteDoublingWaistScale_pos _ d
  have ρ0 : 0 < Real.sqrt τ := Real.sqrt_pos.mpr t0
  have setting : doublingSetting A τ d Q := set h a hu hu1 hg hq hatt
  have rings (j : ZMod b) := half F hF z hz a P v hP hD j
  have crv : ∀ X ∈ M, ‖X‖ = 1 → sphereCurve M X := by
    refine curve _ hv A hmass hp hh ext (P := Q) setting Nc (α := α) (E := C₂*(τ^2*|Real.log τ|^2)) a D
      hu hu1 h B gap χ (fun j => ⟨rfl,rings j⟩) br ?_
    rintro k _ ⟨q,rfl⟩
    exact cyl _ hv hd hd1 hhi ctl hu hu1 h ho k α (B k) (gap k) (hB k) (hhigh k) χ hc he hs hn hm q
  have ρ1 : Real.sqrt τ ≤ 1/400 := br.small.trans (by norm_num)
  have scale {X : E3} (e : ZMod γ ⊕ ZMod b) (hX : X ∈ Q e) : R X = s e X := hR.2.1 e X hX
  have w₁ : Real.sqrt τ ≤ 1/(2*(K*(Real.cosh S+1))) := (small.trans (min_le_left _ _)).trans
    (one_div_le_one_div_of_le (by positivity) (by unfold κ; nlinarith [mul_pos hK cS',mul_pos hL cS,mul_pos hL cS']))
  have w₂ : Real.sqrt τ ≤ 1/(2*(L*(Real.cosh S'+1))) := (small.trans (min_le_left _ _)).trans
    (one_div_le_one_div_of_le (by positivity) (by unfold κ; nlinarith [mul_pos hK cS',mul_pos hL cS,mul_pos hK cS]))
  intro ν hν η W β hW fl sm μ w hw hη ϱ hϱ hϱ'
  have c1 : c*N ≤ cf := (mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (min_le_left _ _)) (by linarith)).trans
    (div_mul_cancel₀ _ (by linarith : N ≠ 0)).le
  have c2 : c*N ≤ ch := (mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (min_le_right _ _)) (by linarith)).trans
    (div_mul_cancel₀ _ (by linarith : N ≠ 0)).le
  have c3 : c*(1+2*N) ≤ c₁ := (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _)) (by linarith)).trans
    (div_mul_cancel₀ _ (by linarith : 1+2*N ≠ 0)).le
  have c4 : c*(1+2*N) ≤ c₂ := (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _)) (by linarith)).trans
    (div_mul_cancel₀ _ (by linarith : 1+2*N ≠ 0)).le
  -- the numbers of one cap
  have num {a₀ ε T cc : ℝ} (a0 : 0 < a₀) (hε : 0 < ε) (hε1 : ε ≤ 1/16) (lT : 2/ε < Real.cosh T-1/2) (hcc : 0 < cc)
      (c3 : c*(1+2*N) ≤ cc) (hμ : μ ≤ c*a₀) :
      2*(a₀/ε) < a₀*(Real.cosh T-1/2) ∧ μ*(1+2*N) ≤ cc*a₀ := by
    constructor
    · rw [show 2*(a₀/ε) = a₀*(2/ε) by ring]
      exact mul_lt_mul_of_pos_left lT a0
    · calc μ*(1+2*N) ≤ c*a₀*(1+2*N) := mul_le_mul_of_nonneg_right hμ (by linarith)
        _ = c*(1+2*N)*a₀ := by ring
        _ ≤ cc*a₀ := mul_le_mul_of_nonneg_right c3 a0.le
  have err {C a₀ μ : ℝ} (a0 : 0 < a₀) (hC : 0 < C) (le : C ≤ Cf+Ch) (h0 : 0 ≤ N*μ) :
      C*(τ+N*μ/a₀) ≤ N*(Cf+Ch)*(τ+μ/a₀) := by
    have μ0 : 0 ≤ μ := nonneg_of_mul_nonneg_right h0 (by linarith)
    have q : 0 ≤ μ/a₀ := by positivity
    calc C*(τ+N*μ/a₀) ≤ C*(N*(τ+μ/a₀)) := by
          refine mul_le_mul_of_nonneg_left ?_ hC.le
          rw [mul_div_assoc]
          nlinarith
      _ = N*C*(τ+μ/a₀) := by ring
      _ ≤ _ := by gcongr
  constructor
  · intro i T hμ
    obtain ⟨rg,eP⟩ := full F hF z hz hu hu1 h ho i (B i) (gap i) (hB i)
    have a0 : 0 < T.a := (hB i).1
    have aK : T.a ≤ K*τ := (hB i).2.1
    have fs := fullScaled_of h hu hu1 i (B i) (gap i) χ (hs₁ i) (r := R) fun X hX => scale (.inl i) hX
    obtain ⟨n₁,n₂⟩ := num a0 hε₁ hε₁1 lS hc₁ c3 hμ
    have ins : T.a*(Real.cosh S+1) < Real.sqrt τ := core_inside t0 hK aK w₁
    obtain ⟨core,sc⟩ := full_core_charts setting hu hu1 h i (B i) (gap i) χ eP rg.1 ins fs ((near₁ F hF z hz).1 i (B i) (gap i) (hB i))
    have side := full_tails setting hu hu1 ρ0 hε₁ h i (B i) (gap i) χ eP rg (br.full_heights i) out fs le_rfl le_rfl
    have μ0 : 0 ≤ μ := (abs_nonneg _).trans (hw.bound _ (chart_point (core _ (origin_strip (by linarith))).1))
    refine (force₁ (E := Cf*(τ+N*μ/T.a)) rg.1 (full_model_tailed h hu hu1 i (B i) (gap i) χ rg.1) hS (by
        have := rg.2.2.2.1
        have : 0 < T.a/ε₁ := div_pos a0 hε₁
        linarith) n₁ (by linarith) hϱ hϱ' (by linarith) hν out hW fl sm hw hη n₂ (core.mono (by norm_num) N5) sc
      (side.mono (by norm_num) N32) fun s' u h0 hh hper => ?_).mono (err a0 hCf (by linarith) (by positivity))
    have hh' := hh
    have hper' := hper
    rw [T.core_eq] at hh' ⊢
    exact pf F hF z hz i (B i) (gap i) (hB i) _ _ η W β s' u h0 (by
      calc N*μ ≤ N*(c*T.a) := mul_le_mul_of_nonneg_left hμ (by linarith)
        _ = c*N*T.a := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right c1 a0.le) hh' hper'
  · intro j T hμ
    have rg := rings j
    have a0 : 0 < T.a := (hP j).1
    have aK : T.a ≤ L*τ := (hP j).2.2.1
    obtain ⟨pl,hsc⟩ := doubling_half_placed setting a D j rfl
    have fs := hsc (hs₂ j) (R := R) fun X hX => scale (.inr j) hX
    obtain ⟨n₁,n₂⟩ := num a0 hε₂ hε₂1 lS' hc₂ c4 hμ
    have ins : T.a*(Real.cosh S'+1) < Real.sqrt τ := core_inside t0 hL aK w₂
    obtain ⟨core,sc⟩ := half_core_charts rg.1 pl ins fs ((near₂ F hF z hz).2 j (P j) (v j) (hP j))
    obtain ⟨side,sph⟩ := tails rg ρ0 ρ1 hε₂ (br.half_heights j) pl out fs le_rfl le_rfl
    have μ0 : 0 ≤ μ := (abs_nonneg _).trans (hw.bound _ (chart_point (core _ (origin_strip (by linarith))).1))
    have nB : middleNeumann (uncurry T.B) (T.a*Real.cosh S') := fun t ht' => by
      have lt : |t| < 4*Real.sqrt τ := by linarith
      have nt : ‖((0,t) : Plane)‖ = |t| := by simp [Prod.norm_def]
      have mk := (hP j).2.2.2.2.2.2.2.2.2.2.1.1.2
      obtain ⟨_,_,_,_,sB⟩ := mk (0,t) (by rw [nt]; exact lt.le)
      exact ⟨sB.differentiableAt (by simp),neu d hd hd1.le _ ρ0 (small.trans (min_le_right _ _)) mk t lt⟩
    have hv' := rg.1
    refine (force₂ (E := Ch*(τ+N*μ/T.a)) (c₀ := l) hv' hS' (by
        have := rg.2.2.2.1
        have : 0 < T.a/ε₂ := div_pos a0 hε₂
        linarith) n₁ (by linarith) hϱ hϱ' ρ1 le_rfl hν out hW fl sm hw hη n₂ fr crv (core.mono (by norm_num) N5) sc
      (side.mono hCt Nt) sph nB fun s' u h0 hh hneu => ?_).mono (err a0 hCh (by linarith) (by positivity))
    exact ph F hF z hz j (P j) (v j) (hP j) ⟨hv'.1,hv'.2.1.1,hv'.2.1.2.1,hv'.2.1.2.2.1⟩ _ η W β s' u h0 (by
      calc N*μ ≤ N*(c*T.a) := mul_le_mul_of_nonneg_left hμ (by linarith)
        _ = c*N*T.a := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right c2 a0.le) hh hneu

/-- lem:pairing for every doubling with `γ ≥ 1` with `ε, ε' ≤ 1/16`. -/
theorem doubling_pairing_small (γ b : ℕ) [NeZero γ] [NeZero b] {χ : ℝ → ℝ}
    (hc : ContDiff ℝ ∞ χ) (he : ∀ x, χ (-x) = χ x) (hs : tsupport χ ⊆ Ioo (-1) 1) (hn : ∀ x, 0 ≤ χ x)
    (hm : 0 < forceMass χ) {α : ℝ} (ha : 0 < α) (ha1 : α < 1)
    {r K L δ : ℝ} (hr : 0 < r) (hK : 0 < K) (hL : 0 < L) (hδ : 0 < δ) (hδ1 : 2*δ ≤ 1/8192) :
      ∀ (C₀ : ℝ) (N : ℕ), 0 < C₀ → ∃ S ε S' ε' C : ℝ, (1 < S ∧ 0 < ε ∧ ε ≤ 1/16) ∧ (1 < S' ∧ 0 < ε' ∧ ε' ≤ 1/16) ∧ 0 < C ∧
        ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ F : IndependentDoublingForces γ b, ‖F‖ ≤ d^2 → ∀ z h a B gap P v hu hu1 s R,
          doublingCase γ b χ α r K L δ d F z h a B gap P v hu hu1 s R →
          let l := realizationCriticalParameter d
          let A := ForceBallField.referenceData γ b d z
          let τ := ForceBallField.referenceWaist γ b d
          let D := forcedHalfInputs A τ d α P v χ
          let M := doublingSurface A τ d fun e => range (mixedBridge (fun i => h.cylinder hu hu1 i (B i) (gap i) χ) (D.patch a) e)
          let Λ := d⁻¹+|Real.log τ|
          ∀ {ν : E3 → E3}, unitNormalOn M ν → ∀ {η : ℝ} {W : Set Phase} {β : Phase × ℝ → Phase}, normalPhases M W →
            auxiliaryFlow η W β → ContDiffOn ℝ ∞ β (W ×ˢ ball (0 : ℝ) η) → C₀*Λ^N*τ^2 < η →
          ∀ {w : E3 → ℝ}, heightOn M R (C₀*Λ^N*τ^2) w →
            (∀ i, fullPairing M β ν R w (fullModel h hu hu1 i (B i) (gap i) χ) (centrePoint A (.inl i)) (fullAxesAt A hu hu1 i) S ε
              (Real.sqrt τ) (C*(Λ^(N+1)*τ))) ∧
            ∀ j, halfPairing l M β ν R w (D.chartBridge a j) (halfFrame l (A.boundaryAngle j)) S' ε' (Real.sqrt τ) (C*(Λ^(N+1)*τ)) := by
    intro C₀ N hC₀
    obtain ⟨S,ε,S',ε',c,C,h₁,h₂,hc',hC,main⟩ := matched_forces_small γ b hc he hs hn hm hr hK hL hδ hδ1 ha ha1
    let m := max 2 L
    have hm' : 0 < m := by positivity
    obtain ⟨κ,hκ,num⟩ := star_size hm' hC₀ hc' hC
    have gp := half_pos (doublingSourceGamma_pos γ b)
    obtain ⟨_,_,win⟩ := matched_normal_window γ b one_pos one_pos
    refine ⟨S,ε,S',ε',C*(1+C₀*m),h₁,h₂,by positivity,?_⟩
    filter_upwards [main,reference_weights γ b,win,doubling_small gp hκ (N+1)]
      with d main wt win sm F hF z h a B gap P v hu hu1 s R hcase l A τ D M Λ ν hν η W β hW fl hβ hη w hw
    obtain ⟨hz,ho,hB,hP,hD,hg,hq,hatt,s₁,s₂,s₃,apart⟩ := hcase
    obtain ⟨hv,-⟩ := win F hF z hz
    obtain ⟨Λ1,small⟩ := sm _ hv
    have t0 : 0 < τ := finiteDoublingWaistScale_pos _ d
    have big := main F hF z hz h a B gap P v ho hB hP hu hu1 hD hg hq hatt s R s₁ s₂ s₃ apart hν hW fl hβ hw hη
    have eΛ : τ ≤ Λ*τ := le_mul_of_one_le_left t0.le Λ1
    refine ⟨fun i => ?_,fun j => ?_⟩
    · have a0 : 0 < (fullModel h hu hu1 i (B i) (gap i) χ).a := (hB i).1
      have aw : τ ≤ m*(fullModel h hu hu1 i (B i) (gap i) χ).a := by
        have w₁ : 1/2 ≤ A.fullWeight i := ((wt F hF z hz).1 i).1
        change τ ≤ m*(τ*A.fullWeight i)
        have : τ*(1/2) ≤ τ*A.fullWeight i := mul_le_mul_of_nonneg_left w₁ t0.le
        have := mul_le_mul_of_nonneg_right (le_max_left 2 L) (show 0 ≤ τ*A.fullWeight i by linarith)
        linarith
      obtain ⟨n₁,n₂,n₃⟩ := num N Λ1 t0 a0 aw eΛ small
      exact fullPairing_of n₃ fun R₁ h₁ h₂ => ((big R₁ h₁ h₂).1 i n₁).mono n₂
    · have a0 : 0 < (D.chartBridge a j).a := (hP j).1
      have aw : τ ≤ m*(D.chartBridge a j).a := (hP j).2.1.trans (mul_le_mul_of_nonneg_right (le_max_right 2 L) a0.le)
      obtain ⟨n₁,n₂,n₃⟩ := num N Λ1 t0 a0 aw eΛ small
      exact halfPairing_of n₃ fun R₁ h₁ h₂ => ((big R₁ h₁ h₂).2 j n₁).mono n₂


end Steklov.Realization.Analytic
