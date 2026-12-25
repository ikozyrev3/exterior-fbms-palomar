module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Topology.Homotopy.Lifting
public import SteklovLean.Realization.Finite.DoublingFullCore
public import SteklovLean.Realization.Finite.InitialFullAnnulus
public import SteklovLean.Realization.Flux.CapPerturb
public import SteklovLean.Realization.Flux.FullBase

/-! This module is a part of a module of the full development: only the declarations needed for the main theorem are kept.
A name mentioned in a comment below and not declared in this repository belongs to the full development. -/
@[expose] public section

/-!
# lem:flux for the doublings

`matched_cap_fluxes`: the doublings with `γ ≥ 1`, at every full and every half centre, uniformly on the force ball.
`genusZero_cap_fluxes`: the doublings of genus zero, at every half centre; there the forces vanish.
Both contain the stability of the cap fluxes under changes of the traces.
The constants are chosen before `d`, the errors are `C |log τ|^m (a² R + a⁴/R³)`.
-/

noncomputable section
open Set Filter Topology Metric MeasureTheory intervalIntegral Function
open scoped RealInnerProductSpace
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace SteklovLean.Realization.Flux
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.StackOuter
  SteklovLean.Realization.Finite.ScaledHolder SteklovLean.Realization.Finite.ForceBallField
  SteklovLean.Realization.Finite.InitialError
open Steklov.Realization.Analytic (fullCentreVectorGraphFlux)
open FraserSargentProperEmbedding (HalfCylinder)
local notation "Plane" => ℝ × ℝ
local notation "E2" => EuclideanSpace ℝ (Fin 2)

open scoped Manifold in
/-- The base at a full centre is smooth up to and including the matching radius. -/
theorem matched_base_smooth : ∃ δ : ℝ, 0 < δ ∧ ∀ {c : ℝ} (_ : 0 < c) (_ : c < 1) (p : HalfCylinder (Real.artanh c))
    {ρ : ℝ} {B : Plane → ℝ}, 0 < ρ → ρ/annulusRadius c p.1 ≤ δ →
    (∀ x ∈ closedBall (0:Plane) (2*ρ), B x = height c p (extChartAt (𝓡∂ 2) p p+
      increment (invFunOn (physicalRadiusNormalizedCoordinates p.1) (ball 0 (16*(ρ/annulusRadius c p.1)))
        ((annulusRadius c p.1)⁻¹ • x)))) → ∀ x : Plane, ‖x‖ ≤ ρ → ContDiffAt ℝ 1 B x := by
  obtain ⟨_,δ,_,hδ,H⟩ := physicalRadius_projection_smooth_scaled_inverse 0 (α := (1/2:ℝ)) (by norm_num) (by norm_num)
  refine ⟨δ/16,by positivity,fun {c} hc hc1 p {ρ B} ρ0 hρ hB x hx => ?_⟩
  set L := annulusRadius c p.1
  have hL : 0 < L := annulusRadius_pos hc hc1 _
  have q0 : 0 < ρ/L := div_pos ρ0 hL
  obtain ⟨I,-,-⟩ := H p.1 (16*(ρ/L)) (by positivity) (by linarith)
  have ny : L⁻¹ • x ∈ ball (0:Plane) (16*(ρ/L)/4) := by
    rw [mem_ball_zero_iff,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hL)]
    have : L⁻¹*‖x‖ ≤ ρ/L := by
      rw [div_eq_inv_mul]
      gcongr
    linarith
  have g : ContDiffAt ℝ 1 (fun x : Plane => invFunOn (physicalRadiusNormalizedCoordinates p.1) (ball 0 (16*(ρ/L))) (L⁻¹ • x)) x :=
    ContDiffAt.comp (f := fun x : Plane => L⁻¹ • x) x ((I _ ny).2.2.of_le (by exact_mod_cast le_top)) (by fun_prop)
  have h : ContDiff ℝ 1 (catHeight p.1) := by
    unfold catHeight cosT
    fun_prop
  have : x ∈ ball (0:Plane) (2*ρ) := by rw [mem_ball_zero_iff]; linarith
  refine ((h.contDiffAt.comp x g).const_smul L).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_ball.mem_nhds this] with x hx
  rw [hB x (ball_subset_closedBall hx),height_scaled hc hc1 p]
  rfl

theorem annulusRadius_lower {c t : ℝ} (hn : 1/4 ≤ neckScale c) : 1/4 ≤ annulusRadius c t := by
  unfold annulusRadius
  nlinarith [Real.one_le_cosh t]

/-- **Cap fluxes at a full centre of the doubling**, uniformly in the data of the bridge. -/
theorem full_cap_flux {K : ℝ} (hK : 1 ≤ K) : ∃ C : ℝ, 0 < C ∧ ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ {u d α : ℝ} {U V : Type} [Fintype U]
    [Fintype V] {A : FiniteDoublingData u U V} (h : fullGraphs A τ d) (hu : 0 < u) (hu1 : u < 1) (i : U)
    (B gap : Plane → ℝ) (χ : ℝ → ℝ), 1/4 ≤ neckScale u → τ ≤ K*(τ*A.fullWeight i) → fullMatchedData A τ d α K i B gap →
    ∀ (R : ℝ) (k : E2), ‖k‖ ≤ 1 → 2*Real.sqrt τ < R → R ≤ articleInitialErrorMatchingRadius τ →
      let T := fullModel h hu hu1 i B gap χ
      |fullCapFlux (tangentTranslation (fullAxesAt A hu hu1 i) k) (centrePoint A (.inl i)) (fullAxesAt A hu hu1 i) T R+
        4*Real.pi*T.a*(T.b*k.ofLp 0+T.c*k.ofLp 1)| ≤ C*|Real.log τ|^12*(T.a^2*R+T.a^4/R^3) ∧
      fullStable (tangentTranslation (fullAxesAt A hu hu1 i) k) (centrePoint A (.inl i)) (fullAxesAt A hu hu1 i) T R
        (C*|Real.log τ|^2) := by
  obtain ⟨C₀,hC₀,pair⟩ := full_pair hK
  obtain ⟨C',hC',pert⟩ := full_cap_perturb hK
  obtain ⟨δ₁,hδ₁,flux⟩ := matched_base_flux
  obtain ⟨δ₂,hδ₂,smooth⟩ := matched_base_smooth
  refine ⟨max C₀ C',by positivity,?_⟩
  have hs : Tendsto Real.sqrt (𝓝[>] 0) (𝓝 0) := by
    simpa using (Real.continuous_sqrt.continuousAt (x := 0)).continuousWithinAt (s := Ioi 0) |>.tendsto
  filter_upwards [pair,pert,hs.eventually (eventually_le_nhds (show 0 < min δ₁ δ₂/10 by positivity)),self_mem_nhdsWithin]
    with τ pair pert small hτ u d α U V _ _ A h hu hu1 i B gap χ hn hw data R k hk hR₁ hR₂
  intro T
  obtain ⟨a0,-,hbc,-,-,-,mB,nB,hB,hgap,-⟩ := data
  have s0 : 0 < Real.sqrt τ := Real.sqrt_pos.mpr hτ
  have mr : articleInitialErrorMatchingRadius τ = 5/2*Real.sqrt τ := rfl
  have R0 : 0 < R := by linarith
  have hR₂' : R ≤ 5/2*Real.sqrt τ := hR₂
  have ρ0 : 0 < articleInitialErrorMatchingRadius τ := by rw [mr]; positivity
  have rel : articleInitialErrorMatchingRadius τ/annulusRadius u (A.fullPole i).val.1 ≤ min δ₁ δ₂ := by
    have := annulusRadius_lower (t := (A.fullPole i).val.1) hn
    rw [div_le_iff₀ (by linarith),mr]
    have : 0 < min δ₁ δ₂ := by positivity
    nlinarith
  have hB' := fun x hx => (hB x hx).1
  have sB (θ : ℝ) : ContDiffAt ℝ 1 B (R • cutNormal θ) := by
    refine smooth hu hu1 _ ρ0 (rel.trans (min_le_right _ _)) hB' _ ?_
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos R0]
    exact (mul_le_of_le_one_right R0.le (cutNormal_norm θ)).trans hR₂
  obtain ⟨cb,-⟩ := ball_trace (D := univ) (I := fullAngles) (R := R) (by norm_num) mB nB R0.le hR₂
    fun θ _ => ⟨sB θ,uniqueDiffWithinAt_univ⟩
  have cg : ContinuousOn (fun θ => planeGrad B univ (R • cutNormal θ)) fullAngles := by
    have g : Continuous fun p : ℝ × Plane => (!₂[p.2.1,p.2.2] : E2) := by fun_prop
    exact g.comp_continuousOn cb
  have main := pair (p := centrePoint A (.inl i)) (L := fullAxesAt A hu hu1 i) k hk a0 hw hbc mB nB hgap hR₁.le hR₂
    (fun θ _ => sB θ) (flux hu hu1 _ R0 hR₂ (rel.trans (min_le_left _ _)) hB' cg k)
  have germ (s θ : ℝ) : T.f s =ᶠ[𝓝 (R • cutNormal θ)] articlePregluingPlateauGraph s B gap :=
    plateau_germ s0 hR₁ (by linarith) (fullTailHeight T.χ T.a T.k T.b T.c s T.B)
      (articlePregluingPlateauGraph s B gap) (h.outer hu hu1 i s) θ
  have e (s : ℝ) : cutFlux (tangentTranslation (fullAxesAt A hu hu1 i) k)
      (fun y => centrePoint A (.inl i)+fullAxesAt A hu hu1 i (flatGraph (T.f s) y)) univ R (-Real.pi) Real.pi =
      cutFlux (tangentTranslation (fullAxesAt A hu hu1 i) k)
        (fun y => centrePoint A (.inl i)+fullAxesAt A hu hu1 i (flatGraph (articlePregluingPlateauGraph s B gap) y)) univ R
        (-Real.pi) Real.pi := by
    refine cutFlux_congr (by linarith [Real.pi_pos]) fun θ _ => ?_
    filter_upwards [germ s θ] with y hy
    unfold flatGraph
    rw [graphPoint_eq,hy,← graphPoint_eq]
  constructor
  · unfold fullCapFlux
    rw [e,e]
    refine main.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) ?_)
    have : 0 < τ*A.fullWeight i := a0
    positivity
  · exact (pert T k hk a0 hbc mB nB hgap R hR₁ hR₂ (fun θ _ => sB θ) germ).mono
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) a0.le R0.le

theorem fullMatchedData_mono {u : ℝ} {U V : Type} [Fintype U] [Fintype V] {A : FiniteDoublingData u U V} {τ d α K K' : ℝ} {i : U}
    {B gap : Plane → ℝ} (hK : K ≤ K') (hτ : 0 ≤ τ) (h : fullMatchedData A τ d α K i B gap) : fullMatchedData A τ d α K' i B gap := by
  obtain ⟨a0,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀⟩ := h
  have q {x : ℝ} (hx : 0 ≤ x) : K*x ≤ K'*x := mul_le_mul_of_nonneg_right hK hx
  exact ⟨a0,h₁.trans (q hτ),h₂.trans (q a0.le),h₃,h₄,h₅,h₆,h₇.trans (q (sq_nonneg _)),
    fun x hx => ⟨(h₈ x hx).1,(h₈ x hx).2.1,(h₈ x hx).2.2.1,(h₈ x hx).2.2.2.trans (q (sq_nonneg _))⟩,
    fullGapEstimate_mono hK a0 h₉,h₁₀⟩

/-- The cap flux at a half centre of the doubling together with its stability. -/
theorem half_cap_stable {K : ℝ} (hK : 1 ≤ K) : ∃ C : ℝ, 0 < C ∧ ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ d : ℝ, 0 < d → d ≤ 1/2 →
    ∀ (θ : Real.Angle) (T : StackHalfBridge) (v : ℂ → ℝ) (α : ℝ), T.gap = gapPlane v →
      0 < T.a → τ ≤ K*T.a → T.a ≤ K*τ → |T.c| ≤ K*T.a →
      MemScaledHolder (ball (0:Plane) (articleInitialErrorMatchingRadius τ)) 6 α (articleInitialErrorMatchingRadius τ)
        (uncurry T.B) →
      scaledHolderNorm (ball (0:Plane) (articleInitialErrorMatchingRadius τ)) 6 α (articleInitialErrorMatchingRadius τ)
        (uncurry T.B) ≤ K*articleInitialErrorMatchingRadius τ^2 →
      halfGapEstimate K τ T.a T.c α v → markedGraph (realizationCriticalParameter d) θ.toReal (Real.sqrt τ) (uncurry T.B) →
      ∀ R : ℝ, 2*Real.sqrt τ < R → R ≤ articleInitialErrorMatchingRadius τ →
        |halfCapFlux (rotationField (realizationCriticalParameter d)) (halfFrame (realizationCriticalParameter d) θ) T
            (Real.sqrt τ) R+2*Real.pi*T.a*T.c| ≤ C*|Real.log τ|^8*(T.a^2*R+T.a^4/R^3) ∧
          halfStable (rotationField (realizationCriticalParameter d)) (halfFrame (realizationCriticalParameter d) θ) T
            (Real.sqrt τ) R (C*|Real.log τ|^2) := by
  obtain ⟨C₁,hC₁,f⟩ := half_cap_flux hK
  obtain ⟨C₂,hC₂,g⟩ := half_cap_perturb hK
  refine ⟨max C₁ C₂,by positivity,?_⟩
  filter_upwards [f,g,self_mem_nhdsWithin] with τ f g hτ d hd hd1 θ T v α h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ R hR₁ hR₂
  have s0 : 0 < Real.sqrt τ := Real.sqrt_pos.mpr hτ
  have R0 : 0 < R := by linarith
  have hR₂' : R ≤ 5/2*Real.sqrt τ := hR₂
  have c1 := realizationCriticalParameter_mem_Ioo (d := d) ⟨hd,by linarith⟩
  constructor
  · refine (f d hd hd1 θ T v α h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ R hR₁ hR₂).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) (by positivity)
  · refine (g (δ := 0) T v h₁ (rotation_halfFrame c1.1 c1.2 θ) (critical_slope hd hd1) (by simp) s0.le h₂ h₃ h₄ h₅ h₆ h₇ h₈ R hR₁ hR₂
      fun φ _ => ?_).mono (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) h₂.le R0.le
    obtain ⟨-,-,-,-,h⟩ := h₉ (R • cutNormal φ) (by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos R0]
      exact (mul_le_of_le_one_right R0.le (cutNormal_norm φ)).trans (by linarith))
    exact h.of_le (by exact_mod_cast le_top)

/-- **lem:flux for the doublings with `γ ≥ 1`**, at every centre, uniformly on the force ball. -/
theorem matched_cap_fluxes (γ b : ℕ) [NeZero γ] [NeZero b] {K L : ℝ} (hK : 0 < K) (hL : 0 < L) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ F : IndependentDoublingForces γ b, ‖F‖ ≤ d^2 →
      ∀ z : AdmissibleCriticalDoublingCoordinates γ b d, z.val = input γ b (branchRadius γ b) d F →
        let A := ForceBallField.referenceData γ b d z
        let τ := ForceBallField.referenceWaist γ b d
        let u := realizationCriticalParameter d
        ∀ (r α : ℝ) (χ : ℝ → ℝ) (R : ℝ), 2*Real.sqrt τ < R → R ≤ articleInitialErrorMatchingRadius τ →
          (∀ (h : fullGraphs A τ d) (hu : 0 < u) (hu1 : u < 1) (B gap : ZMod γ → Plane → ℝ),
            (∀ i, fullMatchedData A τ d α K i (B i) (gap i)) → ∀ (i : ZMod γ) (k : E2), ‖k‖ ≤ 1 →
              let T := fullModel h hu hu1 i (B i) (gap i) χ
              |fullCapFlux (tangentTranslation (fullAxesAt A hu hu1 i) k) (centrePoint A (.inl i)) (fullAxesAt A hu hu1 i) T R+
                4*Real.pi*T.a*(T.b*k.ofLp 0+T.c*k.ofLp 1)| ≤ C*|Real.log τ|^12*(T.a^2*R+T.a^4/R^3) ∧
              fullStable (tangentTranslation (fullAxesAt A hu hu1 i) k) (centrePoint A (.inl i)) (fullAxesAt A hu hu1 i) T R
                (C*|Real.log τ|^2)) ∧
          ∀ (a : collarAtlas A τ d r) (P : ZMod b → ℝ → ℝ → ℝ) (v : ZMod b → ℂ → ℝ),
            (∀ j, forcedHalfData A τ d α L j (P j) (v j)) → ∀ j : ZMod b,
              let T := (forcedHalfInputs A τ d α P v χ).chartBridge a j
              |halfCapFlux (rotationField u) (halfFrame u (A.boundaryAngle j)) T (Real.sqrt τ) R+2*Real.pi*T.a*T.c| ≤
                C*|Real.log τ|^8*(T.a^2*R+T.a^4/R^3) ∧
              halfStable (rotationField u) (halfFrame u (A.boundaryAngle j)) T (Real.sqrt τ) R (C*|Real.log τ|^2) := by
  have gp := half_pos (doublingSourceGamma_pos γ b)
  obtain ⟨C₁,hC₁,full⟩ := full_cap_flux (K := K+2) (by linarith)
  obtain ⟨C₂,hC₂,half⟩ := half_cap_stable (K := L+1) (by linarith)
  obtain ⟨_,_,win⟩ := matched_normal_window γ b one_pos one_pos
  refine ⟨max C₁ C₂,by positivity,?_⟩
  filter_upwards [win,waist_eventually gp full,waist_eventually gp half,reference_weights γ b,self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0:ℝ) < 1/2)).filter_mono nhdsWithin_le_nhds]
    with d win full half weights hd hd1 F hF z hz A τ u r α χ R hR₁ hR₂
  obtain ⟨hv,-⟩ := win F hF z hz
  have t0 : 0 < τ := finiteDoublingWaistScale_pos _ d
  have R0 : 0 < R := by linarith [Real.sqrt_pos.mpr t0]
  constructor
  · intro h hu hu1 B gap data i k hk T
    have w := (weights F hF z hz).1 i
    have a0 : 0 < T.a := (data i).1
    have hw : τ ≤ (K+2)*(τ*A.fullWeight i) := by
      calc τ = 2*(τ*(1/2)) := by ring
        _ ≤ (K+2)*(τ*A.fullWeight i) :=
          mul_le_mul (by linarith) (mul_le_mul_of_nonneg_left w.1 t0.le) (by positivity) (by linarith)
    obtain ⟨r₁,r₂⟩ := full _ hv h hu hu1 i (B i) (gap i) χ (critical_neck_lower hd hd1) hw
      (fullMatchedData_mono (by linarith) t0.le (data i)) R k hk hR₁ hR₂
    have q : 0 ≤ T.a^2*R+T.a^4/R^3 := by positivity
    exact ⟨r₁.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) q),
      r₂.mono (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) a0.le R0.le⟩
  · intro a P v data j T
    obtain ⟨p₁,p₂,p₃,p₄,p₅,p₆,p₇,p₈,p₉,p₁₀,⟨⟨-,p₁₁⟩,-⟩,-⟩ := data j
    have a0 : 0 < T.a := p₁
    have LL : L ≤ L+1 := by linarith
    obtain ⟨r₁,r₂⟩ := half _ hv d hd hd1.le (A.boundaryAngle j) T (v j) α rfl p₁ (p₂.trans (mul_le_mul_of_nonneg_right LL a0.le))
      (p₃.trans (mul_le_mul_of_nonneg_right LL t0.le)) (p₄.trans (mul_le_mul_of_nonneg_right LL a0.le)) p₈
      (p₉.trans (mul_le_mul_of_nonneg_right LL (sq_nonneg _))) (halfGapEstimate_mono LL a0 p₁₀) p₁₁ R hR₁ hR₂
    have q : 0 ≤ T.a^2*R+T.a^4/R^3 := by positivity
    exact ⟨r₁.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) q),
      r₂.mono (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) a0.le R0.le⟩


end SteklovLean.Realization.Flux
