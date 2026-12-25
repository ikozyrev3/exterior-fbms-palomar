module

public import SteklovLean.Realization.Flux.CurveFlux

@[expose] public section

/-!
# The force of one cap is `P z`

`fullSource`, `halfSource`: the function `q` on the surface is the source `Ψz` on one cap. `fullForce`, `halfForce`: the flux of
the graph of `w` through the two cuts `r = R` of the cap is `P z` with `|P + 1| ≤ E`, whenever the graph solves `Ω r² H = Ψz`.
Both cuts are included: `r` is the horizontal radius of the original point, or the horizontal radius of the corrected point.
`full_force_of`, `half_force_of` prove this for one cap from its charts and from the pairing on its core.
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

/-- `q` is the source `Ψz` on the cap of a full centre: `Σ z_j p(σ) e_j(φ)` on the core, with respect to the normal
`L(unitCross DY)` of the bridge, and zero on the tails. If the surface has the opposite normal, the source changes its sign. -/
def fullSource (ν : E3 → E3) (q : E3 → ℝ) (T : FullBridge) (p : E3) (L : E3 ≃ₗᵢ[ℝ] E3) (S r₀ R' : ℝ) (z : Fin 2 → ℝ) : Prop :=
  (∀ y ∈ Ioo (-S) S ×ˢ Ioo (-Real.pi) Real.pi, ∀ k : ℝ, |k| = 1 → ν (p+L (T.core y)) = k • L (unitCross (fderiv ℝ T.core y)) →
    q (p+L (T.core y)) = k*∑ j, z j*(forceSource T.χ y.1*mode j y.2)) ∧
  ∀ d, d = 1 ∨ d = -1 → ∀ x ∈ ring r₀ R', q (p+L (flatGraph (T.f d) x)) = 0

/-- The source `Ψz` on the cap of a half centre: `2 z p(σ) sin φ` on the core and zero on the tails. -/
def halfSource (ν : E3 → E3) (q : E3 → ℝ) (T : StackHalfBridge) (ρ : ℝ) (L : E3 ≃ₗᵢ[ℝ] E3) (S r₀ R' : ℝ) (z : ℝ) : Prop :=
  (∀ y ∈ Ioo (-S) S ×ˢ Ioo (-(Real.pi/2)) (Real.pi/2), ∀ k : ℝ, |k| = 1 →
    ν (0+L (coreChart T y)) = k • L (unitCross (fderiv ℝ (coreChart T) y)) →
    q (0+L (coreChart T y)) = k*(z*(2*forceSource T.χ y.1*Real.sin y.2))) ∧
  ∀ d, d = 1 ∨ d = -1 → ∀ x ∈ halfPlane ∩ ring r₀ R', q (0+L (collarGraph T ρ d x)) = 0

/-- The horizontal radius of the corrected point on the tail `d` of a full bridge. -/
def fullTailRadius (β : Phase × ℝ → Phase) (ν : E3 → E3) (w : E3 → ℝ) (T : FullBridge) (p : E3) (L : E3 ≃ₗᵢ[ℝ] E3) (d : ℝ)
    (x : Plane) : ℝ := flatRadius (fullPlane p L ((graphOver β ν w ∘ fun y => p+L (flatGraph (T.f d) y)) x))

/-- The horizontal radius, in the vertical chart, of the corrected point on the tail `d` of a half bridge. -/
def halfTailRadius (β : Phase × ℝ → Phase) (ν : E3 → E3) (w : E3 → ℝ) (T : StackHalfBridge) (ρ : ℝ) (L : E3 ≃ₗᵢ[ℝ] E3) (d : ℝ)
    (x : Plane) : ℝ := flatRadius (halfPlaneAt L ((graphOver β ν w ∘ fun y => 0+L (collarGraph T ρ d y)) x))

/-- **The force at a full centre is `P z` with `|P + 1| ≤ E`**, for the cut `r = R` in the parameters of the original surface and,
with the same `P`, for the cut at the horizontal radius `R` of the corrected surface. The latter cut is one curve on each tail. -/
def fullForce (M : Set E3) (β : Phase × ℝ → Phase) (ν : E3 → E3) (r w : E3 → ℝ) (T : FullBridge) (p : E3) (L : E3 ≃ₗᵢ[ℝ] E3)
    (S r₀ R' E R : ℝ) : Prop :=
  ∃ P : Fin 2 → Fin 2 → ℝ, (∀ i j, |P i j-(if i = j then -1 else 0)| ≤ E) ∧
    (R+T.a ≤ R' → ∀ d, d = 1 ∨ d = -1 → ∃ g, levelCurve univ (fullTailRadius β ν w T p L d) r₀ R' R g) ∧
    ∀ q, sourceEq M β ν r w q → ∀ z, fullSource ν q T p L S r₀ R' z → ∀ i,
      cutFlux (tangentTranslation L (EuclideanSpace.single i 1)) (graphOver β ν w ∘ fun y => p+L (flatGraph (T.f 1) y)) univ R
          (-Real.pi) Real.pi+
        cutFlux (tangentTranslation L (EuclideanSpace.single i 1)) (graphOver β ν w ∘ fun y => p+L (flatGraph (T.f (-1)) y)) univ R
          (-Real.pi) Real.pi = ∑ j, P i j*z j ∧
      ∀ g₁ g₂, levelCurve univ (fullTailRadius β ν w T p L 1) r₀ R' R g₁ →
        levelCurve univ (fullTailRadius β ν w T p L (-1)) r₀ R' R g₂ →
        curveFlux (tangentTranslation L (EuclideanSpace.single i 1)) (graphOver β ν w ∘ fun y => p+L (flatGraph (T.f 1) y)) univ g₁ Real.pi+
          curveFlux (tangentTranslation L (EuclideanSpace.single i 1)) (graphOver β ν w ∘ fun y => p+L (flatGraph (T.f (-1)) y)) univ g₂
            Real.pi = ∑ j, P i j*z j

/-- **The force at a half centre is `P z` with `|P + 1| ≤ E`**, for both cuts as in `fullForce`. -/
def halfForce (c₀ : ℝ) (M : Set E3) (β : Phase × ℝ → Phase) (ν : E3 → E3) (r w : E3 → ℝ) (T : StackHalfBridge) (ρ : ℝ)
    (L : E3 ≃ₗᵢ[ℝ] E3) (S r₀ R' E R : ℝ) : Prop :=
  let I := Icc (-(Real.pi/2)) (Real.pi/2)
  ∃ P : ℝ, |P+1| ≤ E ∧
    (R+T.a ≤ R' → ∀ d, d = 1 ∨ d = -1 → ∃ g, levelCurve I (halfTailRadius β ν w T ρ L d) r₀ R' R g) ∧ ∀ q, sourceEq M β ν r w q → ∀ z, halfSource ν q T ρ L S r₀ R' z →
    cutFlux (rotationField c₀) (graphOver β ν w ∘ fun y => 0+L (collarGraph T ρ 1 y)) halfPlane R (-(Real.pi/2)) (Real.pi/2)+
      cutFlux (rotationField c₀) (graphOver β ν w ∘ fun y => 0+L (collarGraph T ρ (-1) y)) halfPlane R (-(Real.pi/2)) (Real.pi/2) =
        P*z ∧
    ∀ g₁ g₂, levelCurve I (halfTailRadius β ν w T ρ L 1) r₀ R' R g₁ → levelCurve I (halfTailRadius β ν w T ρ L (-1)) r₀ R' R g₂ →
      curveFlux (rotationField c₀) (graphOver β ν w ∘ fun y => 0+L (collarGraph T ρ 1 y)) halfPlane g₁ (Real.pi/2)+
        curveFlux (rotationField c₀) (graphOver β ν w ∘ fun y => 0+L (collarGraph T ρ (-1) y)) halfPlane g₂ (Real.pi/2) = P*z

theorem sign_unique {s s' : ℝ} {G : Plane →L[ℝ] E3} (inj : Injective G) {N : E3} (h : N = s • unitCross G)
    (h' : N = s' • unitCross G) : s' = s := smul_left_injective ℝ (unitCross_ne_zero inj) (h'.symm.trans h)

theorem origin_strip {half : Bool} {S : ℝ} (hS : 0 < S) : ((0,0) : Plane) ∈ coreStrip half S := by
  refine coreStrip_sub half ⟨⟨by linarith,hS.le⟩,?_⟩
  have := Real.pi_pos
  cases half <;> constructor <;> simp [coreAngle] <;> linarith

theorem core_period (T : FullBridge) (y : Plane) : T.core (y+(0,2*Real.pi)) = T.core y := by
  have e : (((y+(0,2*Real.pi)).1,((y+(0,2*Real.pi)).2 : Real.Angle)) : ℝ × Real.Angle) = (y.1,(y.2 : Real.Angle)) := by
    simp [Real.Angle.coe_add]
  exact congrArg (fullPoint T.χ T.a T.k T.b T.c T.B) e

/-- **The Neumann condition on the core**, in terms of the core chart. -/
theorem chart_neumann {M : Set E3} {r : E3 → ℝ} {μ C S : ℝ} {w : E3 → ℝ} (h : heightOn M r μ w) (hS : 0 < S)
    {T : StackHalfBridge} {L : E3 ≃ₗᵢ[ℝ] E3} (ha : 0 < T.a) (hB : middleNeumann (uncurry T.B) (T.a*Real.cosh S))
    (ch : coreCharted M r true S C (coreChart T) 0 L) : heightNeumann S fun y => w (0+L (coreChart T y)) :=
  h.core_neumann (χ := T.χ) (k := T.k) (c := T.c) (B := uncurry T.B) hS ha hB ch

/-- **One full cap.** -/
theorem full_force_of {C : ℝ} (hC : 1 ≤ C) : ∃ c : ℝ, 0 < c ∧
    ∀ {T : FullBridge} {ρ S R R' r₀ : ℝ}, T.valid ρ → T.tailed ρ → 1 < S → T.a*(Real.cosh 1+1) ≤ r₀ →
      r₀ < T.a*(Real.cosh S-1/2) → T.a*(Real.cosh S+1/2) < ρ → ρ ≤ R → R < R' → R' ≤ 1 →
    ∀ {M : Set E3} {ν : E3 → E3} {r w : E3 → ℝ} {μ η E : ℝ} {V : Set Phase} {β : Phase × ℝ → Phase}, unitNormalOn M ν →
      (∀ X ∈ M, 1 ≤ ‖X‖) → normalPhases M V → auxiliaryFlow η V β → ContDiffOn ℝ ∞ β (V ×ˢ ball (0 : ℝ) η) →
      heightOn M r μ w → μ < η → μ*(1+2*C) ≤ c*T.a →
    ∀ {p : E3} {L : E3 ≃ₗᵢ[ℝ] E3}, coreCharted M r false S C T.core p L →
      (∀ y ∈ coreStrip false S, r (p+L (T.core y)) = T.a*Real.cosh y.1) →
      sideCharted M r (fun d y => p+L (flatGraph (T.f d) y)) univ (univ ∩ ring r₀ R') C →
      (∀ (s : ℝ) (u : Plane → ℝ), 0 ≤ C*μ → coreHeight false S (C*μ) T.core p L η V β s u → periodicOn S u →
        fullPairs T.χ S T.a E T.core p L β s u) →
      fullForce M β ν r w T p L S r₀ R' E R := by
  obtain ⟨c₁,hc₁,main⟩ := full_cap_force hC
  obtain ⟨c₂,K₀,hc₂,hK₀,cut⟩ := full_corrected hC
  refine ⟨min (min c₁ c₂) (1/(4*K₀)),by positivity,?_⟩
  intro T ρ S R R' r₀ hv ht hS S₀ S₁ S₂ hR hR' hR1 M ν r w μ η E V β hν ext hV fl sm hw hη hμ p L core sc side pair
  have S0 : 0 < S := by linarith
  have a0 : 0 < T.a := hv.2.1.1
  have ar : T.a ≤ r₀ := (le_mul_of_one_le_right a0.le (by linarith [Real.cosh_pos 1])).trans S₀
  have r0 : 0 < r₀ := a0.trans_le ar
  have rR : r₀+T.a < R := by linarith
  have low {c' : ℝ} (h0 : 0 < c') (h : min (min c₁ c₂) (1/(4*K₀)) ≤ c') : μ*(1+2*C) ≤ c'*r₀ :=
    hμ.trans ((mul_le_mul_of_nonneg_right h a0.le).trans (mul_le_mul_of_nonneg_left ar h0.le))
  have hμ₁ := low hc₁ ((min_le_left _ _).trans (min_le_left _ _))
  have hμ₂ := low hc₂ ((min_le_left _ _).trans (min_le_right _ _))
  obtain ⟨s,hs,sgn⟩ := core_sign hν S0 core
  have o := origin_strip (half := false) S0
  have μ0 : 0 ≤ μ := (abs_nonneg _).trans (hw.bound _ (chart_point (core _ o).1))
  have small : 2*(K₀*μ) < T.a := by
    have h := hμ.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) a0.le)
    have h' : μ ≤ 1/(4*K₀)*T.a := (le_mul_of_one_le_right μ0 (by linarith)).trans h
    have := mul_le_mul_of_nonneg_left h' (show 0 ≤ 2*K₀ by positivity)
    have e : 2*K₀*(1/(4*K₀)*T.a) = T.a/2 := by field_simp; norm_num
    rw [e] at this
    linarith
  have cuts {d : ℝ} (hd : d = 1 ∨ d = -1) := cut (T := T) r0 (by linarith : r₀ < R') hR1 hν ext hV fl sm hw hη hμ₂ side hd
  obtain ⟨P,hP,pr⟩ := pair s (fun y => w (p+L (T.core y))) (by positivity) (hw.core S0 hC hη core hV fl sm hs)
    (fun y _ _ => congrArg (fun X => w (p+L X)) (core_period T y))
  refine ⟨P,hP,fun h d hd => (cuts hd).1 R (by linarith) (by linarith),fun q eq z src i => ?_⟩
  obtain ⟨s',-,sgn',flux⟩ := main hv ht hS S₀ S₁ S₂ hR hR' hR1 hν ext hV fl sm hw hη hμ₁ eq core side src.2
  obtain rfl := sign_unique (core _ o).1.inj (sgn _ o) (sgn' _ o)
  have mR : R ∈ Ioo r₀ R' := ⟨by linarith,hR'⟩
  refine and_iff_left_of_imp (fun h g₁ g₂ h₁ h₂ => ?_) |>.mpr ?_
  · rw [(cuts (.inl rfl)).2 q eq (src.2 1 (.inl rfl)) h₁ R mR _ (tangentTranslation_killing L _),
      (cuts (.inr rfl)).2 q eq (src.2 (-1) (.inr rfl)) h₂ R mR _ (tangentTranslation_killing L _)]
    exact h
  rw [flux _ (tangentTranslation_killing L _)]
  refine pr z (fun y hy => ?_) i
  have h := core_source eq core hs sgn (g := fun y => ∑ j, z j*(forceSource T.χ y.1*mode j y.2)) src.1 y hy
  rw [sc y (mem_of_mem_nhds (coreStrip_nhds (half := false) hy))] at h
  exact h

/-- **One half cap.** -/
theorem half_force_of {C : ℝ} (hC : 1 ≤ C) : ∃ c : ℝ, 0 < c ∧
    ∀ {T : StackHalfBridge} {ρ S R R' r₀ : ℝ}, T.valid ρ → 1 < S → T.a*(Real.cosh 1+1) ≤ r₀ →
      r₀ < T.a*(Real.cosh S-1/2) → T.a*(Real.cosh S+1/2) < ρ → ρ ≤ R → R < R' → ρ ≤ 1/400 → R' ≤ 4*ρ →
    ∀ {M : Set E3} {ν : E3 → E3} {r w : E3 → ℝ} {c₀ μ η E : ℝ} {V : Set Phase} {β : Phase × ℝ → Phase}, unitNormalOn M ν →
      (∀ X ∈ M, 1 ≤ ‖X‖) → normalPhases M V → auxiliaryFlow η V β → ContDiffOn ℝ ∞ β (V ×ˢ ball (0 : ℝ) η) →
      heightOn M r μ w → μ < η → μ*(1+2*C) ≤ c*T.a → freeBoundary M → (∀ X ∈ M, ‖X‖ = 1 → sphereCurve M X) →
    ∀ {L : E3 ≃ₗᵢ[ℝ] E3}, coreCharted M r true S C (coreChart T) 0 L →
      (∀ y ∈ coreStrip true S, r (0+L (coreChart T y)) = T.a*Real.cosh y.1) →
      sideCharted M r (fun d y => 0+L (collarGraph T ρ d y)) halfPlane (halfPlane ∩ ring r₀ R') C →
      (∀ d, d = 1 ∨ d = -1 → ∀ x ∈ halfPlane ∩ ring r₀ R', x.1 = 0 → ‖0+L (collarGraph T ρ d x)‖ = 1) →
      middleNeumann (uncurry T.B) (T.a*Real.cosh S) →
      (∀ (s : ℝ) (u : Plane → ℝ), 0 ≤ C*μ → coreHeight true S (C*μ) (coreChart T) 0 L η V β s u → heightNeumann S u →
        halfPairs c₀ T.χ S T.a E (coreChart T) L β s u) →
      halfForce c₀ M β ν r w T ρ L S r₀ R' E R := by
  obtain ⟨c₁,hc₁,main⟩ := half_cap_force hC
  obtain ⟨c₂,K₀,hc₂,hK₀,cut⟩ := half_corrected hC
  refine ⟨min (min c₁ c₂) (1/(4*K₀)),by positivity,?_⟩
  intro T ρ S R R' r₀ hv hS S₀ S₁ S₂ hR hR' hρ1 hR4 M ν r w c₀ μ η E V β hν ext hV fl sm hw hη hμ free curve L core sc side sph neu pair
  have S0 : 0 < S := by linarith
  have a0 : 0 < T.a := hv.2.1.1
  have ar : T.a ≤ r₀ := (le_mul_of_one_le_right a0.le (by linarith [Real.cosh_pos 1])).trans S₀
  have r0 : 0 < r₀ := a0.trans_le ar
  have rR : r₀+T.a < R := by linarith
  have low {c' : ℝ} (h0 : 0 < c') (h : min (min c₁ c₂) (1/(4*K₀)) ≤ c') : μ*(1+2*C) ≤ c'*r₀ :=
    hμ.trans ((mul_le_mul_of_nonneg_right h a0.le).trans (mul_le_mul_of_nonneg_left ar h0.le))
  have hμ₁ := low hc₁ ((min_le_left _ _).trans (min_le_left _ _))
  have hμ₂ := low hc₂ ((min_le_left _ _).trans (min_le_right _ _))
  have hR1 : R' ≤ 1 := by linarith
  obtain ⟨s,hs,sgn⟩ := core_sign hν S0 core
  have o := origin_strip (half := true) S0
  have μ0 : 0 ≤ μ := (abs_nonneg _).trans (hw.bound _ (chart_point (core _ o).1))
  have small : 2*(K₀*μ) < T.a := by
    have h := hμ.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) a0.le)
    have h' : μ ≤ 1/(4*K₀)*T.a := (le_mul_of_one_le_right μ0 (by linarith)).trans h
    have := mul_le_mul_of_nonneg_left h' (show 0 ≤ 2*K₀ by positivity)
    have e : 2*K₀*(1/(4*K₀)*T.a) = T.a/2 := by field_simp; norm_num
    rw [e] at this
    linarith
  have cuts {d : ℝ} (hd : d = 1 ∨ d = -1) := cut hv hρ1 r0 (by linarith : r₀ < R') hR4 S₀ hν ext hV fl sm hw hη hμ₂ free curve side sph hd
  obtain ⟨P,hP,pr⟩ := pair s (fun y => w (0+L (coreChart T y))) (by positivity) (hw.core S0 hC hη core hV fl sm hs)
    (chart_neumann hw S0 hv.2.1.1 neu core)
  refine ⟨P,hP,fun h d hd => (cuts hd).1 R (by linarith) (by linarith),fun q eq z src => ?_⟩
  obtain ⟨s',-,sgn',flux⟩ := main hv hS S₀ S₁ S₂ hR hR' hR1 hν ext hV fl sm hw hη hμ₁ eq free curve core side sph src.2
  obtain rfl := sign_unique (core _ o).1.inj (sgn _ o) (sgn' _ o)
  have mR : R ∈ Ioo r₀ R' := ⟨by linarith,hR'⟩
  refine and_iff_left_of_imp (fun h g₁ g₂ h₁ h₂ => ?_) |>.mpr ?_
  · rw [(cuts (.inl rfl)).2 q eq (src.2 1 (.inl rfl)) h₁ R mR _ (rotationField_killing _) (rotationField_tangent _),
      (cuts (.inr rfl)).2 q eq (src.2 (-1) (.inr rfl)) h₂ R mR _ (rotationField_killing _) (rotationField_tangent _)]
    exact h
  rw [flux _ (rotationField_killing _) (rotationField_tangent _)]
  refine pr z fun y hy => ?_
  have h := core_source eq core hs sgn (g := fun y => z*(2*forceSource T.χ y.1*Real.sin y.2)) src.1 y hy
  rw [sc y (mem_of_mem_nhds (coreStrip_nhds (half := true) hy))] at h
  exact h

end SteklovLean.Realization.Flux
