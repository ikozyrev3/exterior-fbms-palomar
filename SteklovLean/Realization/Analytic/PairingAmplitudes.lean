module

public import SteklovLean.Realization.Analytic.BalancedForce
public import SteklovLean.Realization.Analytic.ForceFactors
public import SteklovLean.Realization.Analytic.SmallAnnulusForces
public import SteklovLean.Realization.Analytic.WaistLogBounds
public import SteklovLean.Realization.Assembly.DoublingForceFamily

@[expose] public section

/-! **The amplitudes of a solution and the prescribed forces.** Let `w` be a height of size `C₀ Λ^N τ²` over a doubling of the family whose curvature equation has a source with amplitudes `z` at the bridges. By lem:pairing the actual force at a bridge is
`-c P z` with `P` close to `-Id`, and by the estimate of prop:forcemap it is close to the prescribed force `F`. Here both statements are combined for the same cuts (`doubling_amplitude_pairing`), in the form used by `exists_balanced_force`. -/
noncomputable section
open Set Filter Topology Metric Function
open scoped ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace Steklov.Realization.Analytic
open SteklovLean.Realization.Flux SteklovLean.Realization.Assembly
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.InitialError
  SteklovLean.Realization.Finite.StackOuter SteklovLean.Realization.Finite.FreeBoundary SteklovLean.Realization.Finite.ForceBallField
  SteklovLean.Realization.Finite.AnnulusGraph
local notation "E3" => ExteriorAmbient
local notation "Phase" => ExteriorAmbient × ExteriorAmbient

/-- The pairing and the force estimate at one full bridge, for the same cuts. -/
theorem fullPairing_amplitude {M : Set E3} {β : Phase × ℝ → Phase} {ν : E3 → E3} {r w : E3 → ℝ} {T : FullBridge} {p : E3} {L : E3 ≃ₗᵢ[ℝ] E3} {S ε ρ R E E' lam : ℝ} {F : Fin 2 → ℝ}
    (h : fullPairing M β ν r w T p L S ε ρ E) (hE : E ≤ 1 / 8) (hn : fullActualNear lam β ν w T p L ρ R F E') (h1 : ρ ≤ R) (h2 : R < 4 * ρ) (ha : 2 * (T.a / ε) ≤ ρ) (ha' : R + T.a ≤ 4 * ρ)
    {q : E3 → ℝ} (hq : sourceEq M β ν r w q) {z : Fin 2 → ℝ} (hz : fullSource ν q T p L S (2 * (T.a / ε)) (4 * ρ) z) :
    ∃ f : ℝ × ℝ, IsFullPairing (lam / (4 * Real.pi * T.a ^ 2)) (z 0, z 1) f ∧ |f.1 - F 0| ≤ E' ∧ |f.2 - F 1| ≤ E' := by
  obtain ⟨⟨P, hP, cuts, src⟩, -⟩ := h R h1 h2
  obtain ⟨g₁, l₁⟩ := cuts ha' 1 (.inl rfl)
  obtain ⟨g₂, l₂⟩ := cuts ha' (-1) (.inr rfl)
  have near := hn.2 _ ha g₁ g₂ l₁ l₂
  have e (i : Fin 2) : fullActualForce lam β ν w T p L g₁ g₂ i = -(lam / (4 * Real.pi * T.a ^ 2)) * (P i 0 * z 0 + P i 1 * z 1) := by
    have k := (src q hq z hz i).2 g₁ g₂ l₁ l₂
    rw [Fin.sum_univ_two] at k
    rw [fullActualForce, k, neg_div]
  exact ⟨(fullActualForce lam β ν w T p L g₁ g₂ 0, fullActualForce lam β ν w T p L g₁ g₂ 1), ⟨P, fun i j => (hP i j).trans hE, e 0, e 1⟩, near 0, near 1⟩

/-- The pairing and the force estimate at one half bridge, for the same cuts. -/
theorem halfPairing_amplitude {c₀ : ℝ} {M : Set E3} {β : Phase × ℝ → Phase} {ν : E3 → E3} {r w : E3 → ℝ} {T : StackHalfBridge} {L : E3 ≃ₗᵢ[ℝ] E3} {S ε ρ R E E' F : ℝ}
    (h : halfPairing c₀ M β ν r w T L S ε ρ E) (hE : E ≤ 1 / 8) (hn : halfActualNear c₀ β ν w T L ρ R F E') (h1 : ρ ≤ R) (h2 : R < 4 * ρ) (ha : 2 * (T.a / ε) ≤ ρ) (ha' : R + T.a ≤ 4 * ρ)
    {q : E3 → ℝ} (hq : sourceEq M β ν r w q) {z : ℝ} (hz : halfSource ν q T ρ L S (2 * (T.a / ε)) (4 * ρ) z) :
    ∃ f : ℝ, IsHalfPairing (c₀ / (2 * Real.pi * T.a ^ 2)) z f ∧ |f - F| ≤ E' := by
  obtain ⟨⟨P, hP, cuts, src⟩, -⟩ := h R h1 h2
  obtain ⟨g₁, l₁⟩ := cuts ha' 1 (.inl rfl)
  obtain ⟨g₂, l₂⟩ := cuts ha' (-1) (.inr rfl)
  refine ⟨halfActualForce c₀ β ν w T ρ L g₁ g₂, ⟨P, hP.trans hE, ?_⟩, hn.2 _ ha g₁ g₂ l₁ l₂⟩
  rw [halfActualForce, (src q hq z hz).2 g₁ g₂ l₁ l₂, neg_div]

/-- The prescribed forces at all full centres and at the free half centres, for symmetric data. -/
theorem prescribed_forces {γ b : ℕ} [NeZero γ] [NeZero b] {d : ℝ} {F : IndependentDoublingForces γ b} {A : FiniteDoublingData (realizationCriticalParameter d) (ZMod γ) (ZMod b)}
    (hA : FiniteDoublingDataReflected A) (h : independentFiniteDoublingForces d A = F) :
    (∀ i : EvenReflectionIndex γ, finiteDoublingFullRadialForce d A i.1 = F.1 i ∧ finiteDoublingFullAngularForce d A i.1 = prescribedAngular F i.1) ∧ ∀ j : FreeReflectionIndex b, finiteDoublingBoundaryForce d A j.1 = F.2.2 j := by
  subst h
  refine ⟨fun i => ⟨rfl, ?_⟩, fun j => rfl⟩
  unfold prescribedAngular
  split_ifs with k
  · rfl
  · have e : -i.1 = i.1 := ZMod.val_injective γ (le_antisymm (not_lt.mp k) i.2)
    have a := finiteDoublingFullAngularForce_reflection d A hA i.1
    rw [e] at a
    linarith

/-- **The amplitudes determine the prescribed forces up to small errors.** For the constants of one family there are cores of the bridges such that for all small `d`, every force `|F| ≤ d²`, every doubling of the family with this force and every height `w` of size
`C₀ Λ^N τ²` with a source `q` that is `Ψ z` on the bridges, the forces of the graph of `w` satisfy the pairing with `z` for the factors `fullForceFactor`, `halfForceFactor`, and are `d² / 2`-close to `F`. -/
theorem doubling_amplitude_pairing (γ b : ℕ) [NeZero γ] [NeZero b] {χ : ℝ → ℝ} (hc : ContDiff ℝ ∞ χ) (he : ∀ x, χ (-x) = χ x) (hs : tsupport χ ⊆ Ioo (-1) 1) (hn : ∀ x, 0 ≤ χ x) (hm : 0 < forceMass χ) {α : ℝ} (ha : 0 < α) (ha1 : α < 1)
    {r K L δ : ℝ} (hr : 0 < r) (hK : 0 < K) (hL : 0 < L) (hδ : 0 < δ) (hδ1 : 2 * δ ≤ 1 / 8192) (C₀ : ℝ) (N : ℕ) (hC₀ : 0 < C₀) :
    ∃ S ε S' ε' : ℝ, (1 < S ∧ 0 < ε ∧ ε ≤ 1 / 16) ∧ (1 < S' ∧ 0 < ε' ∧ ε' ≤ 1 / 16) ∧ ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ F : IndependentDoublingForces γ b, ‖F‖ ≤ d ^ 2 → ∀ z h a B gap P v hu hu1 s R,
      doublingCase γ b χ α r K L δ d F z h a B gap P v hu hu1 s R →
      let l := realizationCriticalParameter d
      let A := ForceBallField.referenceData γ b d z
      let τ := ForceBallField.referenceWaist γ b d
      let D := forcedHalfInputs A τ d α P v χ
      let M := doublingSurface A τ d fun e => range (mixedBridge (fun i => h.cylinder hu hu1 i (B i) (gap i) χ) (D.patch a) e)
      let Λ := d⁻¹ + |Real.log τ|
      ∀ {ν : E3 → E3}, unitNormalOn M ν → ∀ {η : ℝ} {W : Set Phase} {β : Phase × ℝ → Phase}, normalPhases M W → auxiliaryFlow η W β → ContDiffOn ℝ ∞ β (W ×ˢ ball (0 : ℝ) η) → C₀ * Λ ^ N * τ ^ 2 < η →
      ∀ {w : E3 → ℝ}, heightOn M R (C₀ * Λ ^ N * τ ^ 2) w → ∀ {q : E3 → ℝ}, sourceEq M β ν R w q →
        (∀ (i : EvenReflectionIndex γ) (x : Fin 2 → ℝ), let T := fullModel h hu hu1 i.1 (B i.1) (gap i.1) χ
          fullSource ν q T (centrePoint A (.inl i.1)) (fullAxesAt A hu hu1 i.1) S (2 * (T.a / ε)) (4 * Real.sqrt τ) x →
            ∃ f : ℝ × ℝ, IsFullPairing (fullForceFactor γ b d F i.1) (x 0, x 1) f ∧ |f.1 - F.1 i| ≤ d ^ 2 / 2 ∧ |f.2 - prescribedAngular F i.1| ≤ d ^ 2 / 2) ∧
        ∀ (j : FreeReflectionIndex b) (x : ℝ), let T := D.chartBridge a j.1
          halfSource ν q T (Real.sqrt τ) (halfFrame l (A.boundaryAngle j.1)) S' (2 * (T.a / ε')) (4 * Real.sqrt τ) x →
            ∃ f : ℝ, IsHalfPairing (halfForceFactor γ b d F j.1) x f ∧ |f - F.2.2 j| ≤ d ^ 2 / 2 := by
  obtain ⟨C, hC, force⟩ := doubling_force_family γ b hc he hs hn hm ha ha1 hr hK hL hδ hδ1 C₀ N hC₀
  obtain ⟨S, ε, S', ε', C', h₁, h₂, hC', pair⟩ := doubling_pairing_small γ b hc he hs hn hm ha ha1 hr hK hL hδ hδ1 C₀ N hC₀
  refine ⟨S, ε, S', ε', h₁, h₂, ?_⟩
  have gp := half_pos (doublingSourceGamma_pos γ b)
  let m := K + L
  have hm0 : 0 < m := by positivity
  have k0 : 0 < min (1 / m) (min (ε / (2 * m)) (ε' / (2 * m))) := by have := h₁.2.1; have := h₂.2.1; positivity
  filter_upwards [force, pair, referenceWaist_varsigma γ b, waist_power gp (show 0 < 1 / (2 * C) by positivity) (10 + 12 + 2 * N) 2, doubling_small gp (show 0 < 1 / (8 * C') by positivity) (N + 1),
    waist_eventually_small gp k0, self_mem_nhdsWithin] with d force pair hv pw sm tiny hd
  change 0 < d at hd
  intro F hF z h a B gap P v hu hu1 s R hcase l A τ D M Λ ν hν η W β hW fl hβ hη w hw q hq
  obtain ⟨res, near⟩ := force F hF z h a B gap P v hu hu1 s R hcase
  obtain ⟨p₁, p₂⟩ := pair F hF z h a B gap P v hu hu1 s R hcase hν hW fl hβ hη hw
  obtain ⟨hz, -, hB, hP, -⟩ := hcase
  have t0 : 0 < τ := finiteDoublingWaistScale_pos _ d
  have s0 : 0 < Real.sqrt τ := Real.sqrt_pos.mpr t0
  have sq : Real.sqrt τ * Real.sqrt τ = τ := Real.mul_self_sqrt t0.le
  obtain ⟨f₁, f₂⟩ := near hν hW fl hβ hη hw (5 / 2 * Real.sqrt τ) (by linarith) le_rfl
  obtain ⟨pF, pH⟩ := prescribed_forces (referenceData_reflected z) res
  have E1 : C' * (Λ ^ (N + 1) * τ) ≤ 1 / 8 := by
    have := mul_le_mul_of_nonneg_left (sm _ hv).2 hC'.le
    refine this.trans_eq ?_
    field_simp
  have E2 : C * (Λ ^ (10 + 12 + 2 * N) * Real.sqrt τ) ≤ d ^ 2 / 2 := by
    have k : Real.sqrt τ * (Λ ^ (10 + 12 + 2 * N) * d⁻¹ ^ 2) ≤ 1 / (2 * C) := pw _ hv
    have := mul_le_mul_of_nonneg_left k (show 0 ≤ C * d ^ 2 by positivity)
    calc _ = C * d ^ 2 * (Real.sqrt τ * (Λ ^ (10 + 12 + 2 * N) * d⁻¹ ^ 2)) := by field_simp
      _ ≤ _ := this
      _ = _ := by field_simp
  have st : Real.sqrt τ ≤ min (1 / m) (min (ε / (2 * m)) (ε' / (2 * m))) := tiny _ hv
  simp only [le_min_iff] at st
  obtain ⟨s1, s2, s3⟩ := st
  -- the waists are small compared with the cuts
  have size {x ε : ℝ} (hε : 0 < ε) (hx : x ≤ m * τ) (h : Real.sqrt τ ≤ ε / (2 * m)) : 2 * (x / ε) ≤ Real.sqrt τ ∧ 5 / 2 * Real.sqrt τ + x ≤ 4 * Real.sqrt τ := by
    constructor
    · rw [le_div_iff₀ (by positivity)] at h
      rw [← mul_div_assoc, div_le_iff₀ hε]
      nlinarith
    · rw [le_div_iff₀ hm0] at s1
      nlinarith
  constructor
  · intro i x T hx
    have aT : T.a ≤ m * τ := (hB i.1).2.1.trans (mul_le_mul_of_nonneg_right (by linarith) t0.le)
    obtain ⟨a1, a2⟩ := size h₁.2.1 aT s2
    obtain ⟨f, k1, k2, k3⟩ := fullPairing_amplitude (p₁ i.1) E1 (f₁ i.1) (by linarith) (by linarith) a1 a2 hq hx
    refine ⟨f, ?_, ?_, ?_⟩
    · rw [fullForceFactor_eq hz]
      exact k1
    · rw [← (pF i).1]
      exact k2.trans E2
    · rw [← (pF i).2]
      exact k3.trans E2
  · intro j x T hx
    have aT : T.a ≤ m * τ := (hP j.1).2.2.1.trans (mul_le_mul_of_nonneg_right (by linarith) t0.le)
    obtain ⟨a1, a2⟩ := size h₂.2.1 aT s3
    obtain ⟨f, k1, k2⟩ := halfPairing_amplitude (p₂ j.1) E1 (f₂ j.1) (by linarith) (by linarith) a1 a2 hq hx
    refine ⟨f, ?_, ?_⟩
    · rw [halfForceFactor_eq hz]
      exact k1
    · rw [← pH j]
      exact k2.trans E2


end Steklov.Realization.Analytic
