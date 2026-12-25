module

public import SteklovLean.Realization.Analytic.DoublingReflection
public import SteklovLean.Realization.Analytic.PairingAmplitudes
public import SteklovLean.Realization.Assembly.DoublingFamily

@[expose] public section

/-! **A force with vanishing amplitudes for the doublings**, `γ, b ≥ 1`. `doubling_balanced_force`: let every surface of a family carry a height of size `C₀ Λ^N τ²` whose curvature equation has the source `Ψ z(F)` on the bridges. If `z(F)` is continuous and symmetric under `i ↦ -i`, `j ↦ -j`,
then `z(F) = 0` for some force of the ball. The heights are a hypothesis here; the pairing, the estimate of the forces and the continuity of the factors are proved. The continuity of the actual force is not used. -/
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

/-- With `P = -Id` the pairing holds for the force `c z`. -/
theorem IsFullPairing.trivial (c : ℝ) (z : ℝ × ℝ) : IsFullPairing c z (c * z.1, c * z.2) := by
  refine ⟨fun i j => if i = j then -1 else 0, fun i j => ?_, ?_, ?_⟩
  · fin_cases i <;> fin_cases j <;> norm_num
  · simp
  · simp
theorem IsHalfPairing.trivial (c z : ℝ) : IsHalfPairing c z (c * z) := ⟨-1, by norm_num, by ring⟩

/-- The height on one doubling with the source `Ψ z` on the bridges: `w` has size `μ`, its curvature equation has the source `q`, and `q` is `Ψ z` on the cores of the bridges and zero on their tails. The cores are given by `S`, `ε` for the full and `S'`, `ε'` for the half bridges. -/
def HasAmplitudes {γ b : ℕ} [NeZero γ] [NeZero b] {r d : ℝ} (X : SteklovLean.Realization.Assembly.DoublingData γ b r d) (χ : ℝ → ℝ) (α S ε S' ε' μ : ℝ) (zF : ZMod γ → ℝ × ℝ) (zH : ZMod b → ℝ) : Prop :=
  ∃ (ν : E3 → E3) (η : ℝ) (V : Set Phase) (β : Phase × ℝ → Phase) (w q : E3 → ℝ), unitNormalOn (X.surface χ α) ν ∧ normalPhases (X.surface χ α) V ∧ auxiliaryFlow η V β ∧ ContDiffOn ℝ ∞ β (V ×ˢ ball (0 : ℝ) η) ∧ μ < η ∧
    heightOn (X.surface χ α) X.R μ w ∧ sourceEq (X.surface χ α) β ν X.R w q ∧
    (∀ i, let T := fullModel X.h X.hu X.hu1 i (X.B i) (X.gap i) χ
      fullSource ν q T (centrePoint X.A (.inl i)) (fullAxesAt X.A X.hu X.hu1 i) S (2 * (T.a / ε)) (4 * Real.sqrt (referenceWaist γ b d)) ![(zF i).1, (zF i).2]) ∧
    ∀ j, let T := (X.D χ α).chartBridge X.a j
      halfSource ν q T (Real.sqrt (referenceWaist γ b d)) (halfFrame (realizationCriticalParameter d) (X.A.boundaryAngle j)) S' (2 * (T.a / ε')) (4 * Real.sqrt (referenceWaist γ b d)) (zH j)

/-- **A force with vanishing amplitudes.** -/
theorem doubling_balanced_force (γ b : ℕ) [NeZero γ] [NeZero b] {χ : ℝ → ℝ} (hχ : profile χ) {α : ℝ} (ha : 0 < α) (ha1 : α < 1) {P : DoublingParameters} (hP : P.Admissible) (C₀ : ℝ) (N : ℕ) (hC₀ : 0 < C₀) :
    ∃ S ε S' ε' : ℝ, (1 < S ∧ 0 < ε ∧ ε ≤ 1 / 16) ∧ (1 < S' ∧ 0 < ε' ∧ ε' ≤ 1 / 16) ∧ ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ X : ForceBall γ b d → SteklovLean.Realization.Assembly.DoublingData γ b P.r d, (∀ F, DoublingMember χ α P F.1 (X F)) →
      ∀ (zF : ForceBall γ b d → ZMod γ → ℝ × ℝ) (zH : ForceBall γ b d → ZMod b → ℝ), Continuous zF → Continuous zH → (∀ F i, zF F (-i) = ((zF F i).1, -(zF F i).2)) → (∀ F j, zH F (-j) = -zH F j) →
        (∀ F, HasAmplitudes (X F) χ α S ε S' ε' (C₀ * (d⁻¹ + |Real.log (referenceWaist γ b d)|) ^ N * referenceWaist γ b d ^ 2) (zF F) (zH F)) → ∃ F, zF F = 0 ∧ zH F = 0 := by
  obtain ⟨hr, hK, hL, ⟨hδ, hδ1⟩, -⟩ := hP
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := hχ
  obtain ⟨S, ε, S', ε', c1, c2, pair⟩ := doubling_amplitude_pairing γ b h₁ h₂ h₃ h₄ h₅ ha ha1 hr hK hL hδ hδ1 C₀ N hC₀
  refine ⟨S, ε, S', ε', c1, c2, ?_⟩
  filter_upwards [pair, forceFactors_continuousOn γ b] with d pair fac
  intro X hX zF zH cF cH sF sH amp
  classical
  have key (F : ForceBall γ b d) : (∀ i : EvenReflectionIndex γ, ∃ f : ℝ × ℝ, IsFullPairing (fullForceFactor γ b d F.1 i.1) (zF F i.1) f ∧ |f.1 - F.1.1 i| ≤ d ^ 2 / 2 ∧ |f.2 - prescribedAngular F.1 i.1| ≤ d ^ 2 / 2) ∧
      ∀ j : FreeReflectionIndex b, ∃ f : ℝ, IsHalfPairing (halfForceFactor γ b d F.1 j.1) (zH F j.1) f ∧ |f - F.1.2.2 j| ≤ d ^ 2 / 2 := by
    obtain ⟨ν, η, V, β, w, q, hν, hV, fl, hβ, hη, hw, hq, s1, s2⟩ := amp F
    obtain ⟨p1, p2⟩ := pair F.1 (mem_closedBall_zero_iff.mp F.2) _ _ _ _ _ _ _ _ _ _ _ (hX F).2.1 hν hV fl hβ hη hw hq
    exact ⟨fun i => p1 i _ (s1 i.1), fun j => p2 j _ (s2 j.1)⟩
  choose fF p1 n1 using fun F => (key F).1
  choose fH p2 n2 using fun F => (key F).2
  have hc := (hX (zeroForce γ b d))
  have u0 := (X (zeroForce γ b d)).hu
  have u1 := (X (zeroForce γ b d)).hu1
  obtain ⟨-, k1, k2⟩ := fac
  refine exists_balanced_force (r := d ^ 2) (by positivity) (zF := zF) (zH := zH) (cF := fun F i => fullForceFactor γ b d F.1 i) (cH := fun F j => halfForceFactor γ b d F.1 j)
    (fF := fun F i => if h : i.val ≤ (-i).val then fF F ⟨i, h⟩ else (fullForceFactor γ b d F.1 i * (zF F i).1, fullForceFactor γ b d F.1 i * (zF F i).2))
    (fH := fun F j => if h : j.val < (-j).val then fH F ⟨j, h⟩ else halfForceFactor γ b d F.1 j * zH F j) cF cH ?_ ?_ ?_ ?_ sF sH ?_ ?_ ?_ ?_
  · exact continuousOn_iff_continuous_domRestrict.mp k1
  · exact continuousOn_iff_continuous_domRestrict.mp k2
  · exact fun F i => fullForceFactor_pos (hX F).2.1.1 u0 u1 i
  · exact fun F j => halfForceFactor_pos (hX F).2.1.1 u0 j
  · intro F i
    by_cases h : i.val ≤ (-i).val
    · simp only [h, ↓reduceDIte]
      exact p1 F ⟨i, h⟩
    · simp only [h, ↓reduceDIte]
      exact IsFullPairing.trivial _ _
  · intro F j
    by_cases h : j.val < (-j).val
    · simp only [h, ↓reduceDIte]
      exact p2 F ⟨j, h⟩
    · simp only [h, ↓reduceDIte]
      exact IsHalfPairing.trivial _ _
  · intro F i
    simp only [i.2, ↓reduceDIte]
    exact n1 F i
  · intro F j
    simp only [j.2, ↓reduceDIte]
    exact n2 F j


/-- The same in the indices of the glued spaces: the coefficients `zF`, `zH` of a family of broken heights, indexed by `Fin γ`, `Fin b`, with the reflections `negIndex`. -/
theorem doubling_balanced_coefficients (γ b : ℕ) [NeZero γ] [NeZero b] {χ : ℝ → ℝ} (hχ : profile χ) {α : ℝ} (ha : 0 < α) (ha1 : α < 1) {P : DoublingParameters} (hP : P.Admissible) (C₀ : ℝ) (N : ℕ) (hC₀ : 0 < C₀) :
    ∃ S ε S' ε' : ℝ, (1 < S ∧ 0 < ε ∧ ε ≤ 1 / 16) ∧ (1 < S' ∧ 0 < ε' ∧ ε' ≤ 1 / 16) ∧ ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ X : ForceBall γ b d → SteklovLean.Realization.Assembly.DoublingData γ b P.r d, (∀ F, DoublingMember χ α P F.1 (X F)) →
      ∀ (zF : ForceBall γ b d → Fin γ → ℝ × ℝ) (zH : ForceBall γ b d → Fin b → ℝ), Continuous zF → Continuous zH → (∀ F i, zF F (negIndex γ i) = Steklov.Realization.Analytic.Neck.coefficientReflect (zF F i)) → (∀ F j, zH F (negIndex b j) = -zH F j) →
        (∀ F, HasAmplitudes (X F) χ α S ε S' ε' (C₀ * (d⁻¹ + |Real.log (referenceWaist γ b d)|) ^ N * referenceWaist γ b d ^ 2) (fun i => zF F ((residueEquiv γ).symm i)) (fun j => zH F ((residueEquiv b).symm j))) → ∃ F, zF F = 0 ∧ zH F = 0 := by
  obtain ⟨S, ε, S', ε', c1, c2, main⟩ := doubling_balanced_force γ b hχ ha ha1 hP C₀ N hC₀
  refine ⟨S, ε, S', ε', c1, c2, main.mono fun d main X hX zF zH cF cH sF sH amp => ?_⟩
  have e {n : ℕ} [NeZero n] (i : ZMod n) : (residueEquiv n).symm (-i) = negIndex n ((residueEquiv n).symm i) := by rw [negIndex, Equiv.apply_symm_apply]
  obtain ⟨F, h1, h2⟩ := main X hX (fun F i => zF F ((residueEquiv γ).symm i)) (fun F j => zH F ((residueEquiv b).symm j))
    (continuous_pi fun i => (continuous_apply _).comp cF) (continuous_pi fun j => (continuous_apply _).comp cH) (fun F i => by simp only [e, sF]; rfl) (fun F j => by simp only [e, sH]) amp
  refine ⟨F, funext fun i => ?_, funext fun j => ?_⟩
  · simpa using congrFun h1 (residueEquiv γ i)
  · simpa using congrFun h2 (residueEquiv b j)


end Steklov.Realization.Analytic
