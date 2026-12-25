module

public import SteklovLean.Realization.Analytic.DoublingInstance
public import SteklovLean.Realization.Finite.DoublingCoordinateAsymptotics

@[expose] public section

/-! **The whole force ball.** thm:finitedoubling gives balanced data for every force `F` with `|F| ≤ d²`. Every choice `d ↦ F(d)` in these balls is an
admissible path, with one constant for all choices; and a property that holds for small `d` along every choice holds for small `d` on the whole ball. -/
noncomputable section
open scoped NNReal Topology
open Filter
namespace Steklov.Realization.Analytic
open Set
open SteklovLean.Realization.Finite (FiniteDoublingCoordinates doublingVarsigma doublingOffset finiteDoublingWaistScale polygonDoublingInputChart
  polygonDoublingForceVariation doublingSourceGamma IndependentDoublingForces doublingCoordinateDifference_abs_le)

/-- The balanced configuration with force `F` at the parameter `d`. -/
def forcedCoordinates (γ b : ℕ) [NeZero γ] [NeZero b] (r d : ℝ) (F : IndependentDoublingForces γ b) : FiniteDoublingCoordinates (ZMod γ) (ZMod b) :=
  polygonDoublingInputChart γ b (polygonDoublingForceVariation γ b r d F)

/-- The radius `r` of the construction in thm:finitedoubling: for small `d` and all `|F| ≤ d²` the configuration solves the balancing equations with
force `F` (the height equations exactly, the independent forces equal to `F`), and all choices `d ↦ F(d)` are admissible paths with one constant. -/
def IsForceRadius (γ b : ℕ) [NeZero γ] [NeZero b] (r : ℝ) : Prop :=
  0 < r ∧ (∃ D : ℝ, ∀ F : ℝ → IndependentDoublingForces γ b, (∀ᶠ d : ℝ in 𝓝[>] 0, ‖F d‖ ≤ d ^ 2) →
      IsDoublingPath D fun d => forcedCoordinates γ b r d (F d)) ∧
    ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ F : IndependentDoublingForces γ b, ‖F‖ ≤ d ^ 2 →
      ∃ z : SteklovLean.Realization.Finite.AdmissibleCriticalDoublingCoordinates γ b d, z.1 = forcedCoordinates γ b r d F ∧
        SteklovLean.Realization.Finite.criticalDoublingResidualMap d z = (0, 0, F)


/-- The same with a constant: if along every choice the property holds with some constant, then one constant serves the whole balls. -/
theorem exists_forall_of_choice {E : Type*} [Zero E] {p : ℝ → E → Prop} {P : ℕ → ℝ → E → Prop} (hm : ∀ k l d x, 0 < d → k ≤ l → P k d x → P l d x)
    (h0 : ∀ᶠ d : ℝ in 𝓝[>] 0, p d 0)
    (h : ∀ F : ℝ → E, (∀ᶠ d : ℝ in 𝓝[>] 0, p d (F d)) → ∃ k, ∀ᶠ d : ℝ in 𝓝[>] 0, P k d (F d)) : ∃ k, ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ x, p d x → P k d x := by
  classical
  -- the largest failing constant below `1/d`
  let bad : ℝ → ℕ → Prop := fun d k => ∃ x, p d x ∧ ¬ P k d x
  let K : ℝ → ℕ := fun d => Nat.findGreatest (bad d) ⌊1 / d⌋₊
  let F : ℝ → E := fun d => if hx : bad d (K d) then hx.choose else 0
  have hF : ∀ᶠ d : ℝ in 𝓝[>] 0, p d (F d) := h0.mono fun d hd => by
    by_cases hx : bad d (K d)
    · simp only [F, dite_eq_left hx]
      exact hx.choose_spec.1
    · simp only [F, dite_eq_right hx]
      exact hd
  obtain ⟨k, hk⟩ := h F hF
  refine ⟨k, ?_⟩
  have hbig : ∀ᶠ d : ℝ in 𝓝[>] 0, k ≤ ⌊1 / d⌋₊ := by
    filter_upwards [tendsto_inv_nhdsGT_zero.eventually (eventually_ge_atTop (k : ℝ))] with d hd
    rw [one_div]
    exact Nat.le_floor hd
  filter_upwards [hk, hbig, self_mem_nhdsWithin] with d hd hdk hd0 x hx
  by_contra hn
  have hb : bad d k := ⟨x, hx, hn⟩
  have hK : bad d (K d) := Nat.findGreatest_spec hdk hb
  have hkK : k ≤ K d := Nat.le_findGreatest hdk hb
  simp only [F, dite_eq_left hK] at hd
  exact hK.choose_spec.2 (hm k (K d) d _ hd0 hkK hd)


end Steklov.Realization.Analytic
