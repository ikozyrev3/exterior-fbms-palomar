module

public import SteklovLean.Realization.Assembly.StackFamily
public import SteklovLean.Realization.Embedding.PlateauDoubling

@[expose] public section

/-! # The bridges of the stackings

The number and the size of the bridges in thm:stacking: `γ+b` bridges between the first two sheets, `γ+1` between the second and the
third, one between any two later consecutive sheets, `ℓ+b+2γ-2` in all; the waists are comparable to `τ`. Here `ℓ = m+2`, `b = B+1`. -/

noncomputable section
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 200000
open Set Topology Filter
namespace SteklovLean.Realization.Assembly
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Flux SteklovLean.Realization.Embedding


variable {gamma B m : ℕ} {v : (i : ℕ) → Fin (stackingPhaseCountExcess gamma B i+1) → Real.Angle} {β : ℝ}
  {P : StackingParameters (stackingPhaseCountExcess gamma B) m}

/-- **The waists of all bridges are comparable to `τ`.** -/
theorem stacking_waists (hP : P.Admissible) : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ f y E O sc R,
    StackingMember gamma B m v β P τ f y E O sc R → ∀ i ∈ Finset.Ioo 0 (m+2), ∀ j,
      (stackBridge (stackingPhaseCountExcess gamma B) m v P.q τ y P.W P.χ E O i j).a =
        stackingPhysicalWaist (stackingPhaseCountExcess gamma B) m v P.q τ y i j ∧
      c*τ ≤ stackingPhysicalWaist (stackingPhaseCountExcess gamma B) m v P.q τ y i j ∧
      stackingPhysicalWaist (stackingPhaseCountExcess gamma B) m v P.q τ y i j ≤ C*τ := by
  obtain ⟨⟨hq,hq1⟩,-,-,-,-,-,-,hC,-,-,-⟩ := hP
  refine ⟨P.q^(m+1)*Real.exp (-P.C),Real.exp P.C,by positivity,by positivity,?_⟩
  filter_upwards [log_large 1,self_mem_nhdsWithin] with τ hl ht f y E O sc R M i hi j
  change 0 < τ at ht
  obtain ⟨hy,-,⟨⟨hY,-,-⟩,-⟩,-⟩ := M
  obtain ⟨h₁,h₂⟩ := Finset.mem_Ioo.mp hi
  obtain ⟨k,rfl⟩ : ∃ k, i = k+1 := ⟨i-1,by omega⟩
  refine ⟨rfl,?_⟩
  have y1 : y.1 = 1/|Real.log τ| := by rw [hy]
  have y0 : 0 ≤ y.1 ∧ y.1 ≤ 1 := by
    rw [y1]
    exact ⟨by positivity,(div_le_one (by linarith)).mpr hl⟩
  let κ : Fin (m+1) := ⟨k,by omega⟩
  have xi := stackingPhysicalXi_active (stackingPhaseCountExcess gamma B) m v y κ j
  have bd : |(y.2.2 κ).2.val j| ≤ P.C :=
    ((norm_le_pi_norm (y.2.2 κ).2.val j).trans (norm_snd_le (y.2.2 κ))).trans
      ((norm_le_pi_norm y.2.2 κ).trans hY.le)
  unfold stackingPhysicalWaist
  rw [xi]
  set x := (y.2.2 κ).2.val j
  have ab : |y.1*x| ≤ P.C := by
    rw [abs_mul,abs_of_nonneg y0.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) y0.2).trans bd
  obtain ⟨l,u⟩ := abs_le.mp ab
  have q₁ : P.q^(m+1) ≤ P.q^(k+1-1) := pow_le_pow_of_le_one hq.le hq1.le (by omega)
  have q₂ : P.q^(k+1-1) ≤ 1 := pow_le_one₀ hq.le hq1.le
  constructor
  · calc P.q^(m+1)*Real.exp (-P.C)*τ = τ*(P.q^(m+1)*Real.exp (-P.C)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul q₁ (Real.exp_le_exp.mpr l) (Real.exp_pos _).le (by positivity)) ht.le
  · calc _ ≤ τ*(1*Real.exp P.C) :=
        mul_le_mul_of_nonneg_left (mul_le_mul q₂ (Real.exp_le_exp.mpr u) (Real.exp_pos _).le zero_le_one) ht.le
      _ = _ := by ring


end SteklovLean.Realization.Assembly
