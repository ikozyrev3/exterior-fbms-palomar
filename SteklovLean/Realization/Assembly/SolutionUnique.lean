module

public import SteklovLean.Realization.Analytic.DoublingUniqueReflection
public import SteklovLean.Realization.Assembly.GlobalSolution
public import SteklovLean.Realization.Assembly.SurfaceFamily

@[expose] public section

/-! **The solutions without jumps on a family of surfaces are unique, and global.** For a family with inverse operators of norm at most `s` and remainders with the quadratic estimate `K` on the ball of radius `r`: a solution without jumps in the ball of radius `R ≤ r`, `4 s K R ≤ 1`, is the only one (`SurfaceFamily.solutions_unique`), and it is a global height (`SurfaceFamily.isGlobalSolution`). The initial error does not occur, so the statement applies to a solution found in another space. -/
noncomputable section
open Set Metric Filter Topology Function
open scoped ContDiff NNReal
namespace SteklovLean.Realization.Assembly
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.StackOuter
open Steklov.Realization.Analytic Jets Collar Holder Neck Interface Steklov.Realization.Nonlinear
open SteklovLean.Realization.Finite.BridgeTail hiding jetOf
open SteklovLean.Realization.Finite.ForceBallField SteklovLean.Realization.Finite.InitialError SteklovLean.Realization.Finite.FreeBoundary
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000
local instance localInstance_16e9399c_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
local notation "Phase" => ExteriorAmbient × ExteriorAmbient
local notation "Ω" => articleSectionTwoAuxiliaryAmbientOmega

namespace SurfaceFamily
variable {X : Type*} {o : X} {EF EH I : Type} [Fintype EF] [Fintype EH] [Fintype I] {γ β : I → ℕ} {d : ℝ} {B : SheetBase d} {hα1 : (B.α : ℝ) ≤ 1} {c0 : ℝ} {𝓕 : SurfaceFamily o EF EH I γ β B hα1 c0}
  {χ : ForceProfileCutoff} {eF : EF × Bool ≃ Σ i, Fin (γ i)} {eH : EH × Bool ≃ Σ i, Fin (β i)} {flow : Phase × ℝ → Phase} {s r K C Λ0 b : ℝ}

/-- The norm of `u` is at most half of `R`. The norm of the pair `(u, z)` is the maximum over the pieces, so `‖u‖ + |z| ≤ R`; and the ball `‖u‖ + |z| ≤ R` lies in the ball of radius `R` of the norm of the pair. -/
def IsInner (𝓕 : SurfaceFamily o EF EH I γ β B hα1 c0) (R : ℝ) (x : X) (u : 𝓕.Heights x) : Prop := 2 * ‖u‖ ≤ R

theorem isInner {J R : ℝ} {x : X} {u : 𝓕.Heights x} (h : ‖u‖ ≤ J) (hJ : 2 * J ≤ R) : 𝓕.IsInner R x u := (mul_le_mul_of_nonneg_left h zero_le_two).trans hJ

/-- **Solutions without jumps are unique in the ball of radius `R`.** -/
theorem solutions_unique (hs : 0 ≤ s) (hK : 0 ≤ K) (m : 𝓕.CurvatureMaps χ eF eH flow s r K) (ah : 𝓕.AreAdmissible C Λ0 b) {R : ℝ} (hr : R ≤ r) (s2 : 4 * s * K * R ≤ 1) (x : X) {u v : 𝓕.Heights x}
    (hu : ‖u‖ ≤ R) (sol : 𝓕.IsSolution χ flow x u) (j : ∃ y, 𝓕.IsImage χ eF eH x u y ∧ y.2.2 = 0) (hv : ‖v‖ ≤ R) (sol' : 𝓕.IsSolution χ flow x v) (j' : ∃ y, 𝓕.IsImage χ eF eH x v y ∧ y.2.2 = 0) : v = u := by
  obtain ⟨K', r1, Kκ, -, a⟩ := ah x
  have jz {v : 𝓕.Heights x} (h : ∃ y, 𝓕.IsImage χ eF eH x v y ∧ y.2.2 = 0) : (m.𝒜 x v).2.2 = 0 := h.elim fun y h => ((m.image x v y).mp h.1).symm ▸ h.2
  have rd {v : 𝓕.Heights x} (hv : ‖v‖ ≤ R) : (𝓕.G x).ReadsCurvature (𝓕.hF x) (𝓕.hH x) B.pos B.δ c0 (𝓕.𝔯 x) (𝓕.h𝔯 x) χ hα1 flow v (m.𝒜 x v + m.f x v) :=
    (𝓕.G x).readsCurvature (𝓕.reads x) ((m.image x v _).mpr rfl) (m.remainder x v (hv.trans hr))
  have ju {v : 𝓕.Heights x} (hv : ‖v‖ ≤ R) (h : ∃ y, 𝓕.IsImage χ eF eH x v y ∧ y.2.2 = 0) : (m.𝒜 x v + m.f x v).2.2 = 0 := by
    change (m.𝒜 x v).2.2 + (m.f x v).2.2 = 0
    rw [jz h, (m.remainder x v (hv.trans hr)).jumps, add_zero]
  have eq : m.𝒜 x v + m.f x v = m.𝒜 x u + m.f x u := reads_of_projected _ a (rd hv) (SurfaceCharts.initial_of_projected _ (rd hu) sol (ju hu j)) sol' (ju hv j')
  have e : m.𝒜 x (v - u) = m.f x u - m.f x v := by
    rw [map_sub]
    exact sub_eq_sub_iff_add_eq_add.mpr (eq.trans (add_comm _ _))
  have n := m.inv x (m.𝒜 x (v - u))
  rw [ContinuousLinearEquiv.symm_apply_apply, e] at n
  have q := m.quad x u v (hu.trans hr) (hv.trans hr)
  rw [norm_sub_rev u v] at q
  have n0 := norm_nonneg (v - u)
  have q2 : K * ((‖u‖ + ‖v‖) * ‖v - u‖) ≤ K * ((2 * R) * ‖v - u‖) := by gcongr; linarith
  have k : ‖v - u‖ ≤ 1 / 2 * ‖v - u‖ := by
    calc _ ≤ s * (K * ((2 * R) * ‖v - u‖)) := n.trans (mul_le_mul_of_nonneg_left (q.trans q2) hs)
      _ = (4 * s * K * R) / 2 * ‖v - u‖ := by ring
      _ ≤ _ := by gcongr
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (by linarith) n0))

/-- **A solution without jumps is the solution of prop:projected**: it is a global height and it is unique. -/
theorem isGlobalSolution (hs : 0 ≤ s) (hK : 0 ≤ K) (oF : 𝓕.HasOperators χ eF eH s) (rm : 𝓕.HasRemainders flow r K) (ah : 𝓕.AreAdmissible C Λ0 b) {R : ℝ} (hr : R ≤ r) (s2 : 4 * s * K * R ≤ 1) {m e₀ R₀ c : ℝ} (H : GlobalCutConstants m e₀ R₀ c)
    {η : ℝ} {V : Set Phase} (fl : auxiliaryFlow η V flow) (hflow : ContDiffOn ℝ ∞ flow (V ×ˢ ball (0 : ℝ) η)) (hV : ∀ x n : ExteriorAmbient, 1 ≤ ‖x‖ → ‖n‖ = 1 → (x, (Ω x)⁻¹ • n) ∈ V) (hη : R < η) (hle : R ≤ c * B.R) (hα : 0 < (B.α : ℝ)) (x : X)
    (cuts : CutsControlled (T := fun i => (B.sheet (𝓕.m x i)).T) (𝓕.G x) (𝓕.SF x) (𝓕.SH x) B.R eF eH m e₀ R₀) {u : 𝓕.Heights x} (hu : ‖u‖ ≤ R) (sol : 𝓕.IsSolution χ flow x u) (j : ∃ y, 𝓕.IsImage χ eF eH x u y ∧ y.2.2 = 0) :
    IsGlobalSolution (𝓕.G x) flow (𝓕.hF x) (𝓕.hH x) B.pos eF eH χ hα1 (𝓕.D x) R u := by
  obtain ⟨mp⟩ := exists_maps oF rm
  obtain ⟨K', r1, Kκ, -, a⟩ := id (ah x)
  obtain ⟨y, hy⟩ := global_solution H fl hflow hV (𝓕.reads x) hα cuts (fun i => (a i).radii.above) (fun i => (a i).radii.le_one) (fun i p hp => (a i).scale_pos (SheetOperatorData.mem_domain (O := ⟨B.sheet (𝓕.m x i), c0, 𝓕.𝔯 x i, 𝓕.h𝔯 x i⟩) ⟨hp.1, fun j => (hp.2 j).le⟩))
    hη hle (fun v => ⟨mp.𝒜 x v, (mp.image x v _).mpr rfl⟩) ⟨u, ⟨hu, sol, j⟩, fun v hv => solutions_unique hs hK mp ah hr s2 x hu sol j hv.1 hv.2.1 hv.2.2⟩
  have e : y = u := solutions_unique hs hK mp ah hr s2 x hu sol j hy.bound hy.equation hy.jumps
  exact e ▸ hy
end SurfaceFamily


end SteklovLean.Realization.Assembly
