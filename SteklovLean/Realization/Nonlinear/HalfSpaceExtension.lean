module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Tactic

@[expose] public section

/-! **Extension of C² functions across the edge of a half space.** A function which is `C²` on the closed half space `{0 ≤ ℓ}` near a point of the edge agrees there with a function which is `C²` in a full neighbourhood. The
extension is `6 f∘r₁ - 8 f∘r₂ + 3 f∘r₃`, where `r_k` multiplies `ℓ` by `-k`. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Steklov.Realization.Nonlinear
set_option autoImplicit false
variable {V F : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Two Taylor series on closed sets which agree on the intersection are one Taylor series on the union. -/
theorem glue_taylor {A B U : Set V} (hA : IsClosed A) (hB : IsClosed B) (hU : ∀ x ∈ U, x ∈ A ∨ x ∈ B) {n : ℕ} {f g : V → F} {p q : V → FormalMultilinearSeries ℝ V F}
    (hp : HasFTaylorSeriesUpToOn n f p (A ∩ U)) (hq : HasFTaylorSeriesUpToOn n g q (B ∩ U)) (e : ∀ x ∈ A ∩ B ∩ U, ∀ m ≤ n, p x m = q x m) [DecidablePred (· ∈ A)] :
    HasFTaylorSeriesUpToOn n (fun x => if x ∈ A then f x else g x) (fun x => if x ∈ A then p x else q x) U := by
  have eA (m : ℕ) : EqOn (fun x => (if x ∈ A then p x else q x) m) (fun x => p x m) (A ∩ U) := fun x hx => by simp [hx.1]
  have eB (m : ℕ) (hm : m ≤ n) : EqOn (fun x => (if x ∈ A then p x else q x) m) (fun x => q x m) (B ∩ U) := fun x hx => by
    by_cases h : x ∈ A
    · simpa [h] using e x ⟨⟨h, hx.1⟩, hx.2⟩ m hm
    · simp [h]
  have cover : U = A ∩ U ∪ B ∩ U := by
    ext x
    constructor
    · exact fun h => (hU x h).imp (fun a => ⟨a, h⟩) fun a => ⟨a, h⟩
    · rintro (h | h) <;> exact h.2
  have away {A : Set V} (hA : IsClosed A) {x : V} (hx : x ∉ A) : 𝓝[A ∩ U] x = ⊥ := by
    refine Filter.empty_mem_iff_bot.mp ?_
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (hA.isOpen_compl.mem_nhds hx)] with y h1 h2 using h2 h1.1
  constructor
  · intro x hx
    by_cases h : x ∈ A
    · simpa [h] using hp.zero_eq x ⟨h, hx⟩
    · simpa [h] using hq.zero_eq x ⟨(hU x hx).resolve_left h, hx⟩
  · intro m hm x hx
    have hm' : m < n := by exact_mod_cast hm
    have key : ∀ C : Set V, IsClosed C → (x ∈ C → HasFDerivWithinAt (fun x => (if x ∈ A then p x else q x) m) ((if x ∈ A then p x else q x) m.succ).curryLeft (C ∩ U) x) →
        HasFDerivWithinAt (fun x => (if x ∈ A then p x else q x) m) ((if x ∈ A then p x else q x) m.succ).curryLeft (C ∩ U) x := fun C hC h => by
      by_cases hx : x ∈ C
      · exact h hx
      · exact HasFDerivWithinAt.of_notMem_closure fun h' => hx (closure_minimal inter_subset_left hC h')
    have h1 := key A hA fun h => by
      have := (hp.fderivWithin m hm x ⟨h, hx⟩).congr (eA m) (eA m ⟨h, hx⟩)
      simpa [h] using this
    have h2 := key B hB fun h => by
      have := (hq.fderivWithin m hm x ⟨h, hx⟩).congr (eB m hm'.le) (eB m hm'.le ⟨h, hx⟩)
      have e' : (if x ∈ A then p x else q x) m.succ = q x m.succ := eB m.succ hm' ⟨h, hx⟩
      rwa [e']
    have := h1.union h2
    rwa [← cover] at this
  · intro m hm x hx
    have hm' : m ≤ n := by exact_mod_cast hm
    have key : ∀ C : Set V, IsClosed C → (x ∈ C → ContinuousWithinAt (fun x => (if x ∈ A then p x else q x) m) (C ∩ U) x) →
        ContinuousWithinAt (fun x => (if x ∈ A then p x else q x) m) (C ∩ U) x := fun C hC h => by
      by_cases hx : x ∈ C
      · exact h hx
      · unfold ContinuousWithinAt; rw [away hC hx]; exact tendsto_bot
    have h1 := key A hA fun h => ((hp.cont m hm) x ⟨h, hx⟩).congr (eA m) (eA m ⟨h, hx⟩)
    have h2 := key B hB fun h => ((hq.cont m hm) x ⟨h, hx⟩).congr (eB m hm') (eB m hm' ⟨h, hx⟩)
    have := h1.union h2
    rwa [← cover] at this

/-- The map which multiplies `ℓ` by `-k` and fixes the edge. -/
def edgeReflect (ℓ : V →L[ℝ] ℝ) (e : V) (k : ℝ) : V →L[ℝ] V := ContinuousLinearMap.id ℝ V - (1 + k) • ℓ.smulRight e

theorem edgeReflect_apply (ℓ : V →L[ℝ] ℝ) (e : V) (k : ℝ) (x : V) : edgeReflect ℓ e k x = x - ((1 + k) * ℓ x) • e := by simp [edgeReflect, smul_smul]

theorem edgeReflect_edge {ℓ : V →L[ℝ] ℝ} (e : V) (k : ℝ) {x : V} (h : ℓ x = 0) : edgeReflect ℓ e k x = x := by rw [edgeReflect_apply, h]; simp

theorem edgeReflect_value {ℓ : V →L[ℝ] ℝ} {e : V} (he : ℓ e = 1) (k : ℝ) (x : V) : ℓ (edgeReflect ℓ e k x) = -k * ℓ x := by
  rw [edgeReflect_apply, map_sub, map_smul, he, smul_eq_mul]; ring

/-- The jets up to order two of the reflected combination agree at the edge. -/
theorem reflect_jet (ℓ : V →L[ℝ] ℝ) (e : V) (m : ℕ) (hm : m ≤ 2) (B : V [×m]→L[ℝ] F) :
    B = (6 : ℝ) • B.compContinuousLinearMap (fun _ => edgeReflect ℓ e 1) + (-8 : ℝ) • B.compContinuousLinearMap (fun _ => edgeReflect ℓ e 2) + (3 : ℝ) • B.compContinuousLinearMap (fun _ => edgeReflect ℓ e 3) := by
  have one (C : V [×1]→L[ℝ] F) (v : V) (a : ℝ) (w : Fin 0 → V) : C (Fin.cons (v - a • e) w) = C (Fin.cons v w) - a • C (Fin.cons e w) := by
    have := congrArg (fun D : V [×0]→L[ℝ] F => D w) (show C.curryLeft (v - a • e) = C.curryLeft v - a • C.curryLeft e by rw [map_sub, map_smul])
    simpa only [ContinuousMultilinearMap.sub_apply, ContinuousMultilinearMap.smul_apply, ContinuousMultilinearMap.curryLeft_apply] using this
  ext v
  simp only [ContinuousMultilinearMap.add_apply, ContinuousMultilinearMap.smul_apply, ContinuousMultilinearMap.compContinuousLinearMap_apply, edgeReflect_apply]
  interval_cases m
  · have h (w : Fin 0 → V) : w = v := Subsingleton.elim _ _
    rw [h fun i => v i - ((1 + 1) * ℓ (v i)) • e, h fun i => v i - ((1 + 2) * ℓ (v i)) • e, h fun i => v i - ((1 + 3) * ℓ (v i)) • e]
    module
  · have h (a : Fin 1 → V) : a = Fin.cons (a 0) (Fin.elim0 : Fin 0 → V) := by ext i; fin_cases i; rfl
    rw [h fun i => v i - ((1 + 1) * ℓ (v i)) • e, h fun i => v i - ((1 + 2) * ℓ (v i)) • e, h fun i => v i - ((1 + 3) * ℓ (v i)) • e, one, one, one, ← h v]
    module
  · have h (a : Fin 2 → V) : a = Fin.cons (a 0) (Fin.cons (a 1) (Fin.elim0 : Fin 0 → V)) := by ext i; fin_cases i <;> rfl
    have two (x y : V) (a b : ℝ) : B (Fin.cons (x - a • e) (Fin.cons (y - b • e) Fin.elim0)) =
        B (Fin.cons x (Fin.cons y Fin.elim0)) - b • B (Fin.cons x (Fin.cons e Fin.elim0)) - a • B (Fin.cons e (Fin.cons y Fin.elim0)) + (a * b) • B (Fin.cons e (Fin.cons e Fin.elim0)) := by
      have q (z : V) := one (B.curryLeft z) y b Fin.elim0
      simp only [ContinuousMultilinearMap.curryLeft_apply] at q
      have r := congrArg (fun D : V [×1]→L[ℝ] F => D (Fin.cons (y - b • e) Fin.elim0)) (show B.curryLeft (x - a • e) = B.curryLeft x - a • B.curryLeft e by rw [map_sub, map_smul])
      simp only [ContinuousMultilinearMap.sub_apply, ContinuousMultilinearMap.smul_apply, ContinuousMultilinearMap.curryLeft_apply] at r
      rw [r, q, q]
      module
    rw [h fun i => v i - ((1 + 1) * ℓ (v i)) • e, h fun i => v i - ((1 + 2) * ℓ (v i)) • e, h fun i => v i - ((1 + 3) * ℓ (v i)) • e, two, two, two]
    conv_lhs => rw [h v]
    module

theorem contDiffOn_of_taylor {f : V → F} {p : V → FormalMultilinearSeries ℝ V F} {U : Set V} (h : HasFTaylorSeriesUpToOn 2 f p U) : ContDiffOn ℝ 2 f U :=
  HasFTaylorSeriesUpToOn.contDiffOn (n := 2) h

/-- **Extension across the edge of a half space.** -/
theorem half_space_extension {ℓ : V →L[ℝ] ℝ} {e : V} (he : ℓ e = 1) {f : V → F} {x₀ : V} (h0 : ℓ x₀ = 0) (hf : ContDiffWithinAt ℝ 2 f {x | 0 ≤ ℓ x} x₀) :
    ∃ E : V → F, ContDiffAt ℝ 2 E x₀ ∧ ∀ x, 0 ≤ ℓ x → E x = f x := by
  classical
  let A : Set V := {x | 0 ≤ ℓ x}
  let B : Set V := {x | ℓ x ≤ 0}
  have cA : IsClosed A := isClosed_le continuous_const ℓ.continuous
  have cB : IsClosed B := isClosed_le ℓ.continuous continuous_const
  have xA : x₀ ∈ A := h0.ge
  obtain ⟨u, hu, p, hp⟩ := (contDiffWithinAt_nat (n := 2)).mp hf
  rw [insert_eq_of_mem xA] at hu
  obtain ⟨O, oO, xO, sO⟩ := mem_nhdsWithin.mp hu
  let r := edgeReflect ℓ e
  let U : Set V := O ∩ (r 1 ⁻¹' O ∩ (r 2 ⁻¹' O ∩ r 3 ⁻¹' O))
  have oU : IsOpen U := oO.inter ((oO.preimage (r 1).continuous).inter ((oO.preimage (r 2).continuous).inter (oO.preimage (r 3).continuous)))
  have fix (k : ℝ) {x : V} (h : ℓ x = 0) : r k x = x := edgeReflect_edge e k h
  have xU : x₀ ∈ U := ⟨xO, by simpa only [mem_preimage, fix _ h0] using xO, by simpa only [mem_preimage, fix _ h0] using xO, by simpa only [mem_preimage, fix _ h0] using xO⟩
  have pA : HasFTaylorSeriesUpToOn ((2 : ℕ) : ℕ∞ω) f p (A ∩ U) := hp.mono fun x hx => sO ⟨hx.2.1, hx.1⟩
  have back {k : ℝ} (hk : 0 ≤ k) (sub : U ⊆ r k ⁻¹' O) := (hp.compContinuousLinearMap (r k)).mono (show B ∩ U ⊆ r k ⁻¹' u from fun x hx => sO ⟨sub hx.2, by
    change 0 ≤ ℓ (edgeReflect ℓ e k x)
    rw [edgeReflect_value he]
    have : ℓ x ≤ 0 := hx.1
    nlinarith⟩)
  have b1 := back (k := 1) (by norm_num) fun x hx => hx.2.1
  have b2 := back (k := 2) (by norm_num) fun x hx => hx.2.2.1
  have b3 := back (k := 3) (by norm_num) fun x hx => hx.2.2.2
  have sc (a : ℝ) {g : V → F} {q : V → FormalMultilinearSeries ℝ V F} (h : HasFTaylorSeriesUpToOn ((2 : ℕ) : ℕ∞ω) g q (B ∩ U)) := h.continuousLinearMap_comp (a • ContinuousLinearMap.id ℝ F)
  have pB := ((sc 6 b1).add (sc (-8) b2)).add (sc 3 b3)
  have G := glue_taylor (n := 2) cA cB (fun x _ => le_total 0 (ℓ x)) pA pB fun x hx m hm => by
    have hx0 : ℓ x = 0 := le_antisymm hx.1.2 hx.1.1
    refine (reflect_jet ℓ e m hm (p x m)).trans ?_
    have q (k : ℝ) : p (r k x) = p x := by rw [fix k hx0]
    change _ = ((6 : ℝ) • ContinuousLinearMap.id ℝ F).compContinuousMultilinearMap ((p (r 1 x) m).compContinuousLinearMap fun _ => r 1) +
      ((-8 : ℝ) • ContinuousLinearMap.id ℝ F).compContinuousMultilinearMap ((p (r 2 x) m).compContinuousLinearMap fun _ => r 2) +
      ((3 : ℝ) • ContinuousLinearMap.id ℝ F).compContinuousMultilinearMap ((p (r 3 x) m).compContinuousLinearMap fun _ => r 3)
    rw [q, q, q]
    ext v
    rfl
  refine ⟨_, ContDiffOn.contDiffAt (contDiffOn_of_taylor G) (oU.mem_nhds xU), fun x hx => ite_eq_left hx⟩


end Steklov.Realization.Nonlinear
