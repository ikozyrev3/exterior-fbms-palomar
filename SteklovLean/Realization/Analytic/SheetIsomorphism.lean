module

public import SteklovLean.Realization.Analytic.EdgeChain
public import SteklovLean.Realization.Analytic.MoveInverse

@[expose] public section

/-! **prop:operator, lem:continuity: the isomorphism of the height spaces of two sheets.** A map of sheets `Φ` that keeps the edge and its normal direction gives the bounded linear map `u ↦ u ∘ Φ`
between the height spaces, with norm at most `C K⁸`. Two such maps that are inverse to each other give an isomorphism. -/
noncomputable section
open scoped NNReal Topology ContDiff
namespace Steklov.Realization.Analytic
open Holder Neck Set Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000
local instance localInstance_b3464ec3_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- The data of a reference sheet that depend on the forces: centres, radii of the annuli, and the matrix. -/
structure SheetMarks (γ β : ℕ) (d : ℝ) where
  tF : Fin γ → Ici (filledDoublingA d)
  θF : Fin γ → ℝ
  θH : Fin β → ℝ
  κ : Fin γ ⊕ Fin β → ℝ
  G : (Fin γ ⊕ Fin β → ℝ) ≃L[ℝ] (Fin γ ⊕ Fin β → ℝ)

/-- The data of the sheets that do not depend on the forces. -/
structure SheetBase (d : ℝ) where
  pole : FilledPole d
  le_half : d ≤ 1 / 2
  R : ℝ
  pos : 0 < R
  α : ℝ≥0
  δ : ℝ

section
variable {γ β : ℕ} {d : ℝ}

/-- The height space of the sheet with the marks `m`. -/
abbrev SheetBase.sheet (B : SheetBase d) (m : SheetMarks γ β d) : SheetHeightData := ⟨⟨γ, β, d, B.pole, B.le_half, m.tF, m.θF, m.θH, m.κ, m.G⟩, B.R, B.pos, B.α, B.δ⟩

/-- **A link between two sheets**: a map of sheets that keeps the edge and its normal, together with the smallness of the holes and lower bounds for the radii. -/
structure SheetLink (B : SheetBase d) (C K : ℝ) (m m' : SheetMarks γ β d) (Φ : ℝ × ℝ → ℝ × ℝ) : Prop where
  exists_map : ∃ (r : ℝ) (f : Fin γ ⊕ Fin β → ℝ), SheetMap B.α C (filledDoublingA d) (filledDoublingT d + 12) r (sheetTau m.tF) (mixAngle m.θF m.θH) (sheetTau m'.tF) (mixAngle m'.θF m'.θH) f Φ ∧
    (∀ j : Fin γ ⊕ Fin β, sheetHole B.R m'.tF j = f j * sheetHole B.R m.tF j) ∧ 1 / K ≤ r ∧ ∀ j : Fin γ ⊕ Fin β, 2 * sheetHole B.R m.tF j ≤ r
  normal : KeepsNormal (filledDoublingA d) Φ
  pieces : SheetPieces (filledDoublingA d) (filledDoublingT d + 12) (sheetTau m.tF) (mixAngle m.θF m.θH) (sheetHole B.R m.tF) m.κ
  pieces' : SheetPieces (filledDoublingA d) (filledDoublingT d + 12) (sheetTau m'.tF) (mixAngle m'.θF m'.θH) (sheetHole B.R m'.tF) m'.κ
  radii : ∀ j, 1 / K ≤ m.κ j
  radii' : ∀ j, 1 / K ≤ m'.κ j
  one_le : 1 ≤ K
  nonneg : 0 ≤ C
  top : 0 ≤ filledDoublingT d + 12
  alpha : 0 < (B.α : ℝ)
  alpha_le : (B.α : ℝ) ≤ 1
  delta : 0 ≤ B.δ
  delta_le : B.δ ≤ 1

/-- The constant of the estimate. -/
def linkConstant (C : ℝ) : ℝ := 26738688000 * 256 * (1024 * 4 * (2 * (C * (217600 * 8))) * 64 + 26738688000 * 256)

namespace SheetLink
variable {B : SheetBase d} {C K : ℝ} {m m' : SheetMarks γ β d} {Φ : ℝ × ℝ → ℝ × ℝ} (L : SheetLink B C K m m' Φ)
include L

theorem constant_nonneg : 0 ≤ linkConstant C * K ^ 8 := by
  have := L.nonneg
  have := L.one_le
  unfold linkConstant
  positivity

/-- The closed sheet goes into the closed sheet. -/
theorem mapsTo : MapsTo Φ (B.sheet m).closed (B.sheet m').closed := by
  obtain ⟨r, f, h, hSh, -, hr⟩ := L.exists_map
  intro p hp
  refine ⟨h.half p hp.1, fun j => ?_⟩
  change sheetHole B.R m'.tF j ≤ holeDist _ _ (Φ p)
  rw [hSh]
  by_contra hcon
  have hf : 0 < f j := by linarith [(h.factor j).1]
  have h1 := (div_lt_iff₀' hf).mpr (not_le.mp hcon)
  have h0 : 0 < sheetHole B.R m.tF j := (B.sheet m).hole_pos j
  have h2 := h.away j _ p (by linarith [hr j]) (h1.trans_le (hp.2 j))
  rw [mul_div_cancel₀ _ hf.ne'] at h2
  exact lt_irrefl _ h2

theorem outside {p : ℝ × ℝ} (hp : (B.sheet m).T.outside B.R p) : (B.sheet m').T.outside B.R (Φ p) := by
  obtain ⟨r, f, h, hSh, -, hr⟩ := L.exists_map
  refine ⟨h.half p hp.1, fun j => ?_⟩
  change sheetHole B.R m'.tF j < holeDist _ _ (Φ p)
  have h0 : 0 < sheetHole B.R m.tF j := (B.sheet m).hole_pos j
  rw [hSh]
  exact h.away j _ p (by linarith [hr j]) (hp.2 j)

/-- **`u ∘ Φ`, set to zero off the sheet, is a height**, and its norm is at most `C K⁸` times the norm of `u`. -/
theorem isHeight_bound {u : ℝ × ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M) (hu : (B.sheet m').IsHeight u) (hb : (B.sheet m').Bound u M) :
    (B.sheet m).IsHeight ((B.sheet m).closed.indicator fun p => u (Φ p)) ∧ (B.sheet m).Bound ((B.sheet m).closed.indicator fun p => u (Φ p)) (linkConstant C * K ^ 8 * M) := by
  obtain ⟨r, f, h, hSh, hKr, hr⟩ := L.exists_map
  have ev {p : ℝ × ℝ} (hp : (B.sheet m').T.outside B.R p) : ∀ᶠ q in 𝓝 p, filledDoublingA d ≤ q.1 → RegularAt (filledDoublingA d) u q := by
    have h1 : ∀ᶠ q in 𝓝 p, ∀ j, sheetHole B.R m'.tF j < holeDist (sheetTau m'.tF j) (mixAngle m'.θF m'.θH j) q :=
      eventually_all.mpr fun j => (continuous_holeDist _ _).continuousAt.eventually (lt_mem_nhds (hp.2 j))
    exact h1.mono fun q hq ha => hu.regular q ⟨ha, hq⟩
  have per (t θ : ℝ) : u (Φ (t, θ + 2 * Real.pi)) = u (Φ (t, θ)) := by
    have := h.periodic (t, θ)
    rw [this, show Φ (t, θ) + (0, 2 * Real.pi) = ((Φ (t, θ)).1, (Φ (t, θ)).2 + 2 * Real.pi) from Prod.ext (add_zero _) rfl, hu.periodic]
  refine ⟨(B.sheet m).isHeight_indicator per (fun p hp => RegularAt.comp_half_plane h.smooth h.half h.left hp.1 (ev (L.outside hp))) fun θ hp => ?_, ?_⟩
  · refine L.normal.neumann h.smooth h.half (ev (L.outside hp)) ?_
    have e : Φ (filledDoublingA d, θ) = (filledDoublingA d, (Φ (filledDoublingA d, θ)).2) := Prod.ext (L.normal.edge θ) rfl
    have ho := L.outside hp
    change (B.sheet m').T.outside B.R (Φ (filledDoublingA d, θ)) at ho
    rw [e] at ho ⊢
    exact hu.neumann _ ho
  · have hs : IsSheetHeight B.α B.δ (filledDoublingA d) (filledDoublingT d + 12) (sheetTau m'.tF) (mixAngle m'.θF m'.θH) (sheetHole B.R m'.tF) m'.κ u M :=
      ⟨fun p hp => (hu.regular p ⟨hp.1.le, hp.2⟩).interior hp.1, hu.periodic, hb⟩
    have hc : ContinuousToEdge (filledDoublingA d) (sheetTau m'.tF) (mixAngle m'.θF m'.θH) (sheetHole B.R m'.tF) u := fun p hp hj => (hu.regular p ⟨hp, hj⟩).value
    have h2 := (h.height L.alpha L.alpha_le L.nonneg hSh hM L.one_le L.top L.delta L.delta_le L.pieces L.pieces' L.radii L.radii' hKr hr hs hc).1.bound
    have P := L.pieces
    exact h2.congr_closed (fun j => by linarith [P.gap j, P.hole_pos j]) (fun j => (P.le_one j).trans_lt (by linarith [Real.pi_gt_three])) P.disjoint (fun j => by linarith [P.top j, P.le_one j]) P.left.le
      fun p hp => indicator_of_mem hp _

/-- **The map `u ↦ u ∘ Φ` of the height spaces.** -/
def pull : (B.sheet m').Space →ₗ[ℝ] (B.sheet m).Space where
  toFun u := (B.sheet m).ofFun ((B.sheet m).closed.indicator fun p => (B.sheet m').toFun u (Φ p)) (M := linkConstant C * K ^ 8 * (‖u‖ + 1)) (mul_nonneg L.constant_nonneg (by positivity))
    (L.isHeight_bound (by positivity) ((B.sheet m').isHeight u) ((B.sheet m').bound_of_lt (lt_add_one ‖u‖))).1
    (L.isHeight_bound (by positivity) ((B.sheet m').isHeight u) ((B.sheet m').bound_of_lt (lt_add_one ‖u‖))).2
  map_add' u v := by
    refine (B.sheet m).toFun_injective (Eq.trans ?_ (map_add (B.sheet m).toFun _ _).symm)
    change ((B.sheet m).closed.indicator fun p => (B.sheet m').toFun (u + v) (Φ p)) = ((B.sheet m).closed.indicator fun p => (B.sheet m').toFun u (Φ p)) + (B.sheet m).closed.indicator fun p => (B.sheet m').toFun v (Φ p)
    rw [map_add, ← indicator_add']
    rfl
  map_smul' k u := by
    refine (B.sheet m).toFun_injective (Eq.trans ?_ (map_smul (B.sheet m).toFun _ _).symm)
    change ((B.sheet m).closed.indicator fun p => (B.sheet m').toFun (k • u) (Φ p)) = k • (B.sheet m).closed.indicator fun p => (B.sheet m').toFun u (Φ p)
    rw [map_smul]
    exact indicator_const_smul _ k _

theorem toFun_pull (u : (B.sheet m').Space) : (B.sheet m).toFun (L.pull u) = (B.sheet m).closed.indicator fun p => (B.sheet m').toFun u (Φ p) := rfl

theorem norm_pull_le (u : (B.sheet m').Space) : ‖L.pull u‖ ≤ linkConstant C * K ^ 8 * ‖u‖ := by
  have hc := L.constant_nonneg
  set c := linkConstant C * K ^ 8
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hM : ‖u‖ < ‖u‖ + ε / (c + 1) := lt_add_of_pos_right _ (by positivity)
  have h0 : 0 ≤ ‖u‖ + ε / (c + 1) := by positivity
  refine ((B.sheet m).norm_le (mul_nonneg hc h0) (L.isHeight_bound h0 ((B.sheet m').isHeight u) ((B.sheet m').bound_of_lt hM)).2).trans ?_
  have h1 : c * (ε / (c + 1)) ≤ ε := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  rw [mul_add]
  linarith

/-- The bounded linear map. -/
def pullCLM : (B.sheet m').Space →L[ℝ] (B.sheet m).Space := L.pull.mkContinuous (linkConstant C * K ^ 8) L.norm_pull_le

theorem norm_pullCLM_le : ‖L.pullCLM‖ ≤ linkConstant C * K ^ 8 := L.pull.mkContinuous_norm_le L.constant_nonneg L.norm_pull_le

/-- Composition with the inverse map. -/
theorem pull_pull {Ψ : ℝ × ℝ → ℝ × ℝ} (L' : SheetLink B C K m' m Ψ) (e : ∀ p, Ψ (Φ p) = p) (u : (B.sheet m).Space) : L.pull (L'.pull u) = u := by
  refine (B.sheet m).toFun_injective (funext fun p => ?_)
  rw [toFun_pull, toFun_pull]
  by_cases hp : p ∈ (B.sheet m).closed
  · rw [indicator_of_mem hp, indicator_of_mem (L.mapsTo hp), e]
  · rw [indicator_of_notMem hp, ((B.sheet m).isHeight u).off p hp]

/-- **The isomorphism of the height spaces.** -/
def equiv {Ψ : ℝ × ℝ → ℝ × ℝ} (L' : SheetLink B C K m' m Ψ) (e : ∀ p, Ψ (Φ p) = p) (e' : ∀ p, Φ (Ψ p) = p) : (B.sheet m').Space ≃L[ℝ] (B.sheet m).Space :=
  ContinuousLinearEquiv.equivOfInverse L.pullCLM L'.pullCLM (fun u => L'.pull_pull L e' u) fun u => L.pull_pull L' e u
end SheetLink

theorem SheetMap.mono {ι : Type*} {α : ℝ≥0} {C C' a S r : ℝ} {τ c τ' c' m : ι → ℝ} {Φ : ℝ × ℝ → ℝ × ℝ} (h : SheetMap α C a S r τ c τ' c' m Φ) (hC : C ≤ C') : SheetMap α C' a S r τ c τ' c' m Φ :=
  { h with comp := fun D E g M hM hE hD hg => (h.comp D E g M hM hE hD hg).mono (mul_le_mul_of_nonneg_right hC hM) }

theorem SheetMap.periodic_int {ι : Type*} {α : ℝ≥0} {C a S r : ℝ} {τ c τ' c' m : ι → ℝ} {Φ : ℝ × ℝ → ℝ × ℝ} (h : SheetMap α C a S r τ c τ' c' m Φ) (p : ℝ × ℝ) (n : ℤ) :
    Φ (p + (0, 2 * Real.pi * n)) = Φ p + (0, 2 * Real.pi * n) := by
  have h1 : Function.Periodic (fun θ => Φ (p.1, θ) - (0, θ)) (2 * Real.pi) := fun θ => by
    have := h.periodic (p.1, θ)
    change Φ (p.1, θ + 2 * Real.pi) = _ at this
    change Φ (p.1, θ + 2 * Real.pi) - (0, θ + 2 * Real.pi) = _
    rw [this]
    ext <;> simp
  have h2 : Φ (p.1, p.2 + n * (2 * Real.pi)) - (0, p.2 + n * (2 * Real.pi)) = Φ p - (0, p.2) := h1.int_mul n p.2
  rw [show p + (0, 2 * Real.pi * n) = (p.1, p.2 + n * (2 * Real.pi)) from Prod.ext (add_zero _) (by change p.2 + 2 * Real.pi * n = _; ring), sub_eq_iff_eq_add.mp h2]
  ext <;> simp
  ring

/-- The angles of the centres may be changed by multiples of `2π`, in the second sheet and in the first. -/
theorem SheetMap.shift_target {ι : Type*} {α : ℝ≥0} {C a S r : ℝ} {τ c τ' c' c'' m : ι → ℝ} {Φ : ℝ × ℝ → ℝ × ℝ} (h : SheetMap α C a S r τ c τ' c' m Φ) (n : ι → ℤ) (e : ∀ j, c'' j = c' j + n j * (2 * Real.pi)) :
    SheetMap α C a S r τ c τ' c'' m Φ :=
  { h with
    away := fun j s p hs hp => by rw [e, holeDist_centre_shift]; exact h.away j s p hs hp
    polar := fun j => by
      obtain ⟨k, hk⟩ := h.polar j
      refine ⟨k - n j, fun z hz => ?_⟩
      rw [hk z hz, e]
      refine Prod.ext rfl ?_
      simp only [centrePolar, Prod.snd_add]
      push_cast
      ring }

theorem SheetMap.shift_source {ι : Type*} {α : ℝ≥0} {C a S r : ℝ} {τ c c'' τ' c' m : ι → ℝ} {Φ : ℝ × ℝ → ℝ × ℝ} (h : SheetMap α C a S r τ c τ' c' m Φ) (n : ι → ℤ) (e : ∀ j, c'' j = c j + n j * (2 * Real.pi)) :
    SheetMap α C a S r τ c'' τ' c' m Φ :=
  { h with
    away := fun j s p hs hp => by rw [e, holeDist_centre_shift] at hp; exact h.away j s p hs hp
    polar := fun j => by
      obtain ⟨k, hk⟩ := h.polar j
      refine ⟨k + n j, fun z hz => ?_⟩
      have h1 : centrePolar (τ j) (c'' j) z = centrePolar (τ j) (c j) z + (0, 2 * Real.pi * n j) := by
        rw [e]
        refine Prod.ext (add_zero _).symm ?_
        simp only [centrePolar, Prod.snd_add]
        ring
      rw [h1, h.periodic_int, hk z hz, add_assoc]
      congr 1
      ext <;> simp
      ring }

/-- `moveMap` keeps the edge and its normal direction, and so does its inverse. -/
theorem MovedSheet.keepsNormal {ι : Type*} [Fintype ι] {a S ρ : ℝ} {τ c : ι → ℝ} {Δ : ι → ℝ × ℝ} {μ : ι → ℝ} (h : MovedSheet a S ρ τ c Δ μ) (hρ : 0 < ρ) (hπ : 2 * ρ < Real.pi) (sΨ : ContDiff ℝ 2 (moveInv ρ τ c Δ μ)) :
    KeepsNormal a (moveMap ρ τ c Δ μ) ∧ KeepsNormal a (moveInv ρ τ c Δ μ) := by
  have h1 : KeepsNormal a (moveMap ρ τ c Δ μ) := ⟨moveMap_edge hρ h.edge, moveMap_normal hρ h.edge hπ⟩
  refine ⟨h1, h1.inverse (contDiff_infty.mp (moveMap_contDiff_point hρ hπ τ c Δ μ) 2) sΨ (fun θ => ?_) h.small.map_inv⟩
  have h2 := h.small.edge_lower hρ h.edge (moveInv ρ τ c Δ μ (a, θ))
  rw [h.small.map_inv, abs_sub_comm] at h2
  change |(moveInv ρ τ c Δ μ (a, θ)).1 - a| ≤ _ at h2
  have h3 : |(moveInv ρ τ c Δ μ (a, θ)).1 - a| = 0 := le_antisymm (by linarith) (abs_nonneg _)
  linarith [abs_eq_zero.mp h3]

/-- **The links for moved marks.** If the marks `m'` arise from `m` by the displacements `Δ`, `μ`, then `moveMap` and its inverse are links between the two sheets, with a constant that depends only on
`α` and `ρ`. Together with `SheetLink.equiv` this is the isomorphism of the height spaces. -/
theorem exists_moved_links {α : ℝ≥0} (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) ≤ 1) {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hπ : 2 * ρ < Real.pi) :
    ∃ C s₀ : ℝ, 0 < s₀ ∧ ∀ {γ β : ℕ} {d K : ℝ} (B : SheetBase d) (m m' : SheetMarks γ β d) (Δ : Fin γ ⊕ Fin β → ℝ × ℝ) (μ : Fin γ ⊕ Fin β → ℝ), B.α = α → 0 ≤ B.δ → B.δ ≤ 1 → 1 ≤ K → 0 ≤ filledDoublingT d + 12 →
      MovedSheet (filledDoublingA d) (filledDoublingT d + 12) ρ (sheetTau m.tF) (mixAngle m.θF m.θH) Δ μ → ∑ j, (‖Δ j‖ + |μ j|) ≤ s₀ →
      (∀ j, sheetTau m'.tF j = sheetTau m.tF j + (Δ j).1) → (∀ j, ((mixAngle m'.θF m'.θH j : ℝ) : Real.Angle) = ((mixAngle m.θF m.θH j + (Δ j).2 : ℝ) : Real.Angle)) → (∀ j : Fin γ ⊕ Fin β, sheetHole B.R m'.tF j = (1 + μ j) * sheetHole B.R m.tF j) →
      SheetPieces (filledDoublingA d) (filledDoublingT d + 12) (sheetTau m.tF) (mixAngle m.θF m.θH) (sheetHole B.R m.tF) m.κ →
      SheetPieces (filledDoublingA d) (filledDoublingT d + 12) (sheetTau m'.tF) (mixAngle m'.θF m'.θH) (sheetHole B.R m'.tF) m'.κ →
      (∀ j, 1 / K ≤ m.κ j) → (∀ j, 1 / K ≤ m'.κ j) → 1 / K ≤ ρ / 2 → (∀ j : Fin γ ⊕ Fin β, 2 * sheetHole B.R m.tF j ≤ ρ) → (∀ j : Fin γ ⊕ Fin β, 2 * sheetHole B.R m'.tF j ≤ ρ / 2) →
        SheetLink B C K m m' (moveMap ρ (sheetTau m.tF) (mixAngle m.θF m.θH) Δ μ) ∧ SheetLink B C K m' m (moveInv ρ (sheetTau m.tF) (mixAngle m.θF m.θH) Δ μ) := by
  obtain ⟨C₁, hC₁, map₁⟩ := exists_moved_sheetMap hα1 hρ hρ1 hπ
  obtain ⟨C₂, s₀, hC₂, hs₀, map₂⟩ := exists_inverse_sheetMap hα1 hρ hρ1 hπ
  refine ⟨C₁ + C₂, s₀, hs₀, fun {γ β d K} B m m' Δ μ hBα hδ hδ1 hK hT h hsum hτ hc hh P P' k k' hKρ hS hS' => ?_⟩
  have eτ : sheetTau m'.tF = fun j => sheetTau m.tF j + (Δ j).1 := funext hτ
  have hn (j) : ∃ n : ℤ, mixAngle m'.θF m'.θH j = mixAngle m.θF m.θH j + (Δ j).2 + n * (2 * Real.pi) := by
    obtain ⟨n, hn⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp (hc j)
    exact ⟨n, by linarith⟩
  choose n hn using hn
  have M₂ := map₂ h hsum
  obtain ⟨n₁, n₂⟩ := h.keepsNormal hρ hπ M₂.smooth
  have hα' : 0 < (B.α : ℝ) := by rw [hBα]; exact hα
  have hα1' : (B.α : ℝ) ≤ 1 := by rw [hBα]; exact hα1
  refine ⟨⟨⟨ρ, fun j => 1 + μ j, ?_, hh, by linarith, hS⟩, n₁, P, P', k, k', hK, by positivity, hT, hα', hα1', hδ, hδ1⟩,
    ⟨⟨ρ / 2, fun j => (1 + μ j)⁻¹, ?_, fun j => ?_, hKρ, hS'⟩, n₂, P', P, k', k, hK, by positivity, hT, hα', hα1', hδ, hδ1⟩⟩
  · rw [eτ, hBα]; exact ((map₁ h).mono (by linarith)).shift_target n hn
  · rw [eτ, hBα]; exact (M₂.mono (by linarith)).shift_source n hn
  · rw [hh, inv_mul_cancel_left₀]
    exact ne_of_gt (lt_of_lt_of_le (by norm_num) (h.factor j).1)
end


end Steklov.Realization.Analytic
