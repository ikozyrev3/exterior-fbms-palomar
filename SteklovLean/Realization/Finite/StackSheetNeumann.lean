module

public import SteklovLean.Realization.Finite.EdgeNeumannSheet

@[expose] public section

/-!
# The free boundary condition on the sheets of a stacking

At the points of the rim outside the marks the field of a sheet has the Robin condition (`stack_sheet_robin`). Hence the
position vector is tangent to the sheet there (`stack_sheet_position`), and the height of the sheet over a half collar
satisfies the Neumann condition (`stack_outer_neumann`). `stack_sheet_size` bounds the fields on the retained parts.
-/

noncomputable section
open Set Filter Metric Topology Function
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace SteklovLean.Realization.Finite.StackOuter
open BridgeScale AnnulusGraph InitialError
local notation "Plane" => ℝ × ℝ
local notation "T₀" => Real.artanh (4/5 : ℝ)

variable {N : ℕ → ℕ} {a : (i : ℕ) → Fin (N i) → Real.Angle} {ell k : ℕ} {ρ : ℝ}

/-- The Robin condition of an interface field at a point of the rim which is not a mark. -/
theorem interface_robin_at (w : (i : ℕ) → Fin (N i) → ℝ) (b φ : ℝ) (i : ℕ)
    (sep : 0 < i ∧ i < ell → ∀ j, (φ : AddCircle (2*Real.pi)) ≠ a i j) :
    stackRobinGerm φ (fun x => b*upsilon (4/5) x.1+stackingInterfaceField ell N a w i x) := by
  by_cases hi : 0 < i ∧ i < ell
  · simp only [stackingInterfaceField,ite_eq_left hi]
    exact stack_native_robin _ _ _ _ (sep hi)
  · simpa [stackingInterfaceField,hi] using
      stack_native_robin (fun j : Empty => j.elim) (fun j => j.elim) b φ (fun j => j.elim)

/-- The one-sided derivative in the Robin condition. -/
theorem _root_.SteklovLean.Realization.Finite.BridgeScale.stackRobinGerm.within {φ : ℝ} {u : stackCylinder → ℝ}
    (h : stackRobinGerm φ u) :
    HasDerivWithinAt (fun t => u (cylinderPoint T₀ (t,φ))) (4/5*u (cylinderPoint T₀ (T₀,φ))) (Ici T₀) T₀ := by
  obtain ⟨F,_,e,d⟩ := h
  have val {t : ℝ} (ht : T₀ ≤ t) (h : ∀ h : stackTime ≤ ((t,φ) : Plane).1, F (t,φ) = u (stackNativePoint (t,φ) h)) :
      u (cylinderPoint T₀ (t,φ)) = F (t,φ) := by
    rw [cylinderPoint_eq (y := (t,φ)) ht]
    exact (h ht).symm
  have e₀ := val (le_refl T₀) e.self_of_nhds
  have line : ContinuousAt (fun t : ℝ => ((t,φ) : Plane)) T₀ := by fun_prop
  rw [e₀]
  refine d.hasDerivWithinAt.congr_of_eventuallyEq ?_ e₀
  filter_upwards [(line.eventually e).filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with t h ht
  exact val ht h

/-- The Robin condition of the field of a sheet at a point of the rim which is not a mark of its interfaces. -/
theorem sheet_robin_at {N : ℕ → ℕ} {a : (i : ℕ) → Fin (N i) → Real.Angle} {ell : ℕ} (w : (i : ℕ) → Fin (N i) → ℝ)
    (α : ℕ → ℝ) (k : ℕ) (φ : ℝ)
    (sep : ∀ i, (i = k-1 ∨ i = k) → 0 < i ∧ i < ell → ∀ j, (φ : AddCircle (2*Real.pi)) ≠ a i j) :
    stackRobinGerm φ (stackingSheetField ell N a w α k) := by
  obtain ⟨F,hF,ef,df⟩ := interface_robin_at (a := a) (ell := ell) w (α k) _ (k-1) (sep _ (.inl rfl))
  obtain ⟨G,hG,eg,dg⟩ := interface_robin_at (a := a) (ell := ell) w 0 _ k (sep _ (.inr rfl))
  refine ⟨fun q => F q-G q,hF.sub hG,?_,(df.sub dg).congr_deriv (by ring)⟩
  filter_upwards [ef,eg] with q h₁ h₂ h
  rw [h₁ h,h₂ h]
  unfold stackingSheetField
  ring

/-- **The Robin condition of the field of a sheet** at the points of the rim outside the shells of the marks. -/
theorem stack_sheet_robin (w : (i : ℕ) → Fin (N i) → ℝ) (α : ℕ → ℝ) (hρ : 0 < ρ) {x : stackCylinder}
    (hx : x ∈ stackBase a ell ρ k) (rim : (x.1 : ℝ) = T₀) :
    stackRobinGerm (cylinderLift x x).2 (stackingSheetField ell N a w α k) := by
  have e := cylinderLift_coe x x
  have sep (i : ℕ) (hik : i = k-1 ∨ i = k) (hi : 0 < i ∧ i < ell) (j : Fin (N i)) :
      ((cylinderLift x x).2 : AddCircle (2*Real.pi)) ≠ a i j := by
    intro h
    have h₁ := hx ⟨⟨⟨i,hi.2⟩,hi.1,hik⟩,j⟩
    have h₂ : x = boundaryCylinderPoint (4/5) (a i j) := e.symm.trans (Prod.ext (Subtype.ext rim) h)
    have h₃ : centreDistance (boundaryCylinderPoint (4/5) (a i j)) x = 0 := by rw [h₂]; exact dist_self _
    change ρ ≤ centreDistance (boundaryCylinderPoint (4/5) (a i j)) x at h₁
    linarith
  exact sheet_robin_at w α k _ sep

/-- **The position vector is tangent to the sheets** at the points of the rim outside the shells of the marks. -/
theorem stack_sheet_position : ∃ ε : ℝ, 0 < ε ∧ ∀ {N : ℕ → ℕ} {a : (i : ℕ) → Fin (N i) → Real.Angle} {ell k : ℕ} {ρ : ℝ}
    (w : (i : ℕ) → Fin (N i) → ℝ) (α : ℕ → ℝ), 0 < ρ → ∀ {x : stackCylinder}, x ∈ stackBase a ell ρ k → (x.1 : ℝ) = T₀ →
      |stackingSheetField ell N a w α k x| < ε →
      ∀ {Φ : Plane → ExteriorAmbient}, sheetExt (stackingSheetField ell N a w α k) (cylinderLift x x) Φ →
        ∃ l : ℝ, 1/4 ≤ l ∧ fderiv ℝ Φ (cylinderLift x x) (1,0) = l • Φ (cylinderLift x x) := by
  obtain ⟨ε,hε,position⟩ := sheet_position
  refine ⟨ε,hε,?_⟩
  intro N a ell k ρ w α hρ x hx rim small Φ hΦ
  have rob := (stack_sheet_robin w α hρ hx rim).within
  have e : cylinderPoint T₀ (T₀,(cylinderLift x x).2) = x := by
    rw [cylinderPoint_eq (y := (T₀,(cylinderLift x x).2)) (le_refl T₀)]
    exact Prod.ext (Subtype.ext rim.symm) (by have h := congrArg Prod.snd (cylinderLift_coe x x); exact h)
  rw [e] at rob
  exact position (by norm_num) (by norm_num) rim small rob (hΦ.smooth.differentiableAt (by norm_num)) hΦ.extends_

/-- **The outer graphs of a half bridge satisfy the Neumann condition** on the edge between the radii `3ρ` and `4ρ`. -/
theorem stack_outer_neumann : ∃ ε : ℝ, 0 < ε ∧ ∀ {N : ℕ → ℕ} {a : (i : ℕ) → Fin (N i) → Real.Angle} {ell k : ℕ} {ρ : ℝ}
    (w : (i : ℕ) → Fin (N i) → ℝ) (α : ℕ → ℝ) {θ : Real.Angle} {b p : ℝ} {g : Plane → stackCylinder} {h : Plane → ℝ},
    stackSheetGraph θ b p ρ (stackingSheetField ell N a w α k) (stackBase a ell ρ k) g h → 0 < ρ → 4*ρ < 1 →
    (∀ x ∈ stackBase a ell ρ k, (x.1 : ℝ) = T₀ → |stackingSheetField ell N a w α k x| < ε ∧
      ∃ Φ, sheetExt (stackingSheetField ell N a w α k) (cylinderLift x x) Φ) →
    ∀ y, 3*ρ < |y| → |y| < 4*ρ → edgeNeumann h y := by
  obtain ⟨ε,hε,framed⟩ := framed_neumann
  refine ⟨ε,hε,?_⟩
  intro N a ell k ρ w α θ b p g h G hρ hρ1 data y y₁ y₂
  have fy : physicalRadiusFlatDisplacement (0,y) = |y| := by
    refine (sq_eq_sq₀ (physicalRadiusFlatDisplacement_nonneg _) (abs_nonneg y)).mp
      ((physicalRadiusFlatDisplacement_sq _).trans ?_)
    simp
  have m : ((0,y) : Plane) ∈ halfAnnulus ρ := ⟨le_refl (0:ℝ),by rw [fy]; exact y₁.le,by rw [fy]; exact y₂.le⟩
  have base := (G.base _ m).1
  have rim : ((g (0,y)).1 : ℝ) = T₀ := by rw [G.rim _ m rfl]; rfl
  obtain ⟨small,Φ,hΦ⟩ := data _ base rim
  have rob := (stack_sheet_robin w α hρ base rim).within
  have e : cylinderPoint T₀ (T₀,(cylinderLift (g (0,y)) (g (0,y))).2) = g (0,y) := by
    rw [cylinderPoint_eq (y := (T₀,(cylinderLift (g (0,y)) (g (0,y))).2)) (le_refl T₀)]
    exact Prod.ext (Subtype.ext rim.symm) (by have h := congrArg Prod.snd (cylinderLift_coe (g (0,y)) (g (0,y))); exact h)
  rw [e] at rob
  exact framed (by norm_num) (by norm_num) (G.framed hρ1) hρ hρ1 y₁ y₂ rim small rob hΦ.smooth hΦ.extends_

/-- The fields of the physical stacking are small on the retained parts, relative to the distance to the origin. -/
theorem stack_sheet_size (n : ℕ → ℕ) (m : ℕ) {κ : ℝ} (hκ : 0 < κ) :
    ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ (v : (i : ℕ) → Fin (n i+1) → Real.Angle) (q : ℝ)
      (z : StackingNormalizedHeightInput n m), 0 < q → q ≤ 1 →
      ‖z.2.2‖ < |Real.log τ| →
      stackingPhysicalNormalizedEndData n m v q τ |Real.log τ| z →
      let α := stackingPhysicalRadialGrowth (m+2) (fun r => q^(r-1))
        (stackingPhysicalHeightOffset n m v z) |Real.log τ|
      let a := stackingPhysicalAngle n m v z
      let u := stackingSheetField (m+2) (stackingHeightSourceCount n) a
        (stackingPhysicalWaist n m v q τ z) α
      ∀ k ∈ Finset.Icc 1 (m+2), ∀ x ∈ stackBase a (m+2) (Real.sqrt τ) k,
        |u k x| ≤ κ*‖annulusCylinderPosition (4/5) x‖ := by
  have h : Tendsto (fun τ : ℝ => τ) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  filter_upwards [stack_physical_small n m hκ,self_mem_nhdsWithin,
    h.eventually_lt_const zero_lt_one,h.eventually_lt_const (Real.exp_pos (-12))]
    with τ small ht ht1 hlog
  change 0 < τ at ht
  intro v q z hq hq1 hs data α a u k hk x hx
  have et := stacking_exp_neg_abs_log τ ht ht1
  have hl : 12 < |Real.log τ| := by
    linarith [(Real.log_lt_iff_lt_exp ht).mpr hlog,neg_le_abs (Real.log τ)]
  have sub := stackBase_retained a ht ht1 hl hx
  have le : τ ≤ Real.exp (-(2*|Real.log τ|/3)) :=
    et.symm.trans_le (Real.exp_le_exp.mpr (by linarith))
  have keep : x ∈ stackRetained (m+2) (stackingHeightSourceCount n) a τ k :=
    ⟨fun hi j => le.trans (sub.1 hi j),fun hi j => le.trans (sub.2 hi j)⟩
  obtain ⟨bm,ba⟩ := stack_physical_bounds hq hq1 ht hs et data
  have := stackSize_pos n m
  exact (stack_relative ht ht1.le (by positivity) bm k (ba k hk) _ keep).2.trans
    (mul_le_mul_of_nonneg_right small (norm_nonneg _))

end SteklovLean.Realization.Finite.StackOuter
