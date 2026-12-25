module

public import SteklovLean.Realization.Finite.ArticleStackingCuts
public import SteklovLean.Realization.Finite.WallSource

@[expose] public section

/-!
# Curvature of the outer sheets of the stacking

The native sheet field `f_k` of the stacking is, in the plane and away from its marks, the field
`b υ + ∑ wⱼ P(t,θ-vⱼ)` whose graph is estimated in `WallSource`.
-/

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite.StackOuter
open AnnulusGraph ScaledHolder StripJacobi BridgeScale
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
local notation "Plane" => ℝ × ℝ
local notation "T₀" => Real.artanh (4/5 : ℝ)

variable {ell : ℕ} {n : ℕ → ℕ} {k : ℕ}

/-- The marks of the sheet `k`, lifted to the plane. -/
def markAngle (angle : (i : ℕ) → Fin (n i) → Real.Angle) (j : stackMarks ell n k) : ℝ :=
  (angle j.1.val.val j.2).toReal

/-- The weights of the sheet `k`: `+` at the interface below, `-` at the interface above. -/
def markWeight (waist : (i : ℕ) → Fin (n i) → ℝ) (j : stackMarks ell n k) : ℝ :=
  (if j.1.val.val = k then -1 else 1)*waist j.1.val.val j.2

theorem mark_sum (g : (i : ℕ) → Fin (n i) → ℝ) :
    ∑ j : stackMarks ell n k, (if j.1.val.val = k then -1 else 1)*g j.1.val.val j.2 =
      (if 0 < k-1 ∧ k-1 < ell then ∑ j, g (k-1) j else 0)-
        (if 0 < k ∧ k < ell then ∑ j, g k j else 0) := by
  classical
  let G : ℕ → ℝ := fun i => ∑ j, g i j
  let H : ℕ → ℝ := fun i => if 0 < i ∧ (i = k-1 ∨ i = k) then (if i = k then -1 else 1)*G i else 0
  have h₁ : ∑ j : stackMarks ell n k, (if j.1.val.val = k then -1 else 1)*g j.1.val.val j.2 =
      ∑ i ∈ Finset.range ell, H i := by
    rw [Fintype.sum_sigma,← Fin.sum_univ_eq_sum_range]
    simp only [H]
    rw [← Finset.sum_filter,Finset.sum_subtype (p := fun i : Fin ell =>
      0 < i.val ∧ (i.val = k-1 ∨ i.val = k)) _ (by simp)]
    exact Finset.sum_congr rfl fun i _ => by simp only [G]; rw [Finset.mul_sum]
  have h₂ (i : ℕ) : H i = (if i = k-1 then (if 0 < k-1 then G (k-1) else 0) else 0)-
      (if i = k then (if 0 < k then G k else 0) else 0) := by
    simp only [H]
    by_cases a : i = k
    · subst a
      by_cases b : 0 < i
      · have : i ≠ i-1 := by omega
        simp [b,this]
      · have : i = 0 := by omega
        subst this; simp
    · by_cases b : i = k-1
      · subst b
        by_cases c : 0 < k-1
        · simp [c,a]
        · simp [c,a]
      · simp [a,b]
  rw [h₁,Finset.sum_congr rfl fun i _ => h₂ i,Finset.sum_sub_distrib,Finset.sum_ite_eq',
    Finset.sum_ite_eq']
  simp only [Finset.mem_range,G]
  congr 1 <;> split_ifs <;> first | rfl | omega

/-- The native sheet field in the plane. -/
theorem sheet_wallField (angle : (i : ℕ) → Fin (n i) → Real.Angle) (waist : (i : ℕ) → Fin (n i) → ℝ)
    (β : ℕ → ℝ) {δ : ℝ} (hd : 0 < δ) {x : Plane}
    (hx : x ∈ wallRegion (markAngle (ell := ell) (k := k) angle) δ) :
    stackingSheetField ell n angle waist β k (⟨x.1,hx.1⟩,(x.2 : AddCircle (2*Real.pi))) =
      wallField (β k) (markAngle (ell := ell) (k := k) angle) (markWeight waist) x := by
  let q : stackCylinder := (⟨x.1,hx.1⟩,(x.2 : AddCircle (2*Real.pi)))
  let g : (i : ℕ) → Fin (n i) → ℝ :=
    fun i j => waist i j*boundaryCylinderPoleFieldExtension (4/5) (angle i j) q
  have h := mark_sum (ell := ell) (k := k) g
  have e (j : stackMarks ell n k) : wallKernel (x.1,-markAngle angle j+x.2) =
      boundaryCylinderPoleFieldExtension (4/5) (angle j.1.val.val j.2) q := by
    rw [kernel_native hx.1 hd (hx.2 j) (angle j.1.val.val j.2),boundaryCylinderPolePullback,
      dite_eq_left (show T₀ ≤ x.1 from hx.1)]
    congr 1
    refine Prod.ext rfl ?_
    change (angle j.1.val.val j.2 : Real.Angle)+((-markAngle angle j+x.2 : ℝ) : Real.Angle) =
      ((x.2 : ℝ) : Real.Angle)
    rw [Real.Angle.coe_add,Real.Angle.coe_neg,markAngle,Real.Angle.coe_toReal]
    abel
  unfold stackingSheetField wallField stackingInterfaceField
  have h' : ∑ j : stackMarks ell n k, markWeight waist j*wallKernel (x.1,-markAngle angle j+x.2) =
      ∑ j : stackMarks ell n k, (if j.1.val.val = k then -1 else 1)*g j.1.val.val j.2 :=
    Finset.sum_congr rfl fun j _ => by rw [e]; unfold markWeight; ring
  rw [h',h]
  change β k*upsilon (4/5) x.1+_-_ = _
  ring

/-- The outer sheet of the pregluing is the auxiliary graph of the planar field. -/
theorem outerSheet_planar (u : stackCylinder → ℝ) (f : Plane → ℝ) (x : Plane) (hx : T₀ ≤ x.1)
    (h : u (⟨x.1,hx⟩,(x.2 : AddCircle (2*Real.pi))) = f x) :
    outerSheet (4/5) u (⟨x.1,hx⟩,(x.2 : AddCircle (2*Real.pi))) = auxSheet (4/5) f x := by
  change endpoint (_,_) = endpoint (_,_)
  rw [h]
  have e₁ := annulusCylinderPosition_coe (4/5) ⟨x.1,hx⟩ x.2
  have e₂ := articleAnnulusCylinderNormal_coe (c := 4/5) ⟨x.1,hx⟩ x.2
  unfold normalPhase
  rw [← e₁,← e₂]
  rfl

theorem mark_mass (waist : (i : ℕ) → Fin (n i) → ℝ) {A : ℝ}
    (h : ∀ j : stackMarks ell n k, |waist j.1.val.val j.2| ≤ A) :
    ∑ j : stackMarks ell n k, |markWeight waist j| ≤ Fintype.card (stackMarks ell n k)*A := by
  have : ∀ j ∈ (Finset.univ : Finset (stackMarks ell n k)), |markWeight waist j| ≤ A := by
    intro j _
    refine le_trans (le_of_eq ?_) (h j)
    unfold markWeight
    rw [abs_mul]
    split_ifs <;> simp
  simpa using Finset.sum_le_card_nsmul _ _ _ this

/-- The auxiliary graph of `f` has normalized curvature at most `B` in the scaled `C^{0,α}` norm, on all
patches of size `r ≥ √(κτ)` at distance at least `r` from the poles `v`, where `|X| ≤ 4`. -/
def wallBound {J : Type} (α ρ κ τ B : ℝ) (v : J → ℝ) (f : Plane → ℝ) : Prop :=
  ∀ r : ℝ, 0 < r → r ≤ 1/2 → κ*τ ≤ r^2 → ∀ S T : Set Plane, IsOpen S → Convex ℝ S →
    (∀ x ∈ S, ∀ y ∈ S, dist x y ≤ 2*r) → (∀ x ∈ S, ∀ y ∈ S, dist x y ≤ ρ) →
    S ⊆ wallRegion v r → T ⊆ closure S → T ⊆ wallRegion v r →
    (∀ x ∈ T, ‖annulusPosition (4/5) x.1 x.2‖ ≤ 4) →
    (∀ x ∈ T, (∀ q, ExpEndpoint (annulusPosition (4/5) x.1 x.2) (annulusNormal x.1 x.2) (f x) q ↔
        auxSheet (4/5) f x = q) ∧ ContDiffAt ℝ 2 (auxSheet (4/5) f) x ∧
      0 < detJet (jet (referenceNormal (4/5) f x.1 x.2) (auxSheet (4/5) f) x.1 x.2 r) ∧
      0 < inner ℝ (oriented (jet (referenceNormal (4/5) f x.1 x.2) (auxSheet (4/5) f) x.1 x.2 r))
        (referenceNormal (4/5) f x.1 x.2)) ∧
    (∀ x ∈ T, ∀ y ∈ T, dist x y/32 ≤ ‖auxSheet (4/5) f x-auxSheet (4/5) f y‖ ∧
          ‖auxSheet (4/5) f x-auxSheet (4/5) f y‖ ≤ 13*dist x y) ∧
    MemScaledHolder T 0 α r (fun x => auxSource (4/5) f x.1 x.2 r) ∧
    scaledHolderNorm T 0 α r (fun x => auxSource (4/5) f x.1 x.2 r) ≤ B

/-- The auxiliary graph of `f` has normalized curvature at most `B` with the weight `e^{δt}`, on unit
patches of the end where `|X| ≥ 4`; there it is the Euclidean normal graph. -/
def endBound (α δ B : ℝ) (f : Plane → ℝ) : Prop :=
  ∀ t θ : ℝ, T₀+2 ≤ t → ∀ S T : Set Plane, IsOpen S → Convex ℝ S → S ⊆ ball (t,θ) 1 →
    T ⊆ closure S → (∀ x ∈ T, 4 ≤ ‖annulusPosition (4/5) x.1 x.2‖) →
    (∀ x ∈ T, (∀ q, ExpEndpoint (annulusPosition (4/5) x.1 x.2) (annulusNormal x.1 x.2)
      (f x) q ↔ sheet (4/5) f x = q) ∧ auxSheet (4/5) f =ᶠ[𝓝 x] sheet (4/5) f) ∧
    MemScaledHolder T 0 α 1 (weightedAux δ (4/5) f) ∧
    scaledHolderNorm T 0 α 1 (weightedAux δ (4/5) f) ≤ B

theorem wall_bound {α L κ : ℝ} (ha : 0 < α) (ha1 : α < 1) (hL : 0 < L) (hκ : 0 < κ) (hκ1 : κ ≤ 1) :
    ∃ ρ C : ℝ, 0 < ρ ∧ 0 < C ∧ ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ {J : Type} [Fintype J] (b : ℝ) (v w : J → ℝ),
      |b| ≤ L*(τ*|Real.log τ|) → ∑ j, |w j| ≤ L*τ →
      wallBound α ρ κ τ (C*(τ^2*|Real.log τ|^6)) v (wallField b v w) := by
  obtain ⟨ρ,C,hρ,hC,main⟩ := wall_source ha ha1 (show 0 < L/κ by positivity)
  refine ⟨ρ,C*64,hρ,by positivity,?_⟩
  have lim : Tendsto (fun τ : ℝ => κ*τ) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · have : Tendsto (fun τ : ℝ => κ*τ) (𝓝 0) (𝓝 (κ*0)) := tendsto_id.const_mul κ
      rw [mul_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with τ h
      exact mul_pos hκ h
  filter_upwards [lim.eventually main,self_mem_nhdsWithin,
    Real.tendsto_log_nhdsGT_zero.eventually_le_atBot (Real.log κ)] with τ main ht hl
  change 0 < τ at ht
  have lκ := Real.log_nonpos hκ.le hκ1
  have e : |Real.log (κ*τ)| = |Real.log κ|+|Real.log τ| := by
    rw [Real.log_mul hκ.ne' ht.ne',abs_of_nonpos (by linarith),abs_of_nonpos lκ,
      abs_of_nonpos (by linarith)]
    ring
  have l₁ : |Real.log κ| ≤ |Real.log τ| := by
    rw [abs_of_nonpos lκ,abs_of_nonpos (by linarith)]; linarith
  have l₂ : |Real.log τ| ≤ |Real.log (κ*τ)| := by rw [e]; linarith [abs_nonneg (Real.log κ)]
  have l₃ : |Real.log (κ*τ)| ≤ 2*|Real.log τ| := by rw [e]; linarith
  intro J _ b v w hb hw r hr hr2 hτ S T ho hv hd hdρ hS hT hTr hp
  obtain ⟨h₁,h₀,h₂,h₃⟩ := main b v w (hb.trans (by
      rw [show L/κ*(κ*τ*|Real.log (κ*τ)|) = L*(τ*|Real.log (κ*τ)|) by field_simp]
      gcongr)) (hw.trans (le_of_eq (by field_simp))) r hr hr2 hτ S T ho hv hd hdρ hS hT hTr hp
  refine ⟨h₁,h₀,h₂,h₃.trans ?_⟩
  have h₄ : (κ*τ)^2 ≤ τ^2 := pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_left ht.le hκ1) 2
  have h₅ := pow_le_pow_left₀ (abs_nonneg _) l₃ 6
  calc C*((κ*τ)^2*|Real.log (κ*τ)|^6) ≤ C*(τ^2*(2*|Real.log τ|)^6) := by gcongr
    _ = _ := by ring

theorem end_bound {α δ L : ℝ} (hδ : δ < 1) (ha : 0 < α) (ha1 : α < 1) (hL : 0 < L) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ {J : Type} [Fintype J] (b : ℝ) (v w : J → ℝ),
      |b| ≤ L*(τ*|Real.log τ|) → ∑ j, |w j| ≤ L*τ →
      endBound α δ (C*(τ^2*|Real.log τ|^2)) (wallField b v w) := by
  obtain ⟨C,hC,main⟩ := wall_end hδ ha ha1 hL
  exact ⟨C,hC,main.mono fun τ h J _ b v w hb hw t θ ht S T ho hv hS hT hf =>
    h b v w hb hw t θ ht S T ho hv hS hT hf⟩

/-- The coefficients of the sheet fields: the growth is at most `L τ|log τ|`, the sum of the weights at most `L τ`. -/
theorem stacking_field_mass (n : ℕ → ℕ) (m : ℕ) : ∃ L : ℝ, 0 < L ∧ ∀ᶠ τ : ℝ in 𝓝[>] 0,
      ∀ (v : (i : ℕ) → Fin (n i+1) → Real.Angle) (q : ℝ) (z : StackingNormalizedHeightInput n m),
        0 < q → q ≤ 1 → ‖z.2.2‖ < |Real.log τ| →
        stackingPhysicalNormalizedEndData n m v q τ |Real.log τ| z →
        let β := stackingPhysicalRadialGrowth (m+2) (fun r => q^(r-1))
          (stackingPhysicalHeightOffset n m v z) |Real.log τ|
        let s := stackingPhysicalWaist n m v q τ z
        ∀ k ∈ Finset.Icc 1 (m+2), |β k| ≤ L*(τ*|Real.log τ|) ∧
          ∑ j, |markWeight (ell := m+2) (k := k) s j| ≤ L*τ := by
  let K := ∑ k ∈ Finset.Icc 1 (m+2), (Fintype.card (stackMarks (m+2) (stackingHeightSourceCount n) k) : ℝ)
  have hK : 0 ≤ K := Finset.sum_nonneg fun _ _ => by positivity
  let L := 8*((m+2 : ℕ) : ℝ)+K*(stackSize n m*Real.exp 1)
  have hN := stackSize_pos n m
  have hL : 0 < L := by unfold L; positivity
  refine ⟨L,hL,?_⟩
  filter_upwards [self_mem_nhdsWithin,
    Real.tendsto_log_nhdsGT_zero.eventually_le_atBot (-1)] with τ ht hl
  change 0 < τ at ht
  intro v q z hq hq1 hz data β s k hk
  have l1 : 1 ≤ |Real.log τ| := by rw [abs_of_nonpos (by linarith)]; linarith
  have et : Real.exp (-|Real.log τ|) = τ := by
    rw [abs_of_nonpos (by linarith),neg_neg,Real.exp_log ht]
  obtain ⟨mass,growth⟩ := stack_physical_bounds hq hq1 ht hz et data
  have hb : |β k| ≤ L*(τ*|Real.log τ|) := by
    refine (growth k hk).trans ?_
    have : 0 ≤ K*(stackSize n m*Real.exp 1)*(τ*|Real.log τ|) := by positivity
    simp only [L]; linarith
  have hw : ∑ j, |markWeight (ell := m+2) (k := k) s j| ≤ L*τ := by
    refine (mark_mass s (A := stackSize n m*(τ*Real.exp 1)) fun j => ?_).trans ?_
    · refine le_trans ?_ (mass j.1.val.val ⟨j.1.2.1,j.1.val.2⟩)
      exact Finset.single_le_sum (f := fun l => |s j.1.val.val l|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ j.2)
    · have h : (Fintype.card (stackMarks (m+2) (stackingHeightSourceCount n) k) : ℝ) ≤ K :=
        Finset.single_le_sum (f := fun k =>
          (Fintype.card (stackMarks (m+2) (stackingHeightSourceCount n) k) : ℝ))
          (fun _ _ => by positivity) hk
      have h' := mul_le_mul_of_nonneg_right h
        (by positivity : 0 ≤ stackSize n m*(τ*Real.exp 1))
      have : 0 ≤ 8*((m+2 : ℕ) : ℝ)*τ := by positivity
      simp only [L]; linarith
  exact ⟨hb,hw⟩

/-- **The outer sheets of the stacking.** For the constructed waists, angles and radial growths, every
sheet field is in the plane a field `f` with poles at the marks of the sheet, and its auxiliary graph has
normalized curvature at most `C τ²|log τ|⁶`: near the wall on patches of size `r ≥ √(κτ)` at distance
at least `r` from the marks, and on the ends with the weight `e^{δt}`. -/
theorem stacking_sheets (n : ℕ → ℕ) (m : ℕ) {α δ κ : ℝ} (hδ : δ < 1) (ha : 0 < α) (ha1 : α < 1)
    (hκ : 0 < κ) (hκ1 : κ ≤ 1) :
    ∃ ρ C : ℝ, 0 < ρ ∧ 0 < C ∧ ∀ᶠ τ : ℝ in 𝓝[>] 0,
      ∀ (v : (i : ℕ) → Fin (n i+1) → Real.Angle) (q : ℝ) (z : StackingNormalizedHeightInput n m),
        0 < q → q ≤ 1 → ‖z.2.2‖ < |Real.log τ| →
        stackingPhysicalNormalizedEndData n m v q τ |Real.log τ| z →
        let β := stackingPhysicalRadialGrowth (m+2) (fun r => q^(r-1))
          (stackingPhysicalHeightOffset n m v z) |Real.log τ|
        let a := stackingPhysicalAngle n m v z
        let s := stackingPhysicalWaist n m v q τ z
        ∀ k ∈ Finset.Icc 1 (m+2),
          let u := stackingSheetField (m+2) (stackingHeightSourceCount n) a s β k
          let marks := markAngle (ell := m+2) (k := k) a
          let f := wallField (β k) marks (markWeight s)
          (∀ r : ℝ, 0 < r → ∀ (x : Plane) (hx : x ∈ wallRegion marks r),
            u (⟨x.1,hx.1⟩,(x.2 : AddCircle (2*Real.pi))) = f x) ∧
          wallBound α ρ κ τ (C*(τ^2*|Real.log τ|^6)) marks f ∧
          endBound α δ (C*(τ^2*|Real.log τ|^6)) f ∧
          ∀ x : Plane, T₀+1 ≤ x.1 → |f x*curvature (4/5) x.1| ≤ 1/2 := by
  obtain ⟨L,hL,mass⟩ := stacking_field_mass n m
  obtain ⟨ρ,C₁,hρ,hC₁,h₁⟩ := wall_bound ha ha1 hL hκ hκ1
  obtain ⟨C₂,hC₂,h₂⟩ := end_bound hδ ha ha1 hL
  refine ⟨ρ,C₁+C₂,hρ,by positivity,?_⟩
  filter_upwards [h₁,h₂,wall_small hL,mass,self_mem_nhdsWithin,
    Real.tendsto_log_nhdsGT_zero.eventually_le_atBot (-1)] with τ h₁ h₂ h₃ mass ht hl
  change 0 < τ at ht
  intro v q z hq hq1 hz data β a s k hk u marks f
  have l1 : 1 ≤ |Real.log τ| := by rw [abs_of_nonpos (by linarith)]; linarith
  obtain ⟨hb,hw⟩ := mass v q z hq hq1 hz data k hk
  have p₆ : |Real.log τ|^2 ≤ |Real.log τ|^6 := pow_le_pow_right₀ l1 (by norm_num)
  refine ⟨fun r hr x hx => sheet_wallField a s β hr hx,?_,?_,h₃ (β k) marks (markWeight s) hb hw⟩
  · intro r hr hr2 hτ S T ho hv hd hdρ hS hT hTr hp
    obtain ⟨g₁,g₀,g₂,g₃⟩ := h₁ (β k) marks (markWeight s) hb hw r hr hr2 hτ S T ho hv hd hdρ hS hT hTr hp
    exact ⟨g₁,g₀,g₂,g₃.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))⟩
  · intro t θ ht' S T ho hv hS hT hf
    obtain ⟨g₁,g₂,g₃⟩ := h₂ (β k) marks (markWeight s) hb hw t θ ht' S T ho hv hS hT hf
    refine ⟨g₁,g₂,g₃.trans ?_⟩
    calc C₂*(τ^2*|Real.log τ|^2) ≤ C₂*(τ^2*|Real.log τ|^6) := by gcongr
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)

end SteklovLean.Realization.Finite.StackOuter
