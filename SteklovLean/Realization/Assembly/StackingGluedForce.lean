module

public import SteklovLean.Realization.Analytic.GluedNonzero
public import SteklovLean.Realization.Assembly.StackingChartForce

@[expose] public section

/-! # The sheets of the stackings with their collars are locally one function of continuous data

`stackVector`: the data of all plateaus and all sheets. `stacking_sheet_family`: for every continuous family of phases and heights the chart
`stackChart` of a sheet is, outside the holes and up to the edge, locally one function of `stackVector` and the point, and it does not meet the origin. -/
noncomputable section
open Set Metric Filter Topology Function
open scoped ContDiff
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.AnnulusGraph
open SteklovLean.Realization.Finite.BridgeScale hiding markCoord
open SteklovLean.Realization.Finite.InitialError SteklovLean.Realization.Finite.StackOuter
namespace SteklovLean.Realization.Assembly
open Steklov.Realization.Analytic Steklov.Realization.Analytic.Collar
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
variable {n : ℕ → ℕ} {m : ℕ}

local notation "Pl" => ℝ × ℝ
local notation "T₀" => Real.artanh (4 / 5 : ℝ)

/-- **The heights are small relative to the distance to the origin** outside the holes. -/
theorem stack_outer_bound (n : ℕ → ℕ) (m : ℕ) {η : ℝ} (hη : 0 < η) : ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ (v : (i : ℕ) → Fin (n i + 1) → Real.Angle) (q d : ℝ) (z : StackingNormalizedHeightInput n m), 0 < q → q ≤ 1 → goodHeights v q τ d z →
    ∀ k ∈ Finset.Icc 1 (m + 2), ∀ p : Pl, T₀ ≤ p.1 → (∀ l : stackMarks (m + 2) (stackingHeightSourceCount n) k, 5 / 2 * Real.sqrt τ ≤ ‖markCoord (markAngle (stackingPhysicalAngle n m v z) l) p‖) →
      |heightSheets v q τ z k (StackOuter.cylinderPoint T₀ p)| ≤ η * ‖annulusPosition (4 / 5) p.1 p.2‖ := by
  filter_upwards [stack_physical_small n m hη, root_log_small one_pos, self_mem_nhdsWithin, (eventually_lt_nhds (one_pos : (0 : ℝ) < 1)).filter_mono nhdsWithin_le_nhds] with τ b sml ht ht1
  change 0 < τ at ht
  intro v q d z hq hq1 good k hk p hp far
  obtain ⟨g1, -, g3⟩ := good
  have s0 := Real.sqrt_pos.mpr ht
  have s1 : τ ≤ Real.sqrt τ := by nlinarith [Real.mul_self_sqrt ht.le, sml.1]
  obtain ⟨bm, ba⟩ := stack_physical_bounds hq hq1 ht g1 (stacking_exp_neg_abs_log τ ht ht1) g3
  have := stackSize_pos n m
  have away (i : ℕ) (hi : i = k - 1 ∨ i = k) : stackAway (m + 2) (stackingHeightSourceCount n) (stackingPhysicalAngle n m v z) τ i (StackOuter.cylinderPoint T₀ p) := fun h j => by
    have h1 := far ⟨⟨⟨i, h.2⟩, h.1, hi⟩, j⟩
    rw [norm_markCoord] at h1
    have h2 := holeDist_le_chord (boundaryCylinderPoint (4 / 5) (stackingPhysicalAngle n m v z i j)) (t := T₀) (θ := (stackingPhysicalAngle n m v z i j).toReal) rfl (Real.Angle.coe_toReal _) hp
    change 5 / 2 * Real.sqrt τ ≤ 4 / 5 * holeDist T₀ (stackingPhysicalAngle n m v z i j).toReal p at h1
    linarith
  have h := (stack_relative ht ht1.le (by positivity) bm k (ba k hk) (StackOuter.cylinderPoint T₀ p) ⟨away _ (.inl rfl), away _ (.inr rfl)⟩).2
  rw [show annulusCylinderPosition (4 / 5) (StackOuter.cylinderPoint T₀ p) = annulusPosition (4 / 5) p.1 p.2 by rw [StackOuter.cylinderPoint_eq hp]; exact annulusCylinderPosition_coe _ ⟨p.1, hp⟩ p.2] at h
  exact h.trans (mul_le_mul_of_nonneg_right b (norm_nonneg _))

/-- The coordinate of a mark depends only on the class of the angle. -/
theorem markCoord_toReal (φ : ℝ) (q : Pl) : markCoord ((φ : Real.Angle).toReal) q = markCoord φ q := by
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp (Real.Angle.coe_toReal (φ : Real.Angle))
  unfold markCoord
  rw [show q.2 - (φ : Real.Angle).toReal = q.2 - φ + 2 * Real.pi * ((-k : ℤ) : ℝ) by push_cast; linarith, wrap_add_int]

/-- The coordinate of a mark near a point, as a smooth function of the lifted angle. -/
def nearCoord (φ₀ : ℝ) (q₀ : Pl) (y : ℝ × Pl) : ℂ := ⟨4 / 5 * (y.2.1 - T₀), 4 / 5 * (wrap (q₀.2 - φ₀) + ((y.2.2 - y.1) - (q₀.2 - φ₀)))⟩

theorem nearCoord_contDiff (φ₀ : ℝ) (q₀ : Pl) : ContDiff ℝ ∞ (nearCoord φ₀ q₀) := by
  have h : nearCoord φ₀ q₀ = fun y => Complex.equivRealProdCLM.symm (4 / 5 * (y.2.1 - T₀), 4 / 5 * (wrap (q₀.2 - φ₀) + ((y.2.2 - y.1) - (q₀.2 - φ₀)))) := by
    funext y
    exact (Complex.equivRealProdCLM.symm_apply_apply (nearCoord φ₀ q₀ y)).symm
  rw [h]
  exact Complex.equivRealProdCLM.symm.contDiff.comp (by fun_prop)

theorem nearCoord_eq {φ₀ : ℝ} {q₀ : Pl} (h : ‖markCoord φ₀ q₀‖ < 2) : ∀ᶠ y in 𝓝 (φ₀, q₀), markCoord y.1 y.2 = nearCoord φ₀ q₀ y := by
  have w : |wrap (q₀.2 - φ₀)| < Real.pi := by
    have h1 := Complex.abs_im_le_norm (markCoord φ₀ q₀)
    change |4 / 5 * wrap (q₀.2 - φ₀)| ≤ _ at h1
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4 / 5)] at h1
    linarith [Real.pi_gt_three]
  have c : ContinuousAt (fun y : ℝ × Pl => |wrap (q₀.2 - φ₀) + ((y.2.2 - y.1) - (q₀.2 - φ₀))|) (φ₀, q₀) := by fun_prop
  filter_upwards [c.eventually (gt_mem_nhds (by simpa using w))] with y hy
  unfold markCoord nearCoord
  rw [← wrap_add_of_small hy]
  congr 3
  ring

/-- The interfaces of the stacking. -/
abbrev Interface (m : ℕ) : Type := {i : Fin (m + 2) // 0 < i.val}

/-- The data of all plateaus and all sheets. -/
abbrev StackVector (n : ℕ → ℕ) (m : ℕ) : Type :=
  ((e : Σ i : Interface m, Fin (stackingHeightSourceCount n i.val.val)) → PlateauVector n e.1.val.val) × ((k : Fin (m + 3)) → LiftedData Empty (stackMarks (m + 2) (stackingHeightSourceCount n) k.val))

def stackVector (v : (i : ℕ) → Fin (n i + 1) → Real.Angle) (q τ : ℝ) (z : StackingNormalizedHeightInput n m) : StackVector n m := (fun e => plateauVector v q τ e.1.val.val e.2 z, fun k => heightData v q τ k.val z)

/-- The data of one collar as a linear function of all data. -/
def collarPart (n : ℕ → ℕ) (m : ℕ) (e : Σ i : Interface m, Fin (stackingHeightSourceCount n i.val.val)) (k : Fin (m + 3)) : StackVector n m →L[ℝ] CollarVector n m e.1.val.val k.val :=
  ((ContinuousLinearMap.proj (R := ℝ) (φ := fun e : Σ i : Interface m, Fin (stackingHeightSourceCount n i.val.val) => PlateauVector n e.1.val.val) e).comp (ContinuousLinearMap.fst ℝ _ _)).prod
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun k : Fin (m + 3) => LiftedData Empty (stackMarks (m + 2) (stackingHeightSourceCount n) k.val)) k).comp (ContinuousLinearMap.snd ℝ _ _))

/-- The side of the bridge at a mark of the sheet `k`: the sheet is the upper one or the lower one. -/
def markSide {k : ℕ} (l : stackMarks (m + 2) (stackingHeightSourceCount n) k) : ℝ := if l.1.val.val = k then -1 else 1


theorem stackSide_mark {k : ℕ} (l : stackMarks (m + 2) (stackingHeightSourceCount n) k) : stackSide l.1.val.val (markSide l) = k := by
  obtain ⟨⟨⟨i, hi⟩, i0, ik⟩, j⟩ := l
  change i = k - 1 ∨ i = k at ik
  change 0 < i at i0
  change stackSide i (if i = k then -1 else 1) = k
  unfold stackSide
  split_ifs with h1 h2 h2
  · exact h1
  · exact absurd (by norm_num) h2
  · norm_num at h2
  · omega

/-- `Z` are the explicit charts of the collars at the marks of the sheet `k`. -/
def IsSheetCollars (W : Pl → Pl) (κ' d r₀ A β C : ℝ) (v : (i : ℕ) → Fin (n i + 1) → Real.Angle) (q τ : ℝ) (z : StackingNormalizedHeightInput n m) (k : ℕ) (Z : stackMarks (m + 2) (stackingHeightSourceCount n) k → ℂ → ExteriorAmbient) : Prop :=
  ∀ l, (∃ (B : ℝ → ℝ → ℝ) (outer : ℝ → Pl → ℝ), bridgeGraph W κ' d r₀ A β v q τ z l.1.val.val l.2 B ∧ IsOuterGraph v q τ z l.1.val.val l.2 (markSide l) (outer (markSide l)) ∧
    IsCollarGraph W C v q τ z l.1.val.val l.2 (markSide l) B (Z l)) ∧ CollarPiece (1 / 20) C τ (markAngle (stackingPhysicalAngle n m v z) l) (heightSheets v q τ z k) (Z l)

/-- The explicit chart of a collar does not meet the origin. -/
theorem IsCollarGraph.ne_zero {W : Pl → Pl} {C : ℝ} {v : (i : ℕ) → Fin (n i + 1) → Real.Angle} {q τ : ℝ} {z : StackingNormalizedHeightInput n m} {i : ℕ} {j : Fin (stackingHeightSourceCount n i)} {sign : ℝ} {B : ℝ → ℝ → ℝ}
    {Z : ℂ → ExteriorAmbient} (h : IsCollarGraph W C v q τ z i j sign B Z) (ht : 0 < τ) (small : C * (τ * |Real.log τ|) ≤ Real.sqrt τ / 80) {ε : ℝ} (hε : C * (τ * |Real.log τ|) ≤ ε)
    (nz : ∀ (p N : ExteriorAmbient) (h : ℝ), 1 ≤ ‖p‖ → ‖N‖ = 1 → |h| ≤ ε * ‖p‖ → endpoint ((p, N), h) ≠ 0) {y : ℂ} (y0 : y ∈ side true) (y1 : 3 / 4 * (5 / 2 * Real.sqrt τ) < ‖y‖) (y2 : ‖y‖ < 7 / 4 * (5 / 2 * Real.sqrt τ)) : Z y ≠ 0 := by
  obtain ⟨Φ, f, ξ, H, ⟨H₁, e1, -, e3, -⟩, D, eZ⟩ := h
  obtain ⟨-, -, -, -, -, bΦ, -, -, mv, -⟩ := D
  have s0 := Real.sqrt_pos.mpr ht
  have hy := (mv y y0).trans small
  have l1 := norm_sub_norm_le y (Φ y)
  have l2 := norm_sub_norm_le (Φ y) y
  rw [norm_sub_rev] at l1
  have p0 : Φ y ∈ side true := bΦ.mapsTo y0
  have b := (e3 (Φ y) p0 (by linarith) (by linarith)).1
  set θ := (stackingPhysicalAngle n m v z i j).toReal
  have len := halfLength_one (by norm_num : (0 : ℝ) < 4 / 5) (by norm_num) θ p0
  have l0 : 0 < Collar.halfLength (4 / 5) θ (Φ y) := zero_lt_one.trans_le len
  rw [eZ, e1 (Φ y) p0, ← mul_div_cancel_right₀ (H₁ (Φ y)) l0.ne', halfPhase_sheet (by norm_num) (by norm_num) θ p0]
  refine nz _ _ _ len (annulusNormal_norm_one _ _) ?_
  rw [abs_mul, abs_of_pos l0]
  exact mul_le_mul_of_nonneg_right (b.trans hε) l0.le

/-- **The sheets of the stackings with their collars are locally one function** of the data `stackVector` and the point, outside the holes and up to the edge. -/
theorem stacking_sheet_family {W : Pl → Pl} {δ : ℝ} (hW : marksInverse W δ) (n : ℕ → ℕ) (m : ℕ) {d : ℝ} (hd : 0 < d) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ (κ' A r₀ β q C : ℝ), κ' ≤ κ → 0 < r₀ → 0 < q → q ≤ 1 → 0 < C → ∀ᶠ τ : ℝ in 𝓝[>] 0,
      ∀ (v : (i : ℕ) → Fin (n i + 1) → Real.Angle) {X : Type} [TopologicalSpace X] (s : Set X) (z : X → StackingNormalizedHeightInput n m), ContinuousOn z s → (∀ x ∈ s, goodHeights v q τ d (z x)) →
        ContinuousOn (fun x => stackVector v q τ (z x)) s ∧
        ∀ k ∈ Finset.Icc 1 (m + 2), ∀ Z : X → stackMarks (m + 2) (stackingHeightSourceCount n) k → ℂ → ExteriorAmbient, (∀ x ∈ s, IsSheetCollars W κ' d r₀ A β C v q τ (z x) k (Z x)) →
          (∀ x ∈ s, MarksApart τ (markAngle (ell := m + 2) (k := k) (stackingPhysicalAngle n m v (z x)))) →
          ∀ x₀ ∈ s, ∀ q₀ : Pl, T₀ ≤ q₀.1 → (∀ l : stackMarks (m + 2) (stackingHeightSourceCount n) k, 5 / 2 * Real.sqrt τ ≤ ‖markCoord (markAngle (stackingPhysicalAngle n m v (z x₀)) l) q₀‖) →
            ∃ 𝒳 : StackVector n m × Pl → ExteriorAmbient, ContDiffAt ℝ 6 𝒳 (stackVector v q τ (z x₀), q₀) ∧ 𝒳 (stackVector v q τ (z x₀), q₀) ≠ 0 ∧
              ∀ᶠ y : X × Pl in 𝓝[s] x₀ ×ˢ 𝓝[{p | T₀ ≤ p.1}] q₀, stackChart τ (markAngle (stackingPhysicalAngle n m v (z y.1))) (heightSheets v q τ (z y.1) k) (Z y.1) y.2 = 𝒳 (stackVector v q τ (z y.1), y.2) := by
  choose κs hκs fam using fun i : Interface m => stacking_collar_family hW n m hd i.val.val ⟨i.2, i.val.2⟩
  obtain ⟨κ, hκ, le⟩ : ∃ κ : ℝ, 0 < κ ∧ ∀ i, κ ≤ κs i := by
    have h1 : ∀ᶠ κ : ℝ in 𝓝[>] 0, ∀ i, κ < κs i := eventually_all.mpr fun i => (gt_mem_nhds (hκs i)).filter_mono nhdsWithin_le_nhds
    obtain ⟨κ, a, b⟩ := (h1.and self_mem_nhdsWithin).exists
    exact ⟨κ, b, fun i => (a i).le⟩
  refine ⟨κ, hκ, fun κ' A r₀ β q C hκ' hr₀ hq hq1 hC => ?_⟩
  obtain ⟨ε₁, hε₁, smooth⟩ := endpoint_relative_smooth
  obtain ⟨ε₂, hε₂, nz⟩ := endpoint_ne_zero
  filter_upwards [eventually_all.mpr fun i => fam i κ' A r₀ β q C (hκ'.trans (le i)) hr₀ hq hq1 hC, stack_outer_bound n m (lt_min hε₁ hε₂), root_log_small (show 0 < min (1 / 10) (min (1 / (80 * C)) (ε₂ / C)) by positivity),
    self_mem_nhdsWithin] with τ fam outer sml ht v X _ s z hz adm
  change 0 < τ at ht
  have s0 := Real.sqrt_pos.mpr ht
  obtain ⟨a1, a2, -⟩ := sml
  have s1 : Real.sqrt τ ≤ 1 / 10 := a1.trans (min_le_left _ _)
  have a3 := a2.trans ((min_le_right _ _).trans (min_le_left _ _))
  have a4 := a2.trans ((min_le_right _ _).trans (min_le_right _ _))
  rw [le_div_iff₀ (by positivity)] at a3 a4
  have e0 : C * (τ * |Real.log τ|) = Real.sqrt τ * |Real.log τ| * C * Real.sqrt τ := by linear_combination (-C * |Real.log τ|) * Real.mul_self_sqrt ht.le
  have sm1 : C * (τ * |Real.log τ|) ≤ Real.sqrt τ / 80 := by
    rw [e0]
    have := mul_le_mul_of_nonneg_right (show Real.sqrt τ * |Real.log τ| * C ≤ 1 / 80 by linarith) s0.le
    linarith
  have sm2 : C * (τ * |Real.log τ|) ≤ ε₂ := by
    rw [e0]
    exact (mul_le_mul a4 (s1.trans (by norm_num)) s0.le hε₂.le).trans_eq (mul_one _)
  have cD (k : ℕ) : ContinuousOn (fun x => heightData v q τ k (z x)) s := (heightData_continuous v q τ k).comp_continuousOn hz
  have cL : ContinuousOn (fun x => stackVector v q τ (z x)) s := by
    refine ContinuousOn.prodMk (continuousOn_pi.mpr fun e => ?_) (continuousOn_pi.mpr fun k => cD k.val)
    exact (fam e.1 v s z e.2 1 hz adm).1.fst
  refine ⟨cL, fun k hk Z hZ apart x₀ hx₀ q₀ h0 far => ?_⟩
  have hk3 : k < m + 3 := by have := (Finset.mem_Icc.mp hk).2; omega
  let K : Fin (m + 3) := ⟨k, hk3⟩
  let M := stackMarks (m + 2) (stackingHeightSourceCount n) k
  let L : X → StackVector n m := fun x => stackVector v q τ (z x)
  let S : Set Pl := {p | T₀ ≤ p.1}
  let F : Filter (X × Pl) := 𝓝[s] x₀ ×ˢ 𝓝[S] q₀
  change ∃ 𝒳 : StackVector n m × Pl → ExteriorAmbient, ContDiffAt ℝ 6 𝒳 (L x₀, q₀) ∧ 𝒳 (L x₀, q₀) ≠ 0 ∧ ∀ᶠ y : X × Pl in F, _ = 𝒳 (L y.1, y.2)
  have hS : ∀ᶠ y in F, y.1 ∈ s ∧ T₀ ≤ y.2.1 := (tendsto_fst.eventually eventually_mem_nhdsWithin).and (tendsto_snd.eventually (eventually_mem_nhdsWithin (s := S) (a := q₀)))
  have t2 : Tendsto (fun y : X × Pl => y.2) F (𝓝 q₀) := tendsto_snd.mono_right nhdsWithin_le_nhds
  -- the lifted angles
  let φ : M → X → ℝ := fun l x => heightAngle v (z x) l.1.val.val l.2
  have eφ (l : M) (x : X) (p : Pl) : markCoord (markAngle (stackingPhysicalAngle n m v (z x)) l) p = markCoord (φ l x) p := markCoord_toReal (φ l x) p
  have tφ (l : M) : Tendsto (fun y : X × Pl => (φ l y.1, y.2)) F (𝓝 (φ l x₀, q₀)) := by
    have c : ContinuousOn (φ l) s := (continuous_apply l).comp_continuousOn (cD k).snd.fst
    exact ((c x₀ hx₀).tendsto.comp tendsto_fst).prodMk_nhds t2
  have tn (l : M) : Tendsto (fun y : X × Pl => ‖markCoord (φ l y.1) y.2‖) F (𝓝 ‖markCoord (φ l x₀) q₀‖) := by
    simp only [norm_markCoord]
    exact ((holeDist_continuous.comp (f := fun y : ℝ × Pl => ((T₀, y.1), y.2)) (by fun_prop)).tendsto (φ l x₀, q₀) |>.comp (tφ l)).const_mul _
  simp only [eφ] at far
  by_cases near : ∃ l : M, ‖markCoord (φ l x₀) q₀‖ < 7 / 4 * (5 / 2 * Real.sqrt τ)
  · -- in the collar of the mark `l`
    obtain ⟨l, hl⟩ := near
    let e : Σ i : Interface m, Fin (stackingHeightSourceCount n i.val.val) := ⟨⟨l.1.val, l.1.2.1⟩, l.2⟩
    have hw : markCoord (φ l x₀) q₀ ∈ side true := mul_nonneg (by norm_num : (0 : ℝ) ≤ 4 / 5) (sub_nonneg.mpr h0)
    obtain ⟨T, cT, eT⟩ : LocalProfile s L (fun x => Z x l) x₀ (markCoord (φ l x₀) q₀) := by
      have h := (fam e.1 v s z l.2 (markSide l) hz adm).2 (fun x => Z x l) (fun x hx => (hZ x hx l).1) x₀ hx₀ _ hw (by linarith [far l]) hl
      have side : (⟨stackSide l.1.val.val (markSide l), by rw [stackSide_mark]; exact hk3⟩ : Fin (m + 3)) = K := Fin.ext (stackSide_mark l)
      exact LocalProfile.comp (collarPart n m e ⟨stackSide l.1.val.val (markSide l), by rw [stackSide_mark]; exact hk3⟩) h
    have ec := nearCoord_eq (φ₀ := φ l x₀) (q₀ := q₀) (hl.trans_le (by linarith))
    let g : StackVector n m × Pl → ℝ × Pl := fun y => ((y.1.2 K).2.1 l, y.2)
    have cg : ContDiff ℝ 6 g := by fun_prop
    have cn : ContDiff ℝ 6 fun y => nearCoord (φ l x₀) q₀ (g y) := ((nearCoord_contDiff (φ l x₀) q₀).of_le (WithTop.coe_le_coe.mpr (le_top : (6 : ℕ∞) ≤ ⊤))).comp cg
    have e0 : nearCoord (φ l x₀) q₀ (g (L x₀, q₀)) = markCoord (φ l x₀) q₀ := ec.self_of_nhds.symm
    refine ⟨fun y => T (y.1, nearCoord (φ l x₀) q₀ (g y)), ContDiffAt.comp (L x₀, q₀) (g := T) (f := fun y : StackVector n m × Pl => (y.1, nearCoord (φ l x₀) q₀ (g y))) (by rw [e0]; exact cT) (contDiffAt_fst.prodMk cn.contDiffAt), ?_, ?_⟩
    · have h := eT.self_of_nhdsWithin (show (x₀, markCoord (φ l x₀) q₀) ∈ s ×ˢ side true from ⟨hx₀, hw⟩)
      change T (L x₀, nearCoord (φ l x₀) q₀ (g (L x₀, q₀))) ≠ 0
      rw [e0, ← h]
      obtain ⟨⟨B, outer, -, -, G⟩, -⟩ := hZ x₀ hx₀ l
      exact G.ne_zero ht sm1 sm2 nz hw (by linarith [far l]) hl
    · have tc : Tendsto (fun y : X × Pl => (y.1, markCoord (φ l y.1) y.2)) F (𝓝[s ×ˢ side true] (x₀, markCoord (φ l x₀) q₀)) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨(tendsto_fst.mono_right nhdsWithin_le_nhds).prodMk_nhds ?_, hS.mono fun y hy => ⟨hy.1, mul_nonneg (by norm_num : (0 : ℝ) ≤ 4 / 5) (sub_nonneg.mpr hy.2)⟩⟩
        have h := (((nearCoord_contDiff (φ l x₀) q₀).continuous.tendsto (φ l x₀, q₀)).comp (tφ l))
        rw [← ec.self_of_nhds] at h
        exact h.congr' (((tφ l).eventually ec).mono fun y hy => hy.symm)
      filter_upwards [tc.eventually eT, (tφ l).eventually ec, (tn l).eventually (gt_mem_nhds (hl.trans_le (by linarith : _ ≤ 37 / 20 * (5 / 2 * Real.sqrt τ)))), hS] with y h1 h2 h3 hy
      rw [stackChart_near (apart y.1 hy.1) (j := l) (by rw [eφ]; exact h3), eφ, h1]
      change T (L y.1, markCoord (φ l y.1) y.2) = T (L y.1, nearCoord (φ l x₀) q₀ (φ l y.1, y.2))
      rw [h2]
  · -- the outer sheet
    push Not at near
    have off (l : M) : T₀ < q₀.1 ∨ ((q₀.2 - (heightData v q τ k (z x₀)).2.1 l : ℝ) : Real.Angle) ≠ 0 := by
      by_contra h
      push Not at h
      obtain ⟨h1, h2⟩ := h
      have w : wrap (q₀.2 - φ l x₀) = 0 := by
        have h3 := abs_wrap_eq_norm (q₀.2 - φ l x₀)
        rw [show ((q₀.2 - φ l x₀ : ℝ) : AddCircle (2 * Real.pi)) = 0 from h2, norm_zero] at h3
        exact abs_eq_zero.mp h3
      have h4 : markCoord (φ l x₀) q₀ = 0 := Complex.ext (by change 4 / 5 * (q₀.1 - T₀) = 0; rw [le_antisymm h1 h0]; ring) (by change 4 / 5 * wrap (q₀.2 - φ l x₀) = 0; rw [w, mul_zero])
      have h5 := far l
      rw [h4, norm_zero] at h5
      linarith
    obtain ⟨G, cG, eG⟩ := sheetField_germ (heightData v q τ k (z x₀)) h0 off
    let g : StackVector n m × Pl → LiftedData Empty M × Pl := fun y => (y.1.2 K, y.2)
    have cg : ContDiff ℝ 6 g := by fun_prop
    have tg : Tendsto (fun y : X × Pl => g (L y.1, y.2)) F (𝓝 (heightData v q τ k (z x₀), q₀)) := ((cD k x₀ hx₀).tendsto.comp tendsto_fst).prodMk_nhds t2
    have val : G (heightData v q τ k (z x₀), q₀) = heightSheets v q τ (z x₀) k (StackOuter.cylinderPoint T₀ q₀) := by rw [heightSheets_eq_lift v q τ (z x₀) k h0]; exact (eG.self_of_nhds h0).symm
    have bd := outer v q d (z x₀) hq hq1 (adm x₀ hx₀) k hk q₀ h0 (fun l => by rw [eφ]; exact far l)
    have p1 : 1 ≤ ‖annulusPosition (4 / 5) q₀.1 q₀.2‖ := annulusPosition_norm_ge_one_of_boundary (by norm_num) (by norm_num) h0
    have P0 := norm_nonneg (annulusPosition (4 / 5) q₀.1 q₀.2)
    refine ⟨fun y => endpoint (normalPhase (4 / 5) y.2, G (g y)), ?_, ?_, ?_⟩
    · refine ContDiffAt.comp (L x₀, q₀) (g := endpoint) (f := fun y : StackVector n m × Pl => (normalPhase (4 / 5) y.2, G (g y))) ?_ ?_
      · refine (smooth _ _ _ p1 (annulusNormal_norm_one _ _) ?_).of_le (WithTop.coe_le_coe.mpr (le_top : (6 : ℕ∞) ≤ ⊤))
        change |G (heightData v q τ k (z x₀), q₀)| ≤ _
        rw [val]
        exact bd.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) P0)
      · exact (((normalPhase_contDiff (4 / 5)).of_le (WithTop.coe_le_coe.mpr (le_top : (6 : ℕ∞) ≤ ⊤))).contDiffAt.comp _ contDiffAt_snd).prodMk
          (ContDiffAt.comp (L x₀, q₀) (g := G) (f := g) (cG.of_le (WithTop.coe_le_coe.mpr (le_top : (6 : ℕ∞) ≤ ⊤))) cg.contDiffAt)
    · refine nz _ _ _ p1 (annulusNormal_norm_one _ _) ?_
      change |G (heightData v q τ k (z x₀), q₀)| ≤ _
      rw [val]
      exact bd.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) P0)
    · have ev : ∀ᶠ y in F, ∀ l : M, 33 / 20 * (5 / 2 * Real.sqrt τ) < ‖markCoord (φ l y.1) y.2‖ := eventually_all.mpr fun l => (tn l).eventually (lt_mem_nhds ((by linarith : _ < 7 / 4 * (5 / 2 * Real.sqrt τ)).trans_le (near l)))
      filter_upwards [ev, tg.eventually eG, hS] with y h1 h2 hy
      rw [stackChart_away (fun l => (hZ y.1 hy.1 l).2) hy.2 fun l => by rw [eφ]; exact (h1 l).le,
        outerSheet_lift (heightSheets v q τ (z y.1) k) (fun p => liftedField (4 / 5) 1 (heightData v q τ k (z y.1), p)) hy.2 (heightSheets_eq_lift v q τ (z y.1) k hy.2)]
      exact congrArg (fun t => endpoint (normalPhase (4 / 5) y.2, t)) (h2 hy.2)


end SteklovLean.Realization.Assembly
