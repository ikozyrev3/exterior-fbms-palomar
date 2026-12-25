module

public import SteklovLean.Realization.Assembly.PiecesGlued
public import SteklovLean.Realization.Assembly.ProjectedGlobal

@[expose] public section

/-! **An element of `X_M` is one function on `M`**, for any charts `G : SurfaceCharts` with `PiecesOn G … M`.

`cut_value_closed`: matching jets at the inner points of a cut give equal values on the closed cut. `PiecesOn.exists_height`: for `x ∈ G.globalHeights` there is one function `w` on `M` which is the height of `x` in every neck and on every sheet, up to the signs `ε`, `σ` of the normals of the pieces.
The signs satisfy `σ * endSign = ε` at every end: this says that the normals of the pieces, with these signs, are one unit normal of `M`. -/
noncomputable section
open Set Metric Filter Function
open scoped ContDiff Topology NNReal
namespace Steklov.Realization.Nonlinear
open Analytic Analytic.Collar Analytic.Jets Analytic.Neck Analytic.Interface SteklovLean.Realization.Finite SteklovLean.Realization.Finite.InitialError SteklovLean.Realization.Finite.FreeBoundary SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Flux
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option autoImplicit false
local notation "Pl" => ℝ × ℝ

local instance localInstance_ad709a80_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩


/-- The cut circle in polar coordinates. -/
theorem cutCircle_polar (H : SheetHeightData) (j : Fin H.T.γ ⊕ Fin H.T.β) (φ : ℝ) : cutCircle H.T H.R j φ = centrePolar (sheetTau H.T.tF j) (mixAngle H.T.θF H.T.θH j) (H.cut j φ) := by
  have k := log_hole_polar (t := sheetTau H.T.tF j) (θ := mixAngle H.T.θF H.T.θH j) H.pos (sheetScale_pos H.T (sheetTau H.T.tF j)) (0, φ)
  refine Eq.trans k ?_
  unfold SheetHeightData.cut sheetHole
  rw [zero_add]

/-- **Equal values on the closed cut.** -/
theorem cut_value_closed (H : SheetHeightData) (j : Fin H.T.γ ⊕ Fin H.T.β) {X Y : Pl → ExteriorAmbient} {s r : ℝ} (hr : 0 < r) (hκ : sheetHole H.R H.T.tF j < H.T.κ j) (low : ∀ φ, |φ| ≤ r → H.a ≤ (cutCircle H.T H.R j φ).1) (strict : ∀ φ, |φ| < r → H.a < (cutCircle H.T H.R j φ).1)
    {y : ℝ → Pl} {J : ℝ → Fin 6 → ℝ} (cJ : Continuous fun φ => J φ 0) (u : H.Space) (m : ∀ φ, |φ| < r → H.CutJetMatch j X s Y (y φ) φ (J φ) u) {φ : ℝ} (hφ : |φ| ≤ r) : H.toFun u (cutCircle H.T H.R j φ) = s * J φ 0 := by
  obtain ⟨K, hK, -⟩ := H.exists_jet j u (lt_add_one _)
  have ring (φ : ℝ) (h : |φ| ≤ r) : H.cut j φ ∈ H.ring j := by
    refine ⟨by rw [← cutCircle_polar]; exact low φ h, (H.exp_cut j φ).ge, (H.exp_cut j φ).le.trans hκ.le⟩
  have val (φ : ℝ) (h : |φ| ≤ r) : K 0 (H.cut j φ) = H.toFun u (cutCircle H.T H.R j φ) := by
    rw [hK.1 _ (ring φ h), cutCircle_polar]; rfl
  have inn : EqOn (fun φ => K 0 (H.cut j φ)) (fun φ => s * J φ 0) (Ioo (-r) r) := fun φ h => by
    have h' : |φ| < r := abs_lt.mpr h
    exact (m φ h' ⟨by rw [← cutCircle_polar]; exact strict φ h', hκ⟩ K hK).value
  have c1 : ContinuousOn (fun φ => K 0 (H.cut j φ)) (Icc (-r) r) := fun φ h => by
    refine (hK.2.1 _ (ring φ (abs_le.mpr h))).continuousWithinAt.comp ?_ fun φ' h' => ring φ' (abs_le.mpr h')
    exact (by unfold SheetHeightData.cut; fun_prop : Continuous (H.cut j)).continuousWithinAt
  have cl : Icc (-r) r ⊆ closure (Ioo (-r) r) := by rw [closure_Ioo (by linarith)]
  have := inn.of_subset_closure c1 (continuous_const.mul cJ).continuousOn Ioo_subset_Icc_self cl (abs_le.mp hφ)
  rw [← val φ hφ]
  exact this

section
variable {EF EH I : Type} [Fintype EF] [Fintype EH] [Fintype I] {SF : EF → ℝ} {SH : EH → ℝ} {T : I → ReferenceSheet} {R : ℝ} {α : ℝ≥0} {hF : ∀ e, neckDNThreshold ≤ SF e} {hH : ∀ e, neckDNThreshold ≤ SH e} {hR : 0 < R} {δ : ℝ}
  {eF : EF × Bool ≃ Σ i, Fin (T i).γ} {eH : EH × Bool ≃ Σ i, Fin (T i).β}

/-- The height of the pieces, with the signs of the normals. -/
def signedPieceHeight (x : BrokenHeights hF hH T hR α δ) (εF : EF → ℝ) (εH : EH → ℝ) (σ : I → ℝ) : EF ⊕ EH ⊕ I → Pl → ℝ
  | .inl e => fun q => εF e * Jets.heightJet (neckDN_pos (hF e)).le (x.1.1 e) 0 q
  | .inr (.inl e) => fun q => εH e * Jets.heightJet (neckDN_pos (hH e)).le (x.1.2.2.1 e).val 0 q
  | .inr (.inr i) => fun q => σ i * (SheetHeightData.mk (T i) R hR α δ).toFun (x.2 i) q

omit [Fintype EF] [Fintype EH] [Fintype I] in
theorem heightJet_same {S : ℝ} (hS : 0 ≤ S) (U : NeckC2HolderJet hS α) (m : Fin 6) {q q' : Pl} (h : SamePoint q q') : Jets.heightJet hS U m q' = Jets.heightJet hS U m q := by
  obtain ⟨h1, n, h2⟩ := h
  have e : ((q'.2 : ℝ) : AddCircle (2 * Real.pi)) = (q.2 : ℝ) := by
    rw [h2, ← zsmul_eq_mul, AddCircle.coe_add, AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero, add_zero]
  unfold Jets.heightJet
  rw [← h1, e]

omit [Fintype EF] [Fintype EH] [Fintype I] in
theorem heightJet_angle_continuous {S : ℝ} (hS : 0 ≤ S) (U : NeckC2HolderJet hS α) (m : Fin 6) (t : ℝ) : Continuous fun φ : ℝ => Jets.heightJet hS U m (t, φ) :=
  (Holder.values (neckC2CoordinateLinear S α m U.val)).continuous.comp
    (Continuous.prodMk (continuous_const (y := projIcc (-S) S (by linarith) t)) (AddCircle.continuous_mk' (2 * Real.pi)))

omit [Fintype EF] [Fintype EH] [Fintype I] in
theorem toFun_same (H : SheetHeightData) (u : H.Space) {q q' : Pl} (h : SamePoint q q') : H.toFun u q' = H.toFun u q := by
  obtain ⟨h1, n, h2⟩ := h
  have p : Function.Periodic (fun t => H.toFun u (q.1, t)) (2 * Real.pi) := fun t => (H.isHeight u).periodic q.1 t
  have k := p.int_mul n q.2
  rw [show q' = (q.1, q.2 + n * (2 * Real.pi)) from Prod.ext h1.symm h2]
  exact k

omit [Fintype EF] [Fintype EH] [Fintype I] in
theorem cutCircle_first (hR : 0 < R) (i : I) (j : Fin (T i).γ ⊕ Fin (T i).β) (φ : ℝ) : (cutCircle (T i) R j φ).1 = sheetTau (T i).tF j + sheetHole R (T i).tF j * Real.cos φ := by
  have k := cutCircle_polar (SheetHeightData.mk (T i) R hR 1 0) j φ
  have e := (SheetHeightData.mk (T i) R hR 1 0).exp_cut j φ
  rw [show cutCircle (T i) R j φ = _ from k]
  change sheetTau (T i).tF j + Real.exp (-((SheetHeightData.mk (T i) R hR 1 0).cut j φ).1) * Real.cos φ = _
  rw [e]

/-- The values agree on the full cuts. -/
theorem PiecesOn.full_value {G : SurfaceCharts EF EH I T} {M : Set ExteriorAmbient} (h : PiecesOn G SF SH R eF eH M) (hκ : ∀ i j, sheetHole R (T i).tF j < (T i).κ j) {x : BrokenHeights hF hH T hR α δ} (hx : x ∈ G.globalHeights hF hH hR δ eF eH)
    (p : EF × Bool) {φ : ℝ} (hφ : |φ| ≤ Real.pi) : (SheetHeightData.mk (T (eF p).1) R hR α δ).toFun (x.2 (eF p).1) (cutCircle (T (eF p).1) R (.inl (eF p).2) φ) = endSign p.2 * Jets.heightJet (neckDN_pos (hF p.1)).le (x.1.1 p.1) 0 (endSign p.2 * SF p.1, φ) := by
  have hole : 0 < sheetHole R (T (eF p).1).tF (.inl (eF p).2) := (SheetHeightData.mk (T (eF p).1) R hR α δ).hole_pos _
  have at_pi : filledDoublingA (T (eF p).1).d ≤ (cutCircle (T (eF p).1) R (.inl (eF p).2) Real.pi).1 := by
    have sd : endSide ((endSign p.2 * SF p.1, Real.pi) : Pl) = p.2 := by
      have := h.posF p.1
      unfold endSide endSign
      cases p.2 <;> simp <;> linarith
    have ab : |((endSign p.2 * SF p.1, Real.pi) : Pl).1| = SF p.1 := by
      have : |endSign p.2| = 1 := by cases p.2 <;> simp [endSign]
      change |endSign p.2 * SF p.1| = _
      rw [abs_mul, this, one_mul, abs_of_pos (h.posF p.1)]
    have t := h.gluing.target (.inl p.1) (endSign p.2 * SF p.1, Real.pi) ab
    change cutCircle (T (eF (p.1, endSide _)).1) R (.inl (eF (p.1, endSide _)).2) Real.pi ∈ closedOutside (T (eF (p.1, endSide _)).1) R at t
    rw [sd] at t
    exact t.1
  rw [cutCircle_first hR, Real.cos_pi] at at_pi
  refine cut_value_closed (SheetHeightData.mk (T (eF p).1) R hR α δ) (.inl (eF p).2) Real.pi_pos (hκ _ _) (fun φ _ => ?_) (fun φ hφ => ?_) (heightJet_angle_continuous _ _ _ _) _ (fun φ _ => hx.full p φ) hφ
  · change filledDoublingA (T (eF p).1).d ≤ (cutCircle (T (eF p).1) R (.inl (eF p).2) φ).1
    rw [cutCircle_first hR]
    nlinarith [Real.neg_one_le_cos φ]
  · change filledDoublingA (T (eF p).1).d < (cutCircle (T (eF p).1) R (.inl (eF p).2) φ).1
    rw [cutCircle_first hR]
    have c : -1 < Real.cos φ := by
      rw [← Real.cos_pi, ← Real.cos_abs φ]
      exact Real.cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg _) le_rfl hφ
    nlinarith

omit [Fintype EF] [Fintype EH] [Fintype I] in
theorem half_first (hR : 0 < R) (i : I) (j : Fin (T i).β) (φ : ℝ) : (cutCircle (T i) R (.inr j) φ).1 = filledDoublingA (T i).d + sheetHole R (T i).tF (.inr j : Fin (T i).γ ⊕ Fin (T i).β) * Real.cos φ := cutCircle_first hR i (.inr j) φ

omit [Fintype EF] [Fintype EH] [Fintype I] in
/-- The values agree on the closed half cuts. -/
theorem half_value {G : SurfaceCharts EF EH I T} (hκ : ∀ i j, sheetHole R (T i).tF j < (T i).κ j) {x : BrokenHeights hF hH T hR α δ} (hx : G.IsGlobal hF hH hR δ eF eH x)
    (p : EH × Bool) {φ : ℝ} (hφ : |φ| ≤ Real.pi / 2) : (SheetHeightData.mk (T (eH p).1) R hR α δ).toFun (x.2 (eH p).1) (cutCircle (T (eH p).1) R (.inr (eH p).2) φ) = endSign p.2 * Jets.heightJet (neckDN_pos (hH p.1)).le (x.1.2.2.1 p.1).val 0 (endSign p.2 * SH p.1, φ) := by
  have hole : 0 < sheetHole R (T (eH p).1).tF (.inr (eH p).2) := (SheetHeightData.mk (T (eH p).1) R hR α δ).hole_pos _
  refine cut_value_closed (SheetHeightData.mk (T (eH p).1) R hR α δ) (.inr (eH p).2) (by positivity) (hκ _ _) (fun φ hφ => ?_) (fun φ hφ => ?_) (heightJet_angle_continuous _ _ _ _) _ (fun φ hφ => hx.half p φ hφ) hφ
  · change filledDoublingA (T (eH p).1).d ≤ (cutCircle (T (eH p).1) R (.inr (eH p).2) φ).1
    rw [half_first hR]
    linarith [mul_nonneg hole.le (Real.cos_nonneg_of_mem_Icc (abs_le.mp hφ))]
  · change filledDoublingA (T (eH p).1).d < (cutCircle (T (eH p).1) R (.inr (eH p).2) φ).1
    rw [half_first hR]
    linarith [mul_pos hole (Real.cos_pos_of_mem_Ioo (abs_lt.mp hφ))]

/-- **An element of `X_M` is one function on `M`.** -/
theorem PiecesOn.exists_height {G : SurfaceCharts EF EH I T} {M : Set ExteriorAmbient} (h : PiecesOn G SF SH R eF eH M) (hM : IsPreconnected M) (hκ : ∀ i j, sheetHole R (T i).tF j < (T i).κ j)
    {εF : EF → ℝ} {εH : EH → ℝ} {σ : I → ℝ} (oF : ∀ p : EF × Bool, σ (eF p).1 * endSign p.2 = εF p.1) (oH : ∀ p : EH × Bool, σ (eH p).1 * endSign p.2 = εH p.1)
    {x : BrokenHeights hF hH T hR α δ} (hx : x ∈ G.globalHeights hF hH hR δ eF eH) :
    ∃ w : ExteriorAmbient → ℝ, (∀ e, ∀ q : Pl, |q.1| ≤ SF e → w (G.pF e + G.qF e (G.YF e q)) = εF e * Jets.heightJet (neckDN_pos (hF e)).le (x.1.1 e) 0 q) ∧
      (∀ e, ∀ q ∈ halfBox (SH e), w (0 + G.qH e (G.YH e q)) = εH e * Jets.heightJet (neckDN_pos (hH e)).le (x.1.2.2.1 e).val 0 q) ∧
      ∀ i, ∀ q ∈ closedOutside (T i) R, w (G.X i q) = σ i * (SheetHeightData.mk (T i) R hR α δ).toFun (x.2 i) q := by
  letI : TopologicalSpace (EF ⊕ EH ⊕ I) := ⊥
  haveI : DiscreteTopology (EF ⊕ EH ⊕ I) := ⟨rfl⟩
  obtain ⟨w, hw⟩ := h.gluing.exists_function hM (u := signedPieceHeight x εF εH σ) (by
    rintro (e | e | i) q _ q' s
    · exact congrArg (εF e * ·) (heightJet_same _ _ _ s)
    · exact congrArg (εH e * ·) (heightJet_same _ _ _ s)
    · exact congrArg (σ i * ·) (toFun_same _ _ s)) (by
    rintro (e | e | i) q hq
    · obtain ⟨n, hn⟩ := wrap_same q.2
      have s : SamePoint ((endSign (endSide q) * SF e, wrap q.2) : Pl) q := ⟨endSide_spec (h.posF e) hq, n, hn⟩
      have k := h.full_value hκ hx (e, endSide q) (φ := wrap q.2) (abs_wrap_le_pi q.2)
      have c := cutCircle_period (T (eF (e, endSide q)).1) R (.inl (eF (e, endSide q)).2) (wrap q.2) n
      rw [← hn] at c
      rw [← c] at k
      have o := oF (e, endSide q)
      refine (congrArg (σ (eF (e, endSide q)).1 * ·) k).trans ?_
      refine (mul_assoc _ _ _).symm.trans ?_
      exact congrArg₂ (· * ·) o (heightJet_same _ _ _ s).symm
    · obtain ⟨n, hn⟩ := wrap_same q.2
      have s : SamePoint ((endSign (endSide q) * SH e, wrap q.2) : Pl) q := ⟨endSide_spec (h.posH e) hq.1, n, hn⟩
      have k := half_value hκ hx (e, endSide q) (φ := wrap q.2) hq.2
      have o := oH (e, endSide q)
      refine (congrArg (σ (eH (e, endSide q)).1 * ·) k).trans ?_
      refine (mul_assoc _ _ _).symm.trans ?_
      exact congrArg₂ (· * ·) o (heightJet_same _ _ _ s).symm
    · exact absurd hq (notMem_empty q))
  refine ⟨w, fun e q hq => hw (.inl e) q hq, fun e q hq => ?_, fun i q hq => hw (.inr (.inr i)) q hq⟩
  have wr : wrap q.2 = q.2 := wrap_of_abs_lt (hq.2.trans_lt (by linarith [Real.pi_pos]))
  have k := hw (.inr (.inl e)) q ⟨hq.1, by rw [wr]; exact hq.2⟩
  change w (0 + G.qH e (G.YH e (q.1, wrap q.2))) = _ at k
  rw [wr] at k
  exact k
end


end Steklov.Realization.Nonlinear
