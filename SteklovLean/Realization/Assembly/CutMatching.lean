module

public import Mathlib.Analysis.Complex.Angle
public import SteklovLean.Realization.Assembly.CutJets
public import SteklovLean.Realization.Nonlinear.HeightFunctions
public import SteklovLean.Realization.Nonlinear.StraightRegion

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace Steklov.Realization.Analytic.Collar
end Steklov.Realization.Analytic.Collar

@[expose] public section

/-! **From one `C²` height to matching jets.** If the height of the neck and the height of the sheet form one `C²` function in the coordinates of a cut, then their 2-jets match at the cut in the sense of `JetsMatch`, the condition in the definition of `X_M`. -/
noncomputable section
open scoped NNReal ContDiff Topology
open Set Filter Metric Function
namespace Steklov.Realization.Nonlinear
open Analytic Holder Neck Interface Jets Analytic.Collar
open SteklovLean.Realization.Finite
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
local instance localInstance_165d1835_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
local notation "Pl" => ℝ × ℝ

section curve
variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]

/-- The second derivative of `F` along a curve through `p` with velocity `v` and acceleration `a`. -/
def curveTwo (F : Pl → B) (p v a : Pl) : B := fderiv ℝ F p a + fderiv ℝ (fderiv ℝ F) p v v

theorem curveTwo_comp {F : Pl → B} {g : Pl → Pl} {p : Pl} (hF : ContDiffAt ℝ 2 F (g p)) (hg : ContDiffAt ℝ 2 g p) (v a : Pl) :
    curveTwo (fun z => F (g z)) p v a = curveTwo F (g p) (fderiv ℝ g p v) (curveTwo g p v a) := by
  have e1 : fderiv ℝ (fun z => F (g z)) =ᶠ[𝓝 p] fun z => (fderiv ℝ F (g z)).comp (fderiv ℝ g z) := by
    filter_upwards [hg.continuousAt.eventually (hF.eventually (by simp)), hg.eventually (by simp)] with z h1 h2
    exact fderiv_comp z (h1.differentiableAt (by norm_num)) (h2.differentiableAt (by norm_num))
  have d1 : HasFDerivAt (fun z => fderiv ℝ F (g z)) ((fderiv ℝ (fderiv ℝ F) (g p)).comp (fderiv ℝ g p)) p :=
    ((hF.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt.comp p (hg.differentiableAt (by norm_num)).hasFDerivAt
  have d2 := ((hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
  have d := (d1.clm_comp d2).congr_of_eventuallyEq e1
  rw [curveTwo, d.fderiv, e1.self_of_nhds, curveTwo, curveTwo, map_add]
  simp [ContinuousLinearMap.compL_apply]
  abel

theorem curveTwo_congr {F G : Pl → B} {p : Pl} (h : F =ᶠ[𝓝 p] G) (v a : Pl) : curveTwo F p v a = curveTwo G p v a := by
  rw [curveTwo, curveTwo, h.fderiv_eq, h.fderiv.fderiv_eq]

theorem chartCurve_eq {X : Pl → ExteriorAmbient} {p : Pl} (hX : ContDiffAt ℝ 2 X p) (v a : Pl) : chartCurve X p v a = curveTwo X p v a := by
  have d := ((hX.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt.clm_apply (hasFDerivAt_const v p)
  rw [chartCurve, d.fderiv, curveTwo]
  simp

theorem jetCurve_eq {F : Pl → ℝ} {p : Pl} (hF : ContDiffAt ℝ 2 F p) {J : Fin 6 → ℝ} (hJ : ∀ m, J m = vjet F p m) (v a : Pl) : jetCurve J v a = curveTwo F p v a := by
  have sy : fderiv ℝ (fderiv ℝ F) p (1, 0) (0, 1) = fderiv ℝ (fderiv ℝ F) p (0, 1) (1, 0) := (hF.isSymmSndFDerivAt (by simp)).eq _ _
  have k (w : Pl) : w = w.1 • ((1, 0) : Pl) + w.2 • ((0, 1) : Pl) := by ext <;> simp
  have e1 : fderiv ℝ F p a = a.1 * fderiv ℝ F p (1, 0) + a.2 * fderiv ℝ F p (0, 1) := by
    conv_lhs => rw [k a]
    simp only [map_add, map_smul, smul_eq_mul]
  have e2 : fderiv ℝ (fderiv ℝ F) p v v = v.1 * (v.1 * fderiv ℝ (fderiv ℝ F) p (1, 0) (1, 0) + v.2 * fderiv ℝ (fderiv ℝ F) p (1, 0) (0, 1)) + v.2 * (v.1 * fderiv ℝ (fderiv ℝ F) p (0, 1) (1, 0) + v.2 * fderiv ℝ (fderiv ℝ F) p (0, 1) (0, 1)) := by
    conv_lhs => rw [k v]
    simp only [map_add, map_smul, smul_eq_mul, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply]
    ring
  rw [curveTwo, e1, e2, sy, jetCurve, hJ, hJ, hJ, hJ, hJ]
  change fderiv ℝ F p (1, 0) * a.1 + fderiv ℝ F p (0, 1) * a.2 + (fderiv ℝ (fderiv ℝ F) p (1, 0) (1, 0) * v.1 ^ 2 + 2 * fderiv ℝ (fderiv ℝ F) p (0, 1) (1, 0) * (v.1 * v.2) + fderiv ℝ (fderiv ℝ F) p (0, 1) (0, 1) * v.2 ^ 2) = _
  ring

/-- Two `C²` functions which agree on a set with unique derivatives have the same derivatives there. -/
theorem fderiv_eq_within {F G : Pl → B} {p : Pl} {D : Set Pl} (hD : UniqueDiffOn ℝ D) (hp : p ∈ D) (hF : ContDiffAt ℝ 2 F p) (hG : ContDiffAt ℝ 2 G p) (h : F =ᶠ[𝓝[D] p] G) :
    fderiv ℝ F p = fderiv ℝ G p ∧ fderiv ℝ (fderiv ℝ F) p = fderiv ℝ (fderiv ℝ G) p := by
  have e : fderiv ℝ F =ᶠ[𝓝[D] p] fderiv ℝ G := by
    filter_upwards [eventually_eventually_nhdsWithin.mpr h, self_mem_nhdsWithin, nhdsWithin_le_nhds (hF.eventually (by simp)), nhdsWithin_le_nhds (hG.eventually (by simp))] with z h1 h2 h3 h4
    rw [← (h3.differentiableAt (by norm_num)).fderivWithin (hD z h2), ← (h4.differentiableAt (by norm_num)).fderivWithin (hD z h2)]
    exact Filter.EventuallyEq.fderivWithin_eq h1 (h1.self_of_nhdsWithin h2)
  refine ⟨e.self_of_nhdsWithin hp, ?_⟩
  rw [← ((hF.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).fderivWithin (hD p hp), ← ((hG.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).fderivWithin (hD p hp)]
  exact Filter.EventuallyEq.fderivWithin_eq e (e.self_of_nhdsWithin hp)

theorem curveTwo_within {F G : Pl → B} {p : Pl} {D : Set Pl} (hD : UniqueDiffOn ℝ D) (hp : p ∈ D) (hF : ContDiffAt ℝ 2 F p) (hG : ContDiffAt ℝ 2 G p) (h : F =ᶠ[𝓝[D] p] G) (v a : Pl) : curveTwo F p v a = curveTwo G p v a := by
  obtain ⟨h1, h2⟩ := fderiv_eq_within hD hp hF hG h
  rw [curveTwo, curveTwo, h1, h2]
end curve

theorem curveTwo_const_mul (s : ℝ) (E : Pl → ℝ) (p v a : Pl) : curveTwo (fun z => s * E z) p v a = s * curveTwo E p v a := by
  have r1 : fderiv ℝ (fun z => s * E z) = fun z => s • fderiv ℝ E z := funext fun z => fderiv_smul_real s E z
  have r2 : fderiv ℝ (fderiv ℝ fun z => s * E z) p = s • fderiv ℝ (fderiv ℝ E) p := by rw [r1]; exact fderiv_smul_real s (fderiv ℝ E) p
  rw [curveTwo, curveTwo, r2, r1]
  simp only [ContinuousLinearMap.smul_apply, smul_eq_mul]
  ring

/-- A nonzero Jacobian gives a surjective derivative. -/
theorem planeJac_surjective {g : Pl → Pl} {p : Pl} (h : planeJac g p ≠ 0) (w : Pl) : ∃ v, fderiv ℝ g p v = w := by
  set A := fderiv ℝ g p (1, 0) with hA
  set C := fderiv ℝ g p (0, 1) with hC
  have e : planeJac g p = A.1 * C.2 - A.2 * C.1 := rfl
  rw [e] at h
  refine ⟨((w.1 * C.2 - w.2 * C.1) / (A.1 * C.2 - A.2 * C.1), (A.1 * w.2 - A.2 * w.1) / (A.1 * C.2 - A.2 * C.1)), ?_⟩
  have k (v : Pl) : fderiv ℝ g p v = v.1 • A + v.2 • C := by
    have : v = v.1 • ((1, 0) : Pl) + v.2 • ((0, 1) : Pl) := by ext <;> simp
    conv_lhs => rw [this]
    simp only [map_add, map_smul, hA, hC]
  rw [k]
  ext
  · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]; rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff h]; ring
  · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]; rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff h]; ring

/-- The jets of a patch jet at a point near which the function extends to a `C²` function. -/
theorem patchJet_eq_vjet {D : Set Pl} (hD : UniqueDiffOn ℝ D) {u : Pl → ℝ} {K : Fin 6 → Pl → ℝ} (h : IsPatchJet D u K) {F : Pl → ℝ} {p : Pl} (hp : p ∈ D) (hF : ContDiffAt ℝ 2 F p) (e : ∀ᶠ z in 𝓝[D] p, u z = F z) (m : Fin 6) :
    K m p = vjet F p m := by
  obtain ⟨k0, k1, k2, k3⟩ := h
  have e0 : K 0 =ᶠ[𝓝[D] p] F := by filter_upwards [e, self_mem_nhdsWithin] with z h1 h2 using (k0 z h2).trans h1
  have ap (a b : ℝ) : realCoordinateDifferential a b (1, 0) = a ∧ realCoordinateDifferential a b (0, 1) = b := by simp [realCoordinateDifferential_apply]
  have e1 : ∀ᶠ z in 𝓝[D] p, realCoordinateDifferential (K 1 z) (K 2 z) = fderiv ℝ F z := by
    filter_upwards [eventually_eventually_nhdsWithin.mpr e0, self_mem_nhdsWithin, nhdsWithin_le_nhds (hF.eventually (by simp))] with z h1 h2 h3
    exact (hD z h2).eq (k1 z h2) (((h3.differentiableAt (by norm_num)).hasFDerivAt.hasFDerivWithinAt).congr_of_eventuallyEq h1 (h1.self_of_nhdsWithin h2))
  have d2 := ((hF.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
  have a1 : K 1 =ᶠ[𝓝[D] p] fun z => fderiv ℝ F z (1, 0) := e1.mono fun z h => by change _ = fderiv ℝ F z (1, 0); rw [← h, (ap _ _).1]
  have a2 : K 2 =ᶠ[𝓝[D] p] fun z => fderiv ℝ F z (0, 1) := e1.mono fun z h => by change _ = fderiv ℝ F z (0, 1); rw [← h, (ap _ _).2]
  have c1 := (hD p hp).eq (k2 p hp) ((d2.clm_apply (hasFDerivAt_const ((1, 0) : Pl) p)).hasFDerivWithinAt.congr_of_eventuallyEq a1 (a1.self_of_nhdsWithin hp))
  have c2 := (hD p hp).eq (k3 p hp) ((d2.clm_apply (hasFDerivAt_const ((0, 1) : Pl) p)).hasFDerivWithinAt.congr_of_eventuallyEq a2 (a2.self_of_nhdsWithin hp))
  have b (T : Pl →L[ℝ] ℝ) (x y : ℝ) (h : realCoordinateDifferential x y = T) : x = T (1, 0) ∧ y = T (0, 1) := by rw [← h]; exact ⟨(ap _ _).1.symm, (ap _ _).2.symm⟩
  have c3 := b _ _ _ c1
  have c4 := b _ _ _ c2
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.zero_apply, map_zero, zero_add, ContinuousLinearMap.flip_apply] at c3 c4
  fin_cases m
  exacts [e0.self_of_nhdsWithin hp, a1.self_of_nhdsWithin hp, a2.self_of_nhdsWithin hp, c3.1, c3.2, c4.2]

/-- **Matching jets.** `g` and `μ` are the coordinate changes from the cut to the chart `Y` of the neck and to the chart `X` of the sheet; `w` is `s E` on the side of the neck and `F` on the side of the sheet. -/
theorem jetsMatch_of_glued {Y X Zc : Pl → ExteriorAmbient} {g μ : Pl → Pl} {p : Pl} (hg : ContDiffAt ℝ 2 g p) (hμ : ContDiffAt ℝ 2 μ p) (jg : planeJac g p ≠ 0) (jμ : planeJac μ p ≠ 0) (eY : ∀ᶠ z in 𝓝 p, Y (g z) = Zc z) (eX : ∀ᶠ z in 𝓝 p, X (μ z) = Zc z)
    (hY : ContDiffAt ℝ 2 Y (g p)) (hX : ContDiffAt ℝ 2 X (μ p)) (inj : Injective (fderiv ℝ Zc p)) {E F w : Pl → ℝ} (hE : ContDiffAt ℝ 2 E (g p)) (hF : ContDiffAt ℝ 2 F (μ p)) (hw : ContDiffAt ℝ 2 w p) {s : ℝ} (p0 : p.1 = 0)
    (wE : ∀ᶠ z in 𝓝 p, z.1 ≤ 0 → w z = s * E (g z)) (wF : ∀ᶠ z in 𝓝 p, 0 ≤ z.1 → w z = F (μ z)) {J K : Fin 6 → ℝ} (hJ : ∀ m, J m = vjet E (g p) m) (hK : ∀ m, K m = vjet F (μ p) m) :
    JetsMatch s Y X (g p) (μ p) J K := by
  have u1 : UniqueDiffOn ℝ {z : Pl | z.1 ≤ 0} := by
    have : {z : Pl | z.1 ≤ 0} = Iic 0 ×ˢ univ := by ext; simp
    rw [this]; exact (uniqueDiffOn_Iic _).prod uniqueDiffOn_univ
  have u2 : UniqueDiffOn ℝ {z : Pl | 0 ≤ z.1} := by
    have : {z : Pl | 0 ≤ z.1} = Ici 0 ×ˢ univ := by ext; simp
    rw [this]; exact (uniqueDiffOn_Ici _).prod uniqueDiffOn_univ
  have sE : ContDiffAt ℝ 2 (fun z => s * E z) (g p) := contDiffAt_const.mul hE
  refine ⟨?_, fun v a x b h1 h2 => ?_⟩
  · rw [hK, hJ]
    exact ((wF.self_of_nhds p0.ge).symm.trans (wE.self_of_nhds p0.le))
  · obtain ⟨v₀, rfl⟩ := planeJac_surjective jg v
    obtain ⟨x₀, rfl⟩ := planeJac_surjective jμ x
    obtain ⟨a₀, ha⟩ := planeJac_surjective jg (a - fderiv ℝ (fderiv ℝ g) p v₀ v₀)
    obtain ⟨b₀, hb⟩ := planeJac_surjective jμ (b - fderiv ℝ (fderiv ℝ μ) p x₀ x₀)
    have ea : a = curveTwo g p v₀ a₀ := by rw [curveTwo, ha, sub_add_cancel]
    have eb : b = curveTwo μ p x₀ b₀ := by rw [curveTwo, hb, sub_add_cancel]
    have eY' : (fun z => Y (g z)) =ᶠ[𝓝 p] Zc := eY
    have eX' : (fun z => X (μ z)) =ᶠ[𝓝 p] Zc := eX
    have fY : fderiv ℝ Zc p = (fderiv ℝ Y (g p)).comp (fderiv ℝ g p) := by rw [← eY'.fderiv_eq]; exact fderiv_comp p (hY.differentiableAt (by norm_num)) (hg.differentiableAt (by norm_num))
    have fX : fderiv ℝ Zc p = (fderiv ℝ X (μ p)).comp (fderiv ℝ μ p) := by rw [← eX'.fderiv_eq]; exact fderiv_comp p (hX.differentiableAt (by norm_num)) (hμ.differentiableAt (by norm_num))
    have vx : v₀ = x₀ := inj (by
      conv_lhs => rw [fY]
      conv_rhs => rw [fX]
      exact h1)
    subst vx
    rw [chartCurve_eq hY, chartCurve_eq hX, ea, eb, ← curveTwo_comp hY hg, ← curveTwo_comp hX hμ, curveTwo_congr eY', curveTwo_congr eX', curveTwo, curveTwo] at h2
    have ab : a₀ = b₀ := inj (add_right_cancel h2)
    subst ab
    rw [jetCurve_eq hF hK, jetCurve_eq hE hJ, eb, ea, ← curveTwo_comp hF hμ]
    have q1 := curveTwo_within u2 p0.ge hw (hF.comp p hμ) (by filter_upwards [nhdsWithin_le_nhds wF, self_mem_nhdsWithin] with z h1 h2 using h1 h2) v₀ a₀
    have q2 := curveTwo_within u1 p0.le hw (sE.comp p hg) (by filter_upwards [nhdsWithin_le_nhds wE, self_mem_nhdsWithin] with z h1 h2 using h1 h2) v₀ a₀
    have q3 := curveTwo_comp sE hg v₀ a₀
    exact (q1.symm.trans (q2.trans q3)).trans (curveTwo_const_mul s E _ _ _)


end Steklov.Realization.Nonlinear
