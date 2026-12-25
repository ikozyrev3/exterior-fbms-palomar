module

public import SteklovLean.Realization.Finite.ArticleNormalHeightTimeConversion
public import SteklovLean.Realization.Nonlinear.ChartChange
public import SteklovLean.Realization.Nonlinear.GraphSecond
public import SteklovLean.Realization.Nonlinear.JacobiFlip

@[expose] public section

/-! **Transversality and orientation for auxiliary graphs.** `graph_transverse`: the geodesics of the auxiliary metric cross the graph of a small height. `flow_reverse`: the geodesic with the opposite direction. `mean_zero_comp`: a chart with zero mean
curvature has zero mean curvature in all coordinates. `graph_second`: the mean curvature determines the second normal derivative of the height. -/
noncomputable section
open Set Metric Filter Topology Function
open scoped ContDiff
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.FreeBoundary SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.InitialError
namespace Steklov.Realization.Nonlinear
open Analytic Analytic.Jets
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "Pl" => ℝ × ℝ
local notation "Phase" => ExteriorAmbient × ExteriorAmbient
local notation "⟪" x ", " y "⟫" => inner ℝ x y
local notation "Ω" => articleSectionTwoAuxiliaryAmbientOmega

/-- **The geodesics cross the graph.** With `K` a bound of the curvature and `δ` a bound of the gradient of the height. -/
theorem graph_transverse : ∃ c : ℝ, 0 < c ∧ ∀ {η : ℝ} {V : Set Phase} {β : Phase × ℝ → Phase}, auxiliaryFlow η V β → ContDiffOn ℝ ∞ β (V ×ˢ ball (0 : ℝ) η) →
    ∀ {Φ n : Pl → ExteriorAmbient} {u : Pl → ℝ} {y : Pl} {Φ' n' : Pl →L[ℝ] ExteriorAmbient} {u' : Pl →L[ℝ] ℝ} {K δ : ℝ}, HasFDerivAt Φ Φ' y → HasFDerivAt n n' y → HasFDerivAt u u' y → Injective Φ' → 1 ≤ ‖Φ y‖ → ‖n y‖ = 1 → (∀ v, ⟪n y, Φ' v⟫ = 0) →
      (Φ y, (Ω (Φ y))⁻¹ • n y) ∈ V → 0 ≤ K → 0 ≤ δ → (∀ v, ‖n' v‖ ≤ K * ‖Φ' v‖) → (∀ v, |u' v| ≤ δ * ‖Φ' v‖) → |u y| < η → |u y| * (1 + K) + δ ≤ c →
      Injective (fderiv ℝ (auxiliaryChartGraph β Φ n u) y) ∧ ∀ v, fderiv ℝ (auxiliaryChartGraph β Φ n u) y v ≠ (β ((Φ y, (Ω (Φ y))⁻¹ • n y), u y)).2 := by
  obtain ⟨c₁, C, hc₁, hC, main⟩ := chart_graph_differential
  obtain ⟨c₂, C₂, hc₂, hC₂, flow⟩ := uniform_flow
  refine ⟨min (min c₁ c₂) (min (1 / (20 * C)) (1 / (4 * C₂))), by positivity, ?_⟩
  intro η V β fl smooth Φ n u y Φ' n' u' K δ dΦ dn du inj r1 hn ho hp hK hδ bn bu hη hle
  have a0 := abs_nonneg (u y)
  have small : |u y| ≤ |u y| * (1 + K) + δ := by nlinarith [mul_nonneg a0 hK]
  have k1 := (small.trans hle).trans ((min_le_left _ _).trans (min_le_left _ _))
  have k2 := (small.trans hle).trans ((min_le_left _ _).trans (min_le_right _ _))
  have k3 := hle.trans ((min_le_right _ _).trans (min_le_left _ _))
  have k4 := (small.trans hle).trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨G', g1, g2⟩ := main fl smooth (D := univ) dΦ.hasFDerivWithinAt dn.hasFDerivWithinAt du.hasFDerivWithinAt r1 hn hp hK hδ bn bu hη k1
  rw [(hasFDerivWithinAt_univ.mp g1).fderiv]
  have eps : C * (|u y| * (1 + K) + δ) ≤ 1 / 20 := by
    rw [le_div_iff₀ (by positivity)] at k3 ⊢; linarith
  have g3 (v : Pl) : ‖G' v - Φ' v‖ ≤ 1 / 20 * ‖Φ' v‖ := (g2 v).trans (mul_le_mul_of_nonneg_right eps (norm_nonneg _))
  refine ⟨(injective_iff_map_eq_zero G').mpr fun v hv => ?_, fun v hv => ?_⟩
  · have := g3 v
    rw [hv, zero_sub, norm_neg] at this
    have z : Φ' v = 0 := norm_le_zero_iff.mp (by linarith [norm_nonneg (Φ' v)])
    exact inj (z.trans (map_zero Φ').symm)
  set g := (Ω (Φ y))⁻¹ with hg
  set b := (β ((Φ y, g • n y), u y)).2 with hb
  have g1' : 1 ≤ g := (one_le_inv₀ (articleSectionTwoAuxiliaryAmbientOmega_pos _)).mpr (articleSectionTwoAuxiliaryAmbientOmega_le_one_of_exterior _ r1)
  have g3' : g ≤ 3 := inverse_multiplier_le r1
  have z2 : ‖g • n y‖ = g := by rw [norm_smul, hn, mul_one, Real.norm_of_nonneg (by linarith)]
  have f2 := (flow fl _ hp r1 (z2.le.trans g3') (u y) hη k2).2
  have f3 : ‖b - g • n y‖ ≤ 1 / 4 := by
    refine ((norm_snd_le (β ((Φ y, g • n y), u y) - (Φ y, g • n y))).trans f2).trans ?_
    rw [le_div_iff₀ (by positivity)] at k4 ⊢; linarith
  have b1 : ‖b‖ ≤ 13 / 4 := by
    have := norm_add_le (b - g • n y) (g • n y)
    rw [sub_add_cancel, z2] at this; linarith
  have i1 : 3 / 4 ≤ ⟪n y, b⟫ := by
    have e : ⟪n y, b⟫ = g + ⟪n y, b - g • n y⟫ := by rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hn]; ring
    have := neg_le_of_abs_le ((abs_real_inner_le_norm (n y) (b - g • n y)).trans (by rw [hn, one_mul]))
    rw [e]; linarith
  have i2 : ⟪n y, b⟫ ≤ 1 / 20 * ‖Φ' v‖ := by
    have e : ⟪n y, b⟫ = ⟪n y, G' v - Φ' v⟫ := by rw [inner_sub_right, ho, sub_zero, hv]
    rw [e]
    exact ((real_inner_le_norm _ _).trans (by rw [hn, one_mul])).trans (g3 v)
  have i3 : ‖Φ' v‖ ≤ ‖b‖ + 1 / 20 * ‖Φ' v‖ := by
    have := norm_sub_le (G' v) (G' v - Φ' v)
    rw [sub_sub_cancel, hv] at this
    have k := g3 v
    rw [hv] at k
    linarith
  linarith

/-- The reversal of the direction. -/
def rev : Phase →L[ℝ] Phase := (ContinuousLinearMap.fst ℝ ExteriorAmbient ExteriorAmbient).prod (-ContinuousLinearMap.snd ℝ ExteriorAmbient ExteriorAmbient)
theorem rev_apply (z : Phase) : rev z = (z.1, -z.2) := rfl
theorem rev_rev (z : Phase) : rev (rev z) = z := by simp [rev_apply]

/-- **The geodesic with the opposite direction.** -/
theorem flow_reverse {η : ℝ} {V : Set Phase} {β : Phase × ℝ → Phase} (fl : auxiliaryFlow η V β) {z : Phase} (hz : z ∈ V) (hz' : rev z ∈ V) {t : ℝ} (ht : |t| < η) : β (rev z, t) = rev (β (z, -t)) := by
  have F : auxiliaryFlow η (rev ⁻¹' V) fun q => rev (β (rev q.1, -q.2)) := by
    refine ⟨fl.1, fl.2.1.preimage rev.continuous, fun q hq => ?_, fun q hq s hs => ?_⟩
    · change rev (β (rev q, -0)) = q
      rw [neg_zero, fl.2.2.1 _ hq, rev_rev]
    · have hs' : -s ∈ ball (0 : ℝ) η := by simpa using hs
      obtain ⟨h1, h2⟩ := fl.2.2.2 _ hq _ hs'
      refine ⟨h1, ?_⟩
      have h3 := rev.hasFDerivAt.comp_hasDerivAt s (h2.scomp s (hasDerivAt_neg s))
      refine (h3.congr_deriv ?_ : HasDerivAt (rev ∘ (fun s => β (rev q, s)) ∘ Neg.neg) _ s)
      change rev ((-1 : ℝ) • articleSectionTwoAuxiliaryAmbientGeodesicSpray (β (rev q, -s))) = articleSectionTwoAuxiliaryAmbientGeodesicSpray (rev (β (rev q, -s)))
      generalize β (rev q, -s) = w
      refine Prod.ext ?_ ?_
      · simp [articleSectionTwoAuxiliaryAmbientGeodesicSpray, rev_apply]
      · simp only [articleSectionTwoAuxiliaryAmbientGeodesicSpray, rev_apply, Prod.smul_mk, inner_neg_right, inner_neg_left, neg_neg, neg_smul, one_smul, mul_neg, smul_neg]
        exact neg_neg _
  have k := (fl.agree F hz' (by rw [mem_preimage, rev_rev]; exact hz) ht ht).self_of_nhds
  simpa only [rev_rev] using k

/-- The mean curvature in the reflected chart. -/
theorem mean_flip {X : Pl → ExteriorAmbient} {p : Pl} (hX : ContDiffAt ℝ 2 X (flip p)) : mean (surfaceEntries (fun q => X (flip q)) p) = -mean (surfaceEntries X (flip p)) := by
  have h (i : Fin 3) (j : Fin 5) : surfaceEntries (fun q => X (flip q)) p (.inl (i, j)) = flipSign j.succ * surfaceEntries X (flip p) (.inl (i, j)) := by
    change jetOf _ i j.succ p = _ * jetOf X i j.succ (flip p)
    rw [jetOf_eq_vjet, jetOf_eq_vjet, vjet_flip hX]
    rfl
  generalize surfaceEntries (fun q => X (flip q)) p = a' at h ⊢
  generalize surfaceEntries X (flip p) = a at h ⊢
  have a0 (i) : a' (.inl (i, 0)) = -a (.inl (i, 0)) := by rw [h]; simp [flipSign]
  have a1 (i) : a' (.inl (i, 1)) = a (.inl (i, 1)) := by rw [h]; simp [flipSign]
  have a2 (i) : a' (.inl (i, 2)) = a (.inl (i, 2)) := by rw [h]; simp [flipSign]
  have a3 (i) : a' (.inl (i, 3)) = -a (.inl (i, 3)) := by rw [h]; simp [flipSign]
  have a4 (i) : a' (.inl (i, 4)) = a (.inl (i, 4)) := by rw [h]; simp [flipSign]
  have d00 : Jets.dot a' 0 0 = Jets.dot a 0 0 := by simp only [Jets.dot, a0]; ring
  have d01 : Jets.dot a' 0 1 = -Jets.dot a 0 1 := by simp only [Jets.dot, a0, a1]; ring
  have d11 : Jets.dot a' 1 1 = Jets.dot a 1 1 := by simp only [Jets.dot, a1]
  have g : gdet a' = gdet a := by simp only [gdet, d00, d01, d11]; ring
  have s2 : sff a' 2 = -sff a 2 := by simp only [sff, trip, g, a0, a1, a2]; ring
  have s3 : sff a' 3 = sff a 3 := by simp only [sff, trip, g, a0, a1, a3]; ring
  have s4 : sff a' 4 = -sff a 4 := by simp only [sff, trip, g, a0, a1, a4]; ring
  simp only [mean, i11, i12, i22, d00, d01, d11, g, s2, s3, s4]
  ring

/-- **A chart with zero mean curvature has zero mean curvature in all coordinates.** -/
theorem mean_zero_comp {Y : Pl → ExteriorAmbient} {ψ : Pl → Pl} {v : Pl} (hY : ContDiffAt ℝ 2 Y (ψ v)) (hψ : ContDiffAt ℝ 2 ψ v) (hJ : planeJac ψ v ≠ 0) (inj : Injective (fderiv ℝ Y (ψ v))) (h : mean (surfaceEntries Y (ψ v)) = 0) :
    mean (surfaceEntries (fun v => Y (ψ v)) v) = 0 := by
  rcases lt_or_gt_of_ne hJ with neg | pos
  · let ψ' : Pl → Pl := fun v => flip (ψ v)
    let Y' : Pl → ExteriorAmbient := fun q => Y (flip q)
    have ff : flip (ψ' v) = ψ v := flip_flip _
    have dψ' : fderiv ℝ ψ' v = flip.comp (fderiv ℝ ψ v) := (flip.hasFDerivAt.comp v (hψ.differentiableAt (by norm_num)).hasFDerivAt).fderiv
    have dY' : fderiv ℝ Y' (ψ' v) = (fderiv ℝ Y (ψ v)).comp flip := by
      have h : HasFDerivAt Y (fderiv ℝ Y (ψ v)) (flip (ψ' v)) := by rw [ff]; exact (hY.differentiableAt (by norm_num)).hasFDerivAt
      exact (h.comp (ψ' v) flip.hasFDerivAt).fderiv
    have inj' : Injective (fderiv ℝ Y' (ψ' v)) := by
      rw [dY']
      exact inj.comp fun a b h => (flip_flip a).symm.trans ((congrArg flip h).trans (flip_flip b))
    have hJ' : 0 < planeJac ψ' v := by
      have : planeJac ψ' v = -planeJac ψ v := by simp only [planeJac, dψ', ContinuousLinearMap.comp_apply, flip_apply]; ring
      rw [this]; linarith
    have hY2 : ContDiffAt ℝ 2 Y (flip (ψ' v)) := by rw [ff]; exact hY
    have k := mean_comp (Y := Y') (ψ := ψ') (ContDiffAt.comp (g := Y) (ψ' v) hY2 flip.contDiff.contDiffAt) (flip.contDiff.contDiffAt.comp v hψ) hJ' (gdet_chart_pos inj')
    have eY : (fun v => Y' (ψ' v)) = fun v => Y (ψ v) := funext fun v => congrArg Y (flip_flip _)
    rw [eY, mean_flip hY2, ff, h, neg_zero] at k
    exact k
  · rw [mean_comp hY hψ pos (gdet_chart_pos inj), h]

/-- **The mean curvature of the graph determines the second normal derivative of the height.** -/
theorem graph_second {η : ℝ} {V : Set Phase} {β : Phase × ℝ → Phase} (fl : auxiliaryFlow η V β) (hβ : ContDiffOn ℝ ∞ β (V ×ˢ ball (0 : ℝ) η)) {X : Pl → ExteriorAmbient} {x : Pl} (hX : ContDiffAt ℝ 3 X x) (inj : Injective (fderiv ℝ X x))
    (hV : (X x, (Ω (X x))⁻¹ • chartNormal X x) ∈ V) {F G : Pl → ℝ} (hF : ContDiffAt ℝ 2 F x) (hG : ContDiffAt ℝ 2 G x) (hη : |F x| < η) (v0 : F x = G x) (v1 : fderiv ℝ F x = fderiv ℝ G x)
    (v2 : ∀ v, fderiv ℝ (fderiv ℝ F) x (0, 1) v = fderiv ℝ (fderiv ℝ G) x (0, 1) v) (i1 : Injective (fderiv ℝ (auxiliaryChartGraph β X (chartNormal X) F) x))
    (i2 : ∀ v, fderiv ℝ (auxiliaryChartGraph β X (chartNormal X) F) x v ≠ (β ((X x, (Ω (X x))⁻¹ • chartNormal X x), F x)).2)
    (h : mean (surfaceEntries (auxiliaryChartGraph β X (chartNormal X) F) x) = mean (surfaceEntries (auxiliaryChartGraph β X (chartNormal X) G) x)) :
    fderiv ℝ (fderiv ℝ F) x (1, 0) (1, 0) = fderiv ℝ (fderiv ℝ G) x (1, 0) (1, 0) := by
  let P : Pl → Phase := fun q => (X q, (Ω (X q))⁻¹ • chartNormal X q)
  let K : Pl × ℝ → ExteriorAmbient := fun q => (β (P q.1, q.2)).1
  have hP : ContDiffAt ℝ 2 P x := (hX.of_le (by norm_num)).prodMk (((inverse_multiplier_smooth.of_le (by simp : (2 : WithTop ℕ∞) ≤ ∞)).contDiffAt.comp x (hX.of_le (by norm_num))).smul (chartNormal_contDiffAt hX inj))
  have mem : (P x, F x) ∈ V ×ˢ ball (0 : ℝ) η := ⟨hV, by simpa using hη⟩
  have sβ : ContDiffAt ℝ ∞ β (P x, F x) := hβ.contDiffAt ((fl.2.1.prod isOpen_ball).mem_nhds mem)
  have hK : ContDiffAt ℝ 2 K (x, F x) := by
    have a : ContDiffAt ℝ 2 (fun q : Pl × ℝ => (P q.1, q.2)) (x, F x) := (ContDiffAt.comp (x, F x) (g := P) hP contDiffAt_fst).prodMk contDiffAt_snd
    exact contDiffAt_fst.comp (x, F x) (ContDiffAt.comp (x, F x) (g := β) (sβ.of_le (by simp)) a)
  have dK : fderiv ℝ K (x, F x) (0, 1) = (β (P x, F x)).2 := by
    have a : HasDerivAt (fun t : ℝ => ((x, t) : Pl × ℝ)) (0, 1) (F x) := (hasDerivAt_const _ x).prodMk (hasDerivAt_id _)
    have b := (hK.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt (F x) a
    have c := (ContinuousLinearMap.fst ℝ ExteriorAmbient ExteriorAmbient).hasFDerivAt.comp_hasDerivAt (F x) (fl.2.2.2 _ hV _ mem.2).2
    exact b.unique c
  obtain ⟨f1, f2⟩ := graph_jets hK hF
  obtain ⟨g1, g2⟩ := graph_jets (u := G) (by rw [← v0]; exact hK) hG
  rw [← v0, ← v1] at g1 g2
  have e1 : fderiv ℝ (auxiliaryChartGraph β X (chartNormal X) F) x = fderiv ℝ (auxiliaryChartGraph β X (chartNormal X) G) x := ContinuousLinearMap.ext fun v => (f1 v).trans (g1 v).symm
  have e2 : fderiv ℝ (fderiv ℝ (auxiliaryChartGraph β X (chartNormal X) F)) x (0, 1) = fderiv ℝ (fderiv ℝ (auxiliaryChartGraph β X (chartNormal X) G)) x (0, 1) :=
    ContinuousLinearMap.ext fun v => (f2 (0, 1) v).trans (by rw [v2 v]; exact (g2 (0, 1) v).symm)
  have e3 : fderiv ℝ (fderiv ℝ (auxiliaryChartGraph β X (chartNormal X) F)) x (1, 0) (1, 0) = fderiv ℝ (fderiv ℝ (auxiliaryChartGraph β X (chartNormal X) G)) x (1, 0) (1, 0) +
      (fderiv ℝ (fderiv ℝ F) x (1, 0) (1, 0) - fderiv ℝ (fderiv ℝ G) x (1, 0) (1, 0)) • (β (P x, F x)).2 := by
    refine (f2 (1, 0) (1, 0)).trans ?_
    refine Eq.trans ?_ (congrArg (· + _) (g2 (1, 0) (1, 0)).symm)
    rw [dK, sub_smul]; abel
  exact sub_eq_zero.mp (mean_second i1 e1 e2 e3 i2 h)


end Steklov.Realization.Nonlinear
