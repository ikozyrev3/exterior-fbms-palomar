module

public import SteklovLean.Realization.Analytic.SheetAxisReflection
public import SteklovLean.Realization.Nonlinear.CurvatureMap

@[expose] public section

/-! **Reflections and the curvature of auxiliary graphs.** A linear isometry of space commutes with the geodesics of the auxiliary metric (`flow_isometry`). If it reverses the orientation, then the chart `S ∘ X ∘ r`,
`r (t, φ) = (t, c - φ)`, with the height `u ∘ r` has at `p` the same normalized curvature as `X` with the height `u` at `r p` (`chartCurvature_reflect`). -/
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

/-- The action of an isometry on phases. -/
def phaseMap (S : ExteriorAmbient ≃ₗᵢ[ℝ] ExteriorAmbient) : Phase →L[ℝ] Phase := (S.toContinuousLinearEquiv : ExteriorAmbient →L[ℝ] ExteriorAmbient).prodMap (S.toContinuousLinearEquiv : ExteriorAmbient →L[ℝ] ExteriorAmbient)
theorem phaseMap_apply (S : ExteriorAmbient ≃ₗᵢ[ℝ] ExteriorAmbient) (z : Phase) : phaseMap S z = (S z.1, S z.2) := rfl
theorem phaseMap_symm (S : ExteriorAmbient ≃ₗᵢ[ℝ] ExteriorAmbient) (z : Phase) : phaseMap S (phaseMap S.symm z) = z := by simp [phaseMap_apply]
theorem phaseMap_symm' (S : ExteriorAmbient ≃ₗᵢ[ℝ] ExteriorAmbient) (z : Phase) : phaseMap S.symm (phaseMap S z) = z := by simp [phaseMap_apply]

/-- **Isometries commute with the geodesics of the auxiliary metric.** -/
theorem flow_isometry {η : ℝ} {V : Set Phase} {β : Phase × ℝ → Phase} (fl : auxiliaryFlow η V β) (S : ExteriorAmbient ≃ₗᵢ[ℝ] ExteriorAmbient) {z : Phase} (hz : z ∈ V) (hz' : phaseMap S z ∈ V) {t : ℝ} (ht : |t| < η) :
    β (phaseMap S z, t) = phaseMap S (β (z, t)) := by
  have F : auxiliaryFlow η (phaseMap S.symm ⁻¹' V) fun q => phaseMap S (β (phaseMap S.symm q.1, q.2)) := by
    refine ⟨fl.1, fl.2.1.preimage (phaseMap S.symm).continuous, fun q hq => ?_, fun q hq s hs => ?_⟩
    · change phaseMap S (β (phaseMap S.symm q, 0)) = q
      rw [fl.2.2.1 _ hq, phaseMap_symm]
    · obtain ⟨h1, h2⟩ := fl.2.2.2 _ hq _ hs
      refine ⟨fun h => h1 (S.map_eq_zero_iff.mp h), ?_⟩
      have h3 := (phaseMap S).hasFDerivAt.comp_hasDerivAt s h2
      refine h3.congr_deriv ?_
      change phaseMap S (articleSectionTwoAuxiliaryAmbientGeodesicSpray (β (phaseMap S.symm q, s))) = articleSectionTwoAuxiliaryAmbientGeodesicSpray (phaseMap S (β (phaseMap S.symm q, s)))
      generalize β (phaseMap S.symm q, s) = w
      refine Prod.ext rfl ?_
      simp only [articleSectionTwoAuxiliaryAmbientGeodesicSpray, phaseMap_apply, S.norm_map, S.inner_map_map, map_smul, map_sub]
  have k := (fl.agree F hz' (by rw [mem_preimage, phaseMap_symm']; exact hz) ht ht).self_of_nhds
  simpa only [phaseMap_symm'] using k

/-- The reflection `(t, φ) ↦ (t, -φ)` of the coordinates. -/
def upDown : Pl ≃L[ℝ] Pl := (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr (ContinuousLinearEquiv.neg ℝ)
theorem upDown_apply (p : Pl) : upDown p = (p.1, -p.2) := rfl

section
variable {C : Type} [NormedAddCommGroup C] [NormedSpace ℝ C]

theorem reflect_eq (c : ℝ) (q : Pl) : sheetReflect c q = upDown q + (0, c) := Prod.ext (add_zero _).symm (by change c - q.2 = -q.2 + c; ring)

theorem fderiv_reflect (f : Pl → C) (c : ℝ) (q : Pl) : fderiv ℝ (fun x => f (sheetReflect c x)) q = (fderiv ℝ f (sheetReflect c q)).comp (upDown : Pl →L[ℝ] Pl) := by
  have e : (fun x => f (sheetReflect c x)) = (fun x => f (x + (0, c))) ∘ upDown := funext fun x => congrArg f (reflect_eq c x)
  rw [e, upDown.comp_right_fderiv, fderiv_comp_add_right, ← reflect_eq]

theorem fderiv_place (S : C ≃ₗᵢ[ℝ] C) (f : Pl → C) (q : Pl) : fderiv ℝ (fun x => S (f x)) q = (S.toContinuousLinearEquiv : C →L[ℝ] C).comp (fderiv ℝ f q) :=
  S.toContinuousLinearEquiv.comp_fderiv (f := f) (x := q)

/-- The reflection of the index of a derivative: `-1` for an odd number of derivatives in `φ`. -/
def upSign : Fin 6 → ℝ := ![1, 1, -1, 1, -1, 1]

/-- **The jet of a reflected chart**, without regularity. -/
theorem vjet_reflect (S : C ≃ₗᵢ[ℝ] C) (f : Pl → C) (c : ℝ) (p : Pl) (m : Fin 6) : vjet (fun q => S (f (sheetReflect c q))) p m = upSign m • S (vjet f (sheetReflect c p) m) := by
  let A : (Pl →L[ℝ] C) ≃L[ℝ] (Pl →L[ℝ] C) := upDown.symm.arrowCongr S.toContinuousLinearEquiv
  have a (T : Pl →L[ℝ] C) (v : Pl) : A T v = S (T (upDown v)) := by simp [A, ContinuousLinearEquiv.arrowCongr]
  have d1 : fderiv ℝ (fun q => S (f (sheetReflect c q))) = fun q => A (fderiv ℝ f (sheetReflect c q)) := by
    funext q
    rw [fderiv_place S (fun q => f (sheetReflect c q)), fderiv_reflect]
    exact ContinuousLinearMap.ext fun v => (a _ v).symm
  have d2 (v w : Pl) : fderiv ℝ (fderiv ℝ fun q => S (f (sheetReflect c q))) p v w = S (fderiv ℝ (fderiv ℝ f) (sheetReflect c p) (upDown v) (upDown w)) := by
    rw [d1]
    have := A.comp_fderiv (f := fun q => fderiv ℝ f (sheetReflect c q)) (x := p)
    refine (congrArg (fun T : Pl →L[ℝ] Pl →L[ℝ] C => T v w) this).trans ?_
    rw [fderiv_reflect]
    exact a _ w
  have d1' (v : Pl) : fderiv ℝ (fun q => S (f (sheetReflect c q))) p v = S (fderiv ℝ f (sheetReflect c p) (upDown v)) := by rw [d1]; exact a _ v
  have u1 : upDown (1, 0) = ((1 : ℝ), (0 : ℝ)) := by simp [upDown_apply]
  have u2 : upDown (0, 1) = -((0 : ℝ), (1 : ℝ)) := by simp [upDown_apply]
  fin_cases m
  · simp [vjet, upSign]
  · change fderiv ℝ _ p (1, 0) = (1 : ℝ) • S (fderiv ℝ f _ (1, 0)); rw [d1', u1, one_smul]
  · change fderiv ℝ _ p (0, 1) = (-1 : ℝ) • S (fderiv ℝ f _ (0, 1)); rw [d1', u2, map_neg, map_neg, neg_one_smul]
  · change fderiv ℝ (fderiv ℝ _) p (1, 0) (1, 0) = (1 : ℝ) • S (fderiv ℝ (fderiv ℝ f) _ (1, 0) (1, 0)); rw [d2, u1, one_smul]
  · change fderiv ℝ (fderiv ℝ _) p (0, 1) (1, 0) = (-1 : ℝ) • S (fderiv ℝ (fderiv ℝ f) _ (0, 1) (1, 0)); rw [d2, u1, u2, map_neg, ContinuousLinearMap.neg_apply, map_neg, neg_one_smul]
  · change fderiv ℝ (fderiv ℝ _) p (0, 1) (0, 1) = (1 : ℝ) • S (fderiv ℝ (fderiv ℝ f) _ (0, 1) (0, 1)); rw [d2, u2, (fderiv ℝ (fderiv ℝ f) (sheetReflect c p)).map_neg, ContinuousLinearMap.neg_apply, ContinuousLinearMap.map_neg, neg_neg, one_smul]
end

/-- `S` reverses the orientation of space. -/
def Reversing (S : ExteriorAmbient ≃ₗᵢ[ℝ] ExteriorAmbient) : Prop := ∀ x y, articleAmbientCross (S x) (S y) = -S (articleAmbientCross x y)

theorem Reversing.triple {S : ExteriorAmbient ≃ₗᵢ[ℝ] ExteriorAmbient} (h : Reversing S) (x y z : ExteriorAmbient) : tp (S x) (S y) (S z) = -tp x y z := by
  have k (x y z : ExteriorAmbient) : tp x y z = ⟪x, articleAmbientCross y z⟫ := by
    rw [inner_eq_sp]
    simp only [Nonlinear.sp, tp, articleAmbientCross]
    simp [cross_apply]
  rw [k, k, h, inner_neg_right, S.inner_map_map]

/-- **The mean curvature of a reflected chart.** -/
theorem mean_reflect {S : ExteriorAmbient ≃ₗᵢ[ℝ] ExteriorAmbient} (hS : Reversing S) (X : Pl → ExteriorAmbient) (c : ℝ) (p : Pl) :
    mean (surfaceEntries (fun q => S (X (sheetReflect c q))) p) = mean (surfaceEntries X (sheetReflect c p)) := by
  have v (i : Fin 5) : vec (surfaceEntries (fun q => S (X (sheetReflect c q))) p) i = (upSign i.succ • S (vjet X (sheetReflect c p) i.succ) : ExteriorAmbient) := by
    funext k
    change jetOf _ k i.succ p = _
    rw [jetOf_eq_vjet, vjet_reflect]
  have v' (i : Fin 5) : vec (surfaceEntries X (sheetReflect c p)) i = (vjet X (sheetReflect c p) i.succ : ExteriorAmbient) := by
    funext k
    change jetOf _ k i.succ _ = _
    exact jetOf_eq_vjet _ _ _ _
  have spm (r s : ℝ) (x y : ExteriorAmbient) : Nonlinear.sp (r • x : ExteriorAmbient) (s • y : ExteriorAmbient) = r * s * Nonlinear.sp x y := by
    simp only [Nonlinear.sp, PiLp.smul_apply, smul_eq_mul]; ring
  have tpm (r s t : ℝ) (x y z : ExteriorAmbient) : tp (r • x : ExteriorAmbient) (s • y : ExteriorAmbient) (t • z : ExteriorAmbient) = r * s * t * tp x y z := by
    simp only [tp, PiLp.smul_apply, smul_eq_mul]; ring
  have spS (x y : ExteriorAmbient) : Nonlinear.sp (S x) (S y) = Nonlinear.sp x y := by rw [← inner_eq_sp, ← inner_eq_sp, S.inner_map_map]
  have d (i j : Fin 5) : dot (surfaceEntries (fun q => S (X (sheetReflect c q))) p) i j = upSign i.succ * upSign j.succ * dot (surfaceEntries X (sheetReflect c p)) i j := by
    rw [dot_eq, dot_eq, v, v, v', v', spm, spS]
  have t (i : Fin 5) : trip (surfaceEntries (fun q => S (X (sheetReflect c q))) p) i = upSign i.succ * trip (surfaceEntries X (sheetReflect c p)) i := by
    rw [trip_eq, trip_eq, v, v, v, v', v', v', tpm, hS.triple]
    simp [upSign]
  generalize surfaceEntries (fun q => S (X (sheetReflect c q))) p = a' at d t ⊢
  generalize surfaceEntries X (sheetReflect c p) = a at d t ⊢
  have d00 : dot a' 0 0 = dot a 0 0 := by rw [d]; simp [upSign]
  have d01 : dot a' 0 1 = -dot a 0 1 := by rw [d]; simp [upSign]
  have d11 : dot a' 1 1 = dot a 1 1 := by rw [d]; simp [upSign]
  have g : gdet a' = gdet a := by simp only [gdet, d00, d01, d11]; ring
  have t2 : trip a' 2 = trip a 2 := by rw [t]; simp [upSign]
  have t3 : trip a' 3 = -trip a 3 := by rw [t]; simp [upSign]
  have t4 : trip a' 4 = trip a 4 := by rw [t]; simp [upSign]
  simp only [mean, i11, i12, i22, sff, d00, d01, d11, g, t2, t3, t4]
  ring

/-- The normal of a reflected chart. -/
theorem normal_reflect {S : ExteriorAmbient ≃ₗᵢ[ℝ] ExteriorAmbient} (hS : Reversing S) (X : Pl → ExteriorAmbient) (c : ℝ) (q : Pl) : chartNormal (fun x => S (X (sheetReflect c x))) q = S (chartNormal X (sheetReflect c q)) := by
  have e : crossOf (fderiv ℝ (fun x => S (X (sheetReflect c x))) q) = S (crossOf (fderiv ℝ X (sheetReflect c q))) := by
    have k1 : fderiv ℝ (fun x => S (X (sheetReflect c x))) q (1, 0) = (1 : ℝ) • S (fderiv ℝ X (sheetReflect c q) (1, 0)) := vjet_reflect S X c q 1
    have k2 : fderiv ℝ (fun x => S (X (sheetReflect c x))) q (0, 1) = (-1 : ℝ) • S (fderiv ℝ X (sheetReflect c q) (0, 1)) := vjet_reflect S X c q 2
    have neg (x y : ExteriorAmbient) : articleAmbientCross x (-y) = -articleAmbientCross x y := by
      ext i; fin_cases i <;> simp [articleAmbientCross, cross_apply] <;> ring
    rw [crossOf, k1, k2, one_smul, show (-1 : ℝ) • S (fderiv ℝ X (sheetReflect c q) (0, 1)) = -S (fderiv ℝ X (sheetReflect c q) (0, 1)) from neg_one_smul ℝ _, neg, hS, neg_neg]
    rfl
  change ‖crossOf (fderiv ℝ (fun x => S (X (sheetReflect c x))) q)‖⁻¹ • crossOf (fderiv ℝ (fun x => S (X (sheetReflect c x))) q) = S (‖crossOf (fderiv ℝ X (sheetReflect c q))‖⁻¹ • crossOf (fderiv ℝ X (sheetReflect c q)))
  rw [e, S.norm_map]
  exact (S.toLinearEquiv.map_smul _ _).symm

/-- **The normalized curvature of a reflected chart with the reflected height.** -/
theorem chartCurvature_reflect {η : ℝ} {V : Set Phase} {β : Phase × ℝ → Phase} (fl : auxiliaryFlow η V β) (hV : ∀ x n : ExteriorAmbient, 1 ≤ ‖x‖ → ‖n‖ = 1 → (x, (Ω x)⁻¹ • n) ∈ V)
    {S : ExteriorAmbient ≃ₗᵢ[ℝ] ExteriorAmbient} (hS : Reversing S) {X Y : Pl → ExteriorAmbient} {u v : Pl → ℝ} {c : ℝ} {p : Pl} (r : ℝ)
    (hX : ∀ᶠ q in 𝓝 (sheetReflect c p), 1 ≤ ‖X q‖ ∧ Injective (fderiv ℝ X q) ∧ |u q| < η) (hY : Y =ᶠ[𝓝 p] fun q => S (X (sheetReflect c q))) (hv : v =ᶠ[𝓝 p] fun q => u (sheetReflect c q)) :
    chartCurvature β Y r v p = chartCurvature β X r u (sheetReflect c p) := by
  have cont : Tendsto (sheetReflect c) (𝓝 p) (𝓝 (sheetReflect c p)) := (show Continuous (sheetReflect c) from continuous_fst.prodMk (continuous_const.sub continuous_snd)).continuousAt
  have eN : chartNormal Y =ᶠ[𝓝 p] fun q => S (chartNormal X (sheetReflect c q)) := by
    filter_upwards [hY.fderiv (𝕜 := ℝ)] with q hq
    rw [chartNormal, hq]
    exact normal_reflect hS X c q
  have eG : auxiliaryChartGraph β Y (chartNormal Y) v =ᶠ[𝓝 p] fun q => S (auxiliaryChartGraph β X (chartNormal X) u (sheetReflect c q)) := by
    filter_upwards [hY, hv, eN, cont.eventually hX] with q h1 h2 h3 ⟨h4, h5, h6⟩
    have n1 : ‖chartNormal X (sheetReflect c q)‖ = 1 := unitCross_norm h5
    have w : Ω (S (X (sheetReflect c q))) = Ω (X (sheetReflect c q)) := congrArg articleSectionTwoAuxiliaryAmbientOmegaProfile (S.norm_map _)
    have k := flow_isometry fl S (hV _ _ h4 n1) (by
      rw [phaseMap_apply]
      change (S _, S (_ • _)) ∈ V
      rw [map_smul, ← w]
      exact hV _ _ (by rwa [S.norm_map]) (by rwa [S.norm_map])) h6
    rw [phaseMap_apply] at k
    simp only [map_smul] at k
    simp only [auxiliaryChartGraph, h1, h2, h3, w]
    exact congrArg Prod.fst k
  have eM : surfaceEntries (auxiliaryChartGraph β Y (chartNormal Y) v) p = surfaceEntries (fun q => S (auxiliaryChartGraph β X (chartNormal X) u (sheetReflect c q))) p := by
    have h1 := eG.eq_of_nhds
    have h2 := (eG.fderiv (𝕜 := ℝ)).eq_of_nhds
    have h3 := ((eG.fderiv (𝕜 := ℝ)).fderiv (𝕜 := ℝ)).eq_of_nhds
    have s : (fun q => scalarEmb (articleAuxiliaryRadialOmegaAmbient (auxiliaryChartGraph β Y (chartNormal Y) v q))) =ᶠ[𝓝 p]
        fun q => scalarEmb (articleAuxiliaryRadialOmegaAmbient (S (auxiliaryChartGraph β X (chartNormal X) u (sheetReflect c q)))) := eG.fun_comp fun x => scalarEmb (articleAuxiliaryRadialOmegaAmbient x)
    have s1 := s.eq_of_nhds
    have s2 := (s.fderiv (𝕜 := ℝ)).eq_of_nhds
    have s3 := ((s.fderiv (𝕜 := ℝ)).fderiv (𝕜 := ℝ)).eq_of_nhds
    funext i
    rcases i with ⟨k, j⟩ | j
    · change jetOf _ k j.succ p = jetOf _ k j.succ p
      fin_cases j <;> simp [jetOf, h1, h2, h3]
    · change jetOf _ 0 j p = jetOf _ 0 j p
      fin_cases j <;> simp only [jetOf] <;> simp [s1, s2, s3]
  rw [chartCurvature, chartCurvature, eM, mean_reflect hS, hY.eq_of_nhds]
  congr 2
  exact congrArg articleAuxiliaryRadialOmegaProfile (S.norm_map _)

/-- **The auxiliary conormal of a reflected chart**: the reflected height has the same conormal derivative. -/
theorem conormal_reflect {a a' : Entry → ℝ} (h : ∀ i j : Fin 5, dot a' i j = upSign i.succ * upSign j.succ * dot a i j) {u u' : Fin 6 → ℝ} (hu : ∀ m, u' m = upSign m * u m) : conormal a' u' = conormal a u := by
  have d00 : dot a' 0 0 = dot a 0 0 := by rw [h]; simp [upSign]
  have d01 : dot a' 0 1 = -dot a 0 1 := by rw [h]; simp [upSign]
  have d11 : dot a' 1 1 = dot a 1 1 := by rw [h]; simp [upSign]
  have g : gdet a' = gdet a := by simp only [gdet, d00, d01, d11]; ring
  have u1 : u' 1 = u 1 := by rw [hu]; simp [upSign]
  have u2 : u' 2 = -u 2 := by rw [hu]; simp [upSign]
  simp only [conormal, con1, con2, i11, i12, d01, d11, g, u1, u2]
  ring

/-- The scalar products of the derivatives of a reflected chart, in any placement. -/
theorem dot_reflect (S : ExteriorAmbient ≃ₗᵢ[ℝ] ExteriorAmbient) {X Y : Pl → ExteriorAmbient} {c : ℝ} {p : Pl} (hY : Y =ᶠ[𝓝 p] fun q => S (X (sheetReflect c q))) (w w' : Fin 6 → Pl → ℝ) (i j : Fin 5) :
    dot (entries (jetOf Y) w' p) i j = upSign i.succ * upSign j.succ * dot (entries (jetOf X) w (sheetReflect c p)) i j := by
  have d (Z : Pl → ExteriorAmbient) (w : Fin 6 → Pl → ℝ) (q : Pl) (i k : Fin 5) : dot (entries (jetOf Z) w q) i k = ⟪vjet Z q i.succ, vjet Z q k.succ⟫ := by
    rw [inner_eq_sp]
    simp only [dot, entries, Sum.elim_inl, jetOf_eq_vjet, Nonlinear.sp]
  have e (m : Fin 6) : vjet Y p m = upSign m • S (vjet X (sheetReflect c p) m) := by
    refine Eq.trans ?_ (vjet_reflect S X c p m)
    have h1 := hY.eq_of_nhds
    have h2 := (hY.fderiv (𝕜 := ℝ)).eq_of_nhds
    have h3 := ((hY.fderiv (𝕜 := ℝ)).fderiv (𝕜 := ℝ)).eq_of_nhds
    fin_cases m <;> simp [vjet, h1, h2, h3]
  rw [d, d, e, e, real_inner_smul_left, real_inner_smul_right, S.inner_map_map]
  ring


end Steklov.Realization.Nonlinear
