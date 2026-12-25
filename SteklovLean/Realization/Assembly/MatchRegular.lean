module

public import SteklovLean.Realization.Assembly.SolutionMatching
public import SteklovLean.Realization.Nonlinear.CutMatching

@[expose] public section

/-! **Matching jets make the glued height `C²`.** The converse of `jetsMatch_of_glued` and `cutMatch_of_glued`: if the 2-jets of the neck height and of the sheet height match along a cut (this is the definition of `X_M`), the height formed by both is of class `C²` across the cut. No equation is used. -/
noncomputable section
open scoped NNReal ContDiff Topology
open Set Filter Metric Function
namespace Steklov.Realization.Nonlinear
open Analytic Holder Neck Interface Jets Analytic.Collar
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.FreeBoundary
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
local instance localInstance_e1716126_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
local notation "Pl" => ℝ × ℝ


/-- A continuous symmetric bilinear form on the plane is determined by its quadratic form. -/
theorem bilinear_eq_of_quadratic {A B : Pl →L[ℝ] Pl →L[ℝ] ℝ} (sA : ∀ v w, A v w = A w v) (sB : ∀ v w, B v w = B w v) (h : ∀ v, A v v = B v v) : A = B := by
  refine ContinuousLinearMap.ext fun v => ContinuousLinearMap.ext fun w => ?_
  have k := h (v + w)
  simp only [map_add, ContinuousLinearMap.add_apply] at k
  linarith [h v, h w, sA v w, sB v w]

/-- **Matching jets give equal derivatives in the coordinates of the cut.** -/
theorem derivatives_of_match {Y X Zc : Pl → ExteriorAmbient} {g μ : Pl → Pl} {p : Pl} (hg : ContDiffAt ℝ 2 g p) (hμ : ContDiffAt ℝ 2 μ p) (eY : ∀ᶠ z in 𝓝 p, Y (g z) = Zc z) (eX : ∀ᶠ z in 𝓝 p, X (μ z) = Zc z)
    (hY : ContDiffAt ℝ 2 Y (g p)) (hX : ContDiffAt ℝ 2 X (μ p)) {E F : Pl → ℝ} (hE : ContDiffAt ℝ 2 E (g p)) (hF : ContDiffAt ℝ 2 F (μ p)) {s : ℝ} {J K : Fin 6 → ℝ} (hJ : ∀ m, J m = vjet E (g p) m) (hK : ∀ m, K m = vjet F (μ p) m)
    (h : JetsMatch s Y X (g p) (μ p) J K) : s * E (g p) = F (μ p) ∧ fderiv ℝ (fun z => s * E (g z)) p = fderiv ℝ (fun z => F (μ z)) p ∧ fderiv ℝ (fderiv ℝ fun z => s * E (g z)) p = fderiv ℝ (fderiv ℝ fun z => F (μ z)) p := by
  have eY' : (fun z => Y (g z)) =ᶠ[𝓝 p] Zc := eY
  have eX' : (fun z => X (μ z)) =ᶠ[𝓝 p] Zc := eX
  have fY : fderiv ℝ Zc p = (fderiv ℝ Y (g p)).comp (fderiv ℝ g p) := by rw [← eY'.fderiv_eq]; exact fderiv_comp p (hY.differentiableAt (by norm_num)) (hg.differentiableAt (by norm_num))
  have fX : fderiv ℝ Zc p = (fderiv ℝ X (μ p)).comp (fderiv ℝ μ p) := by rw [← eX'.fderiv_eq]; exact fderiv_comp p (hX.differentiableAt (by norm_num)) (hμ.differentiableAt (by norm_num))
  have sE : ContDiffAt ℝ 2 (fun z => s * E (g z)) p := contDiffAt_const.mul (hE.comp p hg)
  have sF : ContDiffAt ℝ 2 (fun z => F (μ z)) p := hF.comp p hμ
  have key (v a : Pl) : curveTwo (fun z => s * E (g z)) p v a = curveTwo (fun z => F (μ z)) p v a := by
    have k := h.curve (fderiv ℝ g p v) (curveTwo g p v a) (fderiv ℝ μ p v) (curveTwo μ p v a) (by
      have := fY.symm.trans fX
      exact congrArg (fun T => T v) this) (by
      rw [chartCurve_eq hY, chartCurve_eq hX, ← curveTwo_comp hY hg, ← curveTwo_comp hX hμ, curveTwo_congr eY', curveTwo_congr eX'])
    rw [jetCurve_eq hF hK, jetCurve_eq hE hJ, ← curveTwo_comp hF hμ, ← curveTwo_comp hE hg] at k
    rw [k]
    exact curveTwo_const_mul s (fun z => E (g z)) p v a
  have d1 : fderiv ℝ (fun z => s * E (g z)) p = fderiv ℝ (fun z => F (μ z)) p := ContinuousLinearMap.ext fun a => by
    have := key 0 a
    simpa [curveTwo] using this
  refine ⟨?_, d1, bilinear_eq_of_quadratic (fun v w => (sE.isSymmSndFDerivAt (by simp)).eq v w) (fun v w => (sF.isSymmSndFDerivAt (by simp)).eq v w) fun v => ?_⟩
  · have := h.value
    rw [hK, hJ] at this
    exact this.symm
  · have := key v 0
    simpa [curveTwo] using this

/-- **The glued height is `C²` across a cut where the jets match.** `Gv` extends the sheet height, in the coordinates of the cut. -/
theorem glued_of_cutMatch {H : SheetHeightData} {j : Fin H.T.γ ⊕ Fin H.T.β} {N X Zc : Pl → ExteriorAmbient} {g m : Pl → Pl} {s S φ : ℝ} {D : Set Pl} (C : RegularCut N X Zc g m s S φ D) (hs : |s| = 1) (hS : 0 < S)
    (em : ∀ z, m z = centrePolar (sheetTau H.T.tF j) (mixAngle H.T.θF H.T.θH j) (-(z.1 + Real.log (sheetHole H.R H.T.tF j)), z.2)) {α : ℝ≥0} (U : NeckC2HolderJet hS.le α) (u : H.Space) {Gv : Pl → ℝ} (sG : ContDiffAt ℝ 2 Gv (0, φ))
    (eG : ∀ᶠ z in 𝓝 ((0, φ) : Pl), 0 ≤ z.1 → Gv z = H.toFun u (m z)) (inn : ∀ᶠ ψ in 𝓝 φ, H.Inner j ψ) (mat : ∀ᶠ ψ in 𝓝 φ, H.CutJetMatch j X s N (s * S, ψ) ψ (fun k => heightJet hS.le U k (s * S, ψ)) u) :
    ContDiffAt ℝ 2 (fun z => if z.1 ≤ 0 then s * heightJet hS.le U 0 (g z) else H.toFun u (m z)) (0, φ) := by
  have ss : s * s = 1 := by rw [← sq, ← sq_abs, hs, one_pow]
  obtain ⟨K, hK, -⟩ := H.exists_jet j u (lt_add_one _)
  let L := Real.log (sheetHole H.R H.T.tF j)
  let P := centrePolar (sheetTau H.T.tF j) (mixAngle H.T.θF H.T.θH j)
  let μ : Pl → Pl := fun z => (-(z.1 + L), z.2)
  have νμ (z : Pl) : μ (μ z) = z := Prod.ext (by change -(-(z.1 + L) + L) = z.1; ring) rfl
  have sμ : ContDiff ℝ 3 μ := by fun_prop
  have sP : ContDiff ℝ 3 P := by
    change ContDiff ℝ 3 fun z : Pl => (sheetTau H.T.tF j + Real.exp (-z.1) * Real.cos z.2, mixAngle H.T.θF H.T.θH j + Real.exp (-z.1) * Real.sin z.2)
    fun_prop
  have em' : m = fun z => P (μ z) := funext em
  have cu (ψ : ℝ) : μ (0, ψ) = H.cut j ψ := Prod.ext (by change -(0 + L) = -L; rw [zero_add]) rfl
  have hg : g (0, φ) = (s * S, φ) := C.coord.cut.self_of_nhds rfl
  obtain ⟨E, sE, EU⟩ := heightJet_extension hS U hs φ
  have cg := C.coord.smooth.continuousAt
  rw [ContinuousAt, hg] at cg
  have snd : Tendsto (fun z : Pl => z.2) (𝓝 ((0, φ) : Pl)) (𝓝 φ) := continuous_snd.tendsto _
  have sub := SheetHeightData.near_subset (H := H) (j := j)
  have hKn : IsPatchJet (H.near j) (H.polar j u) K :=
    ⟨fun z hz => hK.1 z (sub hz), fun z hz => (hK.2.1 z (sub hz)).mono sub, fun z hz => (hK.2.2.1 z (sub hz)).mono sub, fun z hz => (hK.2.2.2 z (sub hz)).mono sub⟩
  -- the derivatives of both extensions agree on the cut
  have jets : ∀ᶠ z in 𝓝 ((0, φ) : Pl), z.1 = 0 → s * E (g z) = Gv z ∧ fderiv ℝ (fun z => s * E (g z)) z = fderiv ℝ Gv z ∧ fderiv ℝ (fderiv ℝ fun z => s * E (g z)) z = fderiv ℝ (fderiv ℝ Gv) z := by
    filter_upwards [C.coord.cut, C.coord.smooth.eventually (by simp), eventually_eventually_nhds.mpr C.neck, eventually_eventually_nhds.mpr C.sheet, C.sheetSmooth, cg.eventually (C.neckSmooth.eventually (by simp)), cg.eventually (sE.eventually (by simp)), cg.eventually (eventually_eventually_nhds.mpr EU), sG.eventually (by simp), eventually_eventually_nhds.mpr eG, snd.eventually inn, snd.eventually mat]
      with z h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 z0
    have gz : g z = (s * S, z.2) := h1 z0
    have ez : z = (0, z.2) := Prod.ext z0 rfl
    have mz : μ z = H.cut j z.2 := by rw [← cu z.2, ← ez]
    have F2 : ContDiffAt ℝ 2 (fun q => Gv (μ q)) (μ z) := ContDiffAt.comp (g := Gv) _ (by rw [νμ]; exact h9) (sμ.of_le (by norm_num)).contDiffAt
    have ct : Tendsto μ (𝓝 (H.cut j z.2)) (𝓝 z) := by
      have := sμ.continuous.tendsto (H.cut j z.2)
      rw [← mz, νμ] at this
      rwa [mz] at this
    have k := fun k => patchJet_eq_vjet SheetHeightData.near_unique hKn (F := fun q => Gv (μ q)) h11.mem (by rw [← mz]; exact F2) (by
      filter_upwards [nhdsWithin_le_nhds (ct.eventually h10), self_mem_nhdsWithin] with q a1 a2
      have a3 : q.1 ≤ -L := a2.1.1
      rw [a1 (by change 0 ≤ -(q.1 + L); linarith), em']
      exact congrArg (fun q => H.toFun u (P q)) (νμ q).symm) k
    have M := h12 h11 K hK
    rw [← mz, ← gz] at M
    have r := derivatives_of_match (g := g) (μ := μ) (p := z) (E := E) (F := fun q => Gv (μ q)) (h2.of_le (by norm_num)) (sμ.of_le (by norm_num)).contDiffAt h3 (by rw [em'] at h4; exact h4) (h6.of_le (by norm_num)) (by
      rw [em'] at h5
      exact ContDiffAt.comp (g := X) _ (h5.of_le (by norm_num)) (sP.of_le (by norm_num)).contDiffAt) h7 F2 (fun k => by rw [gz] at h7 h8 ⊢; exact extension_jets hS U hs h7 h8 k) (fun i => by rw [mz]; exact k i) M
    simpa only [νμ] using r
  refine contDiffAt_across_cut (F := fun z => s * E (g z)) (G := Gv) (contDiffAt_const.mul (ContDiffAt.comp (g := E) _ (by rw [hg]; exact sE) (C.coord.smooth.of_le (by norm_num)))) sG ?_ ?_ (jets.mono fun z h z0 => by rw [(h z0).2.1]) (jets.mono fun z h z0 _ _ _ _ => by rw [(h z0).2.2])
  · filter_upwards [C.coord.inner, C.coord.cut, cg.eventually EU] with z h1 h2 h3 z0
    rw [ite_eq_left z0, h3 ?_]
    rcases z0.lt_or_eq with h | h
    · exact (h1 h).le
    · rw [h2 h, ← mul_assoc, ss, one_mul]
  · filter_upwards [eG, jets, C.coord.cut, cg.eventually EU] with z h1 h2 h3 h4 z0
    rcases z0.lt_or_eq with h | h
    · rw [ite_eq_right (not_le.mpr h), h1 z0]
    · rw [ite_eq_left h.symm.le, ← h4 (by rw [h3 h.symm, ← mul_assoc, ss, one_mul])]
      exact (h2 h.symm).1


end Steklov.Realization.Nonlinear
