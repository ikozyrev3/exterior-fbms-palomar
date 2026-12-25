module

public import SteklovLean.Realization.Assembly.CutMatching
public import SteklovLean.Realization.Nonlinear.ClosedJetExtension
public import SteklovLean.Realization.Nonlinear.CutAssembly

@[expose] public section

/-! **Solutions of the projected equation are global heights.** If the height formed by the neck and the sheet is `C²` at a point of a cut, the cut condition of `X_M` holds there (`cutMatch_of_glued`). `projected_global`: a small solution `x = (u, z)` of the projected
equation with zero jumps lies in `X_M`, if all cuts of the surface satisfy `IsFullCut`, `IsHalfCut`, and the height of the pieces is one `C²` function in the coordinates of every cut, up to the free boundary. -/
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
local instance localInstance_6e849b1b_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
local notation "Pl" => ℝ × ℝ

/-- All derivatives of an extension of a neck height at the end are the entries of the jet. -/
theorem extension_jets {S : ℝ} (hS : 0 < S) {α : ℝ≥0} (U : NeckC2HolderJet hS.le α) {s : ℝ} (hs : |s| = 1) {φ : ℝ} {E : Pl → ℝ} (hE : ContDiffAt ℝ 2 E (s * S, φ))
    (EU : ∀ᶠ q in 𝓝 ((s * S, φ) : Pl), s * q.1 ≤ S → E q = heightJet hS.le U 0 q) (m : Fin 6) : heightJet hS.le U m (s * S, φ) = vjet E (s * S, φ) m := by
  have ss : s * s = 1 := by rw [← sq, ← sq_abs, hs, one_pow]
  let c : ℝ → Pl := fun t => (s * (S - t), φ)
  have ct : Tendsto c (𝓝[>] 0) (𝓝 (s * S, φ)) := by
    have : ContinuousAt c 0 := by fun_prop
    have h := this.tendsto
    simp only [c, sub_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  have ev : ∀ᶠ t in 𝓝[>] (0 : ℝ), |(c t).1| < S := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hS)] with t (h1 : 0 < t) (h2 : t < S)
    change |s * (S - t)| < S
    rw [abs_mul, hs, one_mul, abs_of_pos (by linarith)]; linarith
  have eq : ∀ᶠ t in 𝓝[>] (0 : ℝ), heightJet hS.le U m (c t) = vjet E (c t) m := by
    filter_upwards [ev, ct.eventually (eventually_eventually_nhds.mpr EU)] with t h1 h2
    have o : ∀ᶠ q in 𝓝 (c t), |q.1| < S := (isOpen_lt (by fun_prop : Continuous fun q : Pl => |q.1|) continuous_const).mem_nhds h1
    have e : E =ᶠ[𝓝 (c t)] heightJet hS.le U 0 := by
      filter_upwards [h2, o] with q a b
      refine a ((le_abs_self _).trans ?_)
      rw [abs_mul, hs, one_mul]; exact b.le
    rw [← (heightJet_vjet hS.le U).2 _ h1 m]
    simp only [vjet, e.fderiv_eq, e.fderiv.fderiv_eq, e.self_of_nhds]
  have c1 : ContinuousAt (fderiv ℝ E) (s * S, φ) := (hE.fderiv_right (m := 1) (by norm_num)).continuousAt
  have c2 : ContinuousAt (fderiv ℝ (fderiv ℝ E)) (s * S, φ) := ((hE.fderiv_right (m := 1) (by norm_num)).fderiv_right (m := 0) (by norm_num)).continuousAt
  have cE : ContinuousAt (fun q => vjet E q m) (s * S, φ) := by
    fin_cases m
    exacts [hE.continuousAt, c1.clm_apply continuousAt_const, c1.clm_apply continuousAt_const, (c2.clm_apply continuousAt_const).clm_apply continuousAt_const, (c2.clm_apply continuousAt_const).clm_apply continuousAt_const,
      (c2.clm_apply continuousAt_const).clm_apply continuousAt_const]
  exact tendsto_nhds_unique (((heightJet_continuous hS.le U m).tendsto _).comp ct) ((cE.tendsto.comp ct).congr' (eq.mono fun _ h => h.symm))

/-- **The cut condition from one `C²` height.** `m` is the map from the coordinates of the cut to the sheet, `w` the height in these coordinates. -/
theorem cutMatch_of_glued {H : SheetHeightData} {j : Fin H.T.γ ⊕ Fin H.T.β} {N X Zc : Pl → ExteriorAmbient} {g m : Pl → Pl} {s S φ : ℝ} {D : Set Pl} (C : RegularCut N X Zc g m s S φ D) (hs : |s| = 1) (hS : 0 < S)
    (em : ∀ z, m z = centrePolar (sheetTau H.T.tF j) (mixAngle H.T.θF H.T.θH j) (-(z.1 + Real.log (sheetHole H.R H.T.tF j)), z.2)) {α : ℝ≥0} (U : NeckC2HolderJet hS.le α) (u : H.Space) {w : Pl → ℝ} (hw : ContDiffAt ℝ 2 w (0, φ))
    (wU : ∀ᶠ z in 𝓝 ((0, φ) : Pl), z.1 ≤ 0 → w z = s * heightJet hS.le U 0 (g z)) (wu : ∀ᶠ z in 𝓝 ((0, φ) : Pl), 0 ≤ z.1 → w z = H.toFun u (m z)) :
    H.CutJetMatch j X s N (s * S, φ) φ (fun k => heightJet hS.le U k (s * S, φ)) u := by
  intro inner K hK
  let L := Real.log (sheetHole H.R H.T.tF j)
  let P := centrePolar (sheetTau H.T.tF j) (mixAngle H.T.θF H.T.θH j)
  let μ : Pl → Pl := fun z => (-(z.1 + L), z.2)
  let ν : Pl → Pl := fun z => (-(z.1 + L), z.2)
  have νμ (z : Pl) : ν (μ z) = z := Prod.ext (by change -(-(z.1 + L) + L) = z.1; ring) rfl
  have sμ : ContDiff ℝ 3 μ := by fun_prop
  have sP : ContDiff ℝ 3 P := by
    change ContDiff ℝ 3 fun z : Pl => (sheetTau H.T.tF j + Real.exp (-z.1) * Real.cos z.2, mixAngle H.T.θF H.T.θH j + Real.exp (-z.1) * Real.sin z.2)
    fun_prop
  have em' : m = fun z => P (μ z) := funext em
  have cu : μ (0, φ) = H.cut j φ := Prod.ext (by change -(0 + L) = -L; rw [zero_add]) rfl
  have hg : g (0, φ) = (s * S, φ) := C.coord.cut.self_of_nhds rfl
  obtain ⟨E, sE, EU⟩ := heightJet_extension hS U hs φ
  have cg := C.coord.smooth.continuousAt
  rw [ContinuousAt, hg] at cg
  have jμ : planeJac μ (0, φ) ≠ 0 := by
    have d : HasFDerivAt μ ((-ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)) (0, φ) := ((hasFDerivAt_fst.add_const L).neg).prodMk hasFDerivAt_snd
    rw [planeJac, d.fderiv]; norm_num
  have F2 : ContDiffAt ℝ 2 (fun z => w (ν z)) (H.cut j φ) := by
    rw [← cu]
    exact ContDiffAt.comp (g := w) _ (by rw [νμ]; exact hw) (sμ.of_le (by norm_num)).contDiffAt
  have sub := SheetHeightData.near_subset (H := H) (j := j)
  have hKn : IsPatchJet (H.near j) (H.polar j u) K :=
    ⟨fun z hz => hK.1 z (sub hz), fun z hz => (hK.2.1 z (sub hz)).mono sub, fun z hz => (hK.2.2.1 z (sub hz)).mono sub, fun z hz => (hK.2.2.2 z (sub hz)).mono sub⟩
  have k := fun k => patchJet_eq_vjet SheetHeightData.near_unique hKn (F := fun z => w (ν z)) inner.mem F2 (by
    have ct : Tendsto ν (𝓝 (H.cut j φ)) (𝓝 (0, φ)) := by
      have := (sμ.continuous.tendsto (H.cut j φ))
      rw [← cu] at this ⊢
      have e : μ (μ (0, φ)) = (0, φ) := νμ _
      rwa [e] at this
    filter_upwards [nhdsWithin_le_nhds (ct.eventually wu), self_mem_nhdsWithin] with z h1 h2
    have h3 : z.1 ≤ -L := h2.1.1
    rw [h1 (by change 0 ≤ -(z.1 + L); linarith), em']
    exact congrArg (fun z => H.toFun u (P z)) (νμ z).symm) k
  have r := jetsMatch_of_glued (Y := N) (X := fun z => X (P z)) (Zc := Zc) (g := g) (μ := μ) (p := (0, φ)) (E := E) (F := fun z => w (ν z)) (w := w) (s := s) (C.coord.smooth.of_le (by norm_num)) (sμ.of_le (by norm_num)).contDiffAt C.coord.jacobian.self_of_nhds jμ
    C.neck (by have := C.sheet; rwa [em'] at this) (by rw [hg]; exact C.neckSmooth.of_le (by norm_num)) (by
      have := C.sheetSmooth.self_of_nhds
      rw [em'] at this
      exact (ContDiffAt.comp (g := X) _ this sP.contDiffAt).of_le (by norm_num)) (injective_of_cross (C.immersion hg).self_of_nhds.2) (by rw [hg]; exact sE) (by rw [cu]; exact F2) hw rfl
    (by
      filter_upwards [wU, cg.eventually EU, C.coord.inner, C.coord.cut] with z h1 h2 h3 h4 z0
      rw [h1 z0, h2]
      rcases z0.lt_or_eq with h | h
      · exact (h3 h).le
      · rw [h4 h]
        change s * (s * S) ≤ S
        rw [← mul_assoc, ← sq, ← sq_abs, hs]; linarith)
    (Eventually.of_forall fun z _ => congrArg w (νμ z).symm) (J := fun k => heightJet hS.le U k (s * S, φ)) (K := fun k => K k (H.cut j φ)) (fun m => by rw [hg]; exact extension_jets hS U hs sE EU m) (fun m => by rw [cu]; exact k m)
  rw [hg, cu] at r
  exact r


end Steklov.Realization.Nonlinear
