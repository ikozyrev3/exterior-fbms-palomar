module

public import Mathlib.Analysis.Complex.Angle
public import SteklovLean.Realization.Assembly.CutJets
public import SteklovLean.Realization.Nonlinear.CutAssembly
public import SteklovLean.Realization.Nonlinear.CutOperator
public import SteklovLean.Realization.Nonlinear.HeightFunctions
public import SteklovLean.Realization.Nonlinear.TransferEstimate

@[expose] public section

/-! **Matching jets have matching conormal derivatives.** `cutMatch_first`: at an inner point of a cut the height of the sheet has the derivatives `P`, `Q` in the coordinates `(ρ, φ)` of the cut, its value is `s J 0`, and the
auxiliary conormal derivatives of the neck and of the sheet agree. This is the first-order part of the converse of `cutMatch_of_glued`: a height in `X_M` has zero jumps. -/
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
local instance localInstance_53fb4c89_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
local notation "Pl" => ℝ × ℝ

/-- Matching jets match to first order. -/
theorem jetsMatch_first {s : ℝ} {Y X : Pl → ExteriorAmbient} {y p : Pl} {J K : Fin 6 → ℝ} (h : JetsMatch s Y X y p J K) {a b : Pl} (e : fderiv ℝ Y y a = fderiv ℝ X p b) :
    K 1 * b.1 + K 2 * b.2 = s * (J 1 * a.1 + J 2 * a.2) := by
  have z (Z : Pl → ExteriorAmbient) (q c : Pl) : chartCurve Z q 0 c = fderiv ℝ Z q c := by
    have : (fun q => fderiv ℝ Z q (0 : Pl)) = fun _ => 0 := funext fun q => map_zero _
    rw [chartCurve, this]; simp
  have k := h.curve 0 a 0 b (by rw [map_zero, map_zero]) (by rw [z, z, e])
  simpa [jetCurve] using k

/-- The conormal derivative depends only on the first derivatives. -/
theorem conormal_congr (a : Entry → ℝ) {u v : Fin 6 → ℝ} (h1 : u 1 = v 1) (h2 : u 2 = v 2) : conormal a u = conormal a v := by simp only [conormal, h1, h2]

/-- **Equal conormal derivatives.** `ℓ` is the derivative of the height of the sheet in the coordinates of the cut; it is `s J` in the chart of the neck. -/
theorem conormal_of_first {N X Zc : Pl → ExteriorAmbient} {g m : Pl → Pl} {s S φ : ℝ} {D : Set Pl} (C : RegularCut N X Zc g m s S φ D) (hs : |s| = 1) {J : Fin 6 → ℝ} {P Q : ℝ}
    (hP : P = s * (J 1 * (fderiv ℝ g (0, φ) (1, 0)).1 + J 2 * (fderiv ℝ g (0, φ) (1, 0)).2)) (hQ : Q = s * (J 1 * (fderiv ℝ g (0, φ) (0, 1)).1 + J 2 * (fderiv ℝ g (0, φ) (0, 1)).2)) :
    conormal (surfaceEntries N (s * S, φ)) J = con1 (surfaceEntries Zc (0, φ)) * P + con2 (surfaceEntries Zc (0, φ)) * Q := by
  have ss : s * s = 1 := by rw [← sq, ← sq_abs, hs, one_pow]
  have hg : g (0, φ) = (s * S, φ) := C.coord.cut.self_of_nhds rfl
  have along : fderiv ℝ g (0, φ) (0, 1) = (0, 1) := C.coord.along.self_of_nhds rfl
  have across : 0 < s * (fderiv ℝ g (0, φ) (1, 0)).1 := C.coord.across.self_of_nhds
  have dg := C.coord.smooth.differentiableAt (by norm_num)
  let E : Pl →L[ℝ] ℝ := J 1 • ContinuousLinearMap.fst ℝ ℝ ℝ + J 2 • ContinuousLinearMap.snd ℝ ℝ ℝ
  have Ea (v : Pl) : E v = J 1 * v.1 + J 2 * v.2 := by simp [E]
  have k := conormal_comp (X := N) (ψ := g) (v := (0, φ)) (u := E) (by rw [hg]; exact C.neckSmooth.differentiableAt (by norm_num)) dg E.differentiableAt (by rw [along]) (fun h => by rw [h, mul_zero] at across; exact across.false) (by rw [along]; exact one_ne_zero)
    (by rw [hg]; exact gdet_chart_pos C.neckInj)
  have e : (fun x => N (g x)) =ᶠ[𝓝 ((0, φ) : Pl)] Zc := C.neck
  have dE : fderiv ℝ (fun v => E (g v)) (0, φ) = E.comp (fderiv ℝ g (0, φ)) := (E.hasFDerivAt.comp _ dg.hasFDerivAt).fderiv
  rw [surfaceEntries_congr e, hg] at k
  have sg : (fderiv ℝ g (0, φ) (1, 0)).1 / |(fderiv ℝ g (0, φ) (1, 0)).1| = s := by
    set t := (fderiv ℝ g (0, φ) (1, 0)).1
    have t0 : t ≠ 0 := fun h => by rw [h, mul_zero] at across; exact across.false
    have : |t| = s * t := by rw [← abs_of_pos across, abs_mul, hs, one_mul]
    rw [this, div_eq_iff (by rw [← this]; exact abs_ne_zero.mpr t0), ← mul_assoc, ss, one_mul]
  rw [sg] at k
  have kJ : conormal (surfaceEntries N (s * S, φ)) (vjet E (s * S, φ)) = conormal (surfaceEntries N (s * S, φ)) J := conormal_congr _ (by
      change fderiv ℝ E (s * S, φ) (1, 0) = _; rw [E.fderiv, Ea]; simp) (by
      change fderiv ℝ E (s * S, φ) (0, 1) = _; rw [E.fderiv, Ea]; simp)
  rw [kJ] at k
  have k2 : conormal (surfaceEntries Zc (0, φ)) (vjet (fun v => E (g v)) (0, φ)) = con1 (surfaceEntries Zc (0, φ)) * (s * P) + con2 (surfaceEntries Zc (0, φ)) * (s * Q) := by
    have j1 : vjet (fun v => E (g v)) (0, φ) 1 = s * P := by
      change fderiv ℝ (fun v => E (g v)) (0, φ) (1, 0) = _
      rw [dE, ContinuousLinearMap.comp_apply, Ea, hP, ← mul_assoc, ss, one_mul]
    have j2 : vjet (fun v => E (g v)) (0, φ) 2 = s * Q := by
      change fderiv ℝ (fun v => E (g v)) (0, φ) (0, 1) = _
      rw [dE, ContinuousLinearMap.comp_apply, Ea, hQ, ← mul_assoc, ss, one_mul]
    rw [conormal, j1, j2]
  rw [k2] at k
  linear_combination (-s) * k + (con1 (surfaceEntries Zc (0, φ)) * P + con2 (surfaceEntries Zc (0, φ)) * Q - conormal (surfaceEntries N (s * S, φ)) J) * ss

/-- **The first-order content of the cut condition.** -/
theorem cutMatch_first {H : SheetHeightData} {j : Fin H.T.γ ⊕ Fin H.T.β} {N X Zc : Pl → ExteriorAmbient} {g m : Pl → Pl} {s S φ : ℝ} {D : Set Pl} (C : RegularCut N X Zc g m s S φ D) (hs : |s| = 1)
    (em : ∀ z, m z = centrePolar (sheetTau H.T.tF j) (mixAngle H.T.θF H.T.θH j) (-(z.1 + Real.log (sheetHole H.R H.T.tF j)), z.2)) (inner : H.Inner j φ) {J : Fin 6 → ℝ} {u : H.Space} (h : H.CutJetMatch j X s N (s * S, φ) φ J u) :
    H.toFun u (m (0, φ)) = s * J 0 ∧ ∃ P Q : ℝ, HasDerivWithinAt (fun ρ => H.toFun u (m (ρ, φ))) P (Ici 0) 0 ∧ HasDerivAt (fun θ => H.toFun u (m (0, θ))) Q φ ∧
      conormal (surfaceEntries N (s * S, φ)) J = con1 (surfaceEntries Zc (0, φ)) * P + con2 (surfaceEntries Zc (0, φ)) * Q := by
  obtain ⟨K, hK, -⟩ := H.exists_jet j u (lt_add_one ‖u‖)
  have M := h inner K hK
  let L := Real.log (sheetHole H.R H.T.tF j)
  let Po := centrePolar (sheetTau H.T.tF j) (mixAngle H.T.θF H.T.θH j)
  let μ : Pl → Pl := fun z => (-(z.1 + L), z.2)
  have em' : m = fun z => Po (μ z) := funext em
  have cu : μ (0, φ) = H.cut j φ := Prod.ext (by change -(0 + L) = -L; rw [zero_add]) rfl
  have hg : g (0, φ) = (s * S, φ) := C.coord.cut.self_of_nhds rfl
  have dμ : HasFDerivAt μ ((-ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)) (0, φ) := ((hasFDerivAt_fst.add_const L).neg).prodMk hasFDerivAt_snd
  have sP : ContDiff ℝ 3 Po := by
    change ContDiff ℝ 3 fun z : Pl => (sheetTau H.T.tF j + Real.exp (-z.1) * Real.cos z.2, mixAngle H.T.θF H.T.θH j + Real.exp (-z.1) * Real.sin z.2)
    fun_prop
  have dX : DifferentiableAt ℝ (fun z => X (Po z)) (H.cut j φ) := by
    have := C.sheetSmooth.self_of_nhds
    rw [em'] at this
    rw [← cu]
    exact (ContDiffAt.comp (g := X) _ this sP.contDiffAt).differentiableAt (by norm_num)
  have eN : fderiv ℝ Zc (0, φ) = (fderiv ℝ N (s * S, φ)).comp (fderiv ℝ g (0, φ)) := by
    have e : (fun x => N (g x)) =ᶠ[𝓝 ((0, φ) : Pl)] Zc := C.neck
    rw [← e.fderiv_eq, ← hg]
    exact fderiv_comp _ (by rw [hg]; exact C.neckSmooth.differentiableAt (by norm_num)) (C.coord.smooth.differentiableAt (by norm_num))
  have eX : fderiv ℝ Zc (0, φ) = (fderiv ℝ (fun z => X (Po z)) (H.cut j φ)).comp ((-ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)) := by
    have e : (fun z => X (Po (μ z))) =ᶠ[𝓝 ((0, φ) : Pl)] Zc := by have := C.sheet; rwa [em'] at this
    rw [← e.fderiv_eq]
    rw [← cu] at dX ⊢
    exact (dX.hasFDerivAt.comp _ dμ).fderiv
  have fst (v : Pl) := jetsMatch_first M (a := fderiv ℝ g (0, φ) v) (b := (-v.1, v.2)) (by
    have := DFunLike.congr_fun (eN.symm.trans eX) v
    exact this)
  have f1 := fst (1, 0)
  have f2 := fst (0, 1)
  have dK : HasFDerivWithinAt (H.polar j u) (realCoordinateDifferential (K 1 (H.cut j φ)) (K 2 (H.cut j φ))) (Iic (-L) ×ˢ univ) (H.cut j φ) := by
    have a := (hK.2.1 _ (SheetHeightData.near_subset inner.mem)).mono SheetHeightData.near_subset
    have b := a.congr (fun z hz => (hK.1 z (SheetHeightData.near_subset hz)).symm) (hK.1 _ (SheetHeightData.near_subset inner.mem)).symm
    refine b.mono_of_mem_nhdsWithin ?_
    have c : Continuous fun z : Pl => (centrePolar (sheetTau H.T.tF j) (mixAngle H.T.θF H.T.θH j) z).1 := by unfold centrePolar; fun_prop
    exact inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (((isOpen_lt continuous_const c).inter (isOpen_lt (f := fun z : Pl => Real.exp (-z.1)) (g := fun _ => H.T.κ j) (by fun_prop) continuous_const)).mem_nhds inner.mem.2))
  have pol (z : Pl) : H.toFun u (m z) = H.polar j u (μ z) := by rw [em']; rfl
  refine ⟨?_, -K 1 (H.cut j φ), K 2 (H.cut j φ), ?_, ?_, ?_⟩
  · rw [pol, cu, ← hK.1 _ (SheetHeightData.near_subset inner.mem)]
    exact M.value
  · have l : HasDerivWithinAt (fun ρ : ℝ => μ (ρ, φ)) (-1, 0) (Ici 0) 0 := (((hasDerivAt_id (0 : ℝ)).add_const L).neg.prodMk (hasDerivAt_const (0 : ℝ) φ)).hasDerivWithinAt
    have k := HasFDerivWithinAt.comp_hasDerivWithinAt_of_eq (t := Iic (-L) ×ˢ univ) (0 : ℝ) dK l (fun ρ (hρ : 0 ≤ ρ) => ⟨by change -(ρ + L) ≤ -L; linarith, trivial⟩) cu.symm
    refine (k.congr (fun ρ _ => pol _) (pol _)).congr_deriv ?_
    simp [realCoordinateDifferential_apply]
  · have l : HasDerivAt (fun θ : ℝ => μ (0, θ)) (0, 1) φ := (hasDerivAt_const φ (-(0 + L))).prodMk (hasDerivAt_id φ)
    have k := HasFDerivWithinAt.comp_hasDerivWithinAt_of_eq (t := Iic (-L) ×ˢ univ) (s := univ) φ dK l.hasDerivWithinAt (fun θ _ => ⟨by change -(0 + L) ≤ -L; linarith, trivial⟩) cu.symm
    rw [hasDerivWithinAt_univ] at k
    refine (k.congr_of_eventuallyEq (Eventually.of_forall fun θ => pol _)).congr_deriv ?_
    simp [realCoordinateDifferential_apply]
  · refine conormal_of_first C hs ?_ ?_
    · rw [← f1]; ring
    · rw [← f2]; ring


end Steklov.Realization.Nonlinear
