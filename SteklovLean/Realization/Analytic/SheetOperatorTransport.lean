module

public import SteklovLean.Realization.Analytic.DoublingNeckTransport
public import SteklovLean.Realization.Analytic.DoublingSheetFamily
public import SteklovLean.Realization.Analytic.SourceIsomorphism

@[expose] public section

/-! **lem:continuity, the interior operators of the moving sheets.** `IsSheetOperator Y N` says that `N u = 𝔯² J_Y u` on the sheet, for the conjugated Jacobi operator `J_Y` of the chart `Y`. Composition with an identification `Φ`
of two sheets changes an operator that reads `Y` into one that reads `Y ∘ Φ` (`IsSheetOperator.transport`). For the doubling the operators of the glued sheets for the forces `F`, moved to the sheet of the force `0`, are
therefore the continuous family of `doubling_sheet_operator_continuous`. -/
noncomputable section
open scoped NNReal Topology ContDiff
namespace Steklov.Realization.Analytic
open Holder Neck Set Filter Jets Metric Collar Interface
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.ForceBallField SteklovLean.Realization.Finite.InitialError SteklovLean.Realization.Finite.AnnulusGraph
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
local instance localInstance_51e48d25_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- `smoothJet` is the jet of the scalar function. -/
theorem smoothJet_eq_scalarJet {u : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hu : ContDiffAt ℝ 2 u p) (m : Fin 6) : smoothJet u m p = scalarJet u m p := by
  have d : ∀ᶠ q in 𝓝 p, DifferentiableAt ℝ u q := (hu.eventually (by simp)).mono fun q h => h.differentiableAt (by norm_num)
  have d2 : DifferentiableAt ℝ (fderiv ℝ u) p := (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  let E : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) := scalarEmb.toContinuousLinearMap
  have e0 (x : ℝ) : (E x) 0 = x := by change (EuclideanSpace.single (0 : Fin 1) x) 0 = x; simp
  have e1 : fderiv ℝ (fun q => scalarEmb (u q)) =ᶠ[𝓝 p] fun q => E.comp (fderiv ℝ u q) := d.mono fun q h => (E.hasFDerivAt.comp q h.hasFDerivAt).fderiv
  have e2 : fderiv ℝ (fderiv ℝ fun q => scalarEmb (u q)) p = (ContinuousLinearMap.compL ℝ (ℝ × ℝ) ℝ _ E).comp (fderiv ℝ (fderiv ℝ u) p) := by
    rw [e1.fderiv_eq]
    exact ((ContinuousLinearMap.compL ℝ (ℝ × ℝ) ℝ _ E).hasFDerivAt.comp p d2.hasFDerivAt).fderiv
  have p2 (v w : ℝ × ℝ) : partialD v (partialD w u) p = fderiv ℝ (fderiv ℝ u) p v w := by
    have h := d2.hasFDerivAt.clm_apply (hasFDerivAt_const w p)
    change fderiv ℝ (fun q => fderiv ℝ u q w) p v = _
    rw [h.fderiv]
    simp
  fin_cases m
  · exact (e0 _).symm
  · exact ((congrArg (fun T : (ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 1) => (T (1, 0)) 0) e1.self_of_nhds).trans (e0 _)).symm
  · exact ((congrArg (fun T : (ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 1) => (T (0, 1)) 0) e1.self_of_nhds).trans (e0 _)).symm
  · exact (p2 _ _).trans ((congrArg (fun T : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 1) => (T (1, 0) (1, 0)) 0) e2).trans (e0 _)).symm
  · exact (p2 _ _).trans ((congrArg (fun T : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 1) => (T (0, 1) (1, 0)) 0) e2).trans (e0 _)).symm
  · exact (p2 _ _).trans ((congrArg (fun T : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 1) => (T (0, 1) (0, 1)) 0) e2).trans (e0 _)).symm

/-- The jet of a composition with a change of the coordinates of the plane. -/
theorem smoothJet_comp {u : ℝ × ℝ → ℝ} {ψ : ℝ × ℝ → ℝ × ℝ} {v : ℝ × ℝ} (hu : ContDiffAt ℝ 2 u (ψ v)) (hψ : ContDiffAt ℝ 2 ψ v) :
    (fun m => smoothJet (fun q => u (ψ q)) m v) = (planeJet ψ v).pullJet fun m => smoothJet u m (ψ v) := by
  have h1 : (fun m => smoothJet (fun q => u (ψ q)) m v) = fun m => scalarJet (fun q => u (ψ q)) m v := funext (smoothJet_eq_scalarJet (hu.comp v hψ))
  have h2 : (fun m => smoothJet u m (ψ v)) = fun m => scalarJet u m (ψ v) := funext (smoothJet_eq_scalarJet hu)
  rw [h1, h2]
  exact jetOf_comp (scalarEmb.contDiff.contDiffAt.comp _ hu) hψ 0

/-- A map with a differentiable left inverse has an invertible derivative. -/
theorem planeJet_det_ne_zero {ψ χ : ℝ × ℝ → ℝ × ℝ} {v : ℝ × ℝ} (h : ∀ p, χ (ψ p) = p) (hψ : DifferentiableAt ℝ ψ v) (hχ : DifferentiableAt ℝ χ (ψ v)) : (planeJet ψ v).det ≠ 0 := by
  intro e
  have d := hχ.hasFDerivAt.comp v hψ.hasFDerivAt
  rw [show χ ∘ ψ = id from funext h] at d
  have i := d.unique (hasFDerivAt_id v)
  set B := fderiv ℝ χ (ψ v)
  have i1 : B (fderiv ℝ ψ v (1, 0)) = (1, 0) := congrArg (fun T : (ℝ × ℝ) →L[ℝ] ℝ × ℝ => T (1, 0)) i
  have i2 : B (fderiv ℝ ψ v (0, 1)) = (0, 1) := congrArg (fun T : (ℝ × ℝ) →L[ℝ] ℝ × ℝ => T (0, 1)) i
  change (fderiv ℝ ψ v (1, 0)).1 * (fderiv ℝ ψ v (0, 1)).2 - (fderiv ℝ ψ v (1, 0)).2 * (fderiv ℝ ψ v (0, 1)).1 = 0 at e
  generalize fderiv ℝ ψ v (1, 0) = x at e i1
  generalize fderiv ℝ ψ v (0, 1) = y at e i2
  have z1 : y.2 • x - x.2 • y = 0 := by ext <;> simp <;> linarith
  have z2 : x.1 • y - y.1 • x = 0 := by ext <;> simp <;> linarith
  have w1 := congrArg B z1
  have w2 := congrArg B z2
  rw [map_sub, map_smul, map_smul, i1, i2, map_zero] at w1 w2
  have a1 : y.2 = 0 := by simpa using congrArg Prod.fst w1
  have a2 : x.2 = 0 := by simpa using congrArg Prod.snd w1
  have a3 : x.1 = 0 := by simpa using congrArg Prod.snd w2
  have : x = 0 := Prod.ext a3 a2
  rw [this, map_zero] at i1
  simpa using congrArg Prod.fst i1

/-- **The operator of a chart does not depend on the coordinates.** -/
theorem chartJacobi_comp {X : ℝ × ℝ → ExteriorAmbient} {u : ℝ × ℝ → ℝ} {ψ : ℝ × ℝ → ℝ × ℝ} {v : ℝ × ℝ} (hX : GoodAt X (ψ v)) (hu : ContDiffAt ℝ 2 u (ψ v)) (hψ : ContDiffAt ℝ 2 ψ v) (hD : (planeJet ψ v).det ≠ 0) :
    chartJacobi (fun q => X (ψ q)) (fun q => u (ψ q)) v = chartJacobi X u (ψ v) := by
  change conjJacobi (chartEntries (fun q => X (ψ q)) v) (fun m => smoothJet (fun q => u (ψ q)) m v) = _
  rw [smoothJet_comp hu hψ]
  exact conjJacobi_comp hX.1 hX.2.1 hX.2.2 hψ hD _

theorem chartJacobi_congr {X : ℝ × ℝ → ExteriorAmbient} {u w : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (h : u =ᶠ[𝓝 p] w) : chartJacobi X u p = chartJacobi X w p :=
  congrArg (conjJacobi _) (funext fun m => (smoothJet_congr h m).self_of_nhds)

namespace SheetOperatorData

/-- `N` is the normalized operator `u ↦ 𝔯² J_Y u` of the chart `Y` on the sheet. -/
def IsSheetOperator (O : SheetOperatorData) (Y : ℝ × ℝ → ExteriorAmbient) (N : O.Space →L[ℝ] O.src.Space) : Prop :=
  ∀ u p, filledDoublingA O.T.d < p.1 → O.T.outside O.R p → O.src.toFun (N u) (sheetJetPoint (filledDoublingA O.T.d) p) =
    O.𝔯 (sheetJetPoint (filledDoublingA O.T.d) p) ^ 2 * chartJacobi Y (O.toFun u) p

variable {O : SheetOperatorData} {C Λ0 K r1 Kκ : ℝ}

theorem IsSheetOperator.unique (h : O.Admissible C Λ0 K r1 Kκ) {Y : ℝ × ℝ → ExteriorAmbient} {N N' : O.Space →L[ℝ] O.src.Space} (hN : O.IsSheetOperator Y N) (hN' : O.IsSheetOperator Y N') : N = N' :=
  ContinuousLinearMap.ext fun u => source_ext h fun p h1 h2 => (hN u p h1 h2).trans (hN' u p h1 h2).symm

/-- The operators of two charts differ by the difference of their perturbations. -/
theorem IsSheetOperator.add_sub {Y Y' : ℝ × ℝ → ExteriorAmbient} {N L L' : O.Space →L[ℝ] O.src.Space} (hN : O.IsSheetOperator Y N) (hL : O.IsPerturbation Y L) (hL' : O.IsPerturbation Y' L') :
    O.IsSheetOperator Y' (N + L - L') := fun u p h1 h2 => by
  have e : O.src.toFun ((N + L - L') u) = O.src.toFun (N u) + O.src.toFun (L u) - O.src.toFun (L' u) := by
    rw [← map_add, ← map_sub]; rfl
  rw [e]
  change O.src.toFun (N u) _ + O.src.toFun (L u) _ - O.src.toFun (L' u) _ = _
  rw [hN u p h1 h2, hL u p h1 h2, hL' u p h1 h2]
  ring
end SheetOperatorData

/-- **The operator moved by an identification of the sheets reads the moved chart.** `Φ`, `Ψ` are inverse links of the sheets with the marks `m`, `m'`, `𝔯' ∘ Φ = 𝔯`, and `eU`, `eQ` are the compositions with `Φ`. -/
theorem SheetOperatorData.IsSheetOperator.transport {γ β : ℕ} {d C K : ℝ} {B : SheetBase d} {m m' : SheetMarks γ β d} {c0 : ℝ} {𝔯 𝔯' : FilledCylinder (filledDoublingA d) → ℝ}
    {h𝔯 : ∀ p ∈ sheetClosedDomain (sheetTau m.tF) (mixAngle m.θF m.θH) (sheetHole B.R m.tF), 0 ≤ 𝔯 p} {h𝔯' : ∀ p ∈ sheetClosedDomain (sheetTau m'.tF) (mixAngle m'.θF m'.θH) (sheetHole B.R m'.tF), 0 ≤ 𝔯' p}
    {Φ Ψ : ℝ × ℝ → ℝ × ℝ} (L : SheetLink B C K m m' Φ) (L' : SheetLink B C K m' m Ψ) (e1 : ∀ p, Ψ (Φ p) = p) (e2 : ∀ p, Φ (Ψ p) = p)
    (eU : (B.sheet m').Space ≃L[ℝ] (B.sheet m).Space) (eQ : (B.source m' c0 𝔯' h𝔯').Space ≃L[ℝ] (B.source m c0 𝔯 h𝔯).Space)
    (hU : ∀ u, ∀ p ∈ (B.sheet m).closed, (B.sheet m).toFun (eU u) p = (B.sheet m').toFun u (Φ p))
    (hQ : ∀ q, ∀ p ∈ sheetClosedDomain (sheetTau m.tF) (mixAngle m.θF m.θH) (sheetHole B.R m.tF), (B.source m c0 𝔯 h𝔯).toFun (eQ q) p = (B.source m' c0 𝔯' h𝔯').toFun q (cylinderMap (filledDoublingA d) Φ p))
    (h𝔯e : ∀ p, 𝔯' (cylinderMap (filledDoublingA d) Φ p) = 𝔯 p) {Y : ℝ × ℝ → ExteriorAmbient} (hY : ∀ p, filledDoublingA d < p.1 → (B.sheet m).T.outside B.R p → GoodAt (fun q => Y (Φ q)) p)
    {N : (B.sheet m').Space →L[ℝ] (B.source m' c0 𝔯' h𝔯').Space} (hN : SheetOperatorData.IsSheetOperator ⟨B.sheet m', c0, 𝔯', h𝔯'⟩ Y N) :
    SheetOperatorData.IsSheetOperator ⟨B.sheet m, c0, 𝔯, h𝔯⟩ (fun q => Y (Φ q))
      ((eQ : (B.source m' c0 𝔯' h𝔯').Space →L[ℝ] (B.source m c0 𝔯 h𝔯).Space).comp (N.comp (eU.symm : (B.sheet m).Space →L[ℝ] (B.sheet m').Space))) := by
  intro w p h1 h2
  change filledDoublingA d < p.1 at h1
  change (B.sheet m).T.outside B.R p at h2
  obtain ⟨r, f, H, -, -, -⟩ := L.exists_map
  obtain ⟨r', f', H', -, -, -⟩ := L'.exists_map
  let u := eU.symm w
  have hw : eU u = w := eU.apply_symm_apply w
  have o' := L.outside h2
  have a' : filledDoublingA d < (Φ p).1 := H.left p h1
  have mem : sheetJetPoint (filledDoublingA d) p ∈ sheetClosedDomain (sheetTau m.tF) (mixAngle m.θF m.θH) (sheetHole B.R m.tF) :=
    SheetOperatorData.mem_domain (O := ⟨B.sheet m, c0, 𝔯, h𝔯⟩) ⟨h1.le, fun j => (h2.2 j).le⟩
  -- near `p` the height is `u ∘ Φ`
  have near : (B.sheet m).toFun w =ᶠ[𝓝 p] fun q => (B.sheet m').toFun u (Φ q) := by
    have c1 : ∀ᶠ q : ℝ × ℝ in 𝓝 p, filledDoublingA d < q.1 := continuous_fst.continuousAt.eventually (lt_mem_nhds h1)
    have c2 : ∀ᶠ q in 𝓝 p, ∀ j, sheetHole B.R m.tF j < holeDist (sheetTau m.tF j) (mixAngle m.θF m.θH j) q :=
      eventually_all.mpr fun j => (continuous_holeDist _ _).continuousAt.eventually (lt_mem_nhds (h2.2 j))
    filter_upwards [c1, c2] with q q1 q2
    rw [← hw]
    exact hU u q ⟨q1.le, fun j => (q2 j).le⟩
  have reg : ContDiffAt ℝ 2 ((B.sheet m').toFun u) (Φ p) := (((B.sheet m').isHeight u).regular _ o').interior a'
  -- the operator in the coordinates `Φ`
  have key : chartJacobi Y ((B.sheet m').toFun u) (Φ p) = chartJacobi (fun q => Y (Φ q)) ((B.sheet m).toFun w) p := by
    have g : GoodAt (fun q => Y (Φ q)) (Ψ (Φ p)) := by rw [e1]; exact hY p h1 h2
    have r2 : ContDiffAt ℝ 2 (fun q => (B.sheet m').toFun u (Φ q)) (Ψ (Φ p)) := by
      rw [e1]
      exact reg.comp p H.smooth.contDiffAt
    have h := chartJacobi_comp g r2 H'.smooth.contDiffAt (planeJet_det_ne_zero e2 (H'.smooth.contDiffAt.differentiableAt (by norm_num)) (H.smooth.contDiffAt.differentiableAt (by norm_num)))
    simp only [e1, e2] at h
    rw [chartJacobi_congr near]
    exact h
  change (B.source m c0 𝔯 h𝔯).toFun (eQ (N u)) (sheetJetPoint (filledDoublingA d) p) = 𝔯 (sheetJetPoint (filledDoublingA d) p) ^ 2 * chartJacobi (fun q => Y (Φ q)) ((B.sheet m).toFun w) p
  have c := H.cylinderMap_apply h1.le
  rw [hQ _ _ mem, ← h𝔯e, c, ← key]
  exact hN u (Φ p) a' o'

/-- **The interior operators of the sheets of the doubling, moved to the sheet of the force `0`, are continuous in the force.** `z F` are the configurations for the forces of the ball, `Y F` charts of the glued sheets `r`, `𝔯 F` the scale
functions with `𝔯 F ∘ moveMap_F = 𝔯₀`, `N F` operators that read `𝔯² J_{Y F}`, and `eU F`, `eQ F` the compositions with `moveMap_F` (`doubling_sheet_isomorphisms`). `L₀` is the perturbation at the force `0` (`doubling_perturbation_map`). -/
theorem doubling_sheet_transported_continuous (γ b : ℕ) [NeZero γ] [NeZero b] {α : ℝ≥0} (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) ≤ 1) {δ : ℝ} (hδ : 0 ≤ δ) (hδ1 : δ < 1) {C₁ : ℝ} (hC₁ : 0 < C₁) (k : ℕ) :
    ∀ᶠ d : ℝ in 𝓝[>] 0, ∃ (hd : 0 < d) (hd1 : d ≤ 1 / 2) (hu : 0 < realizationCriticalParameter d) (hu1 : realizationCriticalParameter d < 1),
      ∀ (z₀ : AdmissibleCriticalDoublingCoordinates γ b d) (z : ForceBall γ b d → AdmissibleCriticalDoublingCoordinates γ b d), z₀.val = input γ b (branchRadius γ b) d 0 → (∀ F, (z F).val = input γ b (branchRadius γ b) d F.1) →
      let B := doublingSheetBase γ b hd hd1 α δ
      ∀ (κ₀ : Fin γ ⊕ Fin b → ℝ) (κ : ForceBall γ b d → Fin γ ⊕ Fin b → ℝ) (G₀) (G : ForceBall γ b d → (Fin γ ⊕ Fin b → ℝ) ≃L[ℝ] (Fin γ ⊕ Fin b → ℝ)),
        let m₀ := doublingSheetMarks z₀ κ₀ G₀
        let m := fun F => doublingSheetMarks (z F) (κ F) (G F)
        let Φ := fun F : ForceBall γ b d => moveMap (moveRadius γ b) (sheetTau m₀.tF) (mixAngle m₀.θF m₀.θH) (forceShift γ b d F.1) (heightDilation (sheetTau m₀.tF) (forceShift γ b d F.1))
        SheetHeightRadii (sheetTau m₀.tF) (mixAngle m₀.θF m₀.θH) (sheetHole B.R m₀.tF) κ₀ (k * (1 + |Real.log B.R|) ^ k) →
        (∀ F, SheetHeightRadii (sheetTau (m F).tF) (mixAngle (m F).θF (m F).θH) (sheetHole B.R (m F).tF) (κ F) (k * (1 + |Real.log B.R|) ^ k)) →
        ∀ (c0 : ℝ) (𝔯₀ : FilledCylinder (filledDoublingA d) → ℝ) (𝔯 : ForceBall γ b d → FilledCylinder (filledDoublingA d) → ℝ)
          (h𝔯₀ : ∀ p ∈ sheetClosedDomain (sheetTau m₀.tF) (mixAngle m₀.θF m₀.θH) (sheetHole B.R m₀.tF), 0 ≤ 𝔯₀ p)
          (h𝔯 : ∀ F, ∀ p ∈ sheetClosedDomain (sheetTau (m F).tF) (mixAngle (m F).θF (m F).θH) (sheetHole B.R (m F).tF), 0 ≤ 𝔯 F p),
          (∀ F p, 𝔯 F (cylinderMap (filledDoublingA d) (Φ F) p) = 𝔯₀ p) →
          let O₀ : SheetOperatorData := ⟨B.sheet m₀, c0, 𝔯₀, h𝔯₀⟩
          ∀ {C' Λ0 K r1 Kκ : ℝ}, O₀.Admissible C' Λ0 K r1 Kκ → ∀ (r : Bool) (Y : IndependentDoublingForces γ b → ℝ × ℝ → ExteriorAmbient),
            (∀ F ∈ closedBall 0 (d ^ 2), IsGluedSheet hu hu1 r C₁ F (Y F)) → ∀ L₀ : O₀.Space →L[ℝ] O₀.src.Space, O₀.IsPerturbation (Y 0) L₀ →
            ∀ (N : ∀ F, (B.sheet (m F)).Space →L[ℝ] (B.source (m F) c0 (𝔯 F) (h𝔯 F)).Space), (∀ F, SheetOperatorData.IsSheetOperator ⟨B.sheet (m F), c0, 𝔯 F, h𝔯 F⟩ (Y F.1) (N F)) →
            ∀ (eU : ∀ F, (B.sheet (m F)).Space ≃L[ℝ] (B.sheet m₀).Space) (eQ : ∀ F, (B.source (m F) c0 (𝔯 F) (h𝔯 F)).Space ≃L[ℝ] (B.source m₀ c0 𝔯₀ h𝔯₀).Space),
              (∀ F u, ∀ p ∈ (B.sheet m₀).closed, (B.sheet m₀).toFun (eU F u) p = (B.sheet (m F)).toFun u (Φ F p)) →
              (∀ F q, ∀ p ∈ sheetClosedDomain (sheetTau m₀.tF) (mixAngle m₀.θF m₀.θH) (sheetHole B.R m₀.tF),
                (B.source m₀ c0 𝔯₀ h𝔯₀).toFun (eQ F q) p = (B.source (m F) c0 (𝔯 F) (h𝔯 F)).toFun q (cylinderMap (filledDoublingA d) (Φ F) p)) →
              Continuous (fun F => (eQ F : _ →L[ℝ] (B.source m₀ c0 𝔯₀ h𝔯₀).Space).comp ((N F).comp ((eU F).symm : (B.sheet m₀).Space →L[ℝ] (B.sheet (m F)).Space))) ∧
              ∀ F, O₀.IsSheetOperator (fun q => Y F.1 (Φ F q)) ((eQ F : _ →L[ℝ] (B.source m₀ c0 𝔯₀ h𝔯₀).Space).comp ((N F).comp ((eU F).symm : (B.sheet m₀).Space →L[ℝ] (B.sheet (m F)).Space))) := by
  obtain ⟨C₀, l, links⟩ := doubling_sheet_links γ b hα hα1 hδ hδ1.le k
  filter_upwards [links, doubling_sheet_operator_continuous γ b hα.le hα1 hδ hδ1 hC₁ (moveRadius_pos γ b) (moveRadius_le γ b), doubling_forceMoves γ b,
    doubling_moved_sheet_local_chart γ b hC₁ (moveRadius_pos γ b) (moveRadius_le γ b)] with d ⟨hd, hd1, links⟩ ⟨_, _, hu, hu1, cont⟩ moves ⟨_, _, loc⟩
  refine ⟨hd, hd1, hu, hu1, fun z₀ z hz₀ hz => ?_⟩
  intro B κ₀ κ G₀ G m₀ m Φ rad₀ rad c0 𝔯₀ 𝔯 h𝔯₀ h𝔯 e𝔯 O₀ C' Λ0 K r1 Kκ adm r Y hY L₀ hL₀ N hN eU eQ hU hQ
  have mv := moves z₀ hz₀
  obtain ⟨L, L0, Lc, hL⟩ := cont z₀ hz₀ κ₀ G₀ mv c0 𝔯₀ h𝔯₀ adm r Y hY L₀ hL₀
  have good (F : ForceBall γ b d) (p : ℝ × ℝ) (h1 : filledDoublingA d < p.1) (h2 : (B.sheet m₀).T.outside B.R p) : GoodAt (fun q => Y F.1 (Φ F q)) p := by
    obtain ⟨𝒴, h⟩ := loc z₀ hz₀ mv F.1 F.2 r p ⟨h1.le, fun j => (h2.2 j).le⟩
    exact (h Y hY).goodAt (pure_le_nhdsWithin F.2) (continuous_fst.continuousAt.preimage_mem_nhds (Ici_mem_nhds h1))
  have reads (F : ForceBall γ b d) : O₀.IsSheetOperator (fun q => Y F.1 (Φ F q)) ((eQ F : _ →L[ℝ] (B.source m₀ c0 𝔯₀ h𝔯₀).Space).comp ((N F).comp ((eU F).symm : (B.sheet m₀).Space →L[ℝ] (B.sheet (m F)).Space))) := by
    obtain ⟨sm, L1, L2⟩ := links F.1 (mem_closedBall_zero_iff.mp F.2) z₀ (z F) hz₀ (hz F) κ₀ (κ F) G₀ (G F) rad₀ (rad F)
    exact (hN F).transport L1 L2 sm.inv_map sm.map_inv (eU F) (eQ F) (hU F) (hQ F) (e𝔯 F) (good F)
  refine ⟨?_, reads⟩
  let o : ForceBall γ b d := ⟨0, mem_closedBall_self (by positivity)⟩
  let T := fun F : ForceBall γ b d => (eQ F : _ →L[ℝ] (B.source m₀ c0 𝔯₀ h𝔯₀).Space).comp ((N F).comp ((eU F).symm : (B.sheet m₀).Space →L[ℝ] (B.sheet (m F)).Space))
  have co : Continuous fun F : ForceBall γ b d => T o + L 0 - L F.1 := continuous_const.sub (continuousOn_iff_continuous_domRestrict.mp Lc)
  refine co.congr fun F => ?_
  exact ((reads o).add_sub (hL 0 o.2) (hL F.1 F.2)).unique adm (reads F)


end Steklov.Realization.Analytic
