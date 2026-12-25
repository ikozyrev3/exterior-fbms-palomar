module

public import SteklovLean.Realization.Analytic.DoublingImmersed
public import SteklovLean.Realization.Analytic.GluedNeckOperators
public import SteklovLean.Realization.Analytic.NeckInvariance
public import SteklovLean.Realization.Analytic.ProjectedReading
public import SteklovLean.Realization.Analytic.TransportMaps

@[expose] public section

/-! **The residual of a moved solution at the inner points, for a general family of glued surfaces.** Let `x₀` be a height on a fixed surface, moved to the surfaces of all parameters `F`, and let `y F = H_F(u_F) - Ψ z` be the reading of the projected equation at the moved height.
If the moved height solves the projected equation for `F₀` and the curvatures of the moved graphs converge (`NeckLimit`, `SheetLimit`), then the values of `y F`, moved back, tend to `0` at all inner points of the necks and of the sheets for `F → F₀`. -/
noncomputable section
open scoped NNReal Topology ContDiff
namespace Steklov.Realization.Analytic
open Holder Neck Set Filter Metric Function Jets Interface Collar Nonlinear
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.ForceBallField SteklovLean.Realization.Finite.InitialError
open SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.AnnulusGraph
open SteklovLean.Realization.Finite.BridgeTail hiding jetOf
open SteklovLean.Realization.Finite.FreeBoundary
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
local instance localInstance_312e5df1_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
local notation "Phase" => ExteriorAmbient × ExteriorAmbient

theorem heightJet_value {S : ℝ} (hS : 0 ≤ S) {α : ℝ≥0} (U : NeckC2HolderJet hS α) (t : Icc (-S) S) (φ : ℝ) : heightJet hS U 0 (t.1, φ) = values U.val.1 (t, (φ : AddCircle (2 * Real.pi))) := by
  unfold heightJet
  rw [projIcc_val]
  rfl

theorem isOpen_box (a c : ℝ) : IsOpen {t : ℝ × ℝ | |t.1| < a ∧ |t.2| < c} :=
  (isOpen_lt (f := fun t : ℝ × ℝ => |t.1|) (by fun_prop) continuous_const).and (isOpen_lt (f := fun t : ℝ × ℝ => |t.2|) (by fun_prop) continuous_const)

theorem isOpen_openSheet {ι : Type*} [Finite ι] (a : ℝ) (τ c Sh : ι → ℝ) : IsOpen {t : ℝ × ℝ | a < t.1 ∧ ∀ j, Sh j < holeDist (τ j) (c j) t} := by
  have e : {t : ℝ × ℝ | a < t.1 ∧ ∀ j, Sh j < holeDist (τ j) (c j) t} = {t : ℝ × ℝ | a < t.1} ∩ ⋂ j, {t | Sh j < holeDist (τ j) (c j) t} := by
    ext t
    simp
  rw [e]
  exact (isOpen_lt continuous_const continuous_fst).inter (isOpen_iInter_of_finite fun j => isOpen_lt continuous_const (continuous_holeDist _ _))

theorem exists_small_angle (φ : ℝ) : ∃ φ' : ℝ, |φ'| ≤ Real.pi ∧ (φ' : AddCircle (2 * Real.pi)) = (φ : AddCircle (2 * Real.pi)) :=
  ⟨Real.Angle.toReal (φ : Real.Angle), Real.Angle.abs_toReal_le_pi _, Real.Angle.coe_toReal _⟩

variable {P : Type*} [TopologicalSpace P] {EF EH I : Type} [Fintype EF] [Fintype EH] [Fintype I] {γ β : I → ℕ} {d : ℝ} {B : SheetBase d} {m₀ : ∀ i, SheetMarks (γ i) (β i) d} {c0 : ℝ}
  {SF₀ : EF → ℝ} {SH₀ : EH → ℝ} {hF₀ : ∀ e, neckDNThreshold ≤ SF₀ e} {hH₀ : ∀ e, neckDNThreshold ≤ SH₀ e} {𝔯₀ : ∀ _ : I, FilledCylinder (filledDoublingA d) → ℝ}
  {h𝔯₀ : ∀ i, ∀ p ∈ sheetClosedDomain (sheetTau (m₀ i).tF) (mixAngle (m₀ i).θF (m₀ i).θH) (sheetHole B.R (m₀ i).tF), 0 ≤ 𝔯₀ i p}

section moved
variable {m : ∀ i, SheetMarks (γ i) (β i) d} {SF : EF → ℝ} {SH : EH → ℝ} {hF : ∀ e, neckDNThreshold ≤ SF e} {hH : ∀ e, neckDNThreshold ≤ SH e} {𝔯 : ∀ _ : I, FilledCylinder (filledDoublingA d) → ℝ}
  {h𝔯 : ∀ i, ∀ p ∈ sheetClosedDomain (sheetTau (m i).tF) (mixAngle (m i).θF (m i).θH) (sheetHole B.R (m i).tF), 0 ≤ 𝔯 i p}

/-- `x₀` is the height `x` in the variables of the fixed surface. -/
structure MovedHeight (Φ : I → ℝ × ℝ → ℝ × ℝ) (x₀ : BrokenHeights hF₀ hH₀ (fun i => (B.sheet (m₀ i)).T) B.pos B.α B.δ) (x : BrokenHeights hF hH (fun i => (B.sheet (m i)).T) B.pos B.α B.δ) : Prop where
  neckF : ∀ e p p', NeckPoint (SF₀ e) (SF e) p p' → values (x₀.1.1 e).val.1 p = values (x.1.1 e).val.1 p'
  zF : x₀.1.2.1 = x.1.2.1
  neckH : ∀ e p p', NeckPoint (SH₀ e) (SH e) p p' → values (x₀.1.2.2.1 e).val.val.1 p = values (x.1.2.2.1 e).val.val.1 p'
  zH : x₀.1.2.2.2 = x.1.2.2.2
  sheet : ∀ i, ∀ p ∈ (B.sheet (m₀ i)).closed, (B.sheet (m₀ i)).toFun (x₀.2 i) p = (B.sheet (m i)).toFun (x.2 i) (Φ i p)

/-- `y₀` is the data `y` in the variables of the fixed surface. -/
structure MovedData (Φ : I → ℝ × ℝ → ℝ × ℝ) (y₀ : BrokenData (fun i => (B.sheet (m₀ i)).T) B.pos B.α B.δ c0 𝔯₀ h𝔯₀ SF₀ SH₀) (y : BrokenData (fun i => (B.sheet (m i)).T) B.pos B.α B.δ c0 𝔯 h𝔯 SF SH) : Prop where
  neckF : ∀ e p p', NeckPoint (SF₀ e) (SF e) p p' → values (y₀.1.1 e) p = values (y.1.1 e) p'
  neckH : ∀ e p p', NeckPoint (SH₀ e) (SH e) p p' → values (y₀.1.2.2.1 e) p = values (y.1.2.2.1 e) p'
  sheet : ∀ i, ∀ p ∈ sheetClosedDomain (sheetTau (m₀ i).tF) (mixAngle (m₀ i).θF (m₀ i).θH) (sheetHole B.R (m₀ i).tF),
    (B.source (m₀ i) c0 (𝔯₀ i) (h𝔯₀ i)).toFun (y₀.2.1 i) p = (B.source (m i) c0 (𝔯 i) (h𝔯 i)).toFun (y.2.1 i) (cylinderMap (filledDoublingA d) (Φ i) p)

omit [Fintype EF] [Fintype EH] [Fintype I] in
theorem IsHeightTransport.moved {Φ : I → ℝ × ℝ → ℝ × ℝ} {eX : BrokenHeights hF hH (fun i => (B.sheet (m i)).T) B.pos B.α B.δ → BrokenHeights hF₀ hH₀ (fun i => (B.sheet (m₀ i)).T) B.pos B.α B.δ} (h : IsHeightTransport Φ eX) (x) : MovedHeight Φ (eX x) x :=
  ⟨h.neckF x, h.zF x, h.neckH x, h.zH x, h.sheet x⟩

omit [Fintype EF] [Fintype EH] [Fintype I] in
theorem IsDataTransport.moved {Φ : I → ℝ × ℝ → ℝ × ℝ} {eY : BrokenData (fun i => (B.sheet (m i)).T) B.pos B.α B.δ c0 𝔯 h𝔯 SF SH → BrokenData (fun i => (B.sheet (m₀ i)).T) B.pos B.α B.δ c0 𝔯₀ h𝔯₀ SF₀ SH₀} (h : IsDataTransport Φ eY) (y) : MovedData Φ (eY y) y :=
  ⟨h.neckF y, h.neckH y, h.sheet y⟩
end moved

/-- **The limit of the curvature on a neck** for one height `w` moved by `neckStretch`, at the points with angles in `A`; the heights are compared for angles in `V`. -/
def NeckLimit (flow : Phase × ℝ → Phase) (η S₀ : ℝ) (len a : P → ℝ) (X : P → ℝ × ℝ → ExteriorAmbient) (A V : Set ℝ) (F₀ : P) : Prop :=
  ∀ q₀ : ℝ × ℝ, |q₀.1| < S₀ → q₀.2 ∈ A → (∀ F, 1 ≤ ‖X F (neckStretch S₀ (len F) q₀.1, q₀.2)‖) → ∀ (u : P → ℝ × ℝ → ℝ) (w : ℝ × ℝ → ℝ), ContDiffAt ℝ 2 w q₀ → (∀ F, ∀ q : ℝ × ℝ, |q.1| < S₀ → q.2 ∈ V → u F (neckStretch S₀ (len F) q.1, q.2) = w q) → |w q₀| < η →
    Injective (fderiv ℝ (auxiliaryChartGraph flow (X F₀) (chartNormal (X F₀)) (u F₀)) (neckStretch S₀ (len F₀) q₀.1, q₀.2)) →
      Tendsto (fun F => chartCurvature flow (X F) (a F * Real.cosh (neckStretch S₀ (len F) q₀.1)) (u F) (neckStretch S₀ (len F) q₀.1, q₀.2)) (𝓝 F₀)
        (𝓝 (chartCurvature flow (X F₀) (a F₀ * Real.cosh (neckStretch S₀ (len F₀) q₀.1)) (u F₀) (neckStretch S₀ (len F₀) q₀.1, q₀.2)))

/-- **The limit of the curvature on a sheet** `D` for one height `w` moved by the maps `Φ F`, at the points of `E`. -/
def SheetLimit (flow : Phase × ℝ → Phase) (η : ℝ) (X : P → ℝ × ℝ → ExteriorAmbient) (Φ : P → ℝ × ℝ → ℝ × ℝ) (E : Set (ℝ × ℝ)) (F₀ : P) : Prop :=
  ∀ q₀ ∈ E, (∀ F, 1 ≤ ‖X F (Φ F q₀)‖) → ∀ (u : P → ℝ × ℝ → ℝ) (w : ℝ × ℝ → ℝ), ContDiffAt ℝ 2 w q₀ → (∀ᶠ q in 𝓝 q₀, ∀ F, u F (Φ F q) = w q) → |w q₀| < η →
    Injective (fderiv ℝ (auxiliaryChartGraph flow (X F₀) (chartNormal (X F₀)) (u F₀)) (Φ F₀ q₀)) → Tendsto (fun F => chartCurvature flow (X F) 1 (u F) (Φ F q₀)) (𝓝 F₀) (𝓝 (chartCurvature flow (X F₀) 1 (u F₀) (Φ F₀ q₀)))

theorem stretch_lt {S₀ S : ℝ} {k : ℝ → ℝ} (h2 : 2 < S₀) (L : NeckLink S₀ S (neckStretch S₀ S) k) {t : ℝ} (ht : |t| < S₀) : |neckStretch S₀ S t| < S := by
  have m := L.stretch_strictMono h2
  have ht := abs_lt.mp ht
  exact abs_lt.mpr ⟨(neckStretch_left h2 S).symm.trans_lt (m ht.1), (m ht.2).trans_eq (neckStretch_right h2 S)⟩

/-- One height in the variables of two necks. -/
theorem heightJet_stretch {S₀ S : ℝ} {k : ℝ → ℝ} (h2 : 2 < S₀) (L : NeckLink S₀ S (neckStretch S₀ S) k) (hS₀ : 0 ≤ S₀) (hS : 0 ≤ S) {α : ℝ≥0} {U₀ : NeckC2HolderJet hS₀ α} {U : NeckC2HolderJet hS α}
    (h : ∀ p p', NeckPoint S₀ S p p' → values U₀.val.1 p = values U.val.1 p') {t : ℝ × ℝ} (ht : |t.1| < S₀) : heightJet hS U 0 (neckStretch S₀ S t.1, t.2) = heightJet hS₀ U₀ 0 t := by
  have ht' := abs_lt.mp ht
  have hs := abs_lt.mp (stretch_lt h2 L ht)
  let t' : Icc (-S₀) S₀ := ⟨t.1, ht'.1.le, ht'.2.le⟩
  let s' : Icc (-S) S := ⟨neckStretch S₀ S t.1, hs.1.le, hs.2.le⟩
  exact (heightJet_value hS U s' t.2).trans ((h (t', (t.2 : AddCircle (2 * Real.pi))) (s', (t.2 : AddCircle (2 * Real.pi))) ⟨rfl, rfl⟩).symm.trans (heightJet_value hS₀ U₀ t' t.2).symm)

section family
variable {m : P → ∀ i, SheetMarks (γ i) (β i) d} {SF : P → EF → ℝ} {SH : P → EH → ℝ} {hF : ∀ F e, neckDNThreshold ≤ SF F e} {hH : ∀ F e, neckDNThreshold ≤ SH F e} {𝔯 : P → ∀ _ : I, FilledCylinder (filledDoublingA d) → ℝ}
  {h𝔯 : ∀ F i, ∀ p ∈ sheetClosedDomain (sheetTau (m F i).tF) (mixAngle (m F i).θF (m F i).θH) (sheetHole B.R (m F i).tF), 0 ≤ 𝔯 F i p} {χ : ForceProfileCutoff} {hα1 : (B.α : ℝ) ≤ 1} {Φ : P → I → ℝ × ℝ → ℝ × ℝ}
  {x₀ : BrokenHeights hF₀ hH₀ (fun i => (B.sheet (m₀ i)).T) B.pos B.α B.δ} {x : ∀ F, BrokenHeights (hF F) (hH F) (fun i => (B.sheet (m F i)).T) B.pos B.α B.δ}
  {y₀ : P → BrokenData (fun i => (B.sheet (m₀ i)).T) B.pos B.α B.δ c0 𝔯₀ h𝔯₀ SF₀ SH₀} {y : ∀ F, BrokenData (fun i => (B.sheet (m F i)).T) B.pos B.α B.δ c0 (𝔯 F) (h𝔯 F) (SF F) (SH F)}
  {flow : Phase × ℝ → Phase} {η : ℝ} {G : ∀ F, SurfaceCharts EF EH I (fun i => (B.sheet (m F i)).T)} {F₀ : P}
  (hx : ∀ F, MovedHeight (Φ F) x₀ (x F)) (hy : ∀ F, MovedData (Φ F) (y₀ F) (y F)) (reads : ∀ F, (G F).ReadsEquation flow (hF F) (hH F) χ hα1 (x F) (y F)) (ext : ∀ F, (G F).IsExterior (SF F) (SH F) B.R)
  (sol : (G F₀).Projected flow (hF F₀) (hH F₀) B.pos B.δ χ hα1 (𝔯 F₀) (x F₀)) (free : (G F₀).HasFreeBoundary (hF F₀) (hH F₀) B.pos B.δ flow (x F₀))
include hx hy reads ext sol free

theorem residual_neckF (nx : ‖x₀‖ < η) (e : EF) (h2 : 2 < SF₀ e) {k : P → ℝ → ℝ} (L : ∀ F, NeckLink (SF₀ e) (SF F e) (neckStretch (SF₀ e) (SF F e)) (k F))
    (lim : NeckLimit flow η (SF₀ e) (fun F => SF F e) (fun F => (G F).aF e) (fun F => (G F).placedF e) {φ | |φ| ≤ 6} univ F₀) (p : Icc (-SF₀ e) (SF₀ e)) (hp : |p.1| < SF₀ e) (φ : ℝ) :
    Tendsto (fun F => values ((y₀ F).1.1 e) (p, (φ : AddCircle (2 * Real.pi)))) (𝓝 F₀) (𝓝 0) := by
  obtain ⟨φ', hφ', eφ⟩ := exists_small_angle φ
  rw [← eφ]
  have p4 := hφ'.trans_lt Real.pi_lt_four
  have hq (F : P) : |neckStretch (SF₀ e) (SF F e) p.1| < SF F e := stretch_lt h2 (L F) hp
  let q (F : P) : Icc (-SF F e) (SF F e) := ⟨neckStretch (SF₀ e) (SF F e) p.1, (abs_lt.mp (hq F)).1.le, (abs_lt.mp (hq F)).2.le⟩
  have w1 : ‖x₀.1.1 e‖ ≤ ‖x₀‖ := (norm_le_pi_norm x₀.1.1 e).trans ((norm_fst_le x₀.1).trans (norm_fst_le x₀))
  have inj := (free.neckF e ((q F₀).1, φ') (hq F₀).le p4).injective (by
    have o : IsOpen {t : ℝ × ℝ | |t.1| < SF F₀ e ∧ |t.2| < 4} := isOpen_box _ _
    exact mem_of_superset (o.mem_nhds ⟨hq F₀, p4⟩) fun t ht => ⟨ht.1.le, ht.2.le⟩)
  have z := lim (p.1, φ') hp (show |φ'| ≤ 6 by linarith) (fun F => (ext F).neckF e ((q F).1, φ') ⟨(hq F).le, p4.le⟩) (fun F => heightJet (neckDN_pos (hF F e)).le ((x F).1.1 e) 0) (heightJet (neckDN_pos (hF₀ e)).le (x₀.1.1 e) 0)
    ((heightJet_vjet _ _).1.contDiffAt ((isOpen_lt (by fun_prop) continuous_const).mem_nhds hp)) (fun F t ht _ => heightJet_stretch h2 (L F) _ _ ((hx F).neckF e) ht)
    (((heightJet_HB (neckDN_pos (hF₀ e)).le (x₀.1.1 e) 0 univ).1 (p.1, φ') trivial).trans_lt (w1.trans_lt nx)) inj
  have prof (F : P) : values (articleBrokenFullCoreProfileCLM χ B.α hα1 ((x F).1.2.1 e)) (q F, (φ' : AddCircle (2 * Real.pi))) = values (articleBrokenFullCoreProfileCLM χ B.α hα1 (x₀.1.2.1 e)) (p, (φ' : AddCircle (2 * Real.pi))) := by
    rw [articleBrokenFullCoreProfileCLM_values, articleBrokenFullCoreProfileCLM_values, (hx F).zF]
    exact congrArg (· * _) ((L F).coreSource_stretch h2 χ p.1)
  have val (F : P) := ((hy F).neckF e (p, (φ' : AddCircle (2 * Real.pi))) (q F, (φ' : AddCircle (2 * Real.pi))) ⟨rfl, rfl⟩).trans ((reads F).neckF e (q F) (hq F) φ')
  have e0 := (sol.neckF e (q F₀) (hq F₀) φ').trans (prof F₀)
  refine ((z.sub_const (values (articleBrokenFullCoreProfileCLM χ B.α hα1 (x₀.1.2.1 e)) (p, (φ' : AddCircle (2 * Real.pi))))).congr fun F => ((val F).trans (congrArg _ (prof F))).symm).trans_eq ?_
  exact congrArg 𝓝 (sub_eq_zero.mpr e0)

theorem residual_neckH (nx : ‖x₀‖ < η) (e : EH) (h2 : 2 < SH₀ e) {k : P → ℝ → ℝ} (L : ∀ F, NeckLink (SH₀ e) (SH F e) (neckStretch (SH₀ e) (SH F e)) (k F))
    (lim : NeckLimit flow η (SH₀ e) (fun F => SH F e) (fun F => (G F).aH e) (fun F => (G F).placedH e) {φ | |φ| < Real.pi / 2} {φ | |φ| < Real.pi / 2} F₀) (p : HalfAngularCylinder (SH₀ e)) (hp : |p.1.1| < SH₀ e) (hφ : |p.2.1| < Real.pi / 2) :
    Tendsto (fun F => values ((y₀ F).1.2.2.1 e) p) (𝓝 F₀) (𝓝 0) := by
  have hq (F : P) : |neckStretch (SH₀ e) (SH F e) p.1.1| < SH F e := stretch_lt h2 (L F) hp
  let q (F : P) : Icc (-SH F e) (SH F e) := ⟨neckStretch (SH₀ e) (SH F e) p.1.1, (abs_lt.mp (hq F)).1.le, (abs_lt.mp (hq F)).2.le⟩
  have w1 : ‖(x₀.1.2.2.1 e).val‖ ≤ ‖x₀‖ := (norm_le_pi_norm x₀.1.2.2.1 e).trans ((norm_fst_le x₀.1.2.2).trans ((norm_snd_le x₀.1.2).trans ((norm_snd_le x₀.1).trans (norm_fst_le x₀))))
  have pl (F : P) : (fun t => (G F).qH e ((G F).YH e t)) = (G F).placedH e := funext fun t => (zero_add _).symm
  have inj := (free.neckH e ((q F₀).1, p.2.1) ⟨(hq F₀).le, hφ.le⟩).injective (by
    have o : IsOpen {t : ℝ × ℝ | |t.1| < SH F₀ e ∧ |t.2| < Real.pi / 2} := isOpen_box _ _
    exact mem_of_superset (o.mem_nhds ⟨hq F₀, hφ⟩) fun t ht => ⟨ht.1.le, ht.2.le⟩)
  rw [pl F₀] at inj
  have z := lim (p.1.1, p.2.1) hp hφ (fun F => ((ext F).neckH e ((q F).1, p.2.1) ⟨(hq F).le, hφ.le⟩).trans_eq (congrArg norm (congrFun (pl F) _))) (fun F => heightJet (neckDN_pos (hH F e)).le ((x F).1.2.2.1 e).val 0) (heightJet (neckDN_pos (hH₀ e)).le (x₀.1.2.2.1 e).val 0)
    ((heightJet_vjet _ _).1.contDiffAt ((isOpen_lt (by fun_prop) continuous_const).mem_nhds hp)) (fun F t ht _ => heightJet_stretch h2 (L F) _ _ ((hx F).neckH e) ht)
    (((heightJet_HB (neckDN_pos (hH₀ e)).le (x₀.1.2.2.1 e).val 0 univ).1 (p.1.1, p.2.1) trivial).trans_lt (w1.trans_lt nx)) inj
  have prof (F : P) : values (articleBrokenHalfCoreProfileCLM χ B.α hα1 ((x F).1.2.2.2 e)) (q F, p.2) = values (articleBrokenHalfCoreProfileCLM χ B.α hα1 (x₀.1.2.2.2 e)) p := by
    rw [articleBrokenHalfCoreProfileCLM_values, articleBrokenHalfCoreProfileCLM_values, (hx F).zH]
    exact congrArg (fun s : ℝ => 2 * s * _ * _) ((L F).coreSource_stretch h2 χ p.1.1)
  have val (F : P) := ((hy F).neckH e p (q F, p.2) ⟨rfl, rfl⟩).trans ((reads F).neckH e (q F, p.2) (hq F) hφ)
  have e0 := (sol.neckH e (q F₀, p.2) (hq F₀) hφ).trans (prof F₀)
  refine ((z.sub_const (values (articleBrokenHalfCoreProfileCLM χ B.α hα1 (x₀.1.2.2.2 e)) p)).congr fun F => ((val F).trans (congrArg _ (prof F))).symm).trans_eq ?_
  exact congrArg 𝓝 (sub_eq_zero.mpr e0)

theorem residual_sheet (i : I) (nx : ∀ p ∈ (B.sheet (m₀ i)).closed, |(B.sheet (m₀ i)).toFun (x₀.2 i) p| < η) {C K : P → ℝ} (L : ∀ F, SheetLink B (C F) (K F) (m₀ i) (m F i) (Φ F i)) (scale : ∀ F p, 𝔯 F i (cylinderMap (filledDoublingA d) (Φ F i) p) = 𝔯₀ i p)
    (lim : SheetLimit flow η (fun F => (G F).X i) (fun F => Φ F i) {p | filledDoublingA d < p.1 ∧ p ∈ (B.sheet (m₀ i)).closed} F₀) (p : ℝ × ℝ) (h1 : filledDoublingA d < p.1)
    (h2 : ∀ j, sheetHole B.R (m₀ i).tF j < holeDist (sheetTau (m₀ i).tF j) (mixAngle (m₀ i).θF (m₀ i).θH j) p) :
    Tendsto (fun F => (B.source (m₀ i) c0 (𝔯₀ i) (h𝔯₀ i)).toFun ((y₀ F).2.1 i) (sheetJetPoint (filledDoublingA d) p)) (𝓝 F₀) (𝓝 0) := by
  have mv (F : P) : filledDoublingA d < (Φ F i p).1 ∧ (B.sheet (m F i)).T.outside B.R (Φ F i p) := by
    obtain ⟨s, f, H, hSh, -, hr⟩ := (L F).exists_map
    have a := H.left p h1
    refine ⟨a, a.le, fun j => (hSh j).trans_lt (H.away j _ p ?_ (h2 j))⟩
    have := hr j
    have := (L F).pieces.hole_pos j
    linarith
  have near : ∀ᶠ t in 𝓝 p, t ∈ (B.sheet (m₀ i)).closed := by
    have o : IsOpen {t : ℝ × ℝ | filledDoublingA d < t.1 ∧ ∀ j, sheetHole B.R (m₀ i).tF j < holeDist (sheetTau (m₀ i).tF j) (mixAngle (m₀ i).θF (m₀ i).θH j) t} := isOpen_openSheet _ _ _ _
    exact mem_of_superset (o.mem_nhds ⟨h1, h2⟩) fun t ht => ⟨ht.1.le, fun j => (ht.2 j).le⟩
  have cl : p ∈ (B.sheet (m₀ i)).closed := near.self_of_nhds
  have inj := (free.sheet i (Φ F₀ i p) (mv F₀).2).injective (mem_of_superset ((isOpen_lt continuous_const continuous_fst).mem_nhds (mv F₀).1) fun t (ht : filledDoublingA d < t.1) => ht.le)
  have z := lim p ⟨h1, cl⟩ (fun F => (ext F).sheet i (Φ F i p) (mv F).2.1 fun j => ((mv F).2.2 j).le) (fun F => (B.sheet (m F i)).toFun ((x F).2 i)) ((B.sheet (m₀ i)).toFun (x₀.2 i))
    ((((B.sheet (m₀ i)).isHeight (x₀.2 i)).regular p ⟨h1.le, h2⟩).interior h1) (near.mono fun t ht F => ((hx F).sheet i t ht).symm) (nx p cl) inj
  have pt (F : P) : cylinderMap (filledDoublingA d) (Φ F i) (sheetJetPoint (filledDoublingA d) p) = sheetJetPoint (filledDoublingA d) (Φ F i p) := by
    obtain ⟨s, f, H, -⟩ := (L F).exists_map
    exact H.cylinderMap_apply h1.le
  have sc (F : P) : 𝔯 F i (sheetJetPoint (filledDoublingA d) (Φ F i p)) = 𝔯₀ i (sheetJetPoint (filledDoublingA d) p) := (congrArg (𝔯 F i) (pt F)).symm.trans (scale F _)
  have mem : sheetJetPoint (filledDoublingA d) p ∈ sheetClosedDomain (sheetTau (m₀ i).tF) (mixAngle (m₀ i).θF (m₀ i).θH) (sheetHole B.R (m₀ i).tF) := fun j => (h2 j).le.trans_eq (centreDist_sheetJetPoint _ _ h1.le).symm
  have val (F : P) := (((hy F).sheet i _ mem).trans (congrArg ((B.source (m F i) c0 (𝔯 F i) (h𝔯 F i)).toFun ((y F).2.1 i)) (pt F))).trans ((reads F).sheet i (Φ F i p) (mv F).1 (mv F).2)
  have e0 := sol.sheet i (Φ F₀ i p) (mv F₀).1 (mv F₀).2
  refine ((z.const_mul (𝔯₀ i (sheetJetPoint (filledDoublingA d) p) ^ 2)).congr fun F => ((val F).trans (congrArg (fun s : ℝ => s ^ 2 * _) (sc F))).symm).trans_eq ?_
  exact congrArg 𝓝 ((congrArg (fun s : ℝ => s ^ 2 * _) (sc F₀)).symm.trans e0)
end family


end Steklov.Realization.Analytic
