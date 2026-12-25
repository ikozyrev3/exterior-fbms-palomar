module

public import SteklovLean.Realization.Analytic.FieldLift
public import SteklovLean.Realization.Analytic.OuterFormula
public import SteklovLean.Realization.Finite.ArticleFullOrder

@[expose] public section

/-! **lem:continuity: the graphs of the outer sheets at the full centres and the force.** -/
noncomputable section
open scoped Topology ContDiff NNReal Manifold
open Set Filter Metric Function Manifold
namespace Steklov.Realization.Analytic
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.ForceBallField
open SteklovLean.Realization.Finite.InitialError SteklovLean.MazetMendesHalfCylinder
open SteklovLean.FraserSargentProperEmbedding (HalfCylinder)
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {U V : Type} [Fintype U] [Fintype V]

/-- The argument of the components: the height of the centre `i`, the value of the sheet `s = ± 1` and the increment. -/
def outerArg (c τ d s : ℝ) (i : U) (y : LiftedData U V × ℝ × ℝ) : ℝ × ℝ × ℝ × ℝ := ((y.1.1 i).1, s * (τ * liftedField c d (y.1, y.1.1 i + y.2)), y.2)

theorem outerArg_contDiffAt {c : ℝ} (τ d s : ℝ) (i : U) {y : LiftedData U V × ℝ × ℝ} (h : ContDiffAt ℝ ∞ (liftedField (U := U) (V := V) c d) (y.1, y.1.1 i + y.2)) :
    ContDiffAt ℝ ∞ (outerArg (V := V) c τ d s i) y := by
  have m : ContDiff ℝ ∞ fun y : LiftedData U V × ℝ × ℝ => (y.1, y.1.1 i + y.2) := by fun_prop
  have f : ContDiffAt ℝ ∞ (fun y : LiftedData U V × ℝ × ℝ => liftedField c d (y.1, y.1.1 i + y.2)) y := ContDiffAt.comp y (g := liftedField c d) h m.contDiffAt
  exact (by fun_prop : ContDiff ℝ ∞ fun y : LiftedData U V × ℝ × ℝ => (y.1.1 i).1).contDiffAt.prodMk ((contDiffAt_const.mul (contDiffAt_const.mul f)).prodMk contDiffAt_snd)

theorem sheet_value (τ d : ℝ) {c : ℝ} (A : FiniteDoublingData c U V) (k : Fin 2) (q : HalfCylinder (Real.artanh c)) :
    doublingSheets τ d A k q = (if k = 0 then -1 else 1) * (τ * normalizedFiniteDoublingField d A q) := by
  unfold doublingSheets finiteDoublingField
  split <;> ring

/-- Where the sheet is flat, its components at the point `q` are the explicit ones. -/
theorem sheet_components {c : ℝ} (hc : 0 < c) (hc1 : c < 1) (p q : HalfCylinder (Real.artanh c)) (f : HalfCylinder (Real.artanh c) → ℝ) (flat : 3 + 2 * |f q| < ‖annulusCylinderPosition c q‖) :
    fullSheetPlane hc hc1 p f q = outerPlane c (p.1, f q, cylinderPoleCoordinates p q) ∧
      ∀ (v : ℝ × ℝ → ℝ) (y : ℝ × ℝ), fullPlace hc hc1 p (articlePregluingVerticalGraphPoint v y) = outerSheet c f q → v y = outerVert c (p.1, f q, cylinderPoleCoordinates p q) := by
  have e1 : annulusCylinderPosition c q = annulusPosition c (p.1 + (cylinderPoleCoordinates p q).1) (Real.Angle.toReal p.2 + (cylinderPoleCoordinates p q).2) := by
    rw [annulusCylinderPosition_eq_canonical_lift p q, show (p.1 : ℝ) + (cylinderPoleCoordinates p q).1 = q.1 from add_sub_cancel _ _]
  have e2 : annulusCylinderPosition c p = annulusPosition c p.1 (Real.Angle.toReal p.2) := by
    rw [annulusCylinderPosition_eq_canonical_lift p p, cylinderPoleCoordinates_self]
    simp
  have e3 : articleAnnulusCylinderNormal c q = annulusNormal (p.1 + (cylinderPoleCoordinates p q).1) (Real.Angle.toReal p.2 + (cylinderPoleCoordinates p q).2) := by
    rw [fullNormal_lift p q, show (p.1 : ℝ) + (cylinderPoleCoordinates p q).1 = q.1 from add_sub_cancel _ _]
  have e4 : articleAnnulusCylinderNormal c p = annulusNormal p.1 (Real.Angle.toReal p.2) := by
    rw [fullNormal_lift p p, cylinderPoleCoordinates_self]
    simp
  obtain ⟨c1, c2⟩ := frame_components hc hc1 p.1 (Real.Angle.toReal p.2) (cylinderPoleCoordinates p q).1 (cylinderPoleCoordinates p q).2 (f q)
  constructor
  · rw [fullSheetPlane_eq hc hc1 p q f flat, ← fullPlane_base hc hc1 p q, ← map_smul, ← map_add, fullPlane_apply, e1, e2, e3]
    exact c1
  · intro v y h
    rw [fullSheet_vertical hc hc1 p q f flat v y h, ← real_inner_smul_left, ← inner_add_left, e1, e2, e3, e4]
    exact c2

/-- The lifted point `P + w` has the coordinates `w` at the pole. -/
theorem coordinates_of_lift {T : ℝ} (p : HalfCylinder T) {P w : ℝ × ℝ} (hp : (p.1 : ℝ) = P.1) (hp' : p.2 = (P.2 : AddCircle (2 * Real.pi))) (ht : T ≤ P.1 + w.1) (hw : |w.2| < Real.pi) :
    cylinderPoleCoordinates p (StackOuter.cylinderPoint T (P + w)) = w := by
  rw [StackOuter.cylinderPoint_eq (y := P + w) ht]
  refine Prod.ext ?_ ?_
  · change P.1 + w.1 - (p.1 : ℝ) = w.1
    rw [hp]; ring
  · let a : Real.Angle := p.2
    have ha : a = ((P.2 : ℝ) : Real.Angle) := hp'
    change Real.Angle.toReal (((P.2 + w.2 : ℝ) : Real.Angle) - a) = w.2
    rw [ha, Real.Angle.coe_add, add_sub_cancel_left, Real.Angle.toReal_coe_eq_self_iff]
    exact ⟨(abs_lt.mp hw).1, (abs_lt.mp hw).2.le⟩

theorem lift_of_coordinates {T : ℝ} (p q : HalfCylinder T) {P : ℝ × ℝ} (hp : (p.1 : ℝ) = P.1) (hp' : p.2 = (P.2 : AddCircle (2 * Real.pi))) :
    StackOuter.cylinderPoint T (P + cylinderPoleCoordinates p q) = q := by
  have h1 : P.1 + (cylinderPoleCoordinates p q).1 = q.1 := by rw [← hp]; exact add_sub_cancel _ _
  rw [StackOuter.cylinderPoint_eq (y := P + cylinderPoleCoordinates p q) (show T ≤ P.1 + (cylinderPoleCoordinates p q).1 by rw [h1]; exact q.1.2)]
  refine Prod.ext (Subtype.ext h1) ?_
  let a : Real.Angle := p.2
  let b : Real.Angle := q.2
  have ha : a = ((P.2 : ℝ) : Real.Angle) := hp'
  change ((P.2 + Real.Angle.toReal (b - a) : ℝ) : Real.Angle) = b
  rw [Real.Angle.coe_add, Real.Angle.coe_toReal, ← ha, add_sub_cancel]

theorem annulusVectors_contDiff (c : ℝ) : ContDiff ℝ ∞ (fun y : ℝ × ℝ => annulusPosition c y.1 y.2) ∧ ContDiff ℝ ∞ fun y : ℝ × ℝ => annulusNormal y.1 y.2 := by
  have k (y : ℝ × ℝ) : Real.cosh y.1 ≠ 0 := (Real.cosh_pos _).ne'
  constructor
  · apply (contDiff_piLp 2).2
    intro i
    fin_cases i <;> simp [annulusPosition, annulusCoordinates, annulusRadius, annulusHeight] <;> fun_prop
  · apply (contDiff_piLp 2).2
    have ci : ContDiff ℝ ∞ fun y : ℝ × ℝ => (Real.cosh y.1)⁻¹ := contDiff_fst.cosh.inv k
    have ct : ContDiff ℝ ∞ fun y : ℝ × ℝ => Real.tanh y.1 := contDiff_tanh'.comp contDiff_fst
    intro i
    fin_cases i
    · exact ci.neg.mul contDiff_snd.cos
    · exact ci.neg.mul contDiff_snd.sin
    · exact ct

/-- **The horizontal component is a local chart in the increment**. -/
theorem exists_outer_chart : ∃ δ : ℝ, 0 < δ ∧ ∀ {c ρ : ℝ} (hc : 0 < c) (hc1 : c < 1), 1 / 4 ≤ neckScale c → 0 < ρ → ρ ≤ δ → ∀ (τ d : ℝ) (A : FiniteDoublingData c U V) (P : LiftedData U V) (k : Fin 2) (i : U),
    IsLift A P → fullSheetBounds (A.fullPole i).val ρ (doublingSheets τ d A k) → ∀ q ∈ fullShell (A.fullPole i).val ρ, let w := cylinderPoleCoordinates (A.fullPole i).val q
      fullSheetPlane hc hc1 (A.fullPole i).val (doublingSheets τ d A k) q ∈ fullAnnulus ρ → Real.artanh c < (P.1 i + w).1 → (∀ j, OffPole (P.1 i + w) (P.1 j)) → ContDiffAt ℝ ∞ (liftedField (U := U) (V := V) c d) (P, P.1 i + w) →
        ∃ D : (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ, HasFDerivAt (fun w => outerPlane c (outerArg c τ d (if k = 0 then -1 else 1) i (P, w))) (D : (ℝ × ℝ) →L[ℝ] ℝ × ℝ) w := by
  obtain ⟨δ, hδ, O⟩ := sheetProjection_orientation
  refine ⟨δ, hδ, ?_⟩
  intro c ρ hc hc1 hn hρ hs τ d A P k i L B q hq w hx ht off sm
  let p := (A.fullPole i).val
  let f := doublingSheets τ d A k
  let s : ℝ := if k = 0 then -1 else 1
  let l := cylinderLift q q
  have pq : StackOuter.cylinderPoint (Real.artanh c) (P.1 i + w) = q := lift_of_coordinates p q (L.height i) (L.angle i)
  have hl1 : l.1 = (P.1 i).1 + w.1 := by
    change (q.1 : ℝ) = (P.1 i).1 + ((q.1 : ℝ) - p.1)
    rw [← L.height i]; ring
  have hl2 : (l.2 : Real.Angle) = (((P.1 i).2 + w.2 : ℝ) : Real.Angle) := by
    have h1 : (l.2 : Real.Angle) = q.2 := congrArg Prod.snd (cylinderLift_coe q q)
    have h2 : (((P.1 i).2 + w.2 : ℝ) : Real.Angle) = q.2 := congrArg Prod.snd pq
    rw [h1, h2]
  let m : ℝ × ℝ := P.1 i + w - l
  have m1 : m.1 = 0 := by change (P.1 i).1 + w.1 - l.1 = 0; rw [hl1]; ring
  have m2 : (m.2 : Real.Angle) = 0 := by
    change (((P.1 i).2 + w.2 - l.2 : ℝ) : Real.Angle) = 0
    rw [Real.Angle.coe_sub, hl2, sub_self]
  let v : ℝ × ℝ → ℝ := fun y => s * (τ * liftedField c d (P, y + m))
  have lm : l + m = P.1 i + w := by change l + (P.1 i + w - l) = _; abel
  have sv : ContDiffAt ℝ ∞ v l := by
    have : ContDiffAt ℝ ∞ (fun y : ℝ × ℝ => liftedField c d (P, y + m)) l :=
      ContDiffAt.comp l (g := liftedField c d) (f := fun y : ℝ × ℝ => (P, y + m)) (by rw [lm]; exact sm) (by fun_prop)
    exact contDiffAt_const.mul (contDiffAt_const.mul this)
  obtain ⟨cp, cn⟩ := annulusVectors_contDiff c
  let Φ : ℝ × ℝ → ExteriorAmbient := fun y => annulusPosition c y.1 y.2 + v y • annulusNormal y.1 y.2
  -- the value of the sheet near `l`
  have val (y : ℝ × ℝ) (hy : Real.artanh c ≤ y.1) (o : ∀ j, OffPole (y + m) (P.1 j)) : f (⟨y.1, hy⟩, (y.2 : AddCircle (2 * Real.pi))) = v y := by
    have a : Real.artanh c ≤ (y + m).1 := by change _ ≤ y.1 + m.1; rw [m1, add_zero]; exact hy
    have e := field_eq_liftedField (d := d) L a o
    have e' : StackOuter.cylinderPoint (Real.artanh c) (y + m) = (⟨y.1, hy⟩, (y.2 : AddCircle (2 * Real.pi))) := by
      rw [StackOuter.cylinderPoint_eq a]
      refine Prod.ext (Subtype.ext (by change y.1 + m.1 = y.1; rw [m1, add_zero])) ?_
      change ((y.2 + m.2 : ℝ) : Real.Angle) = (y.2 : Real.Angle)
      rw [Real.Angle.coe_add, m2, add_zero]
    rw [e'] at e
    change doublingSheets τ d A k _ = _
    rw [sheet_value, e]
  have offl : ∀ᶠ y in 𝓝 l, ∀ j, OffPole (y + m) (P.1 j) := by
    refine eventually_all.mpr fun j => ?_
    have c1 : Continuous fun y : ℝ × ℝ => Complex.exp (((y + m).1 : ℂ) + ((y + m).2 : ℂ) * Complex.I) := by fun_prop
    exact (isOpen_ne_fun c1 continuous_const).mem_nhds (by change OffPole (l + m) (P.1 j); rw [lm]; exact off j)
  have ql : ((⟨l.1, q.1.2⟩, (l.2 : AddCircle (2 * Real.pi))) : HalfCylinder (Real.artanh c)) = q := cylinderLift_coe q q
  have flat : ∀ᶠ y in 𝓝 l, 3 + 2 * |v y| < ‖annulusPosition c y.1 y.2‖ := by
    have c1 : ContinuousAt (fun y => 3 + 2 * |v y|) l := continuousAt_const.add (continuousAt_const.mul sv.continuousAt.abs)
    refine c1.eventually_lt cp.continuous.norm.continuousAt ?_
    have h := B.flat q hq
    have e1 : f q = v l := by
      have := val l q.1.2 (offl.self_of_nhds)
      rwa [ql] at this
    have e2 : annulusCylinderPosition c q = annulusPosition c l.1 l.2 := by
      rw [← annulusCylinderPosition_coe c ⟨l.1, q.1.2⟩ l.2]
      exact congrArg _ ql.symm
    change 3 + 2 * |f q| < _ at h
    rw [e1, e2] at h
    exact h
  have ext : sheetExt f l Φ := by
    refine ⟨cp.contDiffAt.add (sv.smul cn.contDiffAt), ?_⟩
    filter_upwards [offl, flat] with y h1 h2 hy
    have e1 := val y hy h1
    let qy : HalfCylinder (Real.artanh c) := (⟨y.1, hy⟩, (y.2 : AddCircle (2 * Real.pi)))
    have e2 : annulusCylinderPosition c qy = annulusPosition c y.1 y.2 := annulusCylinderPosition_coe c ⟨y.1, hy⟩ y.2
    have e3 : articleAnnulusCylinderNormal c qy = annulusNormal y.1 y.2 := articleAnnulusCylinderNormal_coe _ _
    have n1 : ‖articleAnnulusCylinderNormal c qy‖ = 1 := by
      have hn := articleAnnulusCylinderNormal_unit c qy
      rw [real_inner_self_eq_norm_sq] at hn
      nlinarith [norm_nonneg (articleAnnulusCylinderNormal c qy)]
    have := (AnnulusGraph.relative_flat (p := annulusCylinderPosition c qy) (v := articleAnnulusCylinderNormal c qy) (h := f qy) (by rw [n1, mul_one, e2, e1]; exact h2)).1
    change outerSheet c f qy = _
    refine this.trans ?_
    rw [e1, e2, e3]
  obtain ⟨reg, det⟩ := O hc hc1 hn hρ hs p f B q hq hx Φ ext
  let G := sheetProjection hc hc1 p Φ
  obtain ⟨g, cg, -, left, -⟩ := planeDet_inverse reg det.ne'
  have dG : HasFDerivAt G (fderiv ℝ G l) l := (reg.differentiableAt (by norm_num)).hasFDerivAt
  have dg := (cg.differentiableAt (by norm_num)).hasFDerivAt
  have comp : (fderiv ℝ g (G l)).comp (fderiv ℝ G l) = ContinuousLinearMap.id ℝ (ℝ × ℝ) :=
    (HasFDerivAt.comp l (g := g) (f := G) dg dG).unique ((hasFDerivAt_id l).congr_of_eventuallyEq left)
  have Di : Function.Injective (fderiv ℝ G l : (ℝ × ℝ) →ₗ[ℝ] ℝ × ℝ) := fun a a' e => by
    have h (x) : fderiv ℝ g (G l) (fderiv ℝ G l x) = x := congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℝ × ℝ => L x) comp
    rw [← h a, ← h a']
    exact congrArg _ e
  let D : (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ := (LinearEquiv.ofInjectiveEndo _ Di).toContinuousLinearEquiv
  refine ⟨D, ?_⟩
  have eD : (D : (ℝ × ℝ) →L[ℝ] ℝ × ℝ) = fderiv ℝ G l := ContinuousLinearMap.ext fun _ => rfl
  have eq : (fun w' => outerPlane c (outerArg c τ d s i (P, w'))) = fun w' => G (w' + (l - w)) := by
    funext w'
    let y := w' + (l - w)
    have ep : annulusCylinderPosition c p = annulusPosition c p.1 (Real.Angle.toReal p.2) := by
      rw [annulusCylinderPosition_eq_canonical_lift p p, cylinderPoleCoordinates_self]
      simp
    have ym : y + m = P.1 i + w' := by change w' + (l - w) + (P.1 i + w - l) = _; abel
    have y1 : y.1 = p.1 + w'.1 := by change w'.1 + (l.1 - w.1) = _; rw [hl1, L.height i]; ring
    have y2 : (((y.2 - Real.Angle.toReal p.2 : ℝ)) : Real.Angle) = (w'.2 : Real.Angle) := by
      change ((w'.2 + (l.2 - w.2) - Real.Angle.toReal p.2 : ℝ) : Real.Angle) = _
      have : (p.2 : Real.Angle) = ((P.1 i).2 : Real.Angle) := L.angle i
      rw [Real.Angle.coe_sub, Real.Angle.coe_add, Real.Angle.coe_sub, hl2, Real.Angle.coe_toReal, this, Real.Angle.coe_add]
      abel
    have fr := (frame_components hc hc1 p.1 (Real.Angle.toReal p.2) w'.1 (y.2 - Real.Angle.toReal p.2) (v y)).1
    rw [← y1, add_sub_cancel, (outer_congr c p.1 (v y) w'.1 y2).1] at fr
    have eG : G y = fullPlane hc hc1 p (annulusPosition c y.1 y.2 - annulusPosition c p.1 (Real.Angle.toReal p.2) + v y • annulusNormal y.1 y.2) := by
      change fullPlane hc hc1 p (-annulusCylinderPosition c p + Φ y) = _
      rw [ep]
      congr 1
      change -_ + (_ + _) = _
      abel
    change _ = G y
    rw [eG, fullPlane_apply]
    refine Eq.trans ?_ fr.symm
    unfold outerArg
    simp only [v, ym, ← L.height i]
    rfl
  change HasFDerivAt (fun w' => outerPlane c (outerArg c τ d s i (P, w'))) _ w
  rw [eq, eD]
  have ew : w + (l - w) = l := by abel
  have := HasFDerivAt.comp w (g := G) (f := fun w' => w' + (l - w)) (by rw [ew]; exact dG) ((hasFDerivAt_id w).add_const _)
  exact this


end Steklov.Realization.Analytic
