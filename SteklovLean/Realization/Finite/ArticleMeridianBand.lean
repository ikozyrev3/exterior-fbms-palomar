module

public import SteklovLean.Realization.Finite.ArticleMeridianLift

@[expose] public section

/-! A common real correction on the part of the cylinder below a full pole. -/
noncomputable section
open Set Filter Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace SteklovLean.Realization.Finite.BridgeScale
open FraserSargentProperEmbedding (HalfCylinder isCompact_time_truncation)
open FinitePunctureCompactness FinitePunctureHausdorff
open FinitePunctureValueGluing FinitePunctureTopology FinitePunctureOpenCharts

open HuberOssermanBridge

variable {T : ℝ}

theorem puncture_argument (t : ℝ) (θ : Real.Angle) :
    (Complex.arg (cylinderPunctureCoordCircle t θ) : Real.Angle) = -θ := by
  obtain ⟨x,rfl⟩ : ∃ x : ℝ, (x : Real.Angle) = θ := ⟨_,Real.Angle.coe_toReal _⟩
  change (Complex.arg (cylinderPunctureCoord t x) : Real.Angle) = _
  rw [cylinderPunctureCoord,Complex.arg_exp,Real.Angle.coe_toIocMod]
  simp
def nativeAngle (q : HalfCylinder T) : Real.Angle := q.2


theorem poleDisk_band (p : HalfCylinder T) :
    ∃ w : HalfCylinder T → ℝ, ContinuousOn w {q | (q.1 : ℝ) < p.1} ∧
      ∀ q : HalfCylinder T, (q.1 : ℝ) < p.1 →
        (Complex.arg (poleDisk p (ofOriginal q)) : Real.Angle) =
          (w q : Real.Angle) - (nativeAngle q) := by
  let S := {q : HalfCylinder T | (q.1 : ℝ) < p.1}
  let a := cylinderPunctureCoordCircle p.1 p.2
  let z := fun q : HalfCylinder T => cylinderPunctureCoordCircle q.1 q.2
  have cz : Continuous z := continuous_subtype_val.comp (closedCylinderPuncture_continuous T)
  let u := fun q : ↥S => (1 : ℂ) - z q.val / a
  let v := fun q : ↥S => -(z q.val / a)
  have cu : Continuous u := continuous_const.sub ((cz.comp continuous_subtype_val).div_const _)
  have cv : Continuous v := ((cz.comp continuous_subtype_val).div_const a).neg
  have close (q) : ‖u q - v q‖ < ‖v q‖ := by
    unfold u v z a
    rw [sub_neg_eq_add,sub_add_cancel,norm_one,norm_neg,norm_div,
      norm_cylinderPunctureCoordCircle,norm_cylinderPunctureCoordCircle,
      one_lt_div (Real.exp_pos _),Real.exp_lt_exp,neg_lt_neg_iff]
    exact q.property
  obtain ⟨f,hf⟩ := angular_correction cu cv close
  let w := fun q => Function.extend (Subtype.val : ↥S → HalfCylinder T) f 0 q +
    Real.Angle.toReal (nativeAngle p) + Real.pi
  have ew (q : ↥S) : w q.val = f q + Real.Angle.toReal (nativeAngle p) + Real.pi := by
    unfold w
    rw [Subtype.val_injective.extend_apply]
  refine ⟨w,?_,?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    exact ((f.continuous.add continuous_const).add continuous_const).congr
      (fun x => (ew x).symm)
  intro q hq
  let x : ↥S := ⟨q,hq⟩
  have nz : z q ≠ 0 := cylinderPunctureCoordCircle_ne_zero _ _
  have na : a ≠ 0 := cylinderPunctureCoordCircle_ne_zero _ _
  have e := hf x
  change (f x : Real.Angle) = (Complex.arg (poleDisk p (ofOriginal q)) : Real.Angle) -
    (Complex.arg (-(z q / a)) : Real.Angle) at e
  rw [Complex.arg_neg_coe_angle (div_ne_zero nz na),Complex.arg_div_coe_angle nz na,
    show (Complex.arg (z q) : Real.Angle) = -(nativeAngle q) from puncture_argument _ _,
    show (Complex.arg a : Real.Angle) = -(nativeAngle p) from puncture_argument _ _] at e
  rw [show w q = _ from ew x,Real.Angle.coe_add,Real.Angle.coe_add,Real.Angle.coe_toReal,e]
  abel

open ForceBallField
variable {b : ℕ} [NeZero b] {U : Type} [Fintype U] {c τ d r κ : ℝ}
variable {A : FiniteDoublingData c U (ZMod b)}

def rimPhase (j : ZMod b) (q : HalfCylinder T) : ℝ :=
  (nativeAngle q - (regularPolygonPhase b j : Real.Angle)).toReal

theorem rimPhase_ray (j : ZMod b) {x : ℝ} (hx : |x| < Real.pi) :
    rimPhase j (boundaryCylinderPoint c (polygonRay j x)) = x := by
  have e : polygonRay j x = (regularPolygonPhase b j : Real.Angle) + (x : Real.Angle) := by
    unfold polygonRay
    rw [← regularPolygonPhase_coe]
    rfl
  change (polygonRay j x - (regularPolygonPhase b j : Real.Angle)).toReal = x
  rw [e,add_sub_cancel_left,Real.Angle.toReal_coe_eq_self_iff]
  exact ⟨(abs_lt.mp hx).1,(abs_lt.mp hx).2.le⟩

def smallRimPhase (A : FiniteDoublingData c U (ZMod b)) (τ : ℝ) :=
  ∀ j : ZMod b, ∃ u : ℝ, (A.boundaryAngle j : Real.Angle) = polygonRay j u ∧
    |u| + 360*Real.sqrt τ < Real.pi

theorem matched_smallRimPhase (γ b : ℕ) [NeZero γ] [NeZero b] :
    ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ F : IndependentDoublingForces γ b, ‖F‖ ≤ d^2 →
    ∀ z : AdmissibleCriticalDoublingCoordinates γ b d,
    z.val = input γ b (branchRadius γ b) d F →
    smallRimPhase (ForceBallField.referenceData γ b d z)
      (ForceBallField.referenceWaist γ b d) := by
  obtain ⟨_,_,rfl,_,_,P⟩ := matched_proper_cuts_weights γ b
  obtain ⟨_,_,_,e,he,H⟩ := Classical.choose_spec (estimates γ b)
  filter_upwards [P,H,he.eventually_lt_const one_pos,
    waist_eventually_small (half_pos (doublingSourceGamma_pos γ b))
      (by norm_num : (0:ℝ) < 1/360)] with d p est err small F hF z hz
  obtain ⟨z₁,h₁,_,_,_,hv,_⟩ := p F hF
  have e₁ : z₁ = z := Subtype.ext (h₁.trans hz.symm)
  subst z₁
  have hdev : ‖z.val - regularPolygonDoublingCoordinates γ b‖ ≤ e d := by
    rw [hz]
    exact (est F hF).2.1
  intro j
  refine ⟨doublingBoundaryAngle z.val j - regularPolygonPhase b j,?_,?_⟩
  · unfold polygonRay
    rw [← regularPolygonPhase_coe,AddCircle.coe_sub,add_comm,sub_add_cancel]
    rfl
  have h := (doublingCoordinateDifference_abs_le z.val
    (regularPolygonDoublingCoordinates γ b)).2.2.2.2.2.2 j
  have m : |doublingBoundaryAngle z.val j - regularPolygonPhase b j| < 1 :=
    h.trans_lt (hdev.trans_lt err)
  linarith [show Real.sqrt (referenceWaist γ b d) ≤ _ from small _ hv,Real.pi_gt_three]

def halfSource (a : collarAtlas A τ d r) (i : Fin 2) (j : ZMod b) (φ : ↥coreAngles) :=
  a.source i j (collarRay (Real.sqrt τ) φ)

theorem halfSource_continuous (a : collarAtlas A τ d r) (ht : 0 < τ) (i : Fin 2) (j : ZMod b) :
    Continuous (halfSource a i j) := by
  have h : Continuous (collarRay (Real.sqrt τ)) := by unfold collarRay ray; fun_prop
  exact (a.source_lipschitz i j).continuousOn.comp_continuous h
    (collarRay_mem (Real.sqrt_pos.mpr ht))

theorem halfSource_below (a : collarAtlas A τ d r) (ht : 0 < τ) (hn : 1/4 ≤ neckScale c)
    (hs : fullShellControl A τ d κ) (k : U) (i : Fin 2) (j : ZMod b) (φ : ↥coreAngles) :
    ((halfSource a i j φ).1 : ℝ) < (A.fullPole k).val.1 := by
  have m := (a.source_spec i j (collarRay_mem (Real.sqrt_pos.mpr ht) φ)).2.1
  have h := (norm_fst_le _).trans (collarLift_le_distance hn (A.boundaryAngle j) (halfSource a i j φ))
  rw [Real.norm_eq_abs] at h
  change |((halfSource a i j φ).1 : ℝ) - Real.artanh c| ≤ _ at h
  change centreDistance _ (halfSource a i j φ) ≤ _ at m
  linarith [(hs i k).1,(abs_le.mp h).2,Real.sqrt_pos.mpr ht]

theorem smallRimPhase.continuous (hp : smallRimPhase A τ) (a : collarAtlas A τ d r)
    (ht : 0 < τ) (hn : 1/4 ≤ neckScale c) (i : Fin 2) (j : ZMod b) :
    Continuous (rimPhase j ∘ halfSource a i j) := by
  obtain ⟨u,hu,hu'⟩ := hp j
  let θ : Real.Angle := A.boundaryAngle j
  let β : Real.Angle := regularPolygonPhase b j
  have e : θ = β + (u : Real.Angle) := by
    change θ = polygonRay j u at hu
    rw [hu]
    unfold polygonRay
    rw [← regularPolygonPhase_coe]
    rfl
  let g := fun φ => nativeAngle (halfSource a i j φ) - β
  have cg : Continuous g :=
    (show Continuous (nativeAngle ∘ halfSource a i j) from
      continuous_snd.comp (halfSource_continuous a ht i j)).sub continuous_const
  apply continuous_iff_continuousAt.mpr
  intro φ
  refine (angle_toReal_continuousAt_of_ne_cut (θ := g φ) ?_).comp (f := g) cg.continuousAt
  let q := halfSource a i j φ
  let x := (nativeAngle q - θ).toReal
  have h := (norm_snd_le _).trans (collarLift_le_distance hn θ q)
  rw [Real.norm_eq_abs] at h
  have m : centreDistance (boundaryCylinderPoint c θ) q ≤ 15*Real.sqrt τ :=
    (a.source_spec i j (collarRay_mem (Real.sqrt_pos.mpr ht) φ)).2.1
  change |x| ≤ _ at h
  have hx : |u+x| < Real.pi := by linarith [abs_add_le u x]
  have eq : g φ = ((u+x : ℝ) : Real.Angle) := by
    rw [Real.Angle.coe_add,show (x : Real.Angle) = nativeAngle q - θ from Real.Angle.coe_toReal _,e]
    change nativeAngle q - β = _
    abel
  intro bad
  rw [eq] at bad
  have b := congrArg Real.Angle.toReal bad
  rw [Real.Angle.toReal_coe_eq_self_iff.mpr ⟨(abs_lt.mp hx).1,(abs_lt.mp hx).2.le⟩,
    Real.Angle.coe_neg,Real.Angle.neg_coe_pi,Real.Angle.toReal_pi] at b
  exact (abs_lt.mp hx).2.ne b

end SteklovLean.Realization.Finite.BridgeScale
