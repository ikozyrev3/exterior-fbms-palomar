module

public import SteklovLean.CatenoidFourierSynthesis
public import SteklovLean.Realization.Finite.AnnulusParameterVariation
public import SteklovLean.Realization.Finite.ArticleAnnulusTubeLocal
public import SteklovLean.Realization.Finite.CompactLocalTubeInjectivity

@[expose] public section

/-! A uniform normal tube over the compact core for all critical annuli. -/
noncomputable section
open Set Filter Topology Metric
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SteklovLean.Realization.Finite.BridgeScale
open AnnulusGraph
open FraserSargentProperEmbedding (HalfCylinder)
variable {c : ℝ}

def annulusTube (c : ℝ) (q : HalfCylinder (Real.artanh c)) (u : ℝ) :=
  endpoint ((annulusCylinderPosition c q,articleAnnulusCylinderNormal c q),u)

theorem annulusTube_lift (q : HalfCylinder (Real.artanh c)) (u θ : ℝ)
    (he : (θ : Real.Angle) = q.2) :
    parameterTube (c,(q.1,θ),u) = (c,annulusTube c q u) := by
  have eq : q = (q.1,(θ : AddCircle (2*Real.pi))) := Prod.ext rfl he.symm
  unfold annulusTube
  rw [eq,annulusCylinderPosition_coe,articleAnnulusCylinderNormal_coe]
  rfl

abbrev Core (B : ℝ) := Icc (1/2:ℝ) (4/5) × Icc (0:ℝ) B × Real.Angle

def tubeCorePoint {B : ℝ} (p : Core B) : HalfCylinder (Real.artanh p.1.val) :=
  (⟨Real.artanh p.1.val + p.2.1.val, le_add_of_nonneg_right p.2.1.property.1⟩,p.2.2)

def tubeCoreMap {B : ℝ} (z : Core B × ℝ) :=
  (z.1.1.val,annulusTube z.1.1.val (tubeCorePoint z.1) z.2)

def tubeCoreLift {B : ℝ} (p : Core B) (z : Core B × ℝ) :=
  (z.1.1.val,((tubeCorePoint z.1).1.val,p.2.2.toReal + (z.1.2.2-p.2.2).toReal),z.2)

theorem tube_lift {B : ℝ} (p : Core B) :
    tubeCoreMap = parameterTube ∘ tubeCoreLift p := by
  funext z
  apply Eq.symm
  apply annulusTube_lift
  change ((p.2.2.toReal + (z.1.2.2-p.2.2).toReal : ℝ) : Real.Angle) = z.1.2.2
  rw [Real.Angle.coe_add,Real.Angle.coe_toReal,Real.Angle.coe_toReal,add_comm,sub_add_cancel]

theorem lift_inj {B : ℝ} (p : Core B) : Function.Injective (tubeCoreLift p) := by
  rintro ⟨⟨a,t,θ⟩,s⟩ ⟨⟨b,u,φ⟩,v⟩ h
  simp only [tubeCoreLift,tubeCorePoint,Prod.mk.injEq] at h
  obtain ⟨hab,⟨htu,hθ⟩,rfl⟩ := h
  obtain rfl := Subtype.ext hab
  obtain rfl := Subtype.ext (add_left_cancel htu)
  have eq := congrArg Real.Angle.coe (add_left_cancel hθ)
  rw [Real.Angle.coe_toReal,Real.Angle.coe_toReal] at eq
  rw [sub_left_inj.mp eq]

theorem lift_cont {B : ℝ} (p : Core B) : ContinuousAt (tubeCoreLift p) (p,0) := by
  have ha := (article_artanh_hasDerivAt (show 0 < p.1.val by linarith [p.1.property.1])
    (show p.1.val < 1 by linarith [p.1.property.2])).continuousAt
  have h : ContinuousAt Real.Angle.toReal (p.2.2 - p.2.2) := by
    rw [sub_self]
    exact angle_toReal_continuousAt_zero
  have H : ContinuousAt (fun z : Core B × ℝ => (z.1.2.2 - p.2.2).toReal) (p,0) :=
    h.comp (f := fun z : Core B × ℝ => z.1.2.2 - p.2.2) (by fun_prop)
  have A : ContinuousAt (fun z : Core B × ℝ => Real.artanh z.1.1.val) (p,0) :=
    ha.tendsto.comp (show ContinuousAt (fun z : Core B × ℝ => z.1.1.val) (p,0) by fun_prop).tendsto
  unfold tubeCoreLift tubeCorePoint
  fun_prop

theorem tube_core (B : ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (p : Core B) u q v, |u| < ε → |v| < ε →
      tubeCoreMap (p,u) = tubeCoreMap (q,v) → p = q ∧ u = v := by
  have localH (p : Core B) := parameterTube_local
    (show 0 < p.1.val by linarith [p.1.property.1])
    (show p.1.val < 1 by linarith [p.1.property.2])
    (t := (tubeCorePoint p).1) (tubeCorePoint p).1.property p.2.2.toReal
  have he (p : Core B) : tubeCoreLift p (p,0) = (p.1.val,((tubeCorePoint p).1.val,p.2.2.toReal),0) := by
    simp [tubeCoreLift]
  have zero (p : Core B) : tubeCoreMap (p,0) = (p.1.val,annulusCylinderPosition p.1.val (tubeCorePoint p)) := by
    rw [tube_lift p,Function.comp_apply,he,(localH p).2.1]
    have e : tubeCorePoint p = ((tubeCorePoint p).1,(p.2.2.toReal : AddCircle (2*Real.pi))) :=
      Prod.ext rfl (Real.Angle.coe_toReal _).symm
    rw [e,annulusCylinderPosition_coe]
  let _ : CompactSpace Real.Angle := AddCircle.compactSpace (2 * Real.pi)
  apply exists_uniform_radius_injOn_compact_zeroSlice tubeCoreMap
  · intro p
    rw [tube_lift p]
    apply ContinuousAt.comp _ (lift_cont p)
    rw [he]
    exact (localH p).1.continuousAt
  · rintro ⟨a,t,θ⟩ ⟨b,u,φ⟩ h
    dsimp only at h
    rw [zero,zero] at h
    obtain rfl := Subtype.ext (show a.val = b.val from congrArg Prod.fst h)
    have inj := (annulusCylinderPosition_isClosedEmbedding
      (show 0 < a.val by linarith [a.property.1])
      (show a.val < 1 by linarith [a.property.2])).injective
    have e : tubeCorePoint (B := B) (a,t,θ) = tubeCorePoint (B := B) (a,u,φ) := inj (congrArg Prod.snd h)
    have e' := congrArg (fun x => x.1.val) e
    have et : t.val = u.val := add_left_cancel e'
    have ea : θ = φ := congrArg (fun x => x.2) e
    exact Prod.ext rfl (Prod.ext (Subtype.ext et) ea)
  intro p
  obtain ⟨U,hU,hi⟩ := (localH p).2.2
  rw [← he] at hU
  rw [tube_lift p]
  exact ⟨_,(lift_cont p).preimage_mem_nhds hU,hi.comp (lift_inj p).injOn (mapsTo_preimage _ _)⟩

theorem annulusTube_compact_wide (B : ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {c : ℝ}, 1/2 ≤ c → c ≤ 4/5 →
      ∀ (p q : HalfCylinder (Real.artanh c)) (u v : ℝ),
      (p.1 : ℝ) - Real.artanh c ≤ B → (q.1 : ℝ) - Real.artanh c ≤ B →
      |u| < ε → |v| < ε → annulusTube c p u = annulusTube c q v → p = q ∧ u = v := by
  obtain ⟨ε,hε,H⟩ := tube_core B
  refine ⟨ε,hε,?_⟩
  intro c hc hc1 p q u v hp hq hu hv eq
  let mk (x : HalfCylinder (Real.artanh c)) (hx : (x.1 : ℝ) - Real.artanh c ≤ B) : Core B :=
    (⟨c,hc,hc1⟩,⟨_,sub_nonneg.mpr (mem_Ici.mp x.1.property),hx⟩,x.2)
  have e (x : HalfCylinder (Real.artanh c)) hx : tubeCorePoint (mk x hx) = x :=
    Prod.ext (Subtype.ext (add_sub_cancel _ _)) rfl
  have he (x : HalfCylinder (Real.artanh c)) hx (w : ℝ) :
      tubeCoreMap (mk x hx,w) = (c,annulusTube c x w) := by
    change (c,annulusTube c (tubeCorePoint (mk x hx)) w) = _
    rw [e x hx]
  obtain ⟨h,h'⟩ := H (mk p hp) u (mk q hq) v hu hv (by rw [he p hp,he q hq,eq])
  have et : (p.1 : ℝ) - Real.artanh c = (q.1 : ℝ) - Real.artanh c :=
    congrArg (fun z => z.2.1.val) h
  exact ⟨Prod.ext (Subtype.ext (sub_left_inj.mp et)) (congrArg (fun z => z.2.2) h),h'⟩


end SteklovLean.Realization.Finite.BridgeScale
