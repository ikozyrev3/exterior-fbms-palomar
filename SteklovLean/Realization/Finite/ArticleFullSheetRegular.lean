module

public import SteklovLean.Realization.Finite.ArticleFullLocalization
public import SteklovLean.Realization.Finite.ArticleFullShellDifference
public import SteklovLean.Realization.Finite.ArticleFullTailNormal
public import SteklovLean.Realization.Finite.ArticleSheetNormal

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! A sheet of the doubling over the annulus of a full bridge is a regular graph in the
Euclidean frame of the pole. The horizontal projection preserves the orientation of the
parameters, so the sheet normal is the upward normal of the graph up to one sign. -/
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace SteklovLean.Realization.Finite.BridgeScale
open FraserSargentProperEmbedding (HalfCylinder)
private abbrev Plane := ℝ × ℝ

theorem planeDet_comp (A B : ℝ × ℝ →L[ℝ] ℝ × ℝ) :
    planeDet (A.comp B) = planeDet A * planeDet B := by
  have h (w : Plane) : A w = w.1 • A (1,0) + w.2 • A (0,1) := by
    rw [← map_smul,← map_smul,← map_add]
    simp
  unfold planeDet
  rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,h (B (1,0)),h (B (0,1))]
  simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ring

theorem planeDet_near {A : ℝ × ℝ →L[ℝ] ℝ × ℝ} {r : ℝ} (hr : 0 < r)
    (h : ‖A - r • ContinuousLinearMap.id ℝ (ℝ × ℝ)‖ ≤ r/3) : 0 < planeDet A := by
  have ent (v : Plane) (hv : ‖v‖ = 1) : |(A v).1 - r*v.1| ≤ r/3 ∧ |(A v).2 - r*v.2| ≤ r/3 := by
    have h1 := (A - r • ContinuousLinearMap.id ℝ (ℝ × ℝ)).le_opNorm v
    rw [hv,mul_one] at h1
    exact ⟨(norm_fst_le _).trans (h1.trans h),(norm_snd_le _).trans (h1.trans h)⟩
  obtain ⟨a1,a2⟩ := ent (1,0) (by simp [Prod.norm_def])
  obtain ⟨a3,a4⟩ := ent (0,1) (by simp [Prod.norm_def])
  simp only [mul_one,mul_zero,sub_zero] at a1 a2 a3 a4
  have b1 : 2*r/3 ≤ (A (1,0)).1 := by linarith [(abs_le.mp a1).1]
  have b4 : 2*r/3 ≤ (A (0,1)).2 := by linarith [(abs_le.mp a4).1]
  have c1 : (2*r/3)*(2*r/3) ≤ (A (1,0)).1*(A (0,1)).2 :=
    mul_le_mul b1 b4 (by positivity) (by linarith)
  have c2 : (A (1,0)).2*(A (0,1)).1 ≤ r/3*(r/3) := (le_abs_self _).trans
    ((abs_mul _ _).trans_le (mul_le_mul a2 a3 (abs_nonneg _) (by positivity)))
  unfold planeDet
  nlinarith [sq_pos_of_pos hr]

theorem normalizedCoordinates_near :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (t : ℝ) (x y : ℝ × ℝ), ‖x‖ ≤ δ → ‖y‖ ≤ δ →
      ‖physicalRadiusNormalizedCoordinates t x - physicalRadiusNormalizedCoordinates t y - (x-y)‖ ≤
        1/8*‖x-y‖ := by
  obtain ⟨B,hB,first⟩ := physicalRadiusNormalizedError_uniform_first_jet
  obtain ⟨_,_,jets⟩ := physicalRadiusNormalizedError_uniform_jets 1
  let δ := min 1 (1/(8*B))
  have hδ : 0 < δ := by unfold δ; positivity
  have hδB : B*δ ≤ 1/8 := by
    have h := mul_le_mul_of_nonneg_left (min_le_right 1 (1/(8*B))) (by linarith : 0 ≤ B)
    refine h.trans (le_of_eq ?_)
    field_simp
  refine ⟨δ,hδ,fun t x y hx hy => ?_⟩
  let e : Plane → Plane := fun x => physicalRadiusNormalizedCoordinates t x-x
  have hn (z : Plane) (hz : z ∈ closedBall (0:Plane) δ) : ‖z‖ ≤ δ := by
    simpa [mem_closedBall,dist_zero_right] using hz
  have h := (convex_closedBall (0:Plane) δ).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := e)
    (C := 1/8)
    (fun z hz => ((jets t z ((hn z hz).trans (min_le_left _ _))).1).differentiableAt (by simp))
    (fun z hz => (first t z ((hn z hz).trans (min_le_left _ _))).trans
      ((mul_le_mul_of_nonneg_left (hn z hz) (by linarith)).trans hδB))
    (by simpa [mem_closedBall,dist_zero_right] using hy : y ∈ closedBall (0:Plane) δ)
    (by simpa [mem_closedBall,dist_zero_right] using hx : x ∈ closedBall (0:Plane) δ)
  have eq : physicalRadiusNormalizedCoordinates t x - physicalRadiusNormalizedCoordinates t y - (x-y) =
      e x - e y := by
    simp only [e]
    abel
  rw [eq]
  exact h

variable {c : ℝ}

/-- In lifted parameters the coordinates about a pole are a translation. -/
theorem poleCoordinates_lift (p q₀ : HalfCylinder (Real.artanh c))
    (h : ‖cylinderPoleCoordinates p q₀‖ < Real.pi) :
    ∀ᶠ y : ℝ × ℝ in 𝓝 (cylinderLift q₀ q₀), ∀ hy : Real.artanh c ≤ y.1,
      cylinderPoleCoordinates p ((⟨y.1,hy⟩,(y.2 : AddCircle (2*Real.pi))) : HalfCylinder (Real.artanh c)) =
        cylinderPoleCoordinates p q₀ + (y - cylinderLift q₀ q₀) := by
  let l := cylinderLift q₀ q₀
  let α : ℝ := (cylinderPoleCoordinates p q₀).2
  have ha : |α| < Real.pi := (norm_snd_le (cylinderPoleCoordinates p q₀)).trans_lt h
  have hl : ((l.2 : ℝ) : AddCircle (2*Real.pi)) = q₀.2 := congrArg Prod.snd (cylinderLift_coe q₀ q₀)
  have hcont : Continuous fun y : Plane => |α+(y.2-l.2)| := by fun_prop
  have ev : ∀ᶠ y : Plane in 𝓝 l, |α+(y.2-l.2)| < Real.pi := by
    refine (hcont.tendsto l).eventually_lt_const ?_
    simpa using ha
  filter_upwards [ev] with y hy hy1
  refine Prod.ext ?_ ?_
  · change y.1 - (p.1 : ℝ) = (q₀.1 - p.1) + (y.1 - q₀.1)
    ring
  · change Real.Angle.toReal (((y.2 : AddCircle (2*Real.pi)) : Real.Angle) - (p.2 : Real.Angle)) =
      α + (y.2-l.2)
    have e : (((y.2 : AddCircle (2*Real.pi)) : Real.Angle) - (p.2 : Real.Angle)) =
        ((α+(y.2-l.2) : ℝ) : Real.Angle) := by
      rw [Real.Angle.coe_add,Real.Angle.coe_sub]
      have h1 : ((α : ℝ) : Real.Angle) = (q₀.2 : Real.Angle) - (p.2 : Real.Angle) := Real.Angle.coe_toReal _
      have h2 : ((l.2 : ℝ) : Real.Angle) = (q₀.2 : Real.Angle) := hl
      rw [h1,h2]
      have alg : ∀ a b e : Real.Angle, a - b = e - b + (a - e) := fun a b e => by abel
      exact alg _ _ _
    rw [e]
    have h3 := abs_lt.mp hy
    exact Real.Angle.toReal_coe_eq_self_iff.mpr ⟨h3.1,h3.2.le⟩

/-- Bounds for a sheet over the shell of a full pole. -/
structure fullSheetBounds (p : HalfCylinder (Real.artanh c)) (ρ : ℝ)
    (f : HalfCylinder (Real.artanh c) → ℝ) : Prop where
  room : 400*ρ < (p.1 : ℝ)-Real.artanh c
  flat : ∀ q ∈ fullShell p ρ, 3+2*|f q| < ‖annulusCylinderPosition c q‖
  small : ∀ q ∈ fullShell p ρ, |f q| ≤ 1/6400
  difference : ∀ q ∈ fullShell p ρ, ∀ z ∈ fullShell p ρ, |f q - f z| * ‖cylinderPoleCoordinates p z‖ ≤
    annulusRadius c p.1 / 16 * ‖cylinderPoleCoordinates p q - cylinderPoleCoordinates p z‖

/-- The horizontal projection of the lifted sheet. -/
def sheetProjection (hc : 0 < c) (hc1 : c < 1) (p : HalfCylinder (Real.artanh c))
    (Φ : ℝ × ℝ → ExteriorAmbient) (y : ℝ × ℝ) : ℝ × ℝ :=
  articlePregluingVerticalGraphProjection ((fullPlace hc hc1 p).symm (Φ y))

theorem fullPlace_symm_smooth (hc : 0 < c) (hc1 : c < 1) (p : HalfCylinder (Real.artanh c)) :
    ContDiff ℝ 6 (fullPlace hc hc1 p).symm := by
  have e : ⇑(fullPlace hc hc1 p).symm = fun Z =>
      (fullFrame hc hc1 p.1 (Real.Angle.toReal p.2)).symm (-annulusCylinderPosition c p + Z) := rfl
  rw [e]
  exact (fullFrame hc hc1 p.1 (Real.Angle.toReal p.2)).symm.contDiff.comp
    (contDiff_const.add contDiff_id)

theorem sheetProjection_orientation :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {c ρ : ℝ} (hc : 0 < c) (hc1 : c < 1), 1/4 ≤ neckScale c → 0 < ρ → ρ ≤ δ →
      ∀ (p : HalfCylinder (Real.artanh c)) (f : HalfCylinder (Real.artanh c) → ℝ),
      fullSheetBounds p ρ f → ∀ q₀ ∈ fullShell p ρ, fullSheetPlane hc hc1 p f q₀ ∈ fullAnnulus ρ →
      ∀ Φ, sheetExt f (cylinderLift q₀ q₀) Φ →
        ContDiffAt ℝ 6 (sheetProjection hc hc1 p Φ) (cylinderLift q₀ q₀) ∧
        0 < planeDet (fderiv ℝ (sheetProjection hc hc1 p Φ) (cylinderLift q₀ q₀)) := by
  obtain ⟨δ₁,h₁,near⟩ := normalizedCoordinates_near
  obtain ⟨δ₂,h₂,band⟩ := fullSourceBand_bounds
  refine ⟨min (min (δ₁/400) δ₂) (1/400),by positivity,?_⟩
  intro c ρ hc hc1 hn hρ hs p f B q₀ hq₀ hx Φ hΦ
  obtain ⟨hs',s3⟩ := le_min_iff.mp hs
  obtain ⟨s1,s2⟩ := le_min_iff.mp hs'
  let l := cylinderLift q₀ q₀
  let r := annulusRadius c p.1
  let w := cylinderPoleCoordinates p q₀
  let x := fullSheetPlane hc hc1 p f q₀
  have hr : 1/4 ≤ r := hn.trans (le_mul_of_one_le_right (neckScale_pos hc hc1).le (Real.one_le_cosh _))
  have hw : ‖w‖ ≤ 360*ρ := (physicalRadiusFlatDisplacement_norm_bounds _).1.trans
    (fullShell_coordinates hn hρ p q₀ hq₀).2.2
  let P := sheetProjection hc hc1 p Φ
  have proj : ContDiff ℝ 6 (fun X : ExteriorAmbient => articlePregluingVerticalGraphProjection X) :=
    ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => ℝ) (0 : Fin 3)).prod
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => ℝ) (1 : Fin 3))).contDiff
  have regP : ContDiffAt ℝ 6 P l :=
    ContDiffAt.comp (g := fun X => articlePregluingVerticalGraphProjection X)
      (f := fun y => (fullPlace hc hc1 p).symm (Φ y)) l proj.contDiffAt
      (ContDiffAt.comp (g := (fullPlace hc hc1 p).symm) (f := Φ) l
        (fullPlace_symm_smooth hc hc1 p).contDiffAt hΦ.smooth)
  refine ⟨regP,?_⟩
  have base (q z : HalfCylinder (Real.artanh c)) (hq : ‖cylinderPoleCoordinates p q‖ ≤ 400*ρ)
      (hz : ‖cylinderPoleCoordinates p z‖ ≤ 400*ρ) :
      ‖physicalProjectedCoordinates p q - physicalProjectedCoordinates p z -
        r • (cylinderPoleCoordinates p q - cylinderPoleCoordinates p z)‖ ≤
        r/8*‖cylinderPoleCoordinates p q - cylinderPoleCoordinates p z‖ := by
    have h := near p.1 _ _ (hq.trans (by linarith)) (hz.trans (by linarith))
    unfold physicalProjectedCoordinates
    rw [← smul_sub,← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos (by linarith : 0 < r)]
    calc r * _ ≤ r * (1/8 * _) := mul_le_mul_of_nonneg_left h (by linarith)
      _ = _ := by ring
  have close0 : ‖physicalProjectedCoordinates p q₀ - x‖ ≤ 9/80*ρ := by
    rw [norm_sub_rev]
    refine (fullSheetPlane_error hc hc1 p q₀ f (B.flat q₀ hq₀)).trans ?_
    change |f q₀| * (2*‖w‖) ≤ _
    calc |f q₀| * (2*‖w‖) ≤ 1/6400*(2*(360*ρ)) :=
          mul_le_mul (B.small q₀ hq₀) (by linarith) (by positivity) (by norm_num)
      _ = _ := by ring
  have rim : Real.artanh c < l.1 := by
    change Real.artanh c < (q₀.1 : ℝ)
    have h := (norm_fst_le w).trans hw
    change |(q₀.1 : ℝ)-p.1| ≤ _ at h
    linarith [B.room,(abs_le.mp h).1]
  have dist0 : ∀ᶠ y : Plane in 𝓝 l, (3*r+1)*‖y-l‖ < ρ/100 := by
    have hcont : Continuous fun y : Plane => (3*r+1)*‖y-l‖ := by fun_prop
    refine (hcont.tendsto l).eventually_lt_const ?_
    simp only [sub_self,norm_zero,mul_zero]
    positivity
  have key : ∀ᶠ y in 𝓝 l, ‖(P y - r • y) - (P l - r • l)‖ ≤ r/3*‖y-l‖ := by
    have pi : ‖w‖ < Real.pi := by linarith [Real.pi_gt_three]
    filter_upwards [poleCoordinates_lift p q₀ pi,hΦ.extends_,dist0,
      continuous_fst.continuousAt.eventually_const_lt rim] with y y1 y2 y3 y4
    let q : HalfCylinder (Real.artanh c) := (⟨y.1,y4.le⟩,(y.2 : AddCircle (2*Real.pi)))
    have e1 : cylinderPoleCoordinates p q = w + (y-l) := y1 y4.le
    have e2 : outerSheet c f q = Φ y := y2 y4.le
    have hn0 := norm_nonneg (y-l)
    have dy : ‖y-l‖ < ρ/100 := by nlinarith
    have hq : ‖cylinderPoleCoordinates p q‖ < 400*ρ := by
      rw [e1]
      linarith [norm_add_le w (y-l)]
    have hb := base q q₀ hq.le (hw.trans (by linarith))
    have ed : cylinderPoleCoordinates p q - cylinderPoleCoordinates p q₀ = y-l := by
      rw [e1]
      exact add_sub_cancel_left _ _
    rw [ed] at hb
    have mem : q ∈ fullShell p ρ := by
      refine band hc hc1 hn hρ s2 p q (mem_iUnion₂.mpr ⟨x,hx,hq,?_⟩)
      rw [mem_closedBall,dist_eq_norm]
      have t1 := norm_sub_norm_le (physicalProjectedCoordinates p q - physicalProjectedCoordinates p q₀)
        (r • (y-l))
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by linarith : 0 < r)] at t1
      have t2 := norm_sub_le_norm_sub_add_norm_sub (physicalProjectedCoordinates p q)
        (physicalProjectedCoordinates p q₀) x
      nlinarith
    have er := fullSheetPlane_error_sub hc hc1 p q q₀ f (B.flat q mem) (B.flat q₀ hq₀)
    rw [ed] at er
    have hd := B.difference q mem q₀ hq₀
    rw [ed] at hd
    have hs1 := mul_le_mul_of_nonneg_right (B.small q mem) hn0
    have pq : P y = fullSheetPlane hc hc1 p f q := by
      change articlePregluingVerticalGraphProjection ((fullPlace hc hc1 p).symm (Φ y)) = _
      rw [← e2]
      rfl
    have pl : P l = fullSheetPlane hc hc1 p f q₀ := by
      change articlePregluingVerticalGraphProjection ((fullPlace hc hc1 p).symm (Φ l)) = _
      rw [← hΦ.extends_.self_of_nhds q₀.1.property,cylinderLift_coe]
      rfl
    have split : (P y - r • y) - (P l - r • l) =
        ((fullSheetPlane hc hc1 p f q - physicalProjectedCoordinates p q) -
          (fullSheetPlane hc hc1 p f q₀ - physicalProjectedCoordinates p q₀)) +
        (physicalProjectedCoordinates p q - physicalProjectedCoordinates p q₀ - r • (y-l)) := by
      rw [pq,pl,smul_sub]
      abel
    rw [split]
    refine (norm_add_le _ _).trans ((add_le_add er hb).trans ?_)
    change |f q| * (2*‖y-l‖) + |f q - f q₀| * (2*‖w‖) + r/8*‖y-l‖ ≤ _
    change |f q - f q₀| * ‖w‖ ≤ r/16*‖y-l‖ at hd
    nlinarith [mul_le_mul_of_nonneg_right hr hn0]
  have dP := (regP.differentiableAt (by norm_num)).hasFDerivAt
  have dJ : HasFDerivAt (fun y => P y - r • y) (fderiv ℝ P l - r • ContinuousLinearMap.id ℝ Plane) l :=
    dP.sub ((hasFDerivAt_id l).const_smul r)
  exact planeDet_near (by linarith : 0 < r) (dJ.le_of_lip' (by linarith) key)

/-- The graph of a sheet over the annulus of a full pole. -/
structure fullSheetGraph (hc : 0 < c) (hc1 : c < 1) (p : HalfCylinder (Real.artanh c)) (ρ : ℝ)
    (f : HalfCylinder (Real.artanh c) → ℝ) (g : ℝ × ℝ → HalfCylinder (Real.artanh c))
    (v : ℝ × ℝ → ℝ) : Prop where
  continuous_source : ContinuousOn g (fullAnnulus ρ)
  maps : MapsTo g (fullAnnulus ρ) (fullShell p ρ)
  graph : ∀ x ∈ fullAnnulus ρ, fullPlace hc hc1 p (flatGraph v x) = outerSheet c f (g x)

theorem fullSheetGraph.plane {hc : 0 < c} {hc1 : c < 1} {p : HalfCylinder (Real.artanh c)} {ρ : ℝ}
    {f : HalfCylinder (Real.artanh c) → ℝ} {g : ℝ × ℝ → HalfCylinder (Real.artanh c)} {v : ℝ × ℝ → ℝ}
    (G : fullSheetGraph hc hc1 p ρ f g v) {x : ℝ × ℝ} (hx : x ∈ fullAnnulus ρ) :
    fullSheetPlane hc hc1 p f (g x) = x := by
  rw [fullSheetPlane,← G.graph x hx,Homeomorph.symm_apply_apply,flatGraph,
    articlePregluingVerticalGraphProjection_point]

/-- The sheet height over the annulus is regular and the base map preserves orientation. -/
theorem fullSheetGraph.regular {hc : 0 < c} {hc1 : c < 1} {p : HalfCylinder (Real.artanh c)} {ρ : ℝ}
    {f : HalfCylinder (Real.artanh c) → ℝ} {g : ℝ × ℝ → HalfCylinder (Real.artanh c)} {v : ℝ × ℝ → ℝ}
    (G : fullSheetGraph hc hc1 p ρ f g v) {x : ℝ × ℝ} (hx : x ∈ fullAnnulus ρ)
    {Φ : ℝ × ℝ → ExteriorAmbient} (hΦ : sheetExt f (cylinderLift (g x) (g x)) Φ)
    (hP : ContDiffAt ℝ 6 (sheetProjection hc hc1 p Φ) (cylinderLift (g x) (g x)))
    (det : 0 < planeDet (fderiv ℝ (sheetProjection hc hc1 p Φ) (cylinderLift (g x) (g x)))) :
    ∃ (H : ℝ × ℝ → ℝ) (I : ℝ × ℝ → ℝ × ℝ), ContDiffAt ℝ 6 H x ∧ ContDiffAt ℝ 6 I x ∧
      v =ᶠ[𝓝[fullAnnulus ρ] x] H ∧ I x = cylinderLift (g x) (g x) ∧
      (∀ᶠ y in 𝓝 x, fullPlace hc hc1 p (flatGraph H y) = Φ (I y)) ∧
      0 < planeDet (fderiv ℝ I x) := by
  let T := fullPlace hc hc1 p
  let l := cylinderLift (g x) (g x)
  let P := sheetProjection hc hc1 p Φ
  have Pl : P l = x := by
    change articlePregluingVerticalGraphProjection (T.symm (Φ l)) = x
    rw [← hΦ.extends_.self_of_nhds (g x).1.property,cylinderLift_coe]
    exact G.plane hx
  obtain ⟨I,hI,I0,gl,gr⟩ := planeDet_inverse hP det.ne'
  change ContDiffAt ℝ 6 I (P l) at hI
  change I (P l) = l at I0
  change ∀ᶠ y in 𝓝 (P l), P (I y) = y at gr
  rw [Pl] at hI I0 gr
  let H : Plane → ℝ := fun y => (T.symm (Φ (I y))).ofLp 2
  have hH : ContDiffAt ℝ 6 H x := by
    have h1 : ContDiffAt ℝ 6 (fun y => T.symm (Φ (I y))) x :=
      ContDiffAt.comp (g := T.symm) (f := fun y => Φ (I y)) x
        (fullPlace_symm_smooth hc hc1 p).contDiffAt
        (ContDiffAt.comp (g := Φ) (f := I) x (by rw [I0]; exact hΦ.smooth) hI)
    exact (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => ℝ) (2 : Fin 3)).contDiff.contDiffAt.comp x h1
  have lim : Tendsto (fun y => cylinderLift (g x) (g y)) (𝓝[fullAnnulus ρ] x) (𝓝 l) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simp only [l,cylinderLift_dist]
    exact tendsto_iff_dist_tendsto_zero.mp (G.continuous_source x hx)
  refine ⟨H,I,hH,hI,?_,I0,?_,?_⟩
  · filter_upwards [lim.eventually hΦ.extends_,lim.eventually gl,self_mem_nhdsWithin] with y y1 y2 hy
    have e1 := y1 (g y).1.property
    rw [show ((⟨(cylinderLift (g x) (g y)).1,(g y).1.property⟩,
      ((cylinderLift (g x) (g y)).2 : AddCircle (2*Real.pi))) : HalfCylinder (Real.artanh c)) = g y
      from cylinderLift_coe _ _,← G.graph y hy] at e1
    have e2 : T.symm (Φ (cylinderLift (g x) (g y))) = flatGraph v y := by
      rw [← e1]
      exact T.symm_apply_apply _
    have e3 : P (cylinderLift (g x) (g y)) = y := by
      change articlePregluingVerticalGraphProjection (T.symm _) = y
      rw [e2,flatGraph,articlePregluingVerticalGraphProjection_point]
    change I (P _) = _ at y2
    rw [e3] at y2
    change v y = (T.symm (Φ (I y))).ofLp 2
    rw [y2,e2]
    exact (articlePregluingVerticalGraphPoint_coord2 v y).symm
  · filter_upwards [gr] with y hy
    have e : flatGraph H y = T.symm (Φ (I y)) := by
      have e0 : ((T.symm (Φ (I y))).ofLp 0,(T.symm (Φ (I y))).ofLp 1) = y := hy
      ext i
      fin_cases i
      · exact (articlePregluingVerticalGraphPoint_coord0 H y).trans (congrArg Prod.fst e0.symm)
      · exact (articlePregluingVerticalGraphPoint_coord1 H y).trans (congrArg Prod.snd e0.symm)
      · exact articlePregluingVerticalGraphPoint_coord2 H y
    change T (flatGraph H y) = _
    rw [e]
    exact T.apply_symm_apply _
  · have d1 := HasFDerivAt.comp x (g := P) (f := I)
      (by rw [I0]; exact (hP.differentiableAt (by norm_num)).hasFDerivAt)
      (hI.differentiableAt (by norm_num)).hasFDerivAt
    have d2 := (hasFDerivAt_id (𝕜 := ℝ) x).congr_of_eventuallyEq
      (show P ∘ I =ᶠ[𝓝 x] id from gr)
    have e := congrArg planeDet (d1.unique d2)
    rw [planeDet_comp] at e
    have e1 : planeDet (ContinuousLinearMap.id ℝ (ℝ × ℝ)) = 1 := by simp [planeDet]
    rw [e1] at e
    exact pos_of_mul_pos_right (e ▸ one_pos) det.le

/-- At the outer circle the frame carries the upward normal of the collar to the normal of
the sheet, up to the sign of the frame. -/
theorem fullSheetGraph.normal_match {hc : 0 < c} {hc1 : c < 1} {p : HalfCylinder (Real.artanh c)}
    {ρ : ℝ} (hρ : 0 < ρ) {f : HalfCylinder (Real.artanh c) → ℝ}
    {g : ℝ × ℝ → HalfCylinder (Real.artanh c)} {v : ℝ × ℝ → ℝ}
    (G : fullSheetGraph hc hc1 p ρ f g v) {x : ℝ × ℝ} (hcut : articlePregluingRadiusSq x = (4*ρ)^2)
    {Φ : ℝ × ℝ → ExteriorAmbient} (hΦ : sheetExt f (cylinderLift (g x) (g x)) Φ)
    (hP : ContDiffAt ℝ 6 (sheetProjection hc hc1 p Φ) (cylinderLift (g x) (g x)))
    (det : 0 < planeDet (fderiv ℝ (sheetProjection hc hc1 p Φ) (cylinderLift (g x) (g x))))
    (tail : ℝ × ℝ → ℝ) {plateau : ℝ × ℝ → ℝ} (hpl : annularRegular ρ plateau) {δ : ℝ} (hδ : |δ| = 1)
    (sign : ∀ D : ℝ × ℝ →L[ℝ] ExteriorAmbient,
      unitCross (((fullFrame hc hc1 p.1 (Real.Angle.toReal p.2)).toContinuousLinearEquiv :
        ExteriorAmbient →L[ℝ] ExteriorAmbient).comp D) =
        δ • fullFrame hc hc1 p.1 (Real.Angle.toReal p.2) (unitCross D)) :
    let F := articlePregluingThreeStageInterpolation ρ tail plateau v
    fullPlace hc hc1 p (flatGraph F x) = outerSheet c f (g x) ∧
      fullFrame hc hc1 p.1 (Real.Angle.toReal p.2) (flatNormal ρ F x) =
        δ • unitCross (fderiv ℝ Φ (cylinderLift (g x) (g x))) := by
  intro F
  have hx : x ∈ fullAnnulus ρ := by
    refine ⟨?_,hcut.le⟩
    rw [hcut]
    nlinarith
  obtain ⟨H,I,hH,hI,eH,I0,comm,pos⟩ := G.regular hx hΦ hP det
  obtain ⟨P,hP',eP⟩ := hpl x hx
  have pc : ContinuousWithinAt plateau (fullAnnulus ρ) x :=
    hP'.continuousAt.continuousWithinAt.congr_of_eventuallyEq eP (eP.self_of_nhdsWithin hx)
  have v0 := eH.self_of_nhdsWithin hx
  have vc : ContinuousWithinAt v (fullAnnulus ρ) x :=
    hH.continuousAt.continuousWithinAt.congr_of_eventuallyEq eH v0
  obtain ⟨h0,h1⟩ := collar_outer_contact (tail := tail) hρ hcut (pc.isBigO_one ℝ) (vc.isBigO_one ℝ)
  have h2 : (fun y => F y - H y) =o[𝓝[fullAnnulus ρ] x] fun y => y-x :=
    h1.congr' (eH.mono fun y hy => by change F y - _ = _; rw [hy]) EventuallyEq.rfl
  obtain ⟨c1,c2⟩ := flatNormal_contact hρ hx hH (h0.trans v0) h2
  let L := fullFrame hc hc1 p.1 (Real.Angle.toReal p.2)
  have dG := ((flatGraph_regular hH).1.differentiableAt (by norm_num)).hasFDerivAt
  have d1 : HasFDerivAt (fun y => fullPlace hc hc1 p (flatGraph H y))
      ((L.toContinuousLinearEquiv : ExteriorAmbient →L[ℝ] ExteriorAmbient).comp
        (fderiv ℝ (flatGraph H) x)) x :=
    (L.toContinuousLinearEquiv.hasFDerivAt.comp x dG).const_add (annulusCylinderPosition c p)
  have d2 := HasFDerivAt.comp x (g := Φ) (f := I)
    (by rw [I0]; exact (hΦ.smooth.differentiableAt (by simp)).hasFDerivAt)
    (hI.differentiableAt (by simp)).hasFDerivAt
  have eq := (d2.congr_of_eventuallyEq (f₁ := fun y => fullPlace hc hc1 p (flatGraph H y)) comm).unique d1
  constructor
  · rw [c1]
    have h3 := comm.self_of_nhds
    rw [h3,I0,← hΦ.extends_.self_of_nhds (g x).1.property,cylinderLift_coe]
  · have h3 := unitCross_comp (fderiv ℝ Φ (cylinderLift (g x) (g x))) (A := fderiv ℝ I x) (d := 1)
      (by simp) (by rw [one_mul]; exact pos)
    rw [one_smul,eq,sign] at h3
    have dd : δ*δ = 1 := by nlinarith [sq_abs δ]
    rw [c2,← h3,smul_smul,dd,one_smul]

end SteklovLean.Realization.Finite.BridgeScale
