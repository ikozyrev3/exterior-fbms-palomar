module

public import SteklovLean.Realization.Finite.ArticleFullShell
public import SteklovLean.Realization.Finite.ArticleMatchedMargin
public import SteklovLean.Realization.Finite.ArticleReferenceTransfer
public import SteklovLean.Realization.Finite.BridgeNativeUniformForce
public import SteklovLean.Realization.Finite.BridgeProjectionInverseComposition
public import SteklovLean.Realization.Finite.BridgeUniformRegularization
public import SteklovLean.Realization.Finite.BridgeWideAnnulusForce
public import SteklovLean.Realization.Finite.HorizontalLogRadius

@[expose] public section

/-! Pairwise control of the logarithmic singularity and its regular remainder. -/
noncomputable section
open Set Filter Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SteklovLean.Realization.Finite.BridgeScale
open ScaledHolder
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

theorem fullShell_inverse_norm (x : ℝ × ℝ) :
    ‖inversePoleCoordinatesCLM x‖ = physicalRadiusFlatDisplacement x := by
  rw [← polePlaneCoordinates_norm,poleCoordinates_inverse]
  rfl

theorem fullShell_log_bound {R : ℝ} (hr : 0 < R) (hr1 : R ≤ 1) :
    (1+|Real.log R|)*R ≤ 1 := by
  rw [abs_of_nonpos (Real.log_nonpos hr.le hr1)]
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hr)
  rw [Real.log_inv] at h
  have H := mul_le_mul_of_nonneg_right h hr.le
  rw [sub_mul,inv_mul_cancel₀ hr.ne'] at H
  linarith

theorem fullShell_remainder {R C a : ℝ} (hr : 0 < R) (hr1 : R ≤ 1)
    (hc : 0 < C) (ha : 0 < a) {u : Plane → ℝ}
    (hm : MemScaledHolder (closedAnnulus R (2*R)) 1 (1/2) R u)
    (hn : scaledHolderNorm (closedAnnulus R (2*R)) 1 (1/2) R u ≤
      C*a*(1+|Real.log R|)*R^2)
    (x y : ℝ × ℝ) (hx : physicalRadiusFlatDisplacement x ∈ Icc R (2*R))
    (hy : physicalRadiusFlatDisplacement y ∈ Icc R (2*R)) :
    |u (inversePoleCoordinatesCLM x)-u (inversePoleCoordinatesCLM y)| ≤
      C*a*(1+Real.pi)*(2*‖x-y‖) := by
  let S : Set Plane := closedAnnulus R (2*R)
  have hR : R < 2*R := by linarith
  have hu : UniqueDiffOn ℝ S := closedAnnulus_uniqueDiffOn hr hR
  have hd (z) (hz : z ∈ S) : ‖fderivWithin ℝ u S z‖ ≤ C*a := by
    rw [← norm_iteratedFDerivWithin_one u (hu z hz)]
    have H := (mul_le_mul' (le_refl (ENNReal.ofReal (R^1)))
      (ofReal_norm_le_eSupNormOn S (iteratedFDerivWithin ℝ 1 u S) z hz)).trans
        (weighted_jet_sup_le_eScaledHolderNorm S 1 1 (1/2) R u le_rfl)
    have he := ENNReal.toReal_mono hm.2.2.2.2.ne H
    rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity),
      ENNReal.toReal_ofReal (norm_nonneg _),pow_one] at he
    apply le_of_mul_le_mul_left _ hr
    apply (he.trans hn).trans
    linarith [mul_le_mul_of_nonneg_left (fullShell_log_bound hr hr1)
      (show 0 ≤ C*a*R by positivity)]
  have mem (w : ℝ × ℝ) (h : physicalRadiusFlatDisplacement w ∈ Icc R (2*R)) :
      inversePoleCoordinatesCLM w ∈ S := by
    change ‖inversePoleCoordinatesCLM w‖ ∈ Icc R (2*R)
    rwa [fullShell_inverse_norm]
  have H := euclideanAnnulus_norm_image_sub_le hr hR
    (hm.2.2.2.1.differentiableOn (by norm_num)) (by positivity) hd (mem x hx) (mem y hy)
  rw [Real.norm_eq_abs,dist_eq_norm,← map_sub,fullShell_inverse_norm] at H
  exact H.trans (mul_le_mul_of_nonneg_left (physicalRadiusFlatDisplacement_norm_bounds _).2
    (by positivity))

theorem fullShell_log_sub {R : ℝ} (hr : 0 < R) {x y : ℝ × ℝ}
    (hx : R ≤ physicalRadiusFlatDisplacement x) (hy : R ≤ physicalRadiusFlatDisplacement y) :
    R * |Real.log (physicalRadiusFlatDisplacement x) -
      Real.log (physicalRadiusFlatDisplacement y)| ≤ 2*‖x-y‖ := by
  have one (u v : ℝ) (hu : R ≤ u) (hv : R ≤ v) :
      R * (Real.log u - Real.log v) ≤ |u-v| := by
    rcases le_total u v with h|h
    · exact (mul_nonpos_of_nonneg_of_nonpos hr.le
        (sub_nonpos.mpr (Real.log_le_log (hr.trans_le hu) h))).trans (abs_nonneg _)
    have hp := hr.trans_le hv
    have hq := hr.trans_le hu
    have H := Real.log_le_sub_one_of_pos (div_pos hq hp)
    rw [Real.log_div hq.ne' hp.ne'] at H
    have hb := mul_le_mul_of_nonneg_right H hp.le
    rw [sub_mul,sub_mul,div_mul_cancel₀ _ hp.ne'] at hb
    linarith [mul_le_mul_of_nonneg_right hv (sub_nonneg.mpr (Real.log_le_log hp h)),
      le_abs_self (u-v)]
  have h := physicalRadiusFlatDisplacement_sub_le x y
  rw [← abs_of_pos hr,← abs_mul,abs_le]
  have H := one _ _ hy hx
  rw [abs_sub_comm] at H
  constructor <;> linarith [one _ _ hx hy]

theorem fullShell_linear_sub {b c : ℝ} (hb : |b| ≤ 2) (hc : |c| ≤ 1)
    (x y : ℝ × ℝ) : |(b*x.1+c*x.2)-(b*y.1+c*y.2)| ≤ 3*‖x-y‖ := by
  rw [show b*x.1+c*x.2-(b*y.1+c*y.2) = b*(x-y).1+c*(x-y).2 by
    simp only [Prod.fst_sub,Prod.snd_sub]; ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  have hx : |(x-y).1| ≤ ‖x-y‖ := by simpa using norm_fst_le (x-y)
  have hy : |(x-y).2| ≤ ‖x-y‖ := by simpa using norm_snd_le (x-y)
  linarith [mul_le_mul hb hx (abs_nonneg _) (by norm_num),
    mul_le_mul hc hy (abs_nonneg _) (by norm_num)]

theorem fullShell_pair {C a b c : ℝ} (hC : 0 < C) (ha : 0 < a)
    (hb : |b| ≤ 2) (hc : |c| ≤ 1)
    (hsmall : a*(4*C*(1+Real.pi)+10) ≤ 1/64)
    (u : Plane → ℝ) (X Y : ℝ) (x y : ℝ × ℝ)
    (hx : 0 < physicalRadiusFlatDisplacement x) (hy : 0 < physicalRadiusFlatDisplacement y)
    (hxs : physicalRadiusFlatDisplacement x ≤ 1)
    (hfx : |X| ≤ 1/6400) (hfy : |Y| ≤ 1/6400)
    (he : X - Y = u (inversePoleCoordinatesCLM x) - u (inversePoleCoordinatesCLM y) +
      a*((b*x.1+c*x.2)-(b*y.1+c*y.2)) +
      a*(Real.log (physicalRadiusFlatDisplacement x)-Real.log (physicalRadiusFlatDisplacement y)))
    (hm : ∀ R, 0 < R → R ≤ physicalRadiusFlatDisplacement x →
      MemScaledHolder (closedAnnulus R (2*R)) 1 (1/2) R u ∧
      scaledHolderNorm (closedAnnulus R (2*R)) 1 (1/2) R u ≤ C*a*(1+|Real.log R|)*R^2) :
    |X-Y| * ‖y‖ ≤ 1/64 * ‖x-y‖ := by
  let R := min (physicalRadiusFlatDisplacement x) (physicalRadiusFlatDisplacement y)
  have hr : 0 < R := lt_min hx hy
  have hrx : R ≤ physicalRadiusFlatDisplacement x := min_le_left _ _
  have hry : R ≤ physicalRadiusFlatDisplacement y := min_le_right _ _
  have hl := (physicalRadiusFlatDisplacement_norm_bounds y).1
  by_cases h : 4*‖x-y‖ < physicalRadiusFlatDisplacement y
  · have hd := abs_le.mp (physicalRadiusFlatDisplacement_sub_le x y)
    have hRmin : R = physicalRadiusFlatDisplacement x ∨ R = physicalRadiusFlatDisplacement y := min_choice _ _
    have h1 : physicalRadiusFlatDisplacement x ≤ 2*R := by rcases hRmin with e|e <;> linarith
    have h2 : physicalRadiusFlatDisplacement y ≤ 2*R := by rcases hRmin with e|e <;> linarith
    obtain ⟨hm',hn⟩ := hm R hr hrx
    have H := fullShell_remainder hr (hrx.trans hxs) hC ha hm' hn x y ⟨hrx,h1⟩ ⟨hry,h2⟩
    have ht := fullShell_log_sub hr hrx hry
    have hh := fullShell_linear_sub hb hc x y
    apply (mul_le_mul_of_nonneg_left (hl.trans h2) (abs_nonneg _)).trans
    rw [he]
    apply (mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans
      (add_le_add (abs_add_le _ _) le_rfl)) (by positivity : 0 ≤ 2*R)).trans
    rw [abs_mul,abs_mul,abs_of_pos ha]
    have hL := mul_le_mul_of_nonneg_left ht ha.le
    have hM := mul_le_mul_of_nonneg_left hh ha.le
    have hN := mul_le_mul_of_nonneg_right hsmall (norm_nonneg (x-y))
    have hR := hrx.trans hxs
    linarith [mul_le_mul_of_nonneg_right H (show 0 ≤ 2*R by positivity),
      mul_le_mul_of_nonneg_right hM (show 0 ≤ 2*R by positivity),
      mul_le_mul_of_nonneg_left hR (show 0 ≤ C*a*(1+Real.pi)*‖x-y‖ by positivity),
      mul_le_mul_of_nonneg_left hR (show 0 ≤ a*‖x-y‖ by positivity)]
  · have hf : |X-Y| ≤ 2/6400 := by linarith [abs_sub (X) (Y)]
    linarith [mul_le_mul_of_nonneg_right hf (norm_nonneg y),norm_nonneg (x-y)]

open FraserSargentProperEmbedding (HalfCylinder)
open ForceBallField

theorem fullShell_coordinates {c ρ : ℝ} (hn : 1/4 ≤ neckScale c) (hr : 0 < ρ)
    (p q : HalfCylinder (Real.artanh c)) (hq : q ∈ fullShell p ρ) :
    q ≠ p ∧ 0 < physicalRadiusFlatDisplacement (cylinderPoleCoordinates p q) ∧
    physicalRadiusFlatDisplacement (cylinderPoleCoordinates p q) ≤ 360*ρ := by
  have hne : q ≠ p := by
    intro e
    have h := hq.1
    rw [e,centreDistance,dist_self] at h
    linarith
  refine ⟨hne,physicalRadiusFlatDisplacement_pos (cylinderPoleCoordinates_ne_zero p q hne),?_⟩
  have h := cylinderPoleChordSeparation_ge_flatRadius_div_three p q
  have hu : centreDistance p q ≤ 15*ρ := hq.2
  unfold centreDistance at hu
  change physicalRadiusFlatDisplacement (cylinderPoleCoordinates p q) / 3 ≤ _ at h
  linarith [ambient_chord_lower hn p q]

variable {U V : Type} [Fintype U] [Fintype V]

def fullShellDifference {c : ℝ} (A : FiniteDoublingData c U V) (τ d : ℝ) :=
  ∀ (i : Fin 2) (j : U),
    let p := (A.fullPole j).val
    let f := doublingSheets τ d A i
    let S := fullShell p (Real.sqrt τ)
    ∀ q ∈ S, ∀ z ∈ S, |f q - f z| * ‖cylinderPoleCoordinates p z‖ ≤
      annulusRadius c p.1 / 16 * ‖cylinderPoleCoordinates p q - cylinderPoleCoordinates p z‖

set_option maxHeartbeats 1200000 in
theorem matched_fullShellDifference (γ b : ℕ) [NeZero γ] [NeZero b] :
    ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ F : IndependentDoublingForces γ b, ‖F‖ ≤ d^2 →
      ∃ z : AdmissibleCriticalDoublingCoordinates γ b d,
        z.val = input γ b (branchRadius γ b) d F ∧ criticalDoublingResidualMap d z = (0,0,F) ∧
        let A := ForceBallField.referenceData γ b d z
        let τ := ForceBallField.referenceWaist γ b d
        fullShellDifference A τ d := by
  obtain ⟨_,T,C,_,rfl,hT,hC,H⟩ := forceBall_full_chart_force_wide_annulus_holder
    γ b 1 2 (by norm_num) (α := 1/2) (by norm_num) (by norm_num)
  obtain ⟨δ,hδ,hreg⟩ := Metric.mem_nhds_iff.mp finiteDoublingField_uniform_native_regularization
  let K := 4*C*(1+Real.pi)+10
  have hK : 0 < K := by unfold K; positivity
  let ε := min (min (T/360) (δ/720)) (min (1/360) (1/(128*K)))
  have he : 0 < ε := by unfold ε; positivity
  obtain ⟨_,_,rfl,_,_,P⟩ := matched_proper_cuts_weights γ b
  filter_upwards [P,H,reference_weights γ b,matched_fullShellControl γ b one_pos,matched_margin γ b,
    waist_eventually_small (half_pos (doublingSourceGamma_pos γ b)) he,self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0:ℝ) < 1/2)).filter_mono nhdsWithin_le_nhds]
    with d h hH hW hS hM hsmall hd hd1 F hF
  change 0 < d at hd
  obtain ⟨z,hz,heq,_,_,hv,_⟩ := h F hF
  obtain ⟨w,hw,_,_,hweight,_,hfr,hfa,_,hchart⟩ := hH F hF
  obtain ⟨w',hw',_,hshell⟩ := hS F hF
  have ew : w = z := Subtype.ext (hw.trans hz.symm)
  have ew' : w' = z := Subtype.ext (hw'.trans hz.symm)
  subst w w'
  refine ⟨z,hz,heq,?_⟩
  intro A τ i j p f S q hq z' hz'
  have hc := realizationCriticalParameter_mem_Ioo (show d ∈ Ioo (0:ℝ) 1 from ⟨hd,by linarith⟩)
  have hn := critical_neck_lower hd hd1
  have ht : 0 < τ := finiteDoublingWaistScale_pos _ _
  have hr := Real.sqrt_pos.mpr ht
  have hs : Real.sqrt τ ≤ ε := hsmall _ hv
  obtain ⟨⟨h₁,h₂⟩,h₃,h₄⟩ := show (Real.sqrt τ ≤ T/360 ∧ Real.sqrt τ ≤ δ/720) ∧
      Real.sqrt τ ≤ 1/360 ∧ Real.sqrt τ ≤ 1/(128*K) by simpa only [ε,le_min_iff] using hs
  unfold waist at hchart
  rw [← hz] at hchart
  simp only [reference_fullWaist,reference_chartLift,reference_radialForce,
    reference_angularForce] at hfr hfa hchart
  have hw₁ : 1/2 ≤ A.fullWeight j := ((hW F hF z hz).1 j).1
  have hw₂ : A.fullWeight j ≤ 11/10 := ((hM F hF z hz).2.2.2 j).2
  let a := τ*A.fullWeight j
  have ha : 0 < a := mul_pos ht (by linarith)
  have hsa : a*K ≤ 1/64 := by
    have hτ : τ ≤ Real.sqrt τ := by nlinarith [Real.sq_sqrt ht.le]
    have hA : a ≤ 2*Real.sqrt τ := by unfold a; nlinarith
    linarith [mul_le_mul_of_nonneg_right hA hK.le,(le_div_iff₀ (by positivity)).mp h₄]
  let β := finiteDoublingFullRadialForce d A j + Real.tanh p.1/2
  let σ := finiteDoublingFullAngularForce d A j
  have hβ : |β| ≤ 2 := by
    apply (abs_add_le _ _).trans
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    have h : |finiteDoublingFullRadialForce d A j| ≤ d^2 := hfr j
    nlinarith [Real.abs_tanh_lt_one p.1]
  have hσ : |σ| ≤ 1 := (hfa j).trans (by nlinarith)
  let cp := ((p.1 : ℝ)-realizationCriticalHeight d,doublingAngle z.val j)
  let B := fun y => τ*finiteDoublingFullRegularPartChartLift d A j y
  let u := fun X : Plane =>
    let x := polePlaneCoordinates X
    B (cp+x) - B cp - a*(β*x.1+σ*x.2)
  let X := finiteDoublingField τ d A
  let v := cylinderPoleCoordinates p
  have repr (w) (hw : w ∈ S) :
      X w = u (inversePoleCoordinatesCLM (v w)) + B cp +
        a*(β*(v w).1+σ*(v w).2) + a*Real.log (physicalRadiusFlatDisplacement (v w)) := by
    obtain ⟨hne,_,hle⟩ := fullShell_coordinates hn hr p w hw
    have hmem : v w ∈ Metric.ball (0,0) δ := by
      rw [Metric.mem_ball,show ((0,0) : ℝ × ℝ) = 0 from rfl,dist_zero_right]
      exact (physicalRadiusFlatDisplacement_norm_bounds _).1.trans_lt (hle.trans_lt (by linarith))
    have h0 := hreg hmem _ hc.1 hc.2 τ d A j w rfl hne
    have h1 : B (cp + v w) = τ * finiteDoublingFullRegularPart d A j w :=
      congrArg (τ * ·) (full_chart_eq_native_coordinates d A j (doublingAngle z.val j) rfl w)
    change X w - a*Real.log (physicalRadiusFlatDisplacement (v w)) = _ at h0
    simp only [u,poleCoordinates_inverse,h1]
    linarith
  have hval (w) (hw : w ∈ S) : |X w| ≤ 1/6400 := by
    have h : |doublingSheets τ d A 1 w| ≤ 1/6400 := (hshell 1 j).2.2.2.1 w hw
    simpa [doublingSheets,X] using h
  obtain ⟨_,hx,hx'⟩ := fullShell_coordinates hn hr p q hq
  obtain ⟨_,hy,_⟩ := fullShell_coordinates hn hr p z' hz'
  have hdiff : |f q - f z'| = |X q - X z'| := by
    unfold f doublingSheets X
    split
    · rw [neg_sub_neg,abs_sub_comm]
    · rfl
  rw [hdiff]
  have hrad : 1/4 ≤ annulusRadius (realizationCriticalParameter d) p.1 :=
    hn.trans (le_mul_of_one_le_right (by linarith) (Real.one_le_cosh _))
  refine (fullShell_pair hC ha hβ hσ hsa u _ _ (v q) (v z') hx hy (by unfold v; linarith)
    (hval q hq) (hval z' hz') ?_ ?_).trans
      (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  · rw [repr q hq,repr z' hz']
    ring
  · intro R hR hRx
    exact hchart j R hR (hRx.trans (hx'.trans (by linarith)))

end SteklovLean.Realization.Finite.BridgeScale
