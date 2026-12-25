module

public import Mathlib.Analysis.Calculus.DifferentialForm.Basic
public import SteklovLean.Realization.Finite.ArticleFullMiddle
public import SteklovLean.Realization.Finite.ArticleMatchedHalfAttachment
public import SteklovLean.Realization.Finite.ArticleReferenceTransfer
public import SteklovLean.Realization.Finite.BridgeFullGapWideCenterCutoff
public import SteklovLean.Realization.Finite.BridgeFullLinearVertical
public import SteklovLean.Realization.Finite.BridgeFullWindowBound

@[expose] public section

noncomputable section
open Set Filter Function Metric Manifold
open scoped Topology RealInnerProductSpace ContDiff Manifold
namespace SteklovLean.Realization.Finite.BridgeScale
open ScaledHolder ForceBallField MazetMendesHalfCylinder
open FraserSargentProperEmbedding (HalfCylinder)
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

def fullMatchedData {u : ℝ} {U V : Type} [Fintype U] [Fintype V]
    (A : FiniteDoublingData u U V) (τ d α K : ℝ) (i : U)
    (B gap : ℝ × ℝ → ℝ) :=
  let p := (A.fullPole i).val
  let L := annulusRadius u p.1
  let a := τ*A.fullWeight i
  let b := a/L*finiteDoublingFullRadialForce d A i
  let c := a/L*finiteDoublingFullAngularForce d A i
  let R := articleInitialErrorMatchingRadius τ
  let Q := fun x : ℝ × ℝ => invFunOn (physicalRadiusNormalizedCoordinates p.1)
    (Metric.ball 0 (16*(R/L))) (L⁻¹ • x)
  let G := fun x => extChartAt (𝓡∂ 2) p p + increment (Q x)
  0 < a ∧ a ≤ K*τ ∧ |b|+|c| ≤ K*a ∧
  Continuous B ∧ B 0 = 0 ∧ fderiv ℝ B 0 = 0 ∧
  MemScaledHolder (ball 0 R) 6 α R B ∧ scaledHolderNorm (ball 0 R) 6 α R B ≤ K*R^2 ∧
  (∀ x ∈ closedBall 0 (2*R), B x = height u p (G x) ∧ tangentProjection u p (G x) = x ∧
    0 < G x 0 ∧ |B x| ≤ K*R^2) ∧
  fullGapEstimate K τ a b c α gap ∧
  ∀ r ∈ Icc (Real.sqrt τ) (2*Real.sqrt τ), ∀ x ∈ tangentRing r,
    ∃ q, q ≠ p ∧ cylinderPoleCoordinates p q = Q x ∧ physicalProjectedCoordinates p q = x ∧
      gap x = fullBaseDensity B x * finiteDoublingField τ d A q

theorem matched_fullData (γ b : ℕ) [NeZero γ] [NeZero b] {α : ℝ}
    (hα : 0 < α) (hα1 : α < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℝ in 𝓝[>] 0,
      ∀ F : IndependentDoublingForces γ b, ‖F‖ ≤ d^2 →
      ∃ z : AdmissibleCriticalDoublingCoordinates γ b d,
        z.val = input γ b (branchRadius γ b) d F ∧ criticalDoublingResidualMap d z = (0,0,F) ∧
        let A := ForceBallField.referenceData γ b d z
        let τ := ForceBallField.referenceWaist γ b d
        ∀ i, ∃ B gap, fullMatchedData A τ d α C i B gap := by
  obtain ⟨_,D,K₀,_,rfl,hD,hK₀,_,hfull⟩ :=
    forceBall_full_gap_wide_center_source_cutoff γ b 4 1 le_rfl hα hα1 (by norm_num)
  obtain ⟨_,H,rfl,_,hH,hdata⟩ := matched_proper_cuts_weights γ b
  obtain ⟨η,J,hη,hJ,harea⟩ := fullBaseDensity_moving hα hα1
  obtain ⟨δ,M,hδ,hM,hmid⟩ := fullMiddle_moving hα hα1
  obtain ⟨E,hE,hbound⟩ := fullGap_window_bound (H := H) hα hα1 hJ hD
  let K := 2*K₀
  have hK : 0 < K := by unfold K; positivity
  let L : ℝ := 5/2
  have hL : 1 ≤ L := by norm_num [L]
  let C := max (max H 2) (max M (E*(4+2*Real.log L)))
  have hC : H ≤ C := le_trans (le_max_left _ _) (le_max_left _ _)
  have h2 : 2 ≤ C := le_trans (le_max_right _ _) (le_max_left _ _)
  have hMC : M ≤ C := le_trans (le_max_left _ _) (le_max_right _ _)
  have hEC : E*(4+2*Real.log L) ≤ C := le_trans (le_max_right _ _) (le_max_right _ _)
  refine ⟨C,hH.trans_le hC,?_⟩
  have hwnd := waist_eventually (half_pos (doublingSourceGamma_pos γ b))
    (articleMatchingRadius_window 1 one_pos hL hK (show 0 < min δ (min η (1/8)) by positivity))
  filter_upwards [hfull,reference_weights γ b,reference_log γ b,hdata,harea,hmid,hwnd,self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0:ℝ) < 1)).filter_mono nhdsWithin_le_nhds]
    with d hf hW hlogs hdta hbase hmiddle hwindow hd hd1 F hF
  obtain ⟨z,hz,hres,_,hℓ,_,hpos,hinterior⟩ := hf F hF
  obtain ⟨w,hw',_,_,_,hv,_,_,hweights,_⟩ := hdta F hF
  have ew : w = z := Subtype.ext (hw'.trans hz.symm)
  subst w
  refine ⟨z,hz,hres,?_⟩
  intro A τ i
  have ht : 0 < τ := finiteDoublingWaistScale_pos _ _
  let R := articleInitialErrorMatchingRadius τ
  obtain ⟨_,_,hs,hm,hloR,hsmall⟩ := hwindow _ hv
  replace hm : 0 < R := hm
  have hR : R < min δ (min η (1/8)) :=
    ((le_mul_of_one_le_left hm.le hL).trans hloR).trans_lt (lt_min_iff.mp hsmall).1
  unfold waist scale at hinterior
  rw [← hz] at hinterior
  simp only [reference_fullWaist,reference_chartLift,reference_radialForce,
    reference_angularForce,reference_fullPole,← referenceData_field] at hinterior
  have hw : ∀ i, 1/2 ≤ A.fullWeight i := fun i => ((hW F hF z hz).1 i).1
  have hlogF := hlogs F hF
  unfold waist at hlogF
  rw [← hz] at hlogF
  have href := criticalFiniteDoublingData_reflected d z.1 z.2.2.2 z.2.2.1.2.2.1
  have he : independentFiniteDoublingForces d
      (criticalFiniteDoublingData d z.val z.property.2.2) = F := congrArg (fun v => v.2.2) hres
  have hforces := reflected_full_forces_le_independent_norm _ href F he (d^2) hF
  simp only [reference_radialForce,reference_angularForce] at hforces
  have hd0 : 0 < d := hd
  have hd2 : d^2 ≤ 1 := pow_le_one₀ hd0.le hd1.le
  have hc' := realizationCriticalParameter_mem_Ioo (d := d) ⟨hd0,hd1⟩
  let p := (A.fullPole i).1
  let a := τ*A.fullWeight i
  let bs := annulusRadius (realizationCriticalParameter d) p.1
  let fr := finiteDoublingFullRadialForce d A i
  let fa := finiteDoublingFullAngularForce d A i
  let P := fullGapPrincipal a (a/bs*fr) (a/bs*fa)
  have hwi : A.fullWeight i ≤ H := (le_abs_self _).trans
    ((Finset.single_le_sum (f := fun j => |A.fullWeight j|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ i)).trans hweights)
  obtain ⟨hbs,Q,h0,hB0,hB',hgraph⟩ := hbase p (hpos i)
  let Y := fun x => extChartAt (𝓡∂ 2) p p + increment (Q x)
  let B := fun x => height (realizationCriticalParameter d) p (Y x)
  let θ := Real.Angle.toReal p.2
  let G := physicalForceGradient (realizationCriticalParameter d) p.1 θ a fr fa
  have ha : 0 < a := mul_pos ht (by linarith only [hw i])
  have hbs' : 0 < bs := zero_lt_one.trans_le hbs
  have hlin (y : ℝ) (hy : |y| ≤ d^2) : |a/bs*y| ≤ a := by
    rw [abs_mul,abs_of_pos (div_pos ha hbs')]
    exact (mul_le_of_le_one_right (by positivity) (hy.trans hd2)).trans (div_le_self ha.le hbs)
  obtain ⟨B',hcB,hzB,hdB,hmemB,hnB,hval⟩ := hmiddle p (hpos i) R hm (lt_min_iff.mp hR).1
  let gap := fun x => fullBaseDensity B x * finiteDoublingField τ d A
    (invFun (cylinderPoleCoordinates p) (Q x))
  have heq : EqOn B B' (ball 0 (2*R)) := by
    intro x hx
    have hg := (hgraph R hm (lt_min_iff.mp (lt_min_iff.mp hR).2).1).1 x
      (ball_subset_ball (by linarith only [hm] : 2*R ≤ 3*R) hx)
    unfold B Y
    rw [hg.2.1]
    exact (hval x (ball_subset_closedBall hx)).1.symm
  refine ⟨B',gap,ha,(mul_le_mul_of_nonneg_left (hwi.trans hC) ht.le).trans_eq (mul_comm _ _),
    ?_,hcB,hzB,hdB,hmemB,hnB.trans (mul_le_mul_of_nonneg_right hMC (sq_nonneg _)),?_,?_⟩
  · change |a/bs*fr|+|a/bs*fa| ≤ C*a
    linarith only [hlin fr (hforces.1 i),hlin fa (hforces.2.1 i),mul_le_mul_of_nonneg_right h2 ha.le]
  · intro x hx
    obtain ⟨e,hp,hg,hn⟩ := hval x hx
    exact ⟨e,hp,hg,hn.trans (mul_le_mul_of_nonneg_right hMC (sq_nonneg _))⟩
  suffices aux : ∀ r ∈ Icc (Real.sqrt τ) (2*Real.sqrt τ),
      (MemScaledHolder (tangentRing r) 4 α r (fun x => gap x - P x) ∧
       scaledHolderNorm (tangentRing r) 4 α r (fun x => gap x - P x) ≤ C*a*|Real.log τ|^2*r^2) ∧
      ∀ x ∈ tangentRing r, ∃ q, q ≠ p ∧ cylinderPoleCoordinates p q =
        invFunOn (physicalRadiusNormalizedCoordinates p.1) (ball 0 (16*(R/bs))) (bs⁻¹ • x) ∧
        physicalProjectedCoordinates p q = x ∧ gap x = fullBaseDensity B' x * finiteDoublingField τ d A q
      from ⟨fun r hr => (aux r hr).1,fun r hr => (aux r hr).2⟩
  intro r hr'
  have hr := (Real.sqrt_pos.mpr ht).trans_le hr'.1
  have hrR : r ≤ R := hr'.2.trans (by unfold R articleInitialErrorMatchingRadius articleInitialErrorRho
                                      linarith only [Real.sqrt_nonneg τ])
  have hrt := hrR.trans_lt (lt_min_iff.mp hR).2
  have hcut : r ≤ (|Real.log τ|⁻¹)^1/K := by
    rw [pow_one]
    rw [pow_one] at hloR
    exact hrR.trans ((le_mul_of_one_le_left hm.le hL).trans hloR)
  have hcut' : r ≤ (|Real.log (finiteDoublingWaistScale (doublingVarsigma z.val) d)|⁻¹)^1/K₀ := by
    have hp : 0 < |Real.log (finiteDoublingWaistScale (doublingVarsigma z.val) d)| := by
      have h := hℓ
      unfold scale at h
      rw [← hz] at h
      linarith
    have hq : 0 < |Real.log τ| := by linarith only [hp,hlogF]
    refine hcut.trans ?_
    rw [pow_one,pow_one,div_le_div_iff₀ hK hK₀,inv_mul_eq_div,inv_mul_eq_div,div_le_div_iff₀ hq hp]
    unfold K
    linarith only [mul_le_mul_of_nonneg_left hlogF hK₀.le]
  have hlo : articleInitialErrorMatchingRadius τ / L ≤ r := by
    simpa [articleInitialErrorMatchingRadius,articleInitialErrorRho,L] using hr'.1
  obtain ⟨hg,hmem,hn,_⟩ := hgraph r hr (lt_min_iff.mp hrt).1
  let ρ := r/bs
  let cp := (((p.1 : ℝ)-realizationCriticalHeight d),doublingAngle z.1 i)
  let f := fun y : ℝ × ℝ => τ*finiteDoublingFullRegularPartChartLift d A i y
  let g := invFunOn (physicalRadiusNormalizedCoordinates p.1) (Metric.ball 0 (16*ρ))
  let v := fun x : Plane =>
    let h := polePlaneCoordinates x
    let Z := annulusPosition (realizationCriticalParameter d) (p.1+h.1) (θ+h.2)-
      annulusPosition (realizationCriticalParameter d) p.1 θ
    f (cp+h)-f cp-inner ℝ G (physicalRadiusProjection (realizationCriticalParameter d) p.1 θ Z)-
      a*(Real.log (1+physicalRadiusLogIncrement p.1 h)/2)
  let V := fun x : ℝ × ℝ => (v ∘ inversePoleCoordinatesCLM ∘ g) (bs⁻¹ • x)
  have hpatch (x) (hx : x ∈ tangentRing r) :=
    hinterior i r hr hcut' x
      (by linarith only [hx.1,(physicalRadiusFlatDisplacement_norm_bounds x).2])
      ((physicalRadiusFlatDisplacement_norm_bounds x).1.trans hx.2)
  have hloc (x) (hx : x ∈ tangentRing r) :
      MemScaledHolder (Metric.ball x (r/8)) 4 α r V ∧
      scaledHolderNorm (Metric.ball x (r/8)) 4 α r V ≤ D*a*(1+|Real.log r|)*r^2 := by
    obtain ⟨hp,_,hV,hVn,_⟩ := hpatch x hx
    rw [hp] at hV hVn
    exact ⟨hV,hVn⟩
  obtain ⟨hu,hun⟩ := hbound τ τ (A.fullWeight i) fr fa bs L r B V ht hs
    (finiteDoublingWaistScale_pos _ _) (by linarith only [abs_nonneg (Real.log τ)]) (hw i) hwi
    ((hforces.1 i).trans hd2) ((hforces.2.1 i).trans hd2) hbs hL hlo hr
    (lt_min_iff.mp hrt).2.le hmem hn hloc
  let U := fun x => fullBaseDensity B x*(P x+V x)-P x
  have aux (x) (hx : x ∈ tangentRing r) :
      U x = gap x - P x ∧ ∃ q, q ≠ p ∧ cylinderPoleCoordinates p q =
        invFunOn (physicalRadiusNormalizedCoordinates p.1) (ball 0 (16*(R/bs))) (bs⁻¹ • x) ∧
        physicalProjectedCoordinates p q = x ∧ gap x = fullBaseDensity B' x * finiteDoublingField τ d A q := by
    obtain ⟨hp,_,_,_,hpt⟩ := hpatch x hx
    rw [hp] at hpt
    obtain ⟨q,⟨hne,hcoord,hproj,hrad,hv⟩,_⟩ := hpt x (mem_ball_self (by positivity))
    have hx' : x ∈ Metric.ball 0 (3*r) := by
      rw [mem_ball,dist_zero_right]
      exact ((physicalRadiusFlatDisplacement_norm_bounds x).1.trans hx.2).trans_lt
        (by linarith only [hr])
    have hq : cylinderPoleCoordinates p q = Q x := hcoord.trans (hg x hx').2.1.symm
    let h := cylinderPoleCoordinates p q
    let Z := annulusPosition (realizationCriticalParameter d) (p.1+h.1) (θ+h.2)-annulusPosition (realizationCriticalParameter d) p.1 θ
    have hpair : inner ℝ G (physicalRadiusProjection (realizationCriticalParameter d) p.1 θ Z) =
        (a/bs*fr)*x.1+(a/bs*fa)*x.2 := by
      have hpair := physical_force_gradient_pairing hc'.1 hc'.2 p q a fr fa
      dsimp only at hpair
      rw [hproj] at hpair
      exact hpair
    change V x = finiteDoublingField τ d A q-articleCatenoidLogTail a (projectedRadius p q)-
      inner ℝ G (physicalRadiusProjection (realizationCriticalParameter d) p.1 θ Z) at hv
    have hgap : gap x = fullBaseDensity B x * finiteDoublingField τ d A q := by
      unfold gap
      rw [← hq,leftInverse_invFun (cylinderPoleCoordinates_injective p) q]
    have hxR : x ∈ ball 0 (2*R) := by
      rw [mem_ball,dist_zero_right]
      apply ((physicalRadiusFlatDisplacement_norm_bounds x).1.trans hx.2).trans_lt
      unfold R articleInitialErrorMatchingRadius articleInitialErrorRho
      linarith only [hr'.2,Real.sqrt_pos.mpr ht]
    have hdens : fullBaseDensity B x = fullBaseDensity B' x := by
      have e : B =ᶠ[𝓝 x] B' := Filter.eventuallyEq_iff_exists_mem.mpr ⟨_,isOpen_ball.mem_nhds hxR,heq⟩
      unfold fullBaseDensity
      rw [e.fderiv_eq]
    refine ⟨?_,q,hne,hq.trans ?_,hproj,by rw [hgap,hdens]⟩
    · unfold U P fullGapPrincipal
      rw [hv,hpair,hrad,hgap]
      ring
    · exact ((hgraph R hm (lt_min_iff.mp (lt_min_iff.mp hR).2).1).1 x
        (ball_subset_ball (by linarith only [hm] : 2*R ≤ 3*R) hxR)).2.1
  have eu : EqOn U (fun x => gap x - P x) (tangentRing r) := fun x hx => (aux x hx).1
  refine ⟨⟨hu.congr eu,?_⟩,fun x hx => (aux x hx).2⟩
  unfold scaledHolderNorm
  rw [← eScaledHolderNorm_congr _ _ _ _ eu]
  apply hun.trans
  linarith only [mul_le_mul_of_nonneg_right hEC (show 0 ≤ a*|Real.log τ|^2*r^2 by positivity)]

end SteklovLean.Realization.Finite.BridgeScale
