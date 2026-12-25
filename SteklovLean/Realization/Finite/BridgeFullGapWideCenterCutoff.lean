module

public import SteklovLean.Realization.Finite.ArticleAuxiliaryOmegaAngularDerivative
public import SteklovLean.Realization.Finite.BridgeArticleShellCutoff
public import SteklovLean.Realization.Finite.BridgeFullGapWideCenter
public import SteklovLean.Realization.Finite.BridgePhysicalScaleDilation

@[expose] public section

noncomputable section
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
open Set Filter Function Metric
open scoped Topology RealInnerProductSpace
namespace SteklovLean.Realization.Finite.BridgeScale
open ScaledHolder ForceBallField
open FraserSargentProperEmbedding (HalfCylinder)
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- The source cutoff gives a dimensionful vertical-chart Hölder estimate
on every moving physical patch of a full pole of the same balanced branch. -/
theorem forceBall_full_gap_wide_center_source_cutoff (γ b k N : ℕ) [NeZero γ] [NeZero b]
    (hN : 1 ≤ N) {α : ℝ} (hα : 0 < α) (hα1 : α < 1) (hk : 1 ≤ k) :
    ∃ r₀ C Ccut : ℝ, 0 < r₀ ∧ r₀ = ForceBallField.branchRadius γ b ∧ 0 < C ∧ 0 < Ccut ∧
      (doublingSourceGamma γ b/2)⁻¹ ≤ Ccut ∧
      ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ F : IndependentDoublingForces γ b, ‖F‖ ≤ d^2 →
        ∃ z : AdmissibleCriticalDoublingCoordinates γ b d,
          z.1 = input γ b r₀ d F ∧ criticalDoublingResidualMap d z = (0,0,F) ∧
          doublingSourceGamma γ b / 2 ≤ d * scale γ b r₀ d F ∧
          let A := criticalFiniteDoublingData d z.1 z.2.2.2
          let τ := waist γ b r₀ d F
          let ℓ := scale γ b r₀ d F
          1 ≤ ℓ ∧ (∀ i, 1/2 ≤ A.fullWeight i) ∧
          (∀ i, |((A.fullPole i).1.1 : ℝ)-realizationCriticalHeight d| ≤ 1) ∧
          ∀ i : ZMod γ, ∀ r : ℝ, 0 < r → r ≤ (ℓ⁻¹)^N/Ccut →
            let p := (A.fullPole i).1
            let a := τ*A.fullWeight i
            let bs := annulusRadius (realizationCriticalParameter d) p.1
            let ρ := r/bs
            ∀ x₀ : ℝ × ℝ, r/2 ≤ ‖x₀‖ → ‖x₀‖ ≤ 2*r →
              let y₀ := bs⁻¹ • x₀
              let cp := (((p.1 : ℝ)-realizationCriticalHeight d),doublingAngle z.1 i)
              let θ := Real.Angle.toReal p.2
              let G := physicalForceGradient (realizationCriticalParameter d) p.1 θ a
                (finiteDoublingFullRadialForce d A i) (finiteDoublingFullAngularForce d A i)
              let f := fun y : ℝ × ℝ => τ*finiteDoublingFullRegularPartChartLift d A i y
              let U : Set (ℝ × ℝ) := Metric.ball y₀ (ρ/8)
              let P := (fun x : ℝ × ℝ => bs⁻¹ • x) ⁻¹' U
              let g := invFunOn (physicalRadiusNormalizedCoordinates p.1) (Metric.ball 0 (16*ρ))
              let v := fun x : Plane =>
                let h := polePlaneCoordinates x
                let Z := annulusPosition (realizationCriticalParameter d) (p.1+h.1) (θ+h.2)-
                  annulusPosition (realizationCriticalParameter d) p.1 θ
                f (cp+h)-f cp-inner ℝ G (physicalRadiusProjection (realizationCriticalParameter d) p.1 θ Z)-
                  a*(Real.log (1+physicalRadiusLogIncrement p.1 h)/2)
              let w := v ∘ inversePoleCoordinatesCLM ∘ g
              let V := fun x : ℝ × ℝ => w (bs⁻¹ • x)
              P = Metric.ball x₀ (r/8) ∧ P.Nonempty ∧ MemScaledHolder P k α r V ∧
              scaledHolderNorm P k α r V ≤ C*a*(1+|Real.log r|)*r^2 ∧
              ∀ x ∈ P, ∃! q : HalfCylinder (Real.artanh (realizationCriticalParameter d)),
                q ≠ p ∧ cylinderPoleCoordinates p q = g (bs⁻¹ • x) ∧
                physicalProjectedCoordinates p q = x ∧
                projectedRadius p q = physicalRadiusFlatDisplacement x ∧
                let h := cylinderPoleCoordinates p q
                let Z := annulusPosition (realizationCriticalParameter d) (p.1+h.1) (θ+h.2)-
                  annulusPosition (realizationCriticalParameter d) p.1 θ
                V x = finiteDoublingField τ d A q-articleCatenoidLogTail a (projectedRadius p q)-
                  inner ℝ G (physicalRadiusProjection (realizationCriticalParameter d) p.1 θ Z) := by
  obtain ⟨r₀,T,C,hr₀,hchosen,hT,hC,hbranch⟩ := forceBall_full_gap_wide_center_holder γ b k hα hα1 hk
  obtain ⟨B,hB,hlogbound⟩ := criticalPhysicalLogRadius_uniform_source_rate (M := 1) (by norm_num)
  let κ := doublingSourceGamma γ b/2
  let L := 1+|Real.log (2:ℝ)|+B
  have hκ : 0 < κ := by dsimp [κ]; exact half_pos (doublingSourceGamma_pos γ b)
  have hL : 0 < L := by dsimp [L]; positivity
  refine ⟨r₀,4*C*L,κ⁻¹,hr₀,hchosen,by positivity,inv_pos.mpr hκ,le_rfl,?_⟩
  filter_upwards [hbranch,hlogbound,self_mem_nhdsWithin,
    (eventually_lt_nhds hκ).filter_mono nhdsWithin_le_nhds,
    (eventually_lt_nhds (show (0:ℝ)<T/2 by positivity)).filter_mono nhdsWithin_le_nhds,
    (eventually_lt_nhds (by norm_num : (0:ℝ)<1/2)).filter_mono nhdsWithin_le_nhds]
    with d hb hlog hd hdκ hdT hdhalf F hF
  change 0 < d at hd
  have hc := realizationCriticalParameter_mem_Ioo (show d ∈ Ioo (0:ℝ) 1 from ⟨hd,by linarith⟩)
  obtain ⟨z,hz,hres,hscale,hw,hpos,hfull⟩ := hb F hF
  have hℓ : 1 ≤ scale γ b r₀ d F := by
    change κ ≤ d*scale γ b r₀ d F at hscale
    nlinarith
  refine ⟨z,hz,hres,hscale,hℓ,hw,hpos,?_⟩
  intro i r hr hcut p a bs ρ x₀ hx₀l hx₀u y₀ cp θ G f U P g v w V
  have hrd := inverse_log_shell_cutoff_le_d hd hκ hℓ hscale le_rfl hN hr hcut
  have hbpos : 0 < bs := annulusRadius_pos hc.1 hc.2 p.1
  have hbhalf : (1/2:ℝ) ≤ bs := (realizationCriticalParameter_ge_half hdhalf.le).trans
    (annulusRadius_ge_boundary_radius hc.1 hc.2 p.1.2)
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hρr : ρ ≤ 2*r := by
    dsimp [ρ]
    apply (div_le_iff₀ hbpos).2
    nlinarith
  have hρT : ρ ≤ T := by linarith
  have hy₀ : ‖y₀‖ = ‖x₀‖/bs := by
    simp [y₀,norm_smul,Real.norm_eq_abs,abs_of_pos hbpos,div_eq_mul_inv, mul_comm]
  have hy₀l : ρ/2 ≤ ‖y₀‖ := by
    rw [hy₀]
    dsimp [ρ]
    have hh := div_le_div_of_nonneg_right hx₀l hbpos.le
    convert hh using 1 <;> ring
  have hy₀u : ‖y₀‖ ≤ 2*ρ := by
    rw [hy₀]
    dsimp [ρ]
    exact (div_le_div_of_nonneg_right hx₀u hbpos.le).trans_eq (by ring)
  have hh := hfull i ρ hρ hρT y₀ hy₀l hy₀u
  have hdil := open_scaledHolder_inverse_dilation Metric.isOpen_ball w hbpos hρ hh.1
  have hscaleρ : bs*ρ = r := by dsimp [ρ]; field_simp
  rw [hscaleρ] at hdil
  have hq : 0 ≤ a := by dsimp [a]; have h := hw i; exact mul_nonneg (Real.exp_pos _).le (by linarith)
  have hlogd : Real.log d ≤ 0 := Real.log_nonpos hd.le (by linarith)
  have hlogr : Real.log r ≤ 0 := Real.log_nonpos hr.le (by linarith)
  have hlogdr : |Real.log d| ≤ |Real.log r| := by
    rw [abs_of_nonpos hlogd,abs_of_nonpos hlogr]
    have h := Real.log_le_log hr hrd
    linarith
  let height := (p.1 : ℝ)-realizationCriticalHeight d
  have hheight : |height| ≤ 1 := hpos i
  have hs : (p.1 : ℝ) = realizationCriticalHeight d+height := by dsimp [height]; ring
  have hbnd := hlog height hheight
  have hscaled : d*|Real.log (2*bs)| ≤ B*d*|Real.log d| := by
    have he : Real.log (1/d) = -Real.log d := by rw [one_div,Real.log_inv]
    have h : d*|Real.log (2*bs)| ≤ B*d*Real.log (1/d) := by
      simpa [abs_mul,abs_of_pos hd,bs,hs] using hbnd
    rw [he,← abs_of_nonpos hlogd] at h
    exact h
  have hpolelog : |Real.log (2*bs)| ≤ B*|Real.log d| := by nlinarith
  have hblog : |Real.log bs| ≤ |Real.log (2:ℝ)|+B*|Real.log r| := by
    have he : Real.log bs = Real.log (2*bs)-Real.log 2 := by
      rw [Real.log_mul (by norm_num : (2:ℝ) ≠ 0) hbpos.ne']; ring
    rw [he]
    have h := abs_sub (Real.log (2*bs)) (Real.log 2)
    have h' := hpolelog.trans (mul_le_mul_of_nonneg_left hlogdr hB.le)
    linarith
  have hlogρ : |Real.log ρ| ≤ |Real.log r|+|Real.log bs| := by
    dsimp [ρ]
    rw [Real.log_div hr.ne' hbpos.ne']
    exact abs_sub _ _
  have hfactor : 1+|Real.log ρ| ≤ L*(1+|Real.log r|) := by
    dsimp [L]
    nlinarith [mul_nonneg (abs_nonneg (Real.log (2:ℝ))) (abs_nonneg (Real.log r)),
      mul_nonneg hB.le (abs_nonneg (Real.log r)),abs_nonneg (Real.log r)]
  have hρsq : ρ^2 ≤ 4*r^2 := by nlinarith [sq_nonneg (2*r-ρ)]
  have hrate : C*a*(1+|Real.log ρ|)*ρ^2 ≤ (4*C*L)*a*(1+|Real.log r|)*r^2 := by
    have hm := mul_le_mul hfactor hρsq (sq_nonneg ρ) (by positivity : 0 ≤ L*(1+|Real.log r|))
    have hn := mul_le_mul_of_nonneg_left hm (show 0 ≤ C*a by positivity)
    nlinarith
  have hne : P.Nonempty := by
    refine ⟨x₀,?_⟩
    change y₀ ∈ Metric.ball y₀ (ρ/8)
    exact Metric.mem_ball_self (by positivity)
  have hball : P = Metric.ball x₀ (r/8) := by
    ext x
    change dist (bs⁻¹ • x) (bs⁻¹ • x₀) < (r/bs)/8 ↔ dist x x₀ < r/8
    rw [dist_smul₀,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hbpos)]
    have he : (r/bs)/8 = bs⁻¹*(r/8) := by ring
    rw [he,mul_lt_mul_iff_right₀ (inv_pos.mpr hbpos)]
  refine ⟨hball,hne,hdil.1,(hdil.2.trans_le hh.2.1).trans hrate,?_⟩
  intro x hx
  have hx' : bs⁻¹ • x ∈ U := hx
  obtain ⟨q,hq,hunique⟩ := hh.2.2 (bs⁻¹ • x) hx'
  have hflat : bs*physicalRadiusFlatDisplacement (bs⁻¹ • x) = physicalRadiusFlatDisplacement x := by
    change bs*Real.sqrt ((bs⁻¹*x.1)^2+(bs⁻¹*x.2)^2) = Real.sqrt (x.1^2+x.2^2)
    rw [show (bs⁻¹*x.1)^2+(bs⁻¹*x.2)^2 = (bs⁻¹)^2*(x.1^2+x.2^2) by ring,
      Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (inv_pos.mpr hbpos).le,
      ← mul_assoc,mul_inv_cancel₀ hbpos.ne',one_mul]
  have hproj : physicalProjectedCoordinates p q = x := by
    rw [hq.2.2.1,smul_smul, mul_inv_cancel₀ hbpos.ne',one_smul]
  refine ⟨q,⟨hq.1,hq.2.1,hproj,hq.2.2.2.1.trans hflat,hq.2.2.2.2⟩,?_⟩
  intro q' hq'
  apply hunique q'
  refine ⟨hq'.1,hq'.2.1,?_,hq'.2.2.2.1.trans hflat.symm,hq'.2.2.2.2⟩
  rw [hq'.2.2.1,smul_smul,mul_inv_cancel₀ hbpos.ne',one_smul]
end SteklovLean.Realization.Finite.BridgeScale


