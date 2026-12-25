module

public import SteklovLean.Realization.Finite.BridgeProjectionScaledHolder
public import SteklovLean.Realization.Finite.BridgeWideAnnulusForce
public import SteklovLean.Realization.Finite.ScaledHolderLinearPost

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite.BridgeScale
open ScaledHolder ForceBallField
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- Quadratic projection error on a fixed-ratio native annulus. -/
theorem projection_error_wide_annulus_holder (k : ℕ) (Λ : ℝ) (hΛ : 1 < Λ) {α : ℝ}
    (hα : 0 < α) (hα1 : α < 1) :
    ∃ T C : ℝ, 0 < T ∧ 0 < C ∧ ∀ t R : ℝ, 0 < R → R ≤ T →
      let e := fun x : Plane => physicalRadiusNormalizedCoordinates t (polePlaneCoordinates x)-polePlaneCoordinates x
      let S : Set Plane := closedAnnulus R (Λ*R)
      MemScaledHolder S k α R e ∧ scaledHolderNorm S k α R e ≤ C*R^2 := by
  obtain ⟨C₀,δ,hC₀,hδ,hball⟩ := physicalRadiusNormalizedError_scaled_holder (k+1) hα hα1
  let T := δ/(2*Λ)
  let L := polePlaneCoordinatesCLM
  let D := (1+‖L‖)^(k+1)
  let K := (k:ℝ)+1+(1+Real.pi)*(2*Λ)^(1-α)
  let C := K*((2*Λ)^2*C₀*D)
  have hD : 0 < D := by dsimp [D]; positivity
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨T,C,by dsimp [T]; positivity,by dsimp [C]; positivity,?_⟩
  intro t R hR hRT e S
  let g := fun x : ℝ × ℝ => physicalRadiusNormalizedCoordinates t x-x
  let B := (2*Λ)^2*C₀*D*R^2
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hRR : R < Λ*R := by nlinarith [mul_pos (sub_pos.mpr hΛ) hR]
  have huniq : UniqueDiffOn ℝ S := closedAnnulus_uniqueDiffOn hR hRR
  have hL (x : Plane) : L x = polePlaneCoordinates x := rfl
  have hball' := hball t ((2*Λ)*R) (by positivity) (by
    have hh := (le_div_iff₀ (by positivity : 0 < 2*Λ)).mp hRT
    nlinarith)
  have hlocal (x : Plane) (hx : x ∈ S) :
      ContDiffAt ℝ (k+1) g (L x) ∧
      ∀ j ≤ k+1, R^j*‖iteratedFDeriv ℝ j g (L x)‖ ≤ (2*Λ)^2*C₀*R^2 := by
    have hxR : R ≤ ‖x‖ ∧ ‖x‖ ≤ Λ*R := hx
    have hnorm : ‖L x‖ ≤ ‖x‖ := by
      have hh := (nativeFixedSource_radius_bounds 0 (L x)).1
      have he : ‖articlePoleRelativePlaneCLM (nativeFixedSourceCoordinates 0 (L x))‖ = ‖x‖ := by
        rw [← polePlaneCoordinates_norm (articlePoleRelativePlaneCLM (nativeFixedSourceCoordinates 0 (L x))),
          nativeFixedSourceCoordinates_relative,hL,polePlaneCoordinates_norm]
      simpa only [he] using hh
    have hxball : L x ∈ Metric.ball (0 : ℝ × ℝ) ((2*Λ)*R) := by
      change dist (L x) 0 < (2*Λ)*R
      rw [dist_zero_right]
      nlinarith [mul_pos (show 0 < Λ by linarith) hR]
    have hcont : ContDiffAt ℝ (k+1) g (L x) := hball'.1.2.2.2.1.contDiffAt (Metric.isOpen_ball.mem_nhds hxball)
    refine ⟨hcont,?_⟩
    intro j hj
    have hjet := scaled_jet_le_scaledHolderNorm Metric.isOpen_ball hball'.1 hj hxball
    have hpow : R^j ≤ ((2*Λ)*R)^j := pow_le_pow_left₀ hR.le (by nlinarith) j
    calc
      _ ≤ ((2*Λ)*R)^j*‖iteratedFDeriv ℝ j g (L x)‖ := mul_le_mul_of_nonneg_right hpow (norm_nonneg _)
      _ ≤ C₀*((2*Λ)*R)^2 := hjet.trans hball'.2
      _ = (2*Λ)^2*C₀*R^2 := by ring
  have he (x : Plane) (hx : x ∈ S) : ContDiffAt ℝ (k+1) e x := by
    have hh := (hlocal x hx).1
    change ContDiffAt ℝ (k+1) (fun y => g (L y)) x
    exact hh.comp x L.contDiff.contDiffAt
  have heon : ContDiffOn ℝ (k+1) e S := fun x hx => (he x hx).contDiffWithinAt
  have hj (j : ℕ) (hj : j ≤ k+1) (x : Plane) (hx : x ∈ S) :
      R^j*‖iteratedFDerivWithin ℝ j e S x‖ ≤ B := by
    have hj' : (j : ℕ∞ω) ≤ k+1 := by exact_mod_cast hj
    rw [iteratedFDerivWithin_eq_iteratedFDeriv huniq ((he x hx).of_le hj') hx]
    have hpull := finite_linear_pullback_jet_bound L j x ((hlocal x hx).1.of_le hj')
    have hLpow : ‖L‖^j ≤ D := by
      dsimp [D]
      exact (pow_le_pow_left₀ (norm_nonneg L) (by linarith : ‖L‖ ≤ 1+‖L‖) j).trans
        (pow_le_pow_right₀ (by linarith [norm_nonneg L] : 1 ≤ 1+‖L‖) hj)
    have hb := (hlocal x hx).2 j hj
    change R^j*‖iteratedFDeriv ℝ j (fun y => g (L y)) x‖ ≤ B
    calc
      _ ≤ R^j*(‖iteratedFDeriv ℝ j g (L x)‖*‖L‖^j) := mul_le_mul_of_nonneg_left hpull (pow_nonneg hR.le _)
      _ = (R^j*‖iteratedFDeriv ℝ j g (L x)‖)*‖L‖^j := by ring
      _ ≤ ((2*Λ)^2*C₀*R^2)*D := by apply mul_le_mul hb hLpow <;> positivity
      _ = B := by dsimp [B]; ring
  obtain ⟨hm,hn⟩ := wide_annulus_scaled_holder_from_jets hΛ hα hα1 hR hB heon hj
  refine ⟨hm,hn.trans ?_⟩
  dsimp [C,K,B]
  ring_nf
  exact le_rfl

/-- Actual projected-force estimate on any fixed-ratio native annulus. -/
theorem forceBall_full_chart_projected_force_wide_holder (γ b k : ℕ) [NeZero γ] [NeZero b] (Λ : ℝ) (hΛ : 1 < Λ)
    {α : ℝ} (hα : 0 < α) (hα1 : α < 1) :
    ∃ r₀ T C : ℝ, 0 < r₀ ∧ r₀ = ForceBallField.branchRadius γ b ∧ 0 < T ∧ 0 < C ∧
      ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ F : IndependentDoublingForces γ b, ‖F‖ ≤ d^2 →
        ∃ z : AdmissibleCriticalDoublingCoordinates γ b d,
          z.1 = input γ b r₀ d F ∧ criticalDoublingResidualMap d z = (0,0,F) ∧
          doublingSourceGamma γ b / 2 ≤ d * scale γ b r₀ d F ∧
          let A := criticalFiniteDoublingData d z.1 z.2.2.2
          let τ := waist γ b r₀ d F
          (∀ i, 1/2 ≤ A.fullWeight i) ∧
          (∀ i, |((A.fullPole i).1.1 : ℝ)-realizationCriticalHeight d| ≤ 1) ∧
          (∀ i, |finiteDoublingFullRadialForce d A i| ≤ d^2) ∧
          (∀ i, |finiteDoublingFullAngularForce d A i| ≤ d^2) ∧
          (∀ j, |finiteDoublingBoundaryForce d A j| ≤ d^2) ∧
          ∀ i : ZMod γ, ∀ R : ℝ, 0 < R → R ≤ T →
            let a := ((A.fullPole i).1.1 : ℝ)-realizationCriticalHeight d
            let p := (a,doublingAngle z.1 i)
            let f := fun y : ℝ × ℝ => τ*finiteDoublingFullRegularPartChartLift d A i y
            let u := fun x : Plane =>
              let v := polePlaneCoordinates x
              f (p+v)-f p-τ*A.fullWeight i*(finiteDoublingFullRadialForce d A i*(physicalRadiusNormalizedCoordinates (A.fullPole i).1.1 v).1+
                finiteDoublingFullAngularForce d A i*(physicalRadiusNormalizedCoordinates (A.fullPole i).1.1 v).2+
                Real.tanh (A.fullPole i).1.1/2*v.1)
            let S : Set Plane := closedAnnulus R (Λ*R)
            MemScaledHolder S k α R u ∧ scaledHolderNorm S k α R u ≤
              C*(τ*A.fullWeight i)*(1+|Real.log R|)*R^2 := by
  obtain ⟨r₀,T₀,C₀,hr₀,hchosen,hT₀,hC₀,hbranch⟩ := forceBall_full_chart_force_wide_annulus_holder γ b k Λ hΛ hα hα1
  obtain ⟨T₁,C₁,hT₁,hC₁,hprojection⟩ := projection_error_wide_annulus_holder k Λ hΛ hα hα1
  refine ⟨r₀,min T₀ T₁,C₀+2*C₁,hr₀,hchosen,by positivity,by positivity,?_⟩
  filter_upwards [hbranch,self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0:ℝ)<1)).filter_mono nhdsWithin_le_nhds]
    with d hb hd hd1 F hF
  change 0 < d at hd
  have hd2 : d^2 ≤ 1 := pow_le_one₀ hd.le hd1.le
  obtain ⟨z,hz,hres,hscale,hw,hpos,hrforce,haforce,hbforce,hfull⟩ := hb F hF
  refine ⟨z,hz,hres,hscale,hw,hpos,hrforce,haforce,hbforce,?_⟩
  intro i R hR hRT a p f u S
  let A := criticalFiniteDoublingData d z.1 z.2.2.2
  let τ := waist γ b r₀ d F
  let q := τ*A.fullWeight i
  let v := fun x : Plane => polePlaneCoordinates x
  let e := fun x : Plane => physicalRadiusNormalizedCoordinates (A.fullPole i).1.1 (v x)-v x
  let L : (ℝ × ℝ) →L[ℝ] ℝ :=
    finiteDoublingFullRadialForce d A i • ContinuousLinearMap.fst ℝ ℝ ℝ +
      finiteDoublingFullAngularForce d A i • ContinuousLinearMap.snd ℝ ℝ ℝ
  let old := fun x : Plane => f (p+v x)-f p-q*((finiteDoublingFullRadialForce d A i+
    Real.tanh (A.fullPole i).1.1/2)*(v x).1+finiteDoublingFullAngularForce d A i*(v x).2)
  let correction := fun x : Plane => q*(L (e x))
  have hq : 0 ≤ q := by
    dsimp [q,τ]
    have hh := hw i
    exact mul_nonneg (Real.exp_pos _).le (by linarith)
  have hrad : |finiteDoublingFullRadialForce d A i| ≤ 1 := (hrforce i).trans hd2
  have hang : |finiteDoublingFullAngularForce d A i| ≤ 1 := (haforce i).trans hd2
  have hL : ‖L‖ ≤ 2 := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
    intro x
    change |finiteDoublingFullRadialForce d A i*x.1+finiteDoublingFullAngularForce d A i*x.2| ≤ 2*‖x‖
    have h1 : |x.1| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using norm_fst_le x
    have h2 : |x.2| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using norm_snd_le x
    calc
      _ ≤ |finiteDoublingFullRadialForce d A i*x.1|+|finiteDoublingFullAngularForce d A i*x.2| := abs_add_le _ _
      _ ≤ ‖x‖+‖x‖ := by
        rw [abs_mul,abs_mul]
        exact add_le_add ((mul_le_of_le_one_left (abs_nonneg _) hrad).trans h1)
          ((mul_le_of_le_one_left (abs_nonneg _) hang).trans h2)
      _ = _ := by ring
  have ho := hfull i R hR (hRT.trans (min_le_left _ _))
  have hp := hprojection (A.fullPole i).1.1 R hR (hRT.trans (min_le_right _ _))
  have hu : UniqueDiffOn ℝ S := closedAnnulus_uniqueDiffOn hR (by nlinarith [mul_pos (sub_pos.mpr hΛ) hR])
  have hlinear : MemScaledHolder S k α R (L ∘ e) := memScaledHolder_linear_post hu L hp.1
  have hcor : MemScaledHolder S k α R correction := hlinear.const_smul hu q
  have hcorB : scaledHolderNorm S k α R correction ≤ (2*C₁)*q*R^2 := by
    change scaledHolderNorm S k α R (q • (L ∘ e)) ≤ _
    rw [scaledHolderNorm_smul S hu hlinear,Real.norm_eq_abs,abs_of_nonneg hq]
    have hh := (scaledHolderNorm_linear_post_le hu L hp.1).trans
      (mul_le_mul (by exact hL) hp.2 (scaledHolderNorm_nonneg _ _ _ _ _) (by norm_num))
    have hh' := mul_le_mul_of_nonneg_left hh hq
    nlinarith
  have hlin (y : ℝ × ℝ) : L y = finiteDoublingFullRadialForce d A i*y.1+
      finiteDoublingFullAngularForce d A i*y.2 := rfl
  have he : u = fun x => old x-correction x := by
    funext x
    dsimp [u,old,correction,e,q,v]
    rw [hlin]
    simp only [Prod.fst_sub,Prod.snd_sub]
    dsimp [τ,A]
    ring
  rw [he]
  refine ⟨ho.1.sub hu hcor,?_⟩
  have hh := scaledHolderNorm_sub_le hu ho.1 hcor
  have hlog : 1 ≤ 1+|Real.log R| := by linarith [abs_nonneg (Real.log R)]
  have hcorr := mul_le_mul_of_nonneg_left hlog (show 0 ≤ 2*C₁*q*R^2 by positivity)
  have hoB : scaledHolderNorm S k α R old ≤ C₀*q*(1+|Real.log R|)*R^2 := ho.2
  calc
    _ ≤ scaledHolderNorm S k α R old+scaledHolderNorm S k α R correction := hh
    _ ≤ C₀*q*(1+|Real.log R|)*R^2+(2*C₁)*q*R^2 := add_le_add hoB hcorB
    _ ≤ _ := by dsimp [q,τ,A]; nlinarith

end SteklovLean.Realization.Finite.BridgeScale


