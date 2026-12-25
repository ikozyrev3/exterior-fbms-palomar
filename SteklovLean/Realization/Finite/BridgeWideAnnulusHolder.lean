module

public import SteklovLean.Realization.Finite.BridgeAnnulusHolderFromJets
public import SteklovLean.Realization.Finite.BridgeFullChartUniformHolder

@[expose] public section

noncomputable section
open Set Filter
open scoped ENNReal Topology ContDiff
namespace SteklovLean.Realization.Finite.BridgeScale
open ScaledHolder ForceBallField
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- Full scaled Holder control from genuine jets on a closed Euclidean annulus of arbitrary fixed eccentricity. -/
theorem wide_annulus_scaled_holder_from_jets {F : Type}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {u : Plane → F} {k : ℕ} {α R B Λ : ℝ}
    (hΛ : 1 < Λ) (hα : 0 < α) (hα1 : α < 1) (hR : 0 < R) (hB : 0 ≤ B)
    (hu : ContDiffOn ℝ (k+1) u (closedAnnulus R (Λ*R)))
    (hj : ∀ j ≤ k+1, ∀ x ∈ closedAnnulus R (Λ*R),
      R^j*‖iteratedFDerivWithin ℝ j u (closedAnnulus R (Λ*R)) x‖ ≤ B) :
    MemScaledHolder (closedAnnulus R (Λ*R)) k α R u ∧
      scaledHolderNorm (closedAnnulus R (Λ*R)) k α R u ≤
        ((k:ℝ)+1+(1+Real.pi)*(2*Λ)^(1-α))*B := by
  let S : Set Plane := closedAnnulus R (Λ*R)
  have hRR : R < Λ*R := by nlinarith [mul_pos (sub_pos.mpr hΛ) hR]
  have hj' (j : ℕ) (hj0 : j ≤ k+1) :
      eSupNormOn S (iteratedFDerivWithin ℝ j u S) ≤ ENNReal.ofReal (B/R^j) := by
    apply iSup_le
    intro x
    apply ENNReal.ofReal_le_ofReal
    exact (le_div_iff₀ (pow_pos hR _)).mpr (by
      simpa only [mul_comm,S] using hj j hj0 x x.property)
  have hfinite (j : ℕ) (hj0 : j ≤ k+1) :
      eSupNormOn S (iteratedFDerivWithin ℝ j u S) < ⊤ :=
    (hj' j hj0).trans_lt ENNReal.ofReal_lt_top
  have htop := euclideanAnnulus_lower_jet_holder_bound hR hRR hu (Nat.lt_succ_self k)
    hα1.le (hfinite (k+1) le_rfl)
  have htop' : eHolderSeminormOn S α (iteratedFDerivWithin ℝ k u S) ≤
      ENNReal.ofReal ((B/R^(k+1))*(1+Real.pi)*((2*Λ)*R)^(1-α)) := by
    apply htop.trans
    apply ENNReal.ofReal_le_ofReal
    have he := (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hj' (k+1) le_rfl)).trans_eq
      (ENNReal.toReal_ofReal (div_nonneg hB (pow_nonneg hR.le _)))
    have hp : 0 ≤ (1+Real.pi)*((2*Λ)*R)^(1-α) := by positivity
    have hh := mul_le_mul_of_nonneg_right he hp
    simpa only [S,mul_assoc] using hh
  have hm : MemScaledHolder S k α R u :=
    (memScaledHolder_iff_components S u k α R).mpr
      ⟨hα,hα1,hR,hu.of_le (by exact_mod_cast Nat.le_succ k),
        fun j hj0 => hfinite j (hj0.trans (Nat.le_succ _)),htop'.trans_lt ENNReal.ofReal_lt_top⟩
  refine ⟨hm,?_⟩
  have hsums : (∑ j ∈ Finset.range (k+1), ENNReal.ofReal (R^j)*
      eSupNormOn S (iteratedFDerivWithin ℝ j u S)) ≤ ENNReal.ofReal (((k:ℝ)+1)*B) := by
    calc
      _ ≤ ∑ j ∈ Finset.range (k+1), ENNReal.ofReal B := by
        apply Finset.sum_le_sum
        intro j hj0
        calc
          _ ≤ ENNReal.ofReal (R^j)*ENNReal.ofReal (B/R^j) :=
            mul_le_mul' le_rfl (hj' j (by have := Finset.mem_range.mp hj0; omega))
          _ = ENNReal.ofReal B := by
            rw [← ENNReal.ofReal_mul (pow_nonneg hR.le _),mul_div_cancel₀ B (pow_ne_zero _ hR.ne')]
      _ = _ := by
        simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
        rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity)]
        push_cast
        rfl
  have hbound : eScaledHolderNorm S k α R u ≤
      ENNReal.ofReal (((k:ℝ)+1)*B+R^((k:ℝ)+α)*((B/R^(k+1))*(1+Real.pi)*((2*Λ)*R)^(1-α))) := by
    unfold eScaledHolderNorm
    rw [ENNReal.ofReal_add (by positivity) (by positivity),ENNReal.ofReal_mul (Real.rpow_nonneg hR.le _)]
    exact add_le_add hsums (mul_le_mul' le_rfl htop')
  unfold scaledHolderNorm
  have ht := (ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound).trans_eq (ENNReal.toReal_ofReal (by positivity))
  have he : R^((k:ℝ)+α)*((B/R^(k+1))*(1+Real.pi)*((2*Λ)*R)^(1-α)) =
      (1+Real.pi)*(2*Λ)^(1-α)*B := by
    rw [Real.mul_rpow (by positivity : (0:ℝ) ≤ 2*Λ) hR.le]
    have hp : R^((k:ℝ)+α)*R^(1-α) = R^(k+1) := by
      rw [← Real.rpow_add hR,show (k:ℝ)+α+(1-α) = (↑(k+1):ℝ) by push_cast; ring,Real.rpow_natCast]
    calc
      _ = (R^((k:ℝ)+α)*R^(1-α))/R^(k+1)*((1+Real.pi)*(2*Λ)^(1-α)*B) := by ring
      _ = _ := by rw [hp,div_self (pow_ne_zero _ hR.ne'),one_mul]
  rw [he] at ht
  convert ht using 1 <;> ring

/-- Uniform full-field Holder bound on every annulus with a fixed radius ratio. -/
theorem forceBall_full_chart_wide_annulus_scaled_holder (γ b k : ℕ) [NeZero γ] [NeZero b] (Λ : ℝ) (hΛ : 1 < Λ)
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
          (∀ i j : ZMod γ, i ≠ j → ∀ θ t : ℝ, |θ| ≤ T →
            0 < articlePoleNativeChordSeparation
              (finitePoleTargetSourceCoordinates t ((A.fullPole j).1.1 : ℝ)
                (doublingAngle z.1 i+θ) ((A.fullPole j).1.2))) ∧
          ∀ i : ZMod γ, ∀ R : ℝ, 0 < R → R ≤ T →
            let a := ((A.fullPole i).1.1 : ℝ)-realizationCriticalHeight d
            let p := (a,doublingAngle z.1 i)
            let f := fun y : ℝ × ℝ => τ*finiteDoublingFullRegularPartChartLift d A i y
            let u := fun x : Plane => f (p+polePlaneCoordinates x)-f p-fderiv ℝ f p (polePlaneCoordinates x)
            let S : Set Plane := closedAnnulus R (Λ*R)
            MemScaledHolder S k α R u ∧ scaledHolderNorm S k α R u ≤
              C*(τ*A.fullWeight i)*(1+|Real.log R|)*R^2 := by
  obtain ⟨r₀,T₀,C₀,hr₀,hchosen,hT₀,hC₀,hbranch⟩ := forceBall_full_chart_uniform_local_holder γ b (k+1) hα hα1
  let T := min (T₀/Λ) (1/Λ)
  let L := polePlaneCoordinatesCLM
  let D := (1+‖L‖)^(k+1)
  let K := (k:ℝ)+1+(1+Real.pi)*(2*Λ)^(1-α)
  let C := K*(Λ^2*C₀*D)
  have hD : 0 < D := by dsimp [D]; positivity
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨r₀,T,C,hr₀,hchosen,by dsimp [T]; positivity,by dsimp [C]; positivity,?_⟩
  filter_upwards [hbranch] with d hb F hF
  obtain ⟨z,hz,hres,hscale,hw,hpos,hgap,hfull⟩ := hb F hF
  refine ⟨z,hz,hres,hscale,hw,hpos,(fun i j hij θ t hθ => hgap i j hij θ t (by
    have hh := hθ.trans (min_le_left (T₀/Λ) (1/Λ))
    have hh' := (le_div_iff₀ (by linarith : 0 < Λ)).mp hh
    nlinarith [mul_nonneg (sub_nonneg.mpr hΛ.le) (abs_nonneg θ)])),?_⟩
  intro i R hR hRT a p f u S
  let A := criticalFiniteDoublingData d z.1 z.2.2.2
  let τ := waist γ b r₀ d F
  let q := τ*A.fullWeight i
  let g := fun x : ℝ × ℝ => f (p+x)-f p-fderiv ℝ f p x
  let B := (Λ^2*C₀*D)*q*(1+|Real.log R|)*R^2
  have hq : 0 ≤ q := by
    dsimp [q,τ]
    have hh := hw i
    exact mul_nonneg (Real.exp_pos _).le (by linarith)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hRR : R < Λ*R := by nlinarith [mul_pos (sub_pos.mpr hΛ) hR]
  have huniq : UniqueDiffOn ℝ S := closedAnnulus_uniqueDiffOn hR hRR
  have hL (x : Plane) : L x = polePlaneCoordinates x := rfl
  have hlocal (x : Plane) (hx : x ∈ S) :
      ContDiffAt ℝ (k+1) g (L x) ∧
      ∀ j ≤ k+1, R^j*‖iteratedFDeriv ℝ j g (L x)‖ ≤ Λ^2*C₀*q*(1+|Real.log R|)*R^2 := by
    let ρ := ‖articlePoleRelativePlaneCLM (nativeFixedSourceCoordinates a (L x))‖
    have hρeq : ρ = ‖x‖ := by
      dsimp [ρ]
      rw [← polePlaneCoordinates_norm (articlePoleRelativePlaneCLM (nativeFixedSourceCoordinates a (L x))),
        nativeFixedSourceCoordinates_relative,hL,polePlaneCoordinates_norm]
    have hxR : R ≤ ‖x‖ ∧ ‖x‖ ≤ Λ*R := hx
    have hρ : 0 < ρ := by rw [hρeq]; linarith
    have hRρ : R ≤ ρ := by rw [hρeq]; exact hxR.1
    have hρR : ρ ≤ Λ*R := by rw [hρeq]; exact hxR.2
    have hρT : ρ ≤ T₀ := by
      have ht := hRT.trans (min_le_left (T₀/Λ) (1/Λ))
      have ht' := (le_div_iff₀ (by linarith : 0 < Λ)).mp ht
      nlinarith
    have hρ1 : ρ ≤ 1 := by
      have ht := hRT.trans (min_le_right (T₀/Λ) (1/Λ))
      have ht' := (le_div_iff₀ (by linarith : 0 < Λ)).mp ht
      nlinarith
    have hlogρ : Real.log ρ ≤ 0 := Real.log_nonpos hρ.le hρ1
    have hlogR : Real.log R ≤ 0 := Real.log_nonpos hR.le (by nlinarith [mul_nonneg (sub_nonneg.mpr hΛ.le) hR.le])
    have hlog : |Real.log ρ| ≤ |Real.log R| := by
      rw [abs_of_nonpos hlogρ,abs_of_nonpos hlogR]
      have hh := Real.log_le_log hR hRρ
      linarith
    have hh := hfull i (L x) hρ hρT
    let δ := ρ/(4*(1+‖articlePoleRelativePlaneCLM‖))
    have hδ : 0 < δ := by dsimp [δ]; positivity
    have hxball : L x ∈ Metric.ball (L x) δ := Metric.mem_ball_self hδ
    have hcont : ContDiffAt ℝ (k+1) g (L x) := hh.1.2.2.2.1.contDiffAt (Metric.isOpen_ball.mem_nhds hxball)
    refine ⟨hcont,?_⟩
    intro j hj
    have hjet := scaled_jet_le_scaledHolderNorm Metric.isOpen_ball hh.1 hj hxball
    have hpow : R^j ≤ ρ^j := pow_le_pow_left₀ hR.le hRρ j
    have hρ2 : ρ^2 ≤ Λ^2*R^2 := by
      simpa [mul_pow] using pow_le_pow_left₀ hρ.le hρR 2
    have hrate : 0 ≤ C₀*q*(1+|Real.log R|) := by positivity
    calc
      _ ≤ ρ^j*‖iteratedFDeriv ℝ j g (L x)‖ := mul_le_mul_of_nonneg_right hpow (norm_nonneg _)
      _ ≤ C₀*q*(1+|Real.log ρ|)*ρ^2 := hjet.trans hh.2
      _ ≤ C₀*q*(1+|Real.log R|)*ρ^2 := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) (sq_nonneg _)
      _ ≤ Λ^2*C₀*q*(1+|Real.log R|)*R^2 := by
        have ht := mul_le_mul_of_nonneg_left hρ2 hrate
        nlinarith
  have hu (x : Plane) (hx : x ∈ S) : ContDiffAt ℝ (k+1) u x := by
    have hh := (hlocal x hx).1
    change ContDiffAt ℝ (k+1) (fun y => g (L y)) x
    exact hh.comp x L.contDiff.contDiffAt
  have huon : ContDiffOn ℝ (k+1) u S := fun x hx => (hu x hx).contDiffWithinAt
  have hj (j : ℕ) (hj : j ≤ k+1) (x : Plane) (hx : x ∈ S) :
      R^j*‖iteratedFDerivWithin ℝ j u S x‖ ≤ B := by
    have hj' : (j : ℕ∞ω) ≤ k+1 := by exact_mod_cast hj
    rw [iteratedFDerivWithin_eq_iteratedFDeriv huniq ((hu x hx).of_le hj') hx]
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
      _ ≤ (Λ^2*C₀*q*(1+|Real.log R|)*R^2)*D := by
        apply mul_le_mul hb hLpow (by positivity) (by positivity)
      _ = B := by dsimp [B]; ring
  obtain ⟨hm,hn⟩ := wide_annulus_scaled_holder_from_jets hΛ hα hα1 hR hB huon hj
  refine ⟨hm,hn.trans ?_⟩
  dsimp [C,K,B,q,τ,A]
  ring_nf
  exact le_rfl


end SteklovLean.Realization.Finite.BridgeScale


