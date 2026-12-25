module

public import SteklovLean.Realization.Finite.BoundaryCubicSixthMode
public import SteklovLean.Realization.Finite.BoundaryNativeQuadraticUniformHolder
public import SteklovLean.Realization.Finite.NativeFiniteBoundaryQuadratic
public import SteklovLean.Realization.Finite.NativeQuadraticPhysical

@[expose] public section

noncomputable section
open Set Filter Metric Function
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite
open ScaledHolder
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000

/-- The literal vertical denominator and radial coefficient in a
joint chart, retaining the boundary time separately from the displacement. -/
def jointVerticalModeWeight (a : ℝ → ℝ → ℝ)
    (p : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ)) : ℝ :=
  sphereChartDenom (articleActualAnnulusChart p.1.1.1 p.1.1.2 0
      (p.1.2.1+p.2.1) (p.1.2.2+p.2.2)) *
    a p.1.1.1 (p.1.2.1+p.2.1)

/-- Joint smoothness at every actual marked boundary centre. -/
theorem jointVerticalModeWeight_contDiffAt (a : ℝ → ℝ → ℝ) (ha : ContDiff ℝ ∞ (fun y : ℝ × ℝ => a y.1 y.2)) {c θ : ℝ}
    (hc : 0 < c) (hc1 : c < 1) :
    ContDiffAt ℝ ∞ (jointVerticalModeWeight a)
      (((c,θ),(Real.artanh c,θ)),(0,0)) := by
  let p₀ : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ) := (((c,θ),(Real.artanh c,θ)),(0,0))
  let T : (((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ)) → ((ℝ × ℝ) × (ℝ × (ℝ × ℝ))) :=
    fun p => (p.1.1,(0,(p.1.2.1+p.2.1,p.1.2.2+p.2.2)))
  have hT : ContDiffAt ℝ ∞ T p₀ := by dsimp [T]; fun_prop
  have hchart : ContDiffAt ℝ ∞ (fun z : (ℝ × ℝ) × (ℝ × (ℝ × ℝ)) =>
      sphereChartDenom (articleActualAnnulusChart z.1.1 z.1.2 z.2.1 z.2.2.1 z.2.2.2)) (T p₀) := by
    simpa [T,p₀] using (articleActualAnnulusChart_factor_joint_contDiffAt (c := c) (θ := θ)
      (p := 0) hc hc1 rfl rfl).2
  have hden := hchart.comp p₀ hT
  have hden' : ContDiffAt ℝ ∞ (fun p : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ) =>
      sphereChartDenom (articleActualAnnulusChart p.1.1.1 p.1.1.2 0
        (p.1.2.1+p.2.1) (p.1.2.2+p.2.2))) p₀ := by
    simpa [T,p₀,Function.comp_def] using hden
  have hu : ContDiffAt ℝ ∞ (fun p : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ) =>
      (p.1.1.1,p.1.2.1+p.2.1)) p₀ := by fun_prop
  exact hden'.mul (ha.contDiffAt.comp p₀ hu)

/-- All native spatial jets of the true vertically normalized coefficient
are uniformly bounded in a common neighborhood, over the whole branch. -/
theorem criticalBranch_verticalModeWeight_native_uniform_jets (a : ℝ → ℝ → ℝ) (ha : ContDiff ℝ ∞ (fun y : ℝ × ℝ => a y.1 y.2)) (n : ℕ) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∀ d : ℝ, 0 < d → d ≤ 1/2 → ∀ φ : Real.Angle,
      ∀ w ∈ Metric.ball (0:ℝ × ℝ) ε,
        let c := realizationCriticalParameter d
        let F := fun v : ℝ × ℝ => nativeBoundaryVerticalDenom c φ.toReal v *
          a c (Real.artanh c+v.1)
        ContDiffAt ℝ (n+1) F w ∧ ‖iteratedFDeriv ℝ n F w‖ ≤ C := by
  let Z := (ℝ × ℝ) × (ℝ × ℝ)
  let K : Set (Z × (ℝ × ℝ)) := (fun z : Z => (z,(0:ℝ × ℝ))) '' criticalBoundaryMarks
  have hK : IsCompact K := criticalBoundaryMarks_compact.image (continuous_id.prodMk continuous_const)
  obtain ⟨ε,C,hε,hC,hjets⟩ := compact_chart_jet_bound (jointVerticalModeWeight a)
    K hK n (fun p hp => by
      obtain ⟨z,hz,rfl⟩ := hp
      obtain ⟨hc,hc1,hq,_⟩ := criticalBoundaryMarks_valid hz
      rcases z with ⟨⟨c,θ⟩,q⟩
      dsimp at hq
      subst q
      exact jointVerticalModeWeight_contDiffAt a ha hc hc1)
  refine ⟨ε,C,hε,hC,?_⟩
  intro d hd hdhalf φ w hw
  dsimp only
  let c := realizationCriticalParameter d
  let θ := φ.toReal
  let z : Z := ((c,θ),(Real.artanh c,θ))
  have hc : (1/2:ℝ) ≤ c := realizationCriticalParameter_ge_half hdhalf
  have hcsq : c^2 = (1-d)/2 := by
    dsimp [c,realizationCriticalParameter]
    rw [Real.sq_sqrt (by linarith : 0 ≤ (1-d)/2)]
  have hchi : c ≤ (3/4:ℝ) := by nlinarith
  have hθ : θ ∈ Icc (-Real.pi) Real.pi := by
    have hh := Real.Angle.abs_toReal_le_pi φ
    exact ⟨(abs_le.mp hh).1,(abs_le.mp hh).2⟩
  have hz : z ∈ criticalBoundaryMarks := ⟨(c,θ),⟨⟨hc,hchi⟩,hθ⟩,rfl⟩
  have hnear : (z,w) ∈ Metric.thickening ε K := by
    apply Metric.mem_thickening_iff.mpr
    refine ⟨(z,0),⟨z,hz,rfl⟩,?_⟩
    rw [Prod.dist_eq]
    simpa [Metric.mem_ball,dist_zero_right] using hw
  obtain ⟨hsmooth,hjet⟩ := hjets _ hnear
  let G : ℝ × ℝ → ℝ := fun v => jointVerticalModeWeight a (z,v)
  have hs : ContDiffAt ℝ (n+1) G w := hsmooth.comp w (by fun_prop)
  have hj := BridgeScale.finite_slice_norm_le z w n (hsmooth.of_le (by exact_mod_cast Nat.le_succ n))
  change ‖iteratedFDeriv ℝ n G w‖ ≤ _ at hj
  have he : G = fun v => nativeBoundaryVerticalDenom c θ v*a c (Real.artanh c+v.1) := by
    rfl
  rw [he] at hs hj
  exact ⟨hs,hj.trans hjet⟩


def verticalModeWeight (a : ℝ → ℝ → ℝ) (d : ℝ) (φ : Real.Angle) (v : ℝ × ℝ) : ℝ :=
  let c := realizationCriticalParameter d
  nativeBoundaryVerticalDenom c φ.toReal v * a c (Real.artanh c+v.1)

theorem verticalModeWeight_uniform_through (a : ℝ → ℝ → ℝ) (ha : ContDiff ℝ ∞ (fun y : ℝ × ℝ => a y.1 y.2)) (n : ℕ) :
    ∃ ε A : ℝ, 0 < ε ∧ 0 < A ∧ ∀ w ∈ Metric.ball (0:ℝ × ℝ) ε,
      ∀ d : ℝ, 0 < d → d ≤ 1/2 → ∀ φ : Real.Angle,
      ContDiffAt ℝ (n+1) (verticalModeWeight a d φ) w ∧
      ∀ j ≤ n, ‖iteratedFDeriv ℝ j (verticalModeWeight a d φ) w‖ ≤ A := by
  classical
  have hn (j : Fin (n+1)) : ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧
      ∀ d : ℝ, 0 < d → d ≤ 1/2 → ∀ φ : Real.Angle,
      ∀ w ∈ Metric.ball (0:ℝ × ℝ) ε,
        let c := realizationCriticalParameter d
        let F := fun v : ℝ × ℝ => nativeBoundaryVerticalDenom c φ.toReal v *
          a c (Real.artanh c+v.1)
        ContDiffAt ℝ ((j:ℕ)+1) F w ∧ ‖iteratedFDeriv ℝ (j:ℕ) F w‖ ≤ C :=
    criticalBranch_verticalModeWeight_native_uniform_jets a ha j
  choose ε B hε hB hnative using hn
  let ε₀ := Finset.univ.inf' (Finset.univ_nonempty : (Finset.univ : Finset (Fin (n+1))).Nonempty) ε
  let A := (∑ j : Fin (n+1), B j)+1
  have hε₀ : 0 < ε₀ := by
    dsimp [ε₀]
    exact (Finset.lt_inf'_iff _).2 (fun j hj => hε j)
  have hεle (j : Fin (n+1)) : ε₀ ≤ ε j := Finset.inf'_le _ (Finset.mem_univ j)
  have hA : 0 < A := by
    dsimp [A]
    have hh : 0 ≤ ∑ j : Fin (n+1), B j := Finset.sum_nonneg (fun j _ => (hB j).le)
    linarith

  refine ⟨ε₀,A,hε₀,hA,?_⟩
  intro w hw d hd hdhalf φ
  have hh (i : Fin (n+1)) := hnative i d hd hdhalf φ w (Metric.ball_subset_ball (hεle i) hw)
  refine ⟨(hh ⟨n,by omega⟩).1,?_⟩
  intro j hj
  let i : Fin (n+1) := ⟨j,by omega⟩
  have hi : B i ≤ ∑ l : Fin (n+1), B l :=
    Finset.single_le_sum (fun l _ => (hB l).le) (Finset.mem_univ i)
  exact (hh i).2.trans (hi.trans (by dsimp [A]; linarith))


/-- The full vertical weight, including the spherical chart factor,
multiplies the centered native remainder before physical pullback. -/
theorem verticalModeWeight_mul_closed_holder
    (a : ℝ → ℝ → ℝ) (ha : ContDiff ℝ ∞ (fun y : ℝ × ℝ => a y.1 y.2))
    (F : ℝ × ℝ → ℝ) (hF : NativeQuadraticJets F) (hs : NativePuncturedSmooth F)
    (k : ℕ) {α : ℝ} (hα : 0 < α) (hα1 : α < 1) :
    ∃ R δ K : ℝ, 0 < R ∧ 0 < δ ∧ 0 < K ∧
      ∀ d : ℝ, 0 < d → d ≤ 1/2 → ∀ φ : Real.Angle,
      let c := realizationCriticalParameter d
      let H := nativeBoundaryHorizontal c φ.toReal
      let D := fun w : ℝ × ℝ => c⁻¹ • H w-w
      let W := fun x : ℝ × ℝ => invFunOn (fun w => w+D w) (Metric.ball 0 R) (c⁻¹ • x)
      let P := fun z : ℂ => verticalModeWeight a d φ (W (z.re,z.im)) * F (W (z.re,z.im))
      (∀ x ∈ Metric.closedBall (0:ℝ × ℝ) δ, H (W x) = x ∧ ‖W x‖ ≤ 4*‖x‖) ∧
      ∀ r : ℝ, 0 < r → r < δ →
        MemScaledHolder (complexHalfAnnulus r (2*r)) k α r P ∧
        scaledHolderNorm (complexHalfAnnulus r (2*r)) k α r P ≤ K*r^2*(1+|Real.log r|) := by
  apply nativeQuadraticFamily_criticalBranch_closed_holder
    (fun d φ q => verticalModeWeight a d φ q * F q) _ _ k hα hα1
  · intro n
    obtain ⟨B,hB,hP⟩ := hF n
    obtain ⟨ε,A,hε,hA,hQjets⟩ := verticalModeWeight_uniform_through a ha n
    let C : ℝ := (2:ℝ)^n*A*B
    refine ⟨C,by dsimp [C]; positivity,?_⟩
    filter_upwards [hP,Metric.ball_mem_nhds (0:ℝ × ℝ) hε,
      Metric.ball_mem_nhds (0:ℝ × ℝ) (by norm_num : (0:ℝ)<1)] with z hzP hzQ hz1 hside d hd hdhalf φ
    let Q := verticalModeWeight a d φ
    let P := F
    have hz1' : ‖z‖ ≤ 1 := (show ‖z‖ < 1 by simpa [Metric.mem_ball,dist_zero_right] using hz1).le
    have hq := hQjets z hzQ d hd hdhalf φ
    have hp := hzP hside
    have hQs : ContDiffAt ℝ n Q z := hq.1.of_le (by simp)
    refine ⟨hQs.mul hp.1,?_⟩
    intro j hj
    obtain ⟨u,hu,hfu⟩ := hQs.contDiffOn (m := n) le_rfl (by simp)
    obtain ⟨v,hv,hsv⟩ := hp.1.contDiffOn (m := n) le_rfl (by simp)
    obtain ⟨U,hUu,hUopen,hzU⟩ := _root_.mem_nhds_iff.mp hu
    obtain ⟨V,hVv,hVopen,hzV⟩ := _root_.mem_nhds_iff.mp hv
    let W := U ∩ V
    have hWopen : IsOpen W := hUopen.inter hVopen
    have hzW : z ∈ W := ⟨hzU,hzV⟩
    have hfW : ContDiffOn ℝ n Q W := hfu.mono (fun _ h => hUu h.1)
    have hPW : ContDiffOn ℝ n P W := hsv.mono (fun _ h => hVv h.2)
    have hprod := ScaledHolder.weighted_jet_mul_le W hWopen.uniqueDiffOn n hfW hPW
      (norm_nonneg z) hj hzW
    simp only [iteratedFDerivWithin_of_isOpen _ hWopen hzW] at hprod
    have hsum : (∑ i ∈ Finset.range (j+1), (j.choose i : ℝ) *
        (‖z‖^i*‖iteratedFDeriv ℝ i Q z‖) * (‖z‖^(j-i)*‖iteratedFDeriv ℝ (j-i) P z‖)) ≤
        (2:ℝ)^j*A*(B*‖z‖^2*(1+|Real.log ‖z‖|)) := by
      calc
        _ ≤ ∑ i ∈ Finset.range (j+1), (j.choose i : ℝ) *
            A*(B*‖z‖^2*(1+|Real.log ‖z‖|)) := by
          apply Finset.sum_le_sum
          intro i hi
          have hi' : i ≤ j := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
          have hQi : ‖z‖^i*‖iteratedFDeriv ℝ i Q z‖ ≤ A := by
            calc
              _ ≤ 1*A := mul_le_mul (pow_le_one₀ (norm_nonneg z) hz1')
                (hq.2 i (by omega)) (norm_nonneg _) (by norm_num)
              _ = A := one_mul _
          have hPi := hp.2 (j-i) (by omega)
          have hh := mul_le_mul hQi hPi (by positivity) hA.le
          have hh' := mul_le_mul_of_nonneg_left hh (show (0:ℝ) ≤ (j.choose i : ℝ) by positivity)
          simpa only [mul_assoc] using hh'
        _ = _ := by
          rw [← Finset.sum_mul,← Finset.sum_mul]
          have hchoose : (∑ i ∈ Finset.range (j+1), (j.choose i : ℝ)) = (2:ℝ)^j := by
            exact_mod_cast Nat.sum_range_choose j
          rw [hchoose]
    have hpow : (2:ℝ)^j ≤ 2^n := pow_le_pow_right₀ (by norm_num) hj
    have hrest : 0 ≤ A*(B*‖z‖^2*(1+|Real.log ‖z‖|)) := by positivity
    have hlast := mul_le_mul_of_nonneg_right hpow hrest
    have hfinal : (2:ℝ)^j*A*(B*‖z‖^2*(1+|Real.log ‖z‖|)) ≤
        C*‖z‖^2*(1+|Real.log ‖z‖|) := by dsimp [C]; nlinarith
    exact hprod.trans (hsum.trans hfinal)
  · intro n
    obtain ⟨ε,A,hε,hA,hQjets⟩ := verticalModeWeight_uniform_through a ha n
    filter_upwards [hs n,Metric.ball_mem_nhds (0:ℝ × ℝ) hε] with z hz hball hn hp d hd hdhalf φ
    have hh := (hQjets z hball d hd hdhalf φ).1
    exact (hh.of_le (by simp : (n:ℕ∞ω) ≤ n+1)).contDiffWithinAt.mul (hz hn hp)


/-- Signed coefficients in the exact expansion through inverse sixth order. -/
def signedCubicModeWeight (m : ℕ) (c t : ℝ) : ℝ :=
  if m = 1 then -boundaryCubicPrincipalCoefficient c t
  else if m = 2 then boundaryCubicFourthCoefficient c t
  else if m = 3 then boundaryCubicFifthPrincipalCoefficient c t
  else boundaryCubicSixthPrincipalCoefficient c t

theorem signedCubicModeWeight_smooth (m : ℕ) :
    ContDiff ℝ ∞ (fun y : ℝ × ℝ => signedCubicModeWeight m y.1 y.2) := by
  have h : ContDiff ℝ ∞ (fun y : ℝ × ℝ => radialW y.2) := radialW_contDiff.comp contDiff_snd
  unfold signedCubicModeWeight
  split_ifs <;> simp only [boundaryCubicSixthPrincipalCoefficient,
    boundaryCubicFifthPrincipalCoefficient,boundaryCubicFourthCoefficient,
    boundaryCubicPrincipalCoefficient,criticality] <;> fun_prop


/-- Exact decomposition of the vertical cubic series before centering. -/
theorem verticalCubicSeries_signed_modes {d : ℝ} (hd : 0 < d) (hdhalf : d ≤ 1/2)
    (φ : Real.Angle) (q : ℝ × ℝ) (hq : 0 ≤ q.1) :
    let c := realizationCriticalParameter d
    let V := nativeBoundaryVerticalDenom c φ.toReal q
    let T := fun m : ℕ => verticalModeWeight (signedCubicModeWeight m) d φ q *
      boundaryDampedCosinePowerSeries (m+2) q.1 q.2
    V * boundaryPoleCubicSeries c q.1 q.2 =
      T 1 + T 2 + T 3 + T 4 + V * boundaryPoleCubicSeventhResidual c q.1 q.2 := by
  have hc := realizationCriticalParameter_ge_half hdhalf
  have hc1 := (realizationCriticalParameter_mem_Ioo
    (show d ∈ Ioo (0:ℝ) 1 from ⟨hd,by linarith⟩)).2
  dsimp only
  rw [boundaryPoleCubicSeries_fourth_decomposition hc hc1 hq,
    boundaryPoleCubicFifthResidual_sixth_decomposition hc hc1 hq]
  norm_num [verticalModeWeight,signedCubicModeWeight]
  ring


end SteklovLean.Realization.Finite
