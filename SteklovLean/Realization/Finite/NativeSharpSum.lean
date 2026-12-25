module

public import SteklovLean.CatenoidFourierSynthesis
public import SteklovLean.Realization.Finite.LowerStripField
public import SteklovLean.Realization.Finite.NativeSharpPole
public import SteklovLean.Realization.Finite.UniformGeometryInteriorPoleFamilyC1

@[expose] public section

noncomputable section
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite

theorem native_pole_range (n : ℕ) {K : Set ArticlePoleCoordinates} (hK : IsCompact K)
    (hangle : ∀ q ∈ K, |q.2.1-q.2.2| ≤ Real.pi) {κ : ℝ} (hκ : 0 < κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ base, ∀ q ∈ K, ∀ r : ℝ, 0 < r → r ≤ 1 →
      κ*r ≤ articlePoleNativeChordSeparation q →
      ContDiffAt ℝ ∞ (nativePoleKernel d base) q ∧
      r^n * ‖iteratedFDeriv ℝ n (nativePoleKernel d base) q‖ ≤ C*(1+|Real.log r|) := by
  let S := K ∩ {q | 1 ≤ ‖articlePoleRelativePlaneCLM q‖}
  have hs : IsCompact S := hK.inter_right (isClosed_le continuous_const
    articlePoleRelativePlaneCLM.continuous.norm)
  have sep (q) (hq : q ∈ S) :
      Complex.exp ((q.1.1 : ℂ)+(q.2.1 : ℂ)*Complex.I) ≠
        Complex.exp ((q.1.2 : ℂ)+(q.2.2 : ℂ)*Complex.I) := by
    apply (twoAngleComplexPoints_ne_iff_relative _ _ _ _).2
    apply (cylinderComplexPoint_ne_iff_native_separation _ _ _).2
    by_contra! hh
    have h := abs_le.mp (hangle q hq.1)
    have hz : q.2.1-q.2.2 = 0 := by
      rcases le_total 0 (q.2.1-q.2.2) with h0|h0
      · exact (AddCircle.coe_eq_zero_iff_of_mem_Ico (p := 2*Real.pi)
          ⟨h0,by linarith [Real.pi_pos]⟩).mp hh.2
      have he : ((-(q.2.1-q.2.2) : ℝ) : Real.Angle) = 0 := by rw [Real.Angle.coe_neg,hh.2,neg_zero]
      exact neg_eq_zero.mp ((AddCircle.coe_eq_zero_iff_of_mem_Ico (p := 2*Real.pi)
        ⟨by linarith,by linarith [Real.pi_pos]⟩).mp he)
    have hp : 1 ≤ ‖articlePoleRelativePlane q‖ := hq.2
    simp [articlePoleRelativePlane,articlePoleRelativeDisplacement,hh.1,sub_eq_zero.mp hz] at hp
    linarith
  obtain ⟨A,hA,ha⟩ := native_pole_sharp n hK hangle (show 0 < κ / Real.sqrt 2 by positivity)
  obtain ⟨B,hB,hb⟩ := criticalInteriorOffDiagonal_joint_uniform_bound n hs sep
  refine ⟨A+B,by positivity,?_⟩
  filter_upwards [ha,hb,self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0:ℝ) < 1)).filter_mono nhdsWithin_le_nhds,
    twoPointCriticalCoordinates_eventually_far (hK.image articlePoleTwoPointRelativeMap.continuous)]
    with d hd he hd0 hd1 hfar
  intro base q hq r hr hr1 hlo
  have hc := realizationCriticalParameter_mem_Ioo (show d ∈ Ioo (0:ℝ) 1 from ⟨hd0,hd1⟩)
  have hcrit : criticality (realizationCriticalParameter d) ≠ 0 := by
    rw [realizationCriticalParameter_criticality hd1.le]
    exact ne_of_gt hd0
  have hh := hfar _ (mem_image_of_mem _ hq)
  have hne : Complex.exp ((q.1.1 : ℂ)+(q.2.1 : ℂ)*Complex.I) ≠
      Complex.exp ((q.1.2 : ℂ)+(q.2.2 : ℂ)*Complex.I) := by
    apply (twoAngleComplexPoints_ne_iff_relative _ _ _ _).2
    apply (cylinderComplexPoint_ne_iff_native_separation _ _ _).2
    by_contra! h
    have hp := (mul_pos hκ hr).trans_le hlo
    simp [articlePoleNativeChordSeparation,h.1,h.2,angleChord_zero] at hp
  refine ⟨interiorCylinderTwoAnglePullback_joint_contDiffAt (T := realizationCriticalHeight d)
    hc.1 hc.2 hcrit base q hh.1 hh.2 hne,?_⟩
  rcases le_total ‖articlePoleRelativePlaneCLM q‖ 1 with h|h
  · have hl : κ / Real.sqrt 2 * r ≤ ‖articlePoleRelativePlaneCLM q‖ := by
      change _ ≤ ‖Complex.orthonormalBasisOneI.repr (articlePoleRelativeDisplacement q)‖
      rw [LinearIsometryEquiv.norm_map,div_mul_eq_mul_div]
      exact (div_le_div_of_nonneg_right hlo (by positivity)).trans
        (articlePoleRelativeDisplacement_norm_ge_nativeChordSeparation_div_sqrt_two q)
    exact (hd base q hq r hr hr1 hl h hne).trans
      (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hr.le hr1)).trans
    ((he base q ⟨hq,h⟩).trans (by nlinarith [abs_nonneg (Real.log r)]))

theorem native_sum_sharp {I : Type*} [Fintype I] (n : ℕ) (M : ℝ) {κ : ℝ} (hκ : 0 < κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℝ in 𝓝[>] 0,
      ∀ (s : I → ℝ) (b : I → AddCircle (2*Real.pi)) (w : I → ℝ) (x : ℝ × ℝ) (r : ℝ),
      |x.1| ≤ M → (∀ i, |s i| ≤ M) → 0 < r → r ≤ 1 →
      (∀ i, κ*r ≤ articlePoleNativeChordSeparation
        (finitePoleTargetSourceCoordinates (realizationCriticalHeight d+x.1)
          (realizationCriticalHeight d+s i) x.2 (b i))) →
      let F := finiteInteriorCylinderPolePullbackSumLift d s b w
      ContDiffAt ℝ ∞ F x ∧ ‖iteratedFDeriv ℝ n F x‖ ≤ (∑ i, |w i|)*(C*(1+|Real.log r|)/r^n) := by
  let K : Set ArticlePoleCoordinates :=
    (Icc (-M) M ×ˢ Icc (-M) M) ×ˢ (Icc (-Real.pi) Real.pi ×ˢ {0})
  have hK : IsCompact K := (isCompact_Icc.prod isCompact_Icc).prod
    (isCompact_Icc.prod isCompact_singleton)
  have ha (q) (hq : q ∈ K) : |q.2.1-q.2.2| ≤ Real.pi := by
    rw [show q.2.2 = 0 from hq.2.2,sub_zero]
    exact abs_le.mpr hq.2.1
  obtain ⟨A,hA,h⟩ := native_pole_range n hK ha hκ
  let L : ℝ × ℝ →L[ℝ] ArticlePoleCoordinates :=
    { toLinearMap :=
        { toFun := fun x => ((x.1, 0), (x.2,0))
          map_add' := by intro x y; ext <;> simp
          map_smul' := by intro r x; ext <;> simp }
      cont := by fun_prop }
  let C := A*(‖L‖^n+1)
  refine ⟨C,by unfold C; positivity,?_⟩
  filter_upwards [h] with d hd
  intro s b w x r hx hs hr hr1 gap F
  let c := realizationCriticalParameter d
  let T := realizationCriticalHeight d
  let f := fun (i : I) (y : ℝ × ℝ) => interiorCylinderTwoAnglePullback c (b i)
    (T+y.1) (T+s i) (y.2-Real.Angle.toReal (finitePoleCircleAngle (b i))) 0
  have he : F = fun y : ℝ × ℝ => ∑ i, w i * f i (y.1,0+y.2) := by
    funext y; simp only [zero_add]; rfl
  rw [he]
  apply LowerStrip.weighted n w (fun _ => 0) f x.1 x.2
  intro i
  rw [zero_add]
  let alpha := Real.Angle.toReal ((x.2 : Real.Angle) - finitePoleCircleAngle (b i))
  let z : ArticlePoleCoordinates := ((x.1,s i),(alpha,0))
  have hz : z ∈ K := ⟨⟨abs_le.mp hx,abs_le.mp (hs i)⟩,
    abs_le.mp (Real.Angle.abs_toReal_le_pi _),rfl⟩
  have hgap : κ*r ≤ articlePoleNativeChordSeparation z := by
    have hα : (alpha : Real.Angle) = (x.2 : Real.Angle) - finitePoleCircleAngle (b i) :=
      Real.Angle.coe_toReal _
    have hh := gap i
    simp only [z,articlePoleNativeChordSeparation,finitePoleTargetSourceCoordinates,
      sub_zero,add_sub_add_left_eq_sub,Real.Angle.coe_sub,Real.Angle.coe_toReal,hα] at hh ⊢
    exact hh
  obtain ⟨hf,hj⟩ := hd (b i) z hz r hr hr1 hgap
  let a : ArticlePoleCoordinates := ((0,s i),(alpha-x.2,0))
  have hp : a + L x = z := by ext <;> simp [a,L,z]
  have hglobalAngle (y : ℝ × ℝ) :
      b i +
        ((y.2 - Real.Angle.toReal (finitePoleCircleAngle (b i)) : ℝ) :
          AddCircle (2 * Real.pi)) = (y.2 : AddCircle (2 * Real.pi)) := by
    let beta := Real.Angle.toReal (finitePoleCircleAngle (b i))
    have hco : (beta : AddCircle (2 * Real.pi)) = b i :=
      Real.Angle.coe_toReal _
    have hshift : beta + (y.2 - beta) = y.2 := by ring
    calc
      b i + ((y.2 - beta : ℝ) : AddCircle (2 * Real.pi))
          = (beta : AddCircle (2 * Real.pi)) +
              ((y.2 - beta : ℝ) : AddCircle (2 * Real.pi)) := by rw [hco]
      _ = (y.2 : AddCircle (2 * Real.pi)) := by
        have hcast : ((beta + (y.2 - beta) : ℝ) : AddCircle (2 * Real.pi)) =
            (y.2 : AddCircle (2 * Real.pi)) := congrArg
              (fun r : ℝ => (r : AddCircle (2 * Real.pi))) hshift
        simpa only [AddCircle.coe_add] using hcast
  have hcenterAngle :
      b i + (alpha : AddCircle (2 * Real.pi)) =
        (x.2 : AddCircle (2 * Real.pi)) := by
    have hα : (alpha : Real.Angle) =
        (x.2 : Real.Angle) - finitePoleCircleAngle (b i) :=
      Real.Angle.coe_toReal _
    change finitePoleCircleAngle (b i) + (alpha : Real.Angle) = _
    rw [hα]
    abel
  have hlocalAngle (y : ℝ × ℝ) :
      b i + ((alpha - x.2 + y.2 : ℝ) : AddCircle (2 * Real.pi)) =
        (y.2 : AddCircle (2 * Real.pi)) := by
    calc
      b i + ((alpha - x.2 + y.2 : ℝ) : AddCircle (2 * Real.pi))
          = b i + (alpha : AddCircle (2 * Real.pi)) -
              (x.2 : AddCircle (2 * Real.pi)) + (y.2 : AddCircle (2 * Real.pi)) := by
                simp only [AddCircle.coe_add, AddCircle.coe_sub]
                abel
      _ = (x.2 : AddCircle (2 * Real.pi)) -
            (x.2 : AddCircle (2 * Real.pi)) + (y.2 : AddCircle (2 * Real.pi)) := by
              rw [hcenterAngle]
      _ = (y.2 : AddCircle (2 * Real.pi)) := by abel
  have eq : f i = fun y => nativePoleKernel d (b i) (a + L y) := by
    funext y
    dsimp [f,nativePoleKernel,a,L,c,T]
    unfold interiorCylinderTwoAnglePullback
    simp only [zero_add,add_zero,sub_zero]
    simpa [AddCircle.coe_zero] using
      interiorCylinderTwoPointPullback_eq_of_same_native_target
        (c := c) (base := b i) (t := T+y.1) (s := T+s i)
        (phi := y.2-Real.Angle.toReal (finitePoleCircleAngle (b i)))
        (psi := alpha-x.2+y.2) (α := (y.2 : AddCircle (2*Real.pi)))
        (hglobalAngle y) (hlocalAngle y)
  rw [eq]
  rw [← hp] at hf hj
  refine ⟨hf.comp x (f := fun y => a + L y) (by fun_prop),?_⟩
  apply (affineLinearPullback_iteratedFDeriv_norm_bound_at L a n x hf).trans
  rw [le_div_iff₀ (by positivity),mul_comm _ (r^n),← mul_assoc]
  exact (mul_le_mul_of_nonneg_right hj (by positivity)).trans
    (by unfold C; nlinarith [show 0 ≤ A*(1+|Real.log r|) by positivity])


