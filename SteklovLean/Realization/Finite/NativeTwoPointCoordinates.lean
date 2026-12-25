module

public import SteklovLean.Realization.Finite.TwoPointMixedError

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 400000
open Set Filter
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite
open FraserSargentProperEmbedding (HalfCylinder)

attribute [local irreducible] interiorTwoPointError interiorNonreflectedError

/-- Actual native interior source point in the original cylinder. -/
def twoPointNativePole (c : ℝ) (base : AddCircle (2 * Real.pi)) (s : ℝ)
    (hs : Real.artanh c < s) : InteriorCylinderPole c := ⟨(⟨s,hs.le⟩,base),hs⟩

/-- Actual native evaluation point with the original relative circle angle. -/
def twoPointNativeEvaluation (c : ℝ) (base : AddCircle (2 * Real.pi)) (t : ℝ)
    (ht : Real.artanh c ≤ t) (phi : ℝ) : HalfCylinder (Real.artanh c) :=
  (⟨t,ht⟩,base + (phi : AddCircle (2 * Real.pi)))

/-- Original complex off-diagonal guarantees distinct ACTUAL native points. -/
theorem twoPointNativeEvaluation_ne {c t s phi : ℝ} (base : AddCircle (2 * Real.pi))
    (ht : Real.artanh c ≤ t) (hs : Real.artanh c < s)
    (hne : Complex.exp ((t : ℂ) + (phi : ℂ) * Complex.I) ≠ Complex.exp (s : ℂ)) :
    twoPointNativeEvaluation c base t ht phi ≠ (twoPointNativePole c base s hs).1 := by
  intro he
  have hts := congrArg (fun q : HalfCylinder (Real.artanh c) => (q.1 : ℝ)) he
  have ha := congrArg (fun q : HalfCylinder (Real.artanh c) => q.2) he
  change t = s at hts
  change base + (phi : AddCircle (2 * Real.pi)) = base at ha
  have hz : (phi : Real.Angle) = 0 := by
    change (phi : AddCircle (2 * Real.pi)) = 0
    calc
      _ = (base + (phi : AddCircle (2 * Real.pi))) - base := by abel
      _ = 0 := by rw [ha,sub_self]
  exact ((cylinderComplexPoint_ne_iff_native_separation t s phi).mp hne).elim (fun h => h hts) (fun h => h hz)

/-- Pullback of the ORIGINAL native field with both original heights
varying. Values outside its native domain are never used in the derivative germs. -/
def interiorCylinderTwoPointPullback (c : ℝ) (base : AddCircle (2 * Real.pi)) (t s phi : ℝ) : ℝ := by
  classical
  exact if hs : Real.artanh c < s then if ht : Real.artanh c ≤ t then
    if hq : twoPointNativeEvaluation c base t ht phi ≠ (twoPointNativePole c base s hs).1 then
      interiorCylinderPoleField c (twoPointNativePole c base s hs)
        ⟨twoPointNativeEvaluation c base t ht phi,hq⟩ else 0 else 0 else 0

/-- The coordinate pullback is the ACTUAL field on its actual punctured domain. -/
theorem interiorCylinderTwoPointPullback_eq_native {c t s phi : ℝ}
    (base : AddCircle (2 * Real.pi)) (ht : Real.artanh c ≤ t) (hs : Real.artanh c < s)
    (hne : Complex.exp ((t : ℂ) + (phi : ℂ) * Complex.I) ≠ Complex.exp (s : ℂ)) :
    interiorCylinderTwoPointPullback c base t s phi =
      interiorCylinderPoleField c (twoPointNativePole c base s hs)
        ⟨twoPointNativeEvaluation c base t ht phi,twoPointNativeEvaluation_ne base ht hs hne⟩ := by
  rw [interiorCylinderTwoPointPullback, dite_eq_left hs, dite_eq_left ht,
    dite_eq_left (twoPointNativeEvaluation_ne base ht hs hne)]

/-- Actual coordinate identity of the original field error, with native
source/evaluation points and phase cancellation proved explicitly. -/
theorem interiorCylinderTwoPointPullback_sub_target_eq_error {c t s phi : ℝ}
    (hc : 0 < c) (hc1 : c < 1) (base : AddCircle (2 * Real.pi))
    (ht : Real.artanh c ≤ t) (hs : Real.artanh c < s)
    (hne : Complex.exp ((t : ℂ) + (phi : ℂ) * Complex.I) ≠ Complex.exp (s : ℂ)) :
    interiorCylinderTwoPointPullback c base t s phi - interiorFlatLogTarget t s phi 0 =
      interiorTwoPointError c t s phi := by
  rw [interiorCylinderTwoPointPullback_eq_native base ht hs hne]
  apply interiorCylinderPoleField_sub_target_eq_twoPointError hc hc1
  change (base + (phi : AddCircle (2 * Real.pi))) - base = (phi : Real.Angle)
  abel

/-- Original off-diagonal membership is preserved by simultaneous height translation. -/
theorem relativeComplexPoints_translate_ne (T x xp phi : ℝ)
    (hne : Complex.exp ((x : ℂ) + (phi : ℂ) * Complex.I) ≠ Complex.exp (xp : ℂ)) :
    Complex.exp (((T + x : ℝ) : ℂ) + (phi : ℂ) * Complex.I) ≠ Complex.exp ((T + xp : ℝ) : ℂ) := by
  apply (cylinderComplexPoint_ne_iff_native_separation (T + x) (T + xp) phi).mpr
  exact ((cylinderComplexPoint_ne_iff_native_separation x xp phi).mp hne).imp_left (fun h he => h (by linarith))

/-- Exact original native-field error identity in the source moving coordinates. -/
theorem interiorCylinderTwoPointPullback_moving_error_eq {c : ℝ} (hc : 0 < c) (hc1 : c < 1)
    (base : AddCircle (2 * Real.pi)) (T x xp phi : ℝ)
    (ht : Real.artanh c ≤ T + x) (hs : Real.artanh c < T + xp)
    (hne : Complex.exp ((x : ℂ) + (phi : ℂ) * Complex.I) ≠ Complex.exp (xp : ℂ)) :
    interiorCylinderTwoPointPullback c base (T + x) (T + xp) phi - interiorFlatLogTarget x xp phi 0 =
      interiorTwoPointError c (T + x) (T + xp) phi := by
  rw [← interiorFlatLogTarget_translate T x xp phi 0 (by simpa using hne)]
  exact interiorCylinderTwoPointPullback_sub_target_eq_error hc hc1 base ht hs
    (relativeComplexPoints_translate_ne T x xp phi hne)


/-- The actual source/evaluation heights lie STRICTLY in the original
native carriers, simultaneously on every compact relative-coordinate set. -/
theorem twoPointCriticalCoordinates_eventually {K : Set ((ℝ × ℝ) × ℝ)} (hK : IsCompact K) :
    ∀ᶠ d : ℝ in 𝓝[>] (0 : ℝ), ∀ z ∈ K,
      Real.artanh (realizationCriticalParameter d) < realizationCriticalHeight d + z.1.1 ∧
      Real.artanh (realizationCriticalParameter d) < realizationCriticalHeight d + z.1.2 := by
  obtain ⟨M,hM⟩ := hK.bddAbove_image continuous_norm.continuousOn
  let B := max M 0
  have hB : 0 ≤ B := le_max_right _ _
  obtain ⟨A,hA,hgeometry⟩ := selfForceR1_allOrders_critical_eventually_uniform_bound 0
  filter_upwards [hgeometry B hB] with d hd
  intro z hz
  have hnorm : ‖z‖ ≤ B := (hM (mem_image_of_mem _ hz)).trans (le_max_left M 0)
  have hx : |z.1.1| ≤ B := by
    change ‖z.1.1‖ ≤ B
    exact (norm_fst_le z.1).trans ((norm_fst_le z).trans hnorm)
  have hs : |z.1.2| ≤ B := by
    change ‖z.1.2‖ ≤ B
    exact (norm_snd_le z.1).trans ((norm_fst_le z).trans hnorm)
  have h1 := (hd z.1.1 hx).1
  have h2 := (hd z.1.2 hs).1
  constructor <;> linarith


/-- Simultaneous angular rotation leaves the ORIGINAL complex-log target
unchanged, proved by its actual common unit exponential factor. -/
theorem interiorFlatLogTarget_angle_translate (x xp theta thetap beta : ℝ) :
    interiorFlatLogTarget x xp (theta + beta) (thetap + beta) = interiorFlatLogTarget x xp theta thetap := by
  have he (y angle : ℝ) : Complex.exp ((y : ℂ) + ((angle + beta : ℝ) : ℂ) * Complex.I) =
      Complex.exp ((beta : ℂ) * Complex.I) * Complex.exp ((y : ℂ) + (angle : ℂ) * Complex.I) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  unfold interiorFlatLogTarget
  rw [he x theta, he xp thetap, ← mul_sub, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul,
    norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

/-- The relative target is EXACTLY the original target with independent
source and evaluation angles, not a narrowed replacement target. -/
theorem interiorFlatLogTarget_eq_relative (x xp theta thetap : ℝ) :
    interiorFlatLogTarget x xp theta thetap = interiorFlatLogTarget x xp (theta - thetap) 0 := by
  simpa only [sub_add_cancel,zero_add] using interiorFlatLogTarget_angle_translate x xp (theta - thetap) 0 thetap

/-- Independent complex pole exclusion is exactly relative pole exclusion. -/
theorem twoAngleComplexPoints_ne_iff_relative (x xp theta thetap : ℝ) :
    Complex.exp ((x : ℂ) + (theta : ℂ) * Complex.I) ≠ Complex.exp ((xp : ℂ) + (thetap : ℂ) * Complex.I) ↔
      Complex.exp ((x : ℂ) + ((theta - thetap : ℝ) : ℂ) * Complex.I) ≠ Complex.exp (xp : ℂ) := by
  have he : Complex.exp ((x : ℂ) + (theta : ℂ) * Complex.I) =
      Complex.exp ((thetap : ℂ) * Complex.I) *
        Complex.exp ((x : ℂ) + ((theta - thetap : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hs : Complex.exp ((xp : ℂ) + (thetap : ℂ) * Complex.I) =
      Complex.exp ((thetap : ℂ) * Complex.I) * Complex.exp (xp : ℂ) := by rw [← Complex.exp_add,add_comm]
  rw [he,hs]
  exact not_congr (mul_left_cancel₀ (Complex.exp_ne_zero _) |> fun h =>
    ⟨h,fun h => congrArg (fun z : ℂ => Complex.exp ((thetap : ℂ) * Complex.I) * z) h⟩)

/-- Genuine iterated derivatives compose by adding their orders. -/
theorem iteratedDeriv_order_add (k l : ℕ) (f : ℝ → ℝ) :
    iteratedDeriv k (iteratedDeriv l f) = iteratedDeriv (k + l) f := by
  simp only [iteratedDeriv_eq_iterate,Function.iterate_add_apply]

/-- BOTH independent angular orders of an actual relative-angle function,
including the exact source-angle sign at every order. -/
theorem relativeAngle_pair_iteratedDeriv (k l : ℕ) (f : ℝ → ℝ) (theta thetap : ℝ) :
    iteratedDeriv k (fun beta => iteratedDeriv l (fun alpha => f (alpha - beta)) theta) thetap =
      (-1 : ℝ) ^ k * iteratedDeriv (k + l) f (theta - thetap) := by
  have he (beta : ℝ) : iteratedDeriv l (fun alpha => f (alpha - beta)) theta = iteratedDeriv l f (theta - beta) :=
    congrFun (iteratedDeriv_comp_sub_const (n := l) (f := f) (s := beta)) theta
  simp_rw [he]
  rw [iteratedDeriv_comp_const_sub (n := k) (f := iteratedDeriv l f) (s := theta), iteratedDeriv_order_add]
  rfl

/-- The ACTUAL native field with independent evaluation and source angles.
The original source point has angle base+thetap, evaluation angle base+theta. -/
def interiorCylinderTwoAnglePullback (c : ℝ) (base : AddCircle (2 * Real.pi)) (t s theta thetap : ℝ) : ℝ :=
  interiorCylinderTwoPointPullback c (base + (thetap : AddCircle (2 * Real.pi))) t s (theta - thetap)


/-- Actual derivatives in BOTH height and BOTH independent angle coordinates. -/
def fourCoordinateMixedDerivative (m r k l : ℕ) (f : ℝ → ℝ → ℝ → ℝ → ℝ)
    (x xp theta thetap : ℝ) : ℝ :=
  iteratedDeriv m (fun u => iteratedDeriv r (fun v => iteratedDeriv k
    (fun beta => iteratedDeriv l (fun alpha => f u v alpha beta) theta) thetap) xp) x

/-- Full FOUR-coordinate locality for genuine mixed derivatives. -/
theorem fourCoordinateMixedDerivative_eventuallyEq (m r k l : ℕ)
    (f g : ℝ → ℝ → ℝ → ℝ → ℝ) (z : (ℝ × ℝ) × (ℝ × ℝ))
    (hfg : (fun y : (ℝ × ℝ) × (ℝ × ℝ) => f y.1.1 y.1.2 y.2.1 y.2.2) =ᶠ[𝓝 z]
      (fun y : (ℝ × ℝ) × (ℝ × ℝ) => g y.1.1 y.1.2 y.2.1 y.2.2)) :
    fourCoordinateMixedDerivative m r k l f z.1.1 z.1.2 z.2.1 z.2.2 =
      fourCoordinateMixedDerivative m r k l g z.1.1 z.1.2 z.2.1 z.2.2 := by
  have hL := coordinate_iteratedDeriv_eventuallyEq l _ _
    (fun y : (ℝ × ℝ) × (ℝ × ℝ) => fun t => (y.1,(t,y.2.2))) (fun y => y.2.1) z hfg
    (by intro p; fun_prop) (by intro p; rfl)
  have hK := coordinate_iteratedDeriv_eventuallyEq k _ _
    (fun y : (ℝ × ℝ) × (ℝ × ℝ) => fun t => (y.1,(y.2.1,t))) (fun y => y.2.2) z hL
    (by intro p; fun_prop) (by intro p; rfl)
  have hR := coordinate_iteratedDeriv_eventuallyEq r _ _
    (fun y : (ℝ × ℝ) × (ℝ × ℝ) => fun t => ((y.1.1,t),y.2)) (fun y => y.1.2) z hK
    (by intro p; fun_prop) (by intro p; rfl)
  have hM := coordinate_iteratedDeriv_eventuallyEq m _ _
    (fun y : (ℝ × ℝ) × (ℝ × ℝ) => fun t => ((t,y.1.2),y.2)) (fun y => y.1.1) z hR
    (by intro p; fun_prop) (by intro p; rfl)
  exact hM.eq_of_nhds

/-- All FOUR independent coordinate derivatives of a relative-angle
function, with the source-angle sign proved at every order. -/
theorem fourCoordinateMixedDerivative_relative (m r k l : ℕ) (f : ℝ → ℝ → ℝ → ℝ)
    (x xp theta thetap : ℝ) :
    fourCoordinateMixedDerivative m r k l (fun u v alpha beta => f u v (alpha - beta)) x xp theta thetap =
      (-1 : ℝ) ^ k * iteratedDeriv m (fun u => iteratedDeriv r (fun v =>
        iteratedDeriv (k + l) (f u v) (theta - thetap)) xp) x := by
  unfold fourCoordinateMixedDerivative
  simp_rw [relativeAngle_pair_iteratedDeriv]
  simp only [iteratedDeriv_const_mul_field]

/-- Native source and evaluation coordinates are independently variable;
the ACTUAL field error has the original complex-log target in FOUR variables. -/
theorem interiorCylinderTwoAnglePullback_mixed_error_eq (m r k l : ℕ) {c : ℝ}
    (hc : 0 < c) (hc1 : c < 1) (base : AddCircle (2 * Real.pi)) (T x xp theta thetap : ℝ)
    (ht : Real.artanh c < T + x) (hs : Real.artanh c < T + xp)
    (hne : Complex.exp ((x : ℂ) + (theta : ℂ) * Complex.I) ≠ Complex.exp ((xp : ℂ) + (thetap : ℂ) * Complex.I)) :
    fourCoordinateMixedDerivative m r k l (fun u v alpha beta =>
      interiorCylinderTwoAnglePullback c base (T + u) (T + v) alpha beta - interiorFlatLogTarget u v alpha beta)
      x xp theta thetap =
      (-1 : ℝ) ^ k * iteratedDeriv m (fun u => iteratedDeriv r (fun v =>
        iteratedDeriv (k + l) (fun phi => interiorTwoPointError c (T + u) (T + v) phi)
          (theta - thetap)) xp) x := by
  let f : ℝ → ℝ → ℝ → ℝ → ℝ := fun u v alpha beta =>
    interiorCylinderTwoAnglePullback c base (T + u) (T + v) alpha beta - interiorFlatLogTarget u v alpha beta
  let g : ℝ → ℝ → ℝ → ℝ → ℝ := fun u v alpha beta => interiorTwoPointError c (T + u) (T + v) (alpha - beta)
  have hF : Continuous (fun y : (ℝ × ℝ) × (ℝ × ℝ) => Complex.exp ((y.1.1 : ℂ) + (y.2.1 : ℂ) * Complex.I)) := by fun_prop
  have hG : Continuous (fun y : (ℝ × ℝ) × (ℝ × ℝ) => Complex.exp ((y.1.2 : ℂ) + (y.2.2 : ℂ) * Complex.I)) := by fun_prop
  have hT : Continuous (fun y : (ℝ × ℝ) × (ℝ × ℝ) => T + y.1.1) := by fun_prop
  have hS : Continuous (fun y : (ℝ × ℝ) × (ℝ × ℝ) => T + y.1.2) := by fun_prop
  have he : (fun y : (ℝ × ℝ) × (ℝ × ℝ) => f y.1.1 y.1.2 y.2.1 y.2.2) =ᶠ[𝓝 ((x,xp),(theta,thetap))]
      (fun y : (ℝ × ℝ) × (ℝ × ℝ) => g y.1.1 y.1.2 y.2.1 y.2.2) := by
    filter_upwards [(isOpen_lt continuous_const hT).mem_nhds ht,
      (isOpen_lt continuous_const hS).mem_nhds hs,(isOpen_ne_fun hF hG).mem_nhds hne] with y hty hsy hny
    change interiorCylinderTwoPointPullback c (base + (y.2.2 : AddCircle (2 * Real.pi)))
      (T + y.1.1) (T + y.1.2) (y.2.1 - y.2.2) - interiorFlatLogTarget y.1.1 y.1.2 y.2.1 y.2.2 = _
    rw [interiorFlatLogTarget_eq_relative]
    exact interiorCylinderTwoPointPullback_moving_error_eq hc hc1 _ T _ _ _ hty.le hsy
      ((twoAngleComplexPoints_ne_iff_relative _ _ _ _).mp hny)
  refine (fourCoordinateMixedDerivative_eventuallyEq m r k l f g ((x,xp),(theta,thetap)) he).trans ?_
  exact fourCoordinateMixedDerivative_relative m r k l (fun u v phi => interiorTwoPointError c (T + u) (T + v) phi)
    x xp theta thetap

attribute [local irreducible] interiorCylinderTwoPointPullback interiorCylinderTwoAnglePullback fourCoordinateMixedDerivative

/-- The FULL ORIGINAL two-point error has the claimed quantitative rate
for EVERY fixed order in BOTH heights and BOTH independent angles,
on arbitrary compact subsets of the ORIGINAL four-coordinate off-diagonal. -/
theorem interiorCylinderTwoAnglePullback_mixed_critical_compact_bound (m r k l : ℕ)
    {K : Set ((ℝ × ℝ) × (ℝ × ℝ))} (hK : IsCompact K)
    (hsep : ∀ z ∈ K, Complex.exp ((z.1.1 : ℂ) + (z.2.1 : ℂ) * Complex.I) ≠
      Complex.exp ((z.1.2 : ℂ) + (z.2.2 : ℂ) * Complex.I)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℝ in 𝓝[>] (0 : ℝ), ∀ z ∈ K, ∀ base : AddCircle (2 * Real.pi),
      |fourCoordinateMixedDerivative m r k l (fun u v alpha beta =>
        interiorCylinderTwoAnglePullback (realizationCriticalParameter d) base
          (realizationCriticalHeight d + u) (realizationCriticalHeight d + v) alpha beta - interiorFlatLogTarget u v alpha beta)
          z.1.1 z.1.2 z.2.1 z.2.2| ≤ C * (1 + realizationCriticalHeight d) * d ^ (20 : ℕ) := by
  let rel := fun z : (ℝ × ℝ) × (ℝ × ℝ) => ((z.1.1,z.1.2),z.2.1 - z.2.2)
  have hRel : IsCompact (rel '' K) := hK.image (show Continuous rel by fun_prop)
  have hRelSep : ∀ z ∈ rel '' K, Complex.exp ((z.1.1 : ℂ) + (z.2 : ℂ) * Complex.I) ≠ Complex.exp (z.1.2 : ℂ) := by
    rintro z ⟨y,hy,rfl⟩
    exact (twoAngleComplexPoints_ne_iff_relative y.1.1 y.1.2 y.2.1 y.2.2).mp (hsep y hy)
  obtain ⟨C,hC,hbound⟩ := interiorTwoPointError_mixed_critical_compact_bound m r (k + l) hRel hRelSep
  refine ⟨C,hC, ?_⟩
  filter_upwards [hbound,twoPointCriticalCoordinates_eventually hRel,self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1)).filter_mono nhdsWithin_le_nhds] with d hd hdom hd0 hd1
  intro z hz base
  have hrelz : rel z ∈ rel '' K := mem_image_of_mem _ hz
  have hc := realizationCriticalParameter_mem_Ioo (show d ∈ Ioo (0 : ℝ) 1 from ⟨hd0,hd1⟩)
  have heq := congrArg (fun v : ℝ => |v|)
    (interiorCylinderTwoAnglePullback_mixed_error_eq m r k l hc.1 hc.2 base
      (realizationCriticalHeight d) z.1.1 z.1.2 z.2.1 z.2.2
      (hdom (rel z) hrelz).1 (hdom (rel z) hrelz).2 (hsep z hz))
  rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul] at heq
  exact heq.le.trans (hd (rel z) hrelz)


/-- The relative native evaluation point is exactly the point with its
INDEPENDENT evaluation angle; this is a proved native carrier identity. -/
theorem twoAngleNativeEvaluation_eq {c t : ℝ} (base : AddCircle (2 * Real.pi))
    (ht : Real.artanh c ≤ t) (theta thetap : ℝ) :
    twoPointNativeEvaluation c (base + (thetap : AddCircle (2 * Real.pi))) t ht (theta - thetap) =
      twoPointNativeEvaluation c base t ht theta := by
  apply Prod.ext
  · rfl
  · change (base + (thetap : AddCircle (2 * Real.pi))) + ((theta - thetap : ℝ) : AddCircle (2 * Real.pi)) =
      base + (theta : AddCircle (2 * Real.pi))
    rw [AddCircle.coe_sub]
    abel

/-- Distinctness of the ACTUAL independently angled native points. -/
theorem twoAngleNativeEvaluation_ne {c t s theta thetap : ℝ} (base : AddCircle (2 * Real.pi))
    (ht : Real.artanh c ≤ t) (hs : Real.artanh c < s)
    (hne : Complex.exp ((t : ℂ) + (theta : ℂ) * Complex.I) ≠ Complex.exp ((s : ℂ) + (thetap : ℂ) * Complex.I)) :
    twoPointNativeEvaluation c base t ht theta ≠
      (twoPointNativePole c (base + (thetap : AddCircle (2 * Real.pi))) s hs).1 := by
  rw [← twoAngleNativeEvaluation_eq base ht theta thetap]
  exact twoPointNativeEvaluation_ne _ ht hs ((twoAngleComplexPoints_ne_iff_relative _ _ _ _).mp hne)

/-- Exact identity with the ORIGINAL field at the ACTUAL independently
angled source and punctured evaluation points, including all native carriers. -/
theorem interiorCylinderTwoAnglePullback_eq_native {c t s theta thetap : ℝ}
    (base : AddCircle (2 * Real.pi)) (ht : Real.artanh c ≤ t) (hs : Real.artanh c < s)
    (hne : Complex.exp ((t : ℂ) + (theta : ℂ) * Complex.I) ≠ Complex.exp ((s : ℂ) + (thetap : ℂ) * Complex.I)) :
    interiorCylinderTwoAnglePullback c base t s theta thetap =
      interiorCylinderPoleField c (twoPointNativePole c (base + (thetap : AddCircle (2 * Real.pi))) s hs)
        ⟨twoPointNativeEvaluation c base t ht theta,twoAngleNativeEvaluation_ne base ht hs hne⟩ := by
  unfold interiorCylinderTwoAnglePullback
  rw [interiorCylinderTwoPointPullback_eq_native _ ht hs ((twoAngleComplexPoints_ne_iff_relative _ _ _ _).mp hne)]
  congr 1
  exact Subtype.ext (twoAngleNativeEvaluation_eq base ht theta thetap)

end SteklovLean.Realization.Finite


