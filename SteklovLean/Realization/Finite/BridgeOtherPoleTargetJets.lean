module

public import SteklovLean.Realization.Finite.BridgeOtherPoleUniformJets
public import SteklovLean.Realization.Finite.UniformGeometryInteriorPoleFamilyC1

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite

/-- Uniform positive-order target jets for a full pole at a fixed native
chord gap, with both heights in a bounded critical window. -/
theorem interiorPole_target_fixed_gap_uniform_jets (n : ℕ) (hn : 0 < n)
    (M κ : ℝ) (hM : 0 ≤ M) (hκ : 0 < κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℝ in 𝓝[>] 0,
      ∀ (base : AddCircle (2 * Real.pi)) (s : ℝ) (x : ℝ × ℝ),
        |x.1| ≤ M → |s| ≤ M →
        κ ≤ articlePoleNativeChordSeparation
          (finitePoleTargetSourceCoordinates (realizationCriticalHeight d + x.1)
            (realizationCriticalHeight d + s) x.2 base) →
        ‖iteratedFDeriv ℝ n (fun y : ℝ × ℝ =>
          interiorCylinderTwoAnglePullback (realizationCriticalParameter d) base
            (realizationCriticalHeight d + y.1) (realizationCriticalHeight d + s)
            (y.2 - Real.Angle.toReal (finitePoleCircleAngle base)) 0) x‖ ≤ C ∧
        ContDiffAt ℝ ∞ (fun y : ℝ × ℝ =>
          interiorCylinderTwoAnglePullback (realizationCriticalParameter d) base
            (realizationCriticalHeight d + y.1) (realizationCriticalHeight d + s)
            (y.2 - Real.Angle.toReal (finitePoleCircleAngle base)) 0) x := by
  let K : Set ArticleRelativePoleCoordinates :=
    ((Icc (-M) M) ×ˢ (Icc (-M) M)) ×ˢ Icc (-Real.pi) Real.pi
  have hK : IsCompact K := (isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc
  obtain ⟨C, hC, hbound⟩ := interiorPole_relative_fixed_gap_uniform_jets n hn M κ hM hκ
  let L : ℝ × ℝ →L[ℝ] ArticleRelativePoleCoordinates :=
    { toLinearMap :=
        { toFun := fun x => ((x.1, 0), x.2)
          map_add' := by intro x y; ext <;> simp
          map_smul' := by intro r x; ext <;> simp }
      cont := by fun_prop }
  let D := C * (‖L‖ ^ n + 1)
  have hD : 0 < D := by dsimp [D]; positivity
  have hfar := twoPointCriticalCoordinates_eventually_far hK
  have hparams := nonreflectedCriticalParameters_eventually
  refine ⟨D, hD, ?_⟩
  filter_upwards [hbound, hfar, hparams, self_mem_nhdsWithin, (eventually_lt_nhds (show (0 : ℝ) < 1 by norm_num)).filter_mono nhdsWithin_le_nhds] with d hboundD hfarD hparamD hdpos hdlt
  intro base s x hx hs hsep
  have hd : 0 < d := by simpa using hdpos
  have hdmem : d ∈ Ioo (0 : ℝ) 1 := ⟨hd, hdlt⟩
  let c := realizationCriticalParameter d
  let T := realizationCriticalHeight d
  have hc := realizationCriticalParameter_mem_Ioo hdmem
  have hcrit : criticality c ≠ 0 := by
    rw [realizationCriticalParameter_criticality (le_of_lt hdlt)]
    exact hd.ne'
  let alpha := Real.Angle.toReal ((x.2 : Real.Angle) - finitePoleCircleAngle base)
  let z : ArticleRelativePoleCoordinates := ((x.1, s), alpha)
  have hangle : ((alpha : ℝ) : Real.Angle) =
      (x.2 : Real.Angle) - finitePoleCircleAngle base := Real.Angle.coe_toReal _
  have halpha : |alpha| ≤ Real.pi := Real.Angle.abs_toReal_le_pi _
  have hzK : z ∈ K := ⟨⟨abs_le.mp hx, abs_le.mp hs⟩, abs_le.mp halpha⟩
  have hgapEq : articlePoleNativeChordSeparation (articleRelativePoleCoordinateMap z) =
      articlePoleNativeChordSeparation (finitePoleTargetSourceCoordinates (T+x.1) (T+s) x.2 base) := by
    calc
      _ = |x.1-s| + angleChord ((alpha : ℝ) : Real.Angle) := by
        simp [z, articlePoleNativeChordSeparation, articleRelativePoleCoordinateMap]
      _ = |x.1-s| + angleChord ((x.2 : Real.Angle) - finitePoleCircleAngle base) := by rw [hangle]
      _ = _ := by
        have ha : ((x.2 - Real.Angle.toReal (finitePoleCircleAngle base) : ℝ) : Real.Angle) =
            (x.2 : Real.Angle) - finitePoleCircleAngle base := by
          rw [Real.Angle.coe_sub, Real.Angle.coe_toReal]
        rw [← ha]
        simp only [articlePoleNativeChordSeparation, finitePoleTargetSourceCoordinates]
        have hr : x.1-s = (T+x.1)-(T+s) := by ring
        rw [hr]
  have hgap : κ ≤ articlePoleNativeChordSeparation (articleRelativePoleCoordinateMap z) := by
    rw [hgapEq]; exact hsep
  have hrelativeOff : z.1.1 ≠ z.1.2 ∨ ((z.2 : ℝ) : Real.Angle) ≠ 0 := by
    by_contra h
    push Not at h
    have hz0 : articlePoleNativeChordSeparation (articleRelativePoleCoordinateMap z) = 0 := by
      simp [articlePoleNativeChordSeparation, articleRelativePoleCoordinateMap, h.1, h.2, angleChord_zero]
    linarith
  have hrelExp := (cylinderComplexPoint_ne_iff_native_separation z.1.1 z.1.2 z.2).2 (by simpa [z] using hrelativeOff)
  have hdiag := (twoAngleComplexPoints_ne_iff_relative z.1.1 z.1.2 z.2 0).2 (by simpa using hrelExp)
  have hdiagMap : Complex.exp ((((articleRelativePoleCoordinateMap z).1.1 : ℝ) : ℂ) +
      (((articleRelativePoleCoordinateMap z).2.1 : ℝ) : ℂ) * Complex.I) ≠
      Complex.exp ((((articleRelativePoleCoordinateMap z).1.2 : ℝ) : ℂ) +
      (((articleRelativePoleCoordinateMap z).2.2 : ℝ) : ℂ) * Complex.I) := by
    simpa [articleRelativePoleCoordinateMap] using hdiag
  have hfarz := hfarD z hzK
  have hfullAt := interiorCylinderTwoAnglePullback_joint_contDiffAt hc.1 hc.2 hcrit base
    (articleRelativePoleCoordinateMap z) hfarz.1 hfarz.2 hdiagMap
  let single : ArticleRelativePoleCoordinates → ℝ := fun q =>
    interiorCylinderTwoAnglePullback c base (T+q.1.1) (T+q.1.2) q.2 0
  have hrelativeAt : ContDiffAt ℝ ∞ single z := by
    simpa [single, articleRelativePoleCoordinateMap, Function.comp_def] using
      hfullAt.comp z articleRelativePoleCoordinateMap.contDiff.contDiffAt
  let a : ArticleRelativePoleCoordinates := ((0,s), alpha-x.2)
  have hpoint : a + L x = z := by ext <;> simp [a, L, z, alpha, sub_eq_add_neg, add_comm]
  have hpull := affineLinearPullback_iteratedFDeriv_norm_bound_at L a n x (by rw [hpoint]; exact hrelativeAt)
  have hjet := hboundD base z hx hs halpha hgap
  have heq : (fun y : ℝ × ℝ => single (a + L y)) =
      (fun y => interiorCylinderTwoAnglePullback c base (T+y.1) (T+s)
        (y.2 - Real.Angle.toReal (finitePoleCircleAngle base)) 0) := by
    funext y
    dsimp [single, a, L]
    unfold interiorCylinderTwoAnglePullback
    rw [sub_zero, sub_zero]
    simp only [AddCircle.coe_zero, add_zero, zero_add]
    apply interiorCylinderTwoPointPullback_eq_of_same_native_target
      (α := (y.2 : AddCircle (2 * Real.pi)))
    · have hc' : base + (alpha : AddCircle (2*Real.pi)) = (x.2 : AddCircle (2*Real.pi)) := by
        change finitePoleCircleAngle base + (alpha : Real.Angle) = _
        rw [hangle]; abel
      simp only [AddCircle.coe_add, AddCircle.coe_sub]
      rw [show base + ((alpha : AddCircle (2*Real.pi)) - (x.2 : AddCircle (2*Real.pi)) + (y.2 : AddCircle (2*Real.pi))) =
          (base + (alpha : AddCircle (2*Real.pi))) - (x.2 : AddCircle (2*Real.pi)) + (y.2 : AddCircle (2*Real.pi)) by abel, hc']
      abel
    · let beta := Real.Angle.toReal (finitePoleCircleAngle base)
      have hb : (beta : AddCircle (2*Real.pi)) = base := Real.Angle.coe_toReal _
      have hshift : beta + (y.2 - beta) = y.2 := by ring
      have hcast : ((beta + (y.2 - beta) : ℝ) : AddCircle (2*Real.pi)) =
          (y.2 : AddCircle (2*Real.pi)) := congrArg
            (fun r : ℝ => (r : AddCircle (2*Real.pi))) hshift
      calc
        base + ((y.2 - beta : ℝ) : AddCircle (2*Real.pi)) =
            (beta : AddCircle (2*Real.pi)) + ((y.2-beta : ℝ) : AddCircle (2*Real.pi)) := by rw [hb]
        _ = (y.2 : AddCircle (2*Real.pi)) := by simpa only [AddCircle.coe_add] using hcast
  have hsmooth : ContDiffAt ℝ ∞ (fun y : ℝ × ℝ => single (a + L y)) x := by
    exact (show ContDiffAt ℝ ∞ single (a + L x) from by rw [hpoint]; exact hrelativeAt).comp x
      (show ContDiffAt ℝ ∞ (fun y : ℝ × ℝ => a + L y) x by fun_prop)
  rw [heq] at hpull hsmooth
  refine ⟨?_, hsmooth⟩
  calc
    _ ≤ ‖iteratedFDeriv ℝ n single (a + L x)‖ * ‖L‖^n := hpull
    _ ≤ C * ‖L‖^n := by rw [hpoint]; exact mul_le_mul_of_nonneg_right hjet (pow_nonneg (norm_nonneg L) n)
    _ ≤ D := by dsimp [D]; nlinarith [pow_nonneg (norm_nonneg L) n]

end SteklovLean.Realization.Finite


