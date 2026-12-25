module

public import SteklovLean.Realization.Finite.BoundaryLogarithmicFourierSeries

@[expose] public section

/-! Actual source-cylinder Fourier field and interior pole field. The
circle carrier is ℝ/(2πℤ), the previously constructed geometric cylinder
is reused, and evaluation domains exclude the actual pole. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Function
open scoped Topology
namespace SteklovLean.Realization.Finite
open FraserSargentProperEmbedding (HalfCylinder)

theorem angle_harmonic_cos_coe (φ : ℝ) (n : ℕ) :
    Real.Angle.cos (n • (φ : Real.Angle)) = Real.cos ((n : ℝ) * φ) := by
  rw [← Real.Angle.coe_nsmul, Real.Angle.cos_coe, nsmul_eq_mul]

theorem angle_coe_ne_zero_implies_phase_ne_one {φ : ℝ} (hφ : (φ : Real.Angle) ≠ 0) :
    Complex.exp ((φ : ℂ) * Complex.I) ≠ 1 := by
  intro he
  have hr := congrArg Complex.re he
  have hc : Real.Angle.cos (φ : Real.Angle) = Real.Angle.cos 0 := by
    simpa only [Complex.exp_ofReal_mul_I_re, Complex.one_re, Real.Angle.cos_coe,
      Real.Angle.cos_zero] using hr
  have ha := Real.Angle.cos_eq_iff_eq_or_eq_neg.mp hc
  exact hφ (by simpa only [neg_zero, or_self] using ha)

/-- The actual NATURALLY ORDERED sum of nonzero modes on the circle.
Evaluation at the singular point is excluded by field-domain subtypes. -/
def greenAngleNonzeroSum (c t s : ℝ) (φ : Real.Angle) : ℝ :=
  ∑'[SummationFilter.conditional ℕ] k : ℕ,
    2 * robinGreenCoefficient c (k + 1) t s * Real.Angle.cos ((k + 1) • φ)

theorem greenAngleNonzeroSum_coe (c t s φ : ℝ) :
    greenAngleNonzeroSum c t s (φ : Real.Angle) =
      ∑'[SummationFilter.conditional ℕ] k : ℕ,
        2 * robinGreenCoefficient c (k + 1) t s * Real.cos (((k + 1 : ℕ) : ℝ) * φ) := by
  apply tsum_congr
  intro k
  rw [angle_harmonic_cos_coe]

/-- Actual convergence at EVERY nonsingular physical circle point, not
just at chosen real angle representatives. -/
theorem greenAngleNonzeroSum_hasSum {c : ℝ} (hc : 0 < c) (hc1 : c < 1)
    {t s : ℝ} (ht : Real.artanh c ≤ t) (hs : Real.artanh c ≤ s)
    (φ : Real.Angle) (hregular : t ≠ s ∨ φ ≠ 0) :
    HasSum (fun k : ℕ => 2 * robinGreenCoefficient c (k + 1) t s *
      Real.Angle.cos ((k + 1) • φ)) (greenAngleNonzeroSum c t s φ)
      (SummationFilter.conditional ℕ) := by
  have hsum : Summable (fun k : ℕ => 2 * robinGreenCoefficient c (k + 1) t s *
      Real.Angle.cos ((k + 1) • φ)) (SummationFilter.conditional ℕ) := by
    induction φ using Real.Angle.induction_on with
    | h φ =>
      have hr : t ≠ s ∨ Complex.exp ((φ : ℂ) * Complex.I) ≠ 1 := by
        rcases hregular with h | h
        · exact Or.inl h
        · exact Or.inr (angle_coe_ne_zero_implies_phase_ne_one h)
      have he := greenFourier_nonzero_ordered_hasSum_log_decomposition hc hc1 ht hs φ hr
      have heq : (fun k : ℕ => 2 * robinGreenCoefficient c (k + 1) t s *
          Real.cos (((k + 1 : ℕ) : ℝ) * φ)) =
          (fun k : ℕ => 2 * robinGreenCoefficient c (k + 1) t s *
            Real.Angle.cos ((k + 1) • (φ : Real.Angle))) := by
        funext k
        rw [angle_harmonic_cos_coe]
      rw [heq] at he
      exact he.summable
  exact hsum.hasSum

/-- The real-coordinate logarithmic expression agrees with the ACTUAL
circle sum, so the latter does not depend on a representative choice. -/
theorem greenAngleNonzeroSum_coe_log_decomposition {c : ℝ} (hc : 0 < c) (hc1 : c < 1)
    {t s φ : ℝ} (ht : Real.artanh c ≤ t) (hs : Real.artanh c ≤ s)
    (hregular : t ≠ s ∨ (φ : Real.Angle) ≠ 0) :
    greenAngleNonzeroSum c t s (φ : Real.Angle) =
      dampedLogKernel |t - s| φ + dampedLogKernel (t + s - 2 * Real.artanh c) φ +
        2 * ∑' k : ℕ, greenFourierRemainder c (k + 1) t s *
          Real.cos (((k + 1 : ℕ) : ℝ) * φ) := by
  rw [greenAngleNonzeroSum_coe]
  apply HasSum.tsum_eq
  apply greenFourier_nonzero_ordered_hasSum_log_decomposition hc hc1 ht hs φ
  exact hregular.imp_right angle_coe_ne_zero_implies_phase_ne_one

/-- Distinct points of the ACTUAL geometric half-cylinder satisfy exactly
the radial-or-angular pole exclusion required by the ordered mode theorem. -/
theorem halfCylinder_ne_pole_separation {T : ℝ} (p q : HalfCylinder T) (h : q ≠ p) :
    (q.1 : ℝ) ≠ (p.1 : ℝ) ∨ (q.2 : Real.Angle) - (p.2 : Real.Angle) ≠ 0 := by
  by_cases hr : (q.1 : ℝ) = (p.1 : ℝ)
  · right
    intro ha
    apply h
    apply Prod.ext
    · exact Subtype.ext hr
    · exact sub_eq_zero.mp ha
  · exact Or.inl hr

/-- Source interior pole: a point of the SAME geometric cylinder with
strictly interior radial coordinate. -/
def InteriorCylinderPole (c : ℝ) :=
  {p : HalfCylinder (Real.artanh c) // Real.artanh c < (p.1 : ℝ)}


/-- The LITERAL source I_p, on the ACTUAL punctured physical cylinder.
The homogeneous zero-mode subtraction is retained with its exact sign. -/
def interiorCylinderPoleField (c : ℝ) (p : InteriorCylinderPole c)
    (q : {q : HalfCylinder (Real.artanh c) // q ≠ p.1}) : ℝ :=
  robinGreenCoefficient c 0 q.1.1 p.1.1 - radialW p.1.1 * upsilon c q.1.1 / criticality c +
    greenAngleNonzeroSum c q.1.1 p.1.1 ((q.1.2 : Real.Angle) - (p.1.2 : Real.Angle))


theorem cylinderGreenField_modes_hasSum {c : ℝ} (hc : 0 < c) (hc1 : c < 1)
    (p : HalfCylinder (Real.artanh c)) (q : {q : HalfCylinder (Real.artanh c) // q ≠ p}) :
    HasSum (fun k : ℕ => 2 * robinGreenCoefficient c (k + 1) q.1.1 p.1 *
      Real.Angle.cos ((k + 1) • ((q.1.2 : Real.Angle) - (p.2 : Real.Angle))))
      (greenAngleNonzeroSum c q.1.1 p.1 ((q.1.2 : Real.Angle) - (p.2 : Real.Angle)))
      (SummationFilter.conditional ℕ) :=
  greenAngleNonzeroSum_hasSum hc hc1 q.1.1.2 p.1.2 _ (halfCylinder_ne_pole_separation p q.1 q.2)


/-- The exact source coefficient at a boundary pole, including the
exceptional n=1 mode, is -y_n/ν_n. -/
theorem robinGreenCoefficient_boundaryPole_positive {c : ℝ} (hc : 0 < c) (hc1 : c < 1)
    {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : Real.artanh c ≤ t) :
    robinGreenCoefficient c n t (Real.artanh c) = -greenDecayingMode c n t / greenModeNu c n := by
  cases n with
  | zero => omega
  | succ n => cases n with
    | zero =>
      change greenFirstKernel c t (Real.artanh c) = -greenDecayingMode c 1 t / greenModeNu c 1
      rw [greenFirstKernel_right c ht, greenFirstRobin_boundary hc hc1]
      ring
    | succ n =>
      let N := n + 2
      let T := Real.artanh c
      have hN : 2 ≤ N := by dsimp [N]; omega
      have hU := greenRobinSolution_robin hc hc1 (by omega : 1 ≤ N)
      have hy := greenDecayingMode_robin hc hc1 N
      have hW := greenRobinSolution_wronskian c N T
      dsimp only [radialRobin] at hU hy
      have hprod : greenRobinSolution c N T * greenModeNu c N =
          2 * (N : ℝ) * ((N : ℝ) ^ 2 - 1) := by
        linear_combination -hW + greenRobinSolution c N T * hy - greenDecayingMode c N T * hU
      change greenHigherKernel c N t T = -greenDecayingMode c N t / greenModeNu c N
      rw [greenHigherKernel_right c N ht]
      apply (div_eq_div_iff (greenModeWronskian_ne_zero hN)
        (greenModeNu_pos hc (by omega : 1 ≤ N)).ne').mpr
      linear_combination -(greenDecayingMode c N t) * hprod

theorem robinGreenCoefficient_boundaryPole_zero {c : ℝ} (hc : 0 < c) (hc1 : c < 1)
    {t : ℝ} (ht : Real.artanh c ≤ t) :
    robinGreenCoefficient c 0 t (Real.artanh c) = radialW t / criticality c := by
  rw [robinGreenCoefficient_zero, greenZeroKernel_right c ht, upsilon_boundary hc hc1, one_mul]

/-- The actual boundary point of the SAME physical circle cylinder. -/
def boundaryCylinderPoint (c : ℝ) (ϑ : AddCircle (2 * Real.pi)) : HalfCylinder (Real.artanh c) :=
  (⟨Real.artanh c, by simp⟩, ϑ)

/-- The LITERAL source P_ϑ, with natural summation order and the actual
punctured boundary cylinder as its evaluation domain. -/
def boundaryCylinderPoleField (c : ℝ) (ϑ : AddCircle (2 * Real.pi))
    (q : {q : HalfCylinder (Real.artanh c) // q ≠ boundaryCylinderPoint c ϑ}) : ℝ :=
  radialW q.1.1 / (2 * criticality c) -
    ∑'[SummationFilter.conditional ℕ] k : ℕ,
      (greenDecayingMode c (k + 1) q.1.1 / greenModeNu c (k + 1)) *
        Real.Angle.cos ((k + 1) • ((q.1.2 : Real.Angle) - ϑ))

/-- The ACTUAL P_ϑ coefficient series converges at every point of its
punctured physical domain. Its value is derived from the boundary G sum. -/
theorem boundaryCylinderPoleField_modes_hasSum {c : ℝ} (hc : 0 < c) (hc1 : c < 1)
    (ϑ : AddCircle (2 * Real.pi))
    (q : {q : HalfCylinder (Real.artanh c) // q ≠ boundaryCylinderPoint c ϑ}) :
    HasSum (fun k : ℕ => (greenDecayingMode c (k + 1) q.1.1 / greenModeNu c (k + 1)) *
      Real.Angle.cos ((k + 1) • ((q.1.2 : Real.Angle) - ϑ)))
      ((-1 / 2 : ℝ) * greenAngleNonzeroSum c q.1.1 (Real.artanh c) ((q.1.2 : Real.Angle) - ϑ))
      (SummationFilter.conditional ℕ) := by
  have hg := cylinderGreenField_modes_hasSum hc hc1 (boundaryCylinderPoint c ϑ) q
  have hscaled := hg.mul_left (-1 / 2 : ℝ)
  have he : (fun k : ℕ => (-1 / 2 : ℝ) *
      (2 * robinGreenCoefficient c (k + 1) q.1.1 (Real.artanh c) *
        Real.Angle.cos ((k + 1) • ((q.1.2 : Real.Angle) - ϑ)))) =
      (fun k : ℕ => (greenDecayingMode c (k + 1) q.1.1 / greenModeNu c (k + 1)) *
        Real.Angle.cos ((k + 1) • ((q.1.2 : Real.Angle) - ϑ))) := by
    funext k
    rw [robinGreenCoefficient_boundaryPole_positive hc hc1 (by omega : 1 ≤ k + 1) q.1.1.2]
    ring
  change HasSum (fun k : ℕ => (-1 / 2 : ℝ) *
    (2 * robinGreenCoefficient c (k + 1) q.1.1 (Real.artanh c) *
      Real.Angle.cos ((k + 1) • ((q.1.2 : Real.Angle) - ϑ))))
    ((-1 / 2 : ℝ) * greenAngleNonzeroSum c q.1.1 (Real.artanh c)
      ((q.1.2 : Real.Angle) - ϑ)) (SummationFilter.conditional ℕ) at hscaled
  rwa [he] at hscaled


/-- The source homogeneous subtraction cancels the ENTIRE zero mode below
the pole. This is an exact field identity; rotational integration is separate. -/
theorem interiorCylinderPoleField_below_eq_nonzero_modes (c : ℝ) (p : InteriorCylinderPole c)
    (q : {q : HalfCylinder (Real.artanh c) // q ≠ p.1}) (ht : (q.1.1 : ℝ) ≤ p.1.1) :
    interiorCylinderPoleField c p q =
      greenAngleNonzeroSum c q.1.1 p.1.1 ((q.1.2 : Real.Angle) - (p.1.2 : Real.Angle)) := by
  change (greenZeroKernel c q.1.1 p.1.1 - radialW p.1.1 * upsilon c q.1.1 / criticality c) + _ = _
  rw [greenZeroKernel_subtracted_left c ht, zero_add]

/-- Above the pole the exact source linear zero-mode term is retained.
This is not yet a theorem about the actual rotational mean of the series. -/
theorem interiorCylinderPoleField_above_eq_zero_plus_modes {c : ℝ} (hd : criticality c ≠ 0)
    (p : InteriorCylinderPole c) (q : {q : HalfCylinder (Real.artanh c) // q ≠ p.1})
    (ht : (p.1.1 : ℝ) ≤ q.1.1) :
    interiorCylinderPoleField c p q =
      (radialW q.1.1 - radialW p.1.1 + ((q.1.1 : ℝ) - p.1.1) * radialW q.1.1 * radialW p.1.1) +
      greenAngleNonzeroSum c q.1.1 p.1.1 ((q.1.2 : Real.Angle) - (p.1.2 : Real.Angle)) := by
  change (greenZeroKernel c q.1.1 p.1.1 - radialW p.1.1 * upsilon c q.1.1 / criticality c) + _ = _
  rw [greenZeroKernel_subtracted_right hd ht]

end SteklovLean.Realization.Finite


