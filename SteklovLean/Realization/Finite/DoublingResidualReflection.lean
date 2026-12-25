module

public import SteklovLean.Realization.Finite.BoundaryOddForce
public import SteklovLean.Realization.Finite.DoublingFieldReflection
public import SteklovLean.Realization.Finite.GreenRegularizedModeC1

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology ComplexConjugate
namespace SteklovLean.Realization.Finite
open FraserSargentProperEmbedding (HalfCylinder)
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 300000

/-- Evenness of the ORIGINAL logarithmic correction in its angular variable. -/
theorem logarithmicPoleCorrection_angular_even (h phi : ℝ) :
    logarithmicPoleCorrection (h,-phi) = logarithmicPoleCorrection (h,phi) := by
  have he : localLogDisplacement (h,-phi) = conj (localLogDisplacement (h,phi)) := by
    simp [localLogDisplacement]
  unfold logarithmicPoleCorrection
  rw [he,exponentialLogCorrection_conj]

/-- Evenness of the ORIGINAL damped logarithm, including zero damping. -/
theorem dampedLogKernel_angular_even (h phi : ℝ) :
    dampedLogKernel h (-phi) = dampedLogKernel h phi := by
  have he : (((-phi : ℝ) : ℂ)*Complex.I) = conj ((phi : ℂ)*Complex.I) := by simp
  have hz : (1 : ℂ)-(Real.exp (-h) : ℂ)*conj (Complex.exp ((phi : ℂ)*Complex.I)) =
      conj ((1 : ℂ)-(Real.exp (-h) : ℂ)*Complex.exp ((phi : ℂ)*Complex.I)) := by
    simp only [map_sub,map_one,map_mul,Complex.conj_ofReal]
  unfold dampedLogKernel
  rw [he,Complex.exp_conj,hz,Complex.norm_conj]

/-- The actual ORIGINAL own regular lift is even in angle, from its actual
mean, reflected logarithm, full remainder and original correction. -/
theorem interiorPoleRegularPartLift_angular_even (c s t phi : ℝ) :
    interiorPoleRegularPartLift c s (t,-phi) = interiorPoleRegularPartLift c s (t,phi) := by
  unfold interiorPoleRegularPartLift
  rw [dampedLogKernel_angular_even,greenPositiveRemainderSum_even,logarithmicPoleCorrection_angular_even]

/-- Angular reversal negates the ODD projection, even for traces with cusps. -/
theorem poleOddPart_comp_neg (f : ℝ → ℝ) :
    poleOddPart (fun phi => f (-phi)) = (fun phi => -poleOddPart f phi) := by
  funext phi
  simp only [poleOddPart,neg_neg]
  ring

/-- Genuine local equality of traces transfers to their local odd parts;
BOTH evaluations phi and -phi remain in the actual source neighborhood. -/
theorem poleOddPart_eventuallyEq {f g : ℝ → ℝ} (h : f =ᶠ[𝓝 (0 : ℝ)] g) :
    poleOddPart f =ᶠ[𝓝 (0 : ℝ)] poleOddPart g := by
  have hn : Tendsto (fun phi : ℝ => -phi) (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ)) := by
    simpa only [neg_zero] using continuous_neg.tendsto (0 : ℝ)
  filter_upwards [h,h.comp_tendsto hn] with phi hp hm
  change f (-phi) = g (-phi) at hm
  simp only [poleOddPart,hp,hm]

variable {c : ℝ} {gamma b : ℕ} [NeZero gamma] [NeZero b]

/-- ENTIRE native full regular lifts transform by angular reversal on their
original local charts. Source own logarithmic subtraction is preserved. -/
theorem finiteDoublingFullRegularLift_reflection (d : ℝ)
    (A : FiniteDoublingData c (ZMod gamma) (ZMod b)) (href : FiniteDoublingDataReflected A)
    (i : ZMod gamma) (t phi : ℝ) (hphi : phi ∈ Ioo (-Real.pi) Real.pi) :
    finiteDoublingFullRegularLift d A (-i) t (-phi) = finiteDoublingFullRegularLift d A i t phi := by
  classical
  by_cases ht : Real.artanh c ≤ t
  · have hp : A.fullPole (-i) = interiorPoleAngularReflection (A.fullPole i) := Subtype.ext (href.2.2.1 i)
    have hs0 := congrArg (fun q : HalfCylinder (Real.artanh c) => (q.1 : ℝ)) (href.2.2.1 i)
    have hs : (((A.fullPole (-i)).1.1 : ℝ)) = ((A.fullPole i).1.1 : ℝ) := by
      simpa only [cylinderAngularReflection] using hs0
    have ha : (A.fullPole (-i)).1.2 = -(A.fullPole i).1.2 := congrArg Prod.snd (href.2.2.1 i)
    let q : HalfCylinder (Real.artanh c) := (⟨t,ht⟩,(A.fullPole i).1.2+(phi : AddCircle (2*Real.pi)))
    let q' : HalfCylinder (Real.artanh c) := (⟨t,ht⟩,(A.fullPole (-i)).1.2+((-phi : ℝ) : AddCircle (2*Real.pi)))
    have hqr : q' = cylinderAngularReflection q := by
      apply Prod.ext
      · rfl
      · change (A.fullPole (-i)).1.2+((-phi : ℝ) : AddCircle (2*Real.pi)) = -((A.fullPole i).1.2+(phi : AddCircle (2*Real.pi)))
        rw [ha,AddCircle.coe_neg]
        abel
    have hN : normalizedFiniteDoublingField d A q' = normalizedFiniteDoublingField d A q := by
      rw [hqr,normalizedFiniteDoublingField_reflection d A href]
    have hI : interiorCylinderPoleFieldExtension c (A.fullPole (-i)) q' = interiorCylinderPoleFieldExtension c (A.fullPole i) q := by
      rw [hqr,hp,interiorCylinderPoleFieldExtension_reflection]
    have hm : -Real.pi < -phi ∧ -phi ≤ Real.pi := by constructor <;> linarith [hphi.1,hphi.2]
    have hR : interiorCylinderPoleRegularPart c (A.fullPole (-i)) q' = interiorCylinderPoleRegularPart c (A.fullPole i) q := by
      rw [interiorCylinderPoleRegularPart_native_angle_lift c (A.fullPole (-i)) ⟨t,ht⟩ hm,
        interiorCylinderPoleRegularPart_native_angle_lift c (A.fullPole i) ⟨t,ht⟩ ⟨hphi.1,hphi.2.le⟩,
        hs,interiorPoleRegularPartLift_angular_even]
    rw [finiteDoublingFullRegularLift,dite_eq_left ht,finiteDoublingFullRegularLift,dite_eq_left ht]
    change finiteDoublingFullRegularPart d A (-i) q' = finiteDoublingFullRegularPart d A i q
    unfold finiteDoublingFullRegularPart
    rw [hN,href.1 i,hI,hR]
  · simp only [finiteDoublingFullRegularLift,dite_eq_right ht]

/-- The literal ENTIRE boundary regular trace in its actual native chart. -/
def finiteDoublingBoundaryRegularTrace (d : ℝ)
    (A : FiniteDoublingData c (ZMod gamma) (ZMod b)) (j : ZMod b) (phi : ℝ) : ℝ :=
  finiteDoublingBoundaryRegularPart d A j
    (boundaryCylinderPoint c (A.boundaryAngle j+(phi : AddCircle (2*Real.pi))))

/-- Local boundary regular traces transform before taking their ODD parts;
the allowed even cusp is retained, never differentiated as a whole trace. -/
theorem finiteDoublingBoundaryRegularTrace_reflection (d : ℝ)
    (A : FiniteDoublingData c (ZMod gamma) (ZMod b)) (href : FiniteDoublingDataReflected A)
    (j : ZMod b) (phi : ℝ) (hphi : phi ∈ Ioo (-Real.pi) Real.pi) :
    finiteDoublingBoundaryRegularTrace d A (-j) (-phi) = finiteDoublingBoundaryRegularTrace d A j phi := by
  let q := boundaryCylinderPoint c (A.boundaryAngle j+(phi : AddCircle (2*Real.pi)))
  let q' := boundaryCylinderPoint c (A.boundaryAngle (-j)+((-phi : ℝ) : AddCircle (2*Real.pi)))
  have hqr : q' = cylinderAngularReflection q := by
    change boundaryCylinderPoint c (A.boundaryAngle (-j)+((-phi : ℝ) : AddCircle (2*Real.pi))) =
      boundaryCylinderPoint c (-(A.boundaryAngle j+(phi : AddCircle (2*Real.pi))))
    congr 1
    rw [href.2.2.2.1 j,AddCircle.coe_neg]
    abel
  have hN : normalizedFiniteDoublingField d A q' = normalizedFiniteDoublingField d A q := by
    rw [hqr,normalizedFiniteDoublingField_reflection d A href]
  have hP : boundaryCylinderPoleFieldExtension c (A.boundaryAngle (-j)) q' =
      boundaryCylinderPoleFieldExtension c (A.boundaryAngle j) q := by
    rw [hqr,href.2.2.2.1 j,boundaryCylinderPoleFieldExtension_reflection]
  have hm : -Real.pi < -phi ∧ -phi ≤ Real.pi := by constructor <;> linarith [hphi.1,hphi.2]
  have hR : boundaryCylinderPoleRegularPart c (A.boundaryAngle (-j)) q' =
      boundaryCylinderPoleRegularPart c (A.boundaryAngle j) q := by
    rw [boundaryCylinderPoleRegularPart_trace (A.boundaryAngle (-j)) hm,
      boundaryCylinderPoleRegularPart_trace (A.boundaryAngle j) ⟨hphi.1,hphi.2.le⟩,
      greenPositiveRemainderSum_even,logarithmicPoleCorrection_boundary_even]
  change finiteDoublingBoundaryRegularPart d A (-j) q' = finiteDoublingBoundaryRegularPart d A j q
  unfold finiteDoublingBoundaryRegularPart
  rw [hN,href.2.1 j,hP,hR]

/-- Reflected ORIGINAL full centres have the same physical height. -/
theorem reflectedDoubling_full_height (A : FiniteDoublingData c (ZMod gamma) (ZMod b))
    (href : FiniteDoublingDataReflected A) (i : ZMod gamma) :
    (((A.fullPole (-i)).1.1 : ℝ)) = ((A.fullPole i).1.1 : ℝ) := by
  have hs := congrArg (fun q : HalfCylinder (Real.artanh c) => (q.1 : ℝ)) (href.2.2.1 i)
  simpa only [cylinderAngularReflection] using hs

attribute [local irreducible] finiteDoublingFullRegularLift finiteDoublingFullRegularPart
  finiteDoublingBoundaryRegularPart

/-- ACTUAL original regular constants at reflected full poles are equal. -/
theorem finiteDoublingFullRegularValue_reflection (d : ℝ)
    (A : FiniteDoublingData c (ZMod gamma) (ZMod b)) (href : FiniteDoublingDataReflected A) (i : ZMod gamma) :
    finiteDoublingFullRegularPart d A (-i) (A.fullPole (-i)).1 = finiteDoublingFullRegularPart d A i (A.fullPole i).1 := by
  rw [← finiteDoublingFullRegularLift_at_source d A (-i),← finiteDoublingFullRegularLift_at_source d A i,
    reflectedDoubling_full_height A href i]
  simpa only [neg_zero] using finiteDoublingFullRegularLift_reflection d A href i (A.fullPole i).1.1 0
    (show (0 : ℝ) ∈ Ioo (-Real.pi) Real.pi from ⟨neg_neg_of_pos Real.pi_pos,Real.pi_pos⟩)

/-- Both scaled height families have the exact source reflection parity. -/
theorem finiteDoublingFullHeightResidual_reflection (varsigma d : ℝ)
    (A : FiniteDoublingData c (ZMod gamma) (ZMod b)) (href : FiniteDoublingDataReflected A) (i : ZMod gamma) :
    finiteDoublingFullHeightResidual varsigma d A (-i) = finiteDoublingFullHeightResidual varsigma d A i := by
  unfold finiteDoublingFullHeightResidual
  rw [finiteDoublingFullRegularValue_reflection d A href i,href.1 i,reflectedDoubling_full_height A href i]

theorem finiteDoublingBoundaryHeightResidual_reflection (varsigma d : ℝ)
    (A : FiniteDoublingData c (ZMod gamma) (ZMod b)) (href : FiniteDoublingDataReflected A) (j : ZMod b) :
    finiteDoublingBoundaryHeightResidual varsigma d A (-j) = finiteDoublingBoundaryHeightResidual varsigma d A j := by
  have he := finiteDoublingBoundaryRegularTrace_reflection d A href j 0
    (show (0 : ℝ) ∈ Ioo (-Real.pi) Real.pi from ⟨neg_neg_of_pos Real.pi_pos,Real.pi_pos⟩)
  simp only [finiteDoublingBoundaryRegularTrace,neg_zero,AddCircle.coe_zero,add_zero] at he
  unfold finiteDoublingBoundaryHeightResidual
  rw [he,href.2.1 j]

/-- The full radial force is EVEN under the original reflection. -/
theorem finiteDoublingFullRadialForce_reflection (d : ℝ)
    (A : FiniteDoublingData c (ZMod gamma) (ZMod b)) (href : FiniteDoublingDataReflected A) (i : ZMod gamma) :
    finiteDoublingFullRadialForce d A (-i) = finiteDoublingFullRadialForce d A i := by
  have he : (fun t : ℝ => finiteDoublingFullRegularLift d A (-i) t 0) =
      (fun t : ℝ => finiteDoublingFullRegularLift d A i t 0) := by
    funext t
    simpa only [neg_zero] using finiteDoublingFullRegularLift_reflection d A href i t 0
      (show (0 : ℝ) ∈ Ioo (-Real.pi) Real.pi from ⟨neg_neg_of_pos Real.pi_pos,Real.pi_pos⟩)
  unfold finiteDoublingFullRadialForce
  rw [he,href.1 i,reflectedDoubling_full_height A href i]

/-- The full angular force is ODD, transported through the ORIGINAL local
germ. Actual force derivative existence on source data was proved separately. -/
theorem finiteDoublingFullAngularForce_reflection (d : ℝ)
    (A : FiniteDoublingData c (ZMod gamma) (ZMod b)) (href : FiniteDoublingDataReflected A) (i : ZMod gamma) :
    finiteDoublingFullAngularForce d A (-i) = -finiteDoublingFullAngularForce d A i := by
  have he : (fun phi : ℝ => finiteDoublingFullRegularLift d A (-i) (A.fullPole (-i)).1.1 phi) =ᶠ[𝓝 (0 : ℝ)]
      (fun phi => finiteDoublingFullRegularLift d A i (A.fullPole i).1.1 (-phi)) := by
    filter_upwards [Ioo_mem_nhds (neg_neg_of_pos Real.pi_pos) Real.pi_pos] with phi hphi
    have hm : -phi ∈ Ioo (-Real.pi) Real.pi := by constructor <;> linarith [hphi.1,hphi.2]
    have hh := finiteDoublingFullRegularLift_reflection d A href i (A.fullPole i).1.1 (-phi) hm
    simpa only [neg_neg,reflectedDoubling_full_height A href i] using hh
  unfold finiteDoublingFullAngularForce
  rw [he.deriv_eq,deriv_comp_neg,neg_zero,href.1 i,neg_div]

/-- The original boundary force is ODD in the source-prescribed odd-trace
sense; the whole potentially cusped regular trace is not differentiated. -/
theorem finiteDoublingBoundaryForce_reflection (d : ℝ)
    (A : FiniteDoublingData c (ZMod gamma) (ZMod b)) (href : FiniteDoublingDataReflected A) (j : ZMod b) :
    finiteDoublingBoundaryForce d A (-j) = -finiteDoublingBoundaryForce d A j := by
  let F := finiteDoublingBoundaryRegularTrace d A
  have he : F (-j) =ᶠ[𝓝 (0 : ℝ)] (fun phi => F j (-phi)) := by
    filter_upwards [Ioo_mem_nhds (neg_neg_of_pos Real.pi_pos) Real.pi_pos] with phi hphi
    have hm : -phi ∈ Ioo (-Real.pi) Real.pi := by constructor <;> linarith [hphi.1,hphi.2]
    simpa only [neg_neg] using finiteDoublingBoundaryRegularTrace_reflection d A href j (-phi) hm
  have hodd : poleOddPart (F (-j)) =ᶠ[𝓝 (0 : ℝ)] (fun phi => -poleOddPart (F j) phi) := by
    have hh := poleOddPart_eventuallyEq he
    rwa [poleOddPart_comp_neg] at hh
  change deriv (poleOddPart (F (-j))) 0 / A.boundaryWeight (-j) =
    -(deriv (poleOddPart (F j)) 0 / A.boundaryWeight j)
  have hneg : deriv (fun phi : ℝ => -poleOddPart (F j) phi) 0 = -deriv (poleOddPart (F j)) 0 := by
    convert! (deriv.neg (f := poleOddPart (F j)) (x := (0 : ℝ))) using 1
  rw [hodd.deriv_eq,hneg,href.2.1 j,neg_div]


end SteklovLean.Realization.Finite


