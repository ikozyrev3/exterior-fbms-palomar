module

public import SteklovLean.Realization.Finite.DoublingFieldRegularization

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology ComplexConjugate
namespace SteklovLean.Realization.Finite
open FraserSargentProperEmbedding (HalfCylinder)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 100000


/-- Actual odd projection is linear on arbitrary trace functions. -/
theorem poleOddPart_add (f g : ℝ → ℝ) :
    poleOddPart (fun t => f t+g t) = (fun t => poleOddPart f t+poleOddPart g t) := by
  funext t
  unfold poleOddPart
  ring

theorem poleOddPart_const_mul (a : ℝ) (f : ℝ → ℝ) :
    poleOddPart (fun t => a*f t) = (fun t => a*poleOddPart f t) := by
  funext t
  unfold poleOddPart
  ring

/-- When the entire trace IS differentiable, the source odd-part convention
agrees with its ordinary derivative; this requires actual differentiability. -/
theorem poleOddPart_hasDerivAt {f : ℝ → ℝ} {a : ℝ} (hf : HasDerivAt f a 0) :
    HasDerivAt (poleOddPart f) a 0 := by
  letI : NormedSpace ℝ ℝ := NormedField.toNormedSpace
  have hn : HasDerivAt (fun t : ℝ => f (-t)) (-a) 0 := by
    have hf' : HasDerivAt f a (-(0 : ℝ)) := by simpa using hf
    have h := hf'.hasFDerivAt.comp 0 (hasDerivAt_neg (0 : ℝ)).hasFDerivAt
    convert! h.hasDerivAt using 1 <;> simp
  have hd : HasDerivAt (poleOddPart f) ((a-(-a))/2) 0 := (hf.sub hn).div_const 2
  convert hd using 1 <;> ring

/-- The ORIGINAL divided-difference log correction is invariant under complex
conjugation, including its actual value at zero. -/
theorem exponentialLogCorrection_conj (z : ℂ) :
    exponentialLogCorrection (conj z) = exponentialLogCorrection z := by
  by_cases hz : z = 0
  · simp [hz]
  have hcz : conj z ≠ 0 := by simpa using hz
  have he : dslope Complex.exp 0 (conj z) = conj (dslope Complex.exp 0 z) := by
    rw [dslope_of_ne _ hcz,dslope_of_ne _ hz]
    simp [slope,Complex.exp_conj]
  unfold exponentialLogCorrection
  rw [he,Complex.norm_conj]

/-- Evenness of the actual flat logarithmic correction on the boundary line. -/
theorem logarithmicPoleCorrection_boundary_even (phi : ℝ) :
    logarithmicPoleCorrection (0,-phi) = logarithmicPoleCorrection (0,phi) := by
  have he : localLogDisplacement (0,-phi) = conj (localLogDisplacement (0,phi)) := by
    simp [localLogDisplacement]
  unfold logarithmicPoleCorrection
  rw [he,exponentialLogCorrection_conj]

/-- Original positive remainder is even, proved on its original summands. -/
theorem greenPositiveRemainderSum_even (c t s phi : ℝ) :
    greenPositiveRemainderSum c t s (-phi) = greenPositiveRemainderSum c t s phi := by
  unfold greenPositiveRemainderSum
  apply tsum_congr
  intro k
  simp only [mul_neg,Real.cos_neg]

/-- Native boundary self regular trace in the actual small real angle chart. -/
theorem boundaryCylinderPoleRegularPart_trace {c : ℝ} (v : AddCircle (2*Real.pi))
    {phi : ℝ} (hphi : -Real.pi < phi ∧ phi ≤ Real.pi) :
    boundaryCylinderPoleRegularPart c v (boundaryCylinderPoint c (v+(phi : AddCircle (2*Real.pi)))) =
      radialW (Real.artanh c)/(2*criticality c) + greenPositiveRemainderSum c (Real.artanh c) (Real.artanh c) phi +
        logarithmicPoleCorrection (0,phi) := by
  have ha : Real.Angle.toReal ((v+(phi : AddCircle (2*Real.pi)))-v) = phi := by
    rw [add_sub_cancel_left]
    exact Real.Angle.toReal_coe_eq_self_iff.mpr hphi
  simp only [boundaryCylinderPoleRegularPart,cylinderPoleCoordinates,boundaryCylinderPoint,sub_self,ha]

/-- The own boundary regular trace has an EXACTLY ZERO odd part on a
neighborhood, even though the WHOLE trace can have a Lipschitz cusp. -/
theorem boundaryCylinderPoleRegularPart_odd_eventually_zero {c : ℝ}
    (v : AddCircle (2*Real.pi)) :
    poleOddPart (fun phi : ℝ => boundaryCylinderPoleRegularPart c v
      (boundaryCylinderPoint c (v+(phi : AddCircle (2*Real.pi))))) =ᶠ[𝓝 (0 : ℝ)] (fun _ => 0) := by
  filter_upwards [Ioo_mem_nhds (neg_neg_of_pos Real.pi_pos) Real.pi_pos] with phi hphi
  have hp : -Real.pi < phi ∧ phi ≤ Real.pi := ⟨hphi.1,hphi.2.le⟩
  have hm : -Real.pi < -phi ∧ -phi ≤ Real.pi := by constructor <;> linarith [hphi.1,hphi.2]
  change (boundaryCylinderPoleRegularPart c v (boundaryCylinderPoint c (v+(phi : AddCircle (2*Real.pi)))) -
    boundaryCylinderPoleRegularPart c v (boundaryCylinderPoint c (v+((-phi : ℝ) : AddCircle (2*Real.pi)))))/2 = 0
  rw [boundaryCylinderPoleRegularPart_trace v hp,boundaryCylinderPoleRegularPart_trace v hm,
    greenPositiveRemainderSum_even,logarithmicPoleCorrection_boundary_even]
  ring

/-- The source angular self-force is GENUINELY differentiable and zero in
the specified odd-part sense, without differentiating the even cusp. -/
theorem boundaryCylinderPoleRegularPart_odd_hasDerivAt {c : ℝ}
    (v : AddCircle (2*Real.pi)) :
    HasDerivAt (poleOddPart (fun phi : ℝ => boundaryCylinderPoleRegularPart c v
      (boundaryCylinderPoint c (v+(phi : AddCircle (2*Real.pi)))))) 0 0 := by
  exact (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq
    (boundaryCylinderPoleRegularPart_odd_eventually_zero v)

/-- All OTHER source contributions to the boundary trace, on the original
native boundary curve. The own self field has been removed exactly. -/
def finiteDoublingBoundaryOtherTrace {c : ℝ} {I J : Type*} [Fintype I] [Fintype J]
    (d : ℝ) (A : FiniteDoublingData c I J) (j : J) (phi : ℝ) : ℝ := by
  classical
  let q := boundaryCylinderPoint c (A.boundaryAngle j+(phi : AddCircle (2*Real.pi)))
  exact A.background/d*upsilon c q.1 +
    ∑ j' ∈ Finset.univ.erase j, A.boundaryWeight j' * boundaryCylinderPoleFieldExtension c (A.boundaryAngle j') q +
    ∑ i, A.fullWeight i * interiorCylinderPoleFieldExtension c (A.fullPole i) q

/-- The entire boundary force germ loses its OWN even self trace exactly.
This uses the native original regular expression and all actual weights. -/
theorem finiteDoublingBoundaryRegularPart_odd_eq_others {c : ℝ} {I J : Type*}
    [Fintype I] [Fintype J] (d : ℝ) (A : FiniteDoublingData c I J) (j : J) :
    poleOddPart (fun phi : ℝ => finiteDoublingBoundaryRegularPart d A j
      (boundaryCylinderPoint c (A.boundaryAngle j+(phi : AddCircle (2*Real.pi))))) =ᶠ[𝓝 (0 : ℝ)]
        poleOddPart (finiteDoublingBoundaryOtherTrace d A j) := by
  classical
  have he : (fun phi : ℝ => finiteDoublingBoundaryRegularPart d A j
      (boundaryCylinderPoint c (A.boundaryAngle j+(phi : AddCircle (2*Real.pi))))) =
      (fun phi => finiteDoublingBoundaryOtherTrace d A j phi + A.boundaryWeight j *
        boundaryCylinderPoleRegularPart c (A.boundaryAngle j)
          (boundaryCylinderPoint c (A.boundaryAngle j+(phi : AddCircle (2*Real.pi))))) := by
    funext phi
    exact finiteDoublingBoundaryRegularPart_expansion d A j _
  rw [he,poleOddPart_add,poleOddPart_const_mul]
  filter_upwards [boundaryCylinderPoleRegularPart_odd_eventually_zero (c := c) (A.boundaryAngle j)] with phi hphi
  simp only [hphi,mul_zero,add_zero]


end SteklovLean.Realization.Finite


