module

public import SteklovLean.Realization.Finite.ForceBallBranch

@[expose] public section

/-! The waist scale at zero force, which the article fixes for the whole force ball,
and the finite data normalized by it. The doubling field, the forces and the physical
waists do not change; only the scale factored out of the weights does. -/
noncomputable section
open Set Filter Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SteklovLean.Realization.Finite
open FraserSargentProperEmbedding (HalfCylinder)

/-- All weights and the background multiplied by one factor. -/
def FiniteDoublingData.rescale {c : ℝ} {I J : Type*} (A : FiniteDoublingData c I J) (l : ℝ) :
    FiniteDoublingData c I J where
  fullPole := A.fullPole
  boundaryAngle := A.boundaryAngle
  fullWeight i := l * A.fullWeight i
  boundaryWeight j := l * A.boundaryWeight j
  background := l * A.background

section
variable {c : ℝ} {I J : Type*} [Fintype I] [Fintype J] (A : FiniteDoublingData c I J) (d l : ℝ)

theorem normalizedField_rescale (q : HalfCylinder (Real.artanh c)) :
    normalizedFiniteDoublingField d (A.rescale l) q = l * normalizedFiniteDoublingField d A q := by
  simp only [normalizedFiniteDoublingField,FiniteDoublingData.rescale,mul_add,Finset.mul_sum]
  congr 1
  · congr 1
    · ring
    · exact Finset.sum_congr rfl fun j _ => by ring
  · exact Finset.sum_congr rfl fun i _ => by ring

theorem finiteDoublingField_rescale {s t : ℝ} (hs : s ≠ 0) :
    finiteDoublingField s d (A.rescale (t/s)) = finiteDoublingField t d A := by
  funext q
  rw [finiteDoublingField,normalizedField_rescale,finiteDoublingField,← mul_assoc,mul_div_cancel₀ _ hs]

theorem fullRegularPart_rescale (i : I) (q : HalfCylinder (Real.artanh c)) :
    finiteDoublingFullRegularPart d (A.rescale l) i q = l * finiteDoublingFullRegularPart d A i q := by
  unfold finiteDoublingFullRegularPart
  rw [normalizedField_rescale]
  simp only [FiniteDoublingData.rescale]
  ring

theorem boundaryRegularPart_rescale (j : J) (q : HalfCylinder (Real.artanh c)) :
    finiteDoublingBoundaryRegularPart d (A.rescale l) j q =
      l * finiteDoublingBoundaryRegularPart d A j q := by
  unfold finiteDoublingBoundaryRegularPart
  rw [normalizedField_rescale]
  simp only [FiniteDoublingData.rescale]
  ring

theorem fullRegularLift_rescale (i : I) (t φ : ℝ) :
    finiteDoublingFullRegularLift d (A.rescale l) i t φ = l * finiteDoublingFullRegularLift d A i t φ := by
  unfold finiteDoublingFullRegularLift
  split_ifs
  · exact fullRegularPart_rescale A d l i _
  · simp

variable {l}

theorem fullRadialForce_rescale (hl : l ≠ 0) (i : I) :
    finiteDoublingFullRadialForce d (A.rescale l) i = finiteDoublingFullRadialForce d A i := by
  unfold finiteDoublingFullRadialForce
  simp only [fullRegularLift_rescale,deriv_const_mul_field]
  simp only [FiniteDoublingData.rescale]
  rw [mul_div_mul_left _ _ hl]

theorem fullAngularForce_rescale (hl : l ≠ 0) (i : I) :
    finiteDoublingFullAngularForce d (A.rescale l) i = finiteDoublingFullAngularForce d A i := by
  unfold finiteDoublingFullAngularForce
  simp only [fullRegularLift_rescale,deriv_const_mul_field]
  simp only [FiniteDoublingData.rescale]
  rw [mul_div_mul_left _ _ hl]

theorem boundaryForce_rescale (hl : l ≠ 0) (j : J) :
    finiteDoublingBoundaryForce d (A.rescale l) j = finiteDoublingBoundaryForce d A j := by
  have e : poleOddPart (fun φ : ℝ => finiteDoublingBoundaryRegularPart d (A.rescale l) j
      (boundaryCylinderPoint c ((A.rescale l).boundaryAngle j + (φ : AddCircle (2*Real.pi))))) =
      fun φ => l * poleOddPart (fun φ : ℝ => finiteDoublingBoundaryRegularPart d A j
        (boundaryCylinderPoint c (A.boundaryAngle j + (φ : AddCircle (2*Real.pi))))) φ := by
    funext φ
    unfold poleOddPart
    beta_reduce
    rw [boundaryRegularPart_rescale,boundaryRegularPart_rescale,← mul_sub,mul_div_assoc]
    rfl
  unfold finiteDoublingBoundaryForce
  rw [e,deriv_const_mul_field]
  simp only [FiniteDoublingData.rescale]
  rw [mul_div_mul_left _ _ hl]
end

namespace ForceBallField
variable (γ b : ℕ) [NeZero γ] [NeZero b]

/-- The selected branch depends on the force in a Lipschitz way. -/
theorem input_lipschitz :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ F G : IndependentDoublingForces γ b,
      ‖F‖ ≤ d^2 → ‖G‖ ≤ d^2 →
      |doublingVarsigma (input γ b (branchRadius γ b) d F) -
        doublingVarsigma (input γ b (branchRadius γ b) d G)| ≤ B*‖F-G‖ := by
  obtain ⟨r,δ,B,hr,_,hB,H⟩ := polygonDoublingNativeResidualChart_uniform_inverse_balls γ b
  obtain ⟨_,_,_,e,he,E⟩ := Classical.choose_spec (estimates γ b)
  refine ⟨B,hB,?_⟩
  filter_upwards [H,E,he.eventually_lt_const hr] with d h est small F G hF hG
  let u := fun F => polygonDoublingForceVariation γ b (branchRadius γ b) d F
  have sol (F : IndependentDoublingForces γ b) (hF : ‖F‖ ≤ d^2) :
      u F ∈ Metric.closedBall 0 r ∧
        polygonDoublingNativeResidualChart γ b d (u F) = polygonDoublingForceTarget γ b F := by
    obtain ⟨_,dev,z,hz,res,_⟩ := est F hF
    have nm : ‖u F‖ ≤ e d := by
      have e1 : input γ b (branchRadius γ b) d F - regularPolygonDoublingCoordinates γ b =
          doublingInputEmbedding γ b (u F) := by
        unfold input
        rw [polygonDoublingInputChart_eq_add]
        exact add_sub_cancel_left _ _
      have e2 : ‖doublingInputEmbedding γ b (u F)‖ = ‖u F‖ := rfl
      rw [← e2,← e1]
      exact dev
    have mem : u F ∈ Metric.closedBall 0 r := by
      rw [Metric.mem_closedBall,dist_zero_right]
      exact nm.trans small.le
    obtain ⟨⟨z',hz',e'⟩,_⟩ := h.1 _ mem
    have ez : z' = z := Subtype.ext (hz'.trans hz.symm)
    exact ⟨mem,e'.trans (ez ▸ res)⟩
  have lip := h.2.2.2 _ (sol F hF).1 _ (sol G hG).1
  rw [(sol F hF).2,(sol G hG).2,polygonDoublingForceTarget_norm_sub] at lip
  refine le_trans ?_ lip
  have e3 : doublingVarsigma (input γ b (branchRadius γ b) d F) -
      doublingVarsigma (input γ b (branchRadius γ b) d G) = (u F - u G).1 := by
    change (-doublingSourceGamma γ b+(u F).1) - (-doublingSourceGamma γ b+(u G).1) = (u F).1-(u G).1
    ring
  rw [e3]
  exact norm_fst_le (u F - u G)

/-- The article's scale `τ`: the waist scale at zero force. -/
def referenceWaist (d : ℝ) : ℝ := waist γ b (branchRadius γ b) d 0

theorem referenceWaist_pos (d : ℝ) : 0 < referenceWaist γ b d := finiteDoublingWaistScale_pos _ _

/-- The finite data at force `F`, normalized by the scale at zero force. -/
def referenceData (d : ℝ) (z : AdmissibleCriticalDoublingCoordinates γ b d) :
    FiniteDoublingData (realizationCriticalParameter d) (ZMod γ) (ZMod b) :=
  (criticalFiniteDoublingData d z.val z.property.2.2).rescale
    (finiteDoublingWaistScale (doublingVarsigma z.val) d / referenceWaist γ b d)

/-- Both normalizations have the same field. -/
theorem referenceData_field (d : ℝ) (z : AdmissibleCriticalDoublingCoordinates γ b d) :
    finiteDoublingField (referenceWaist γ b d) d (referenceData γ b d z) =
      finiteDoublingField (finiteDoublingWaistScale (doublingVarsigma z.val) d) d
        (criticalFiniteDoublingData d z.val z.property.2.2) :=
  finiteDoublingField_rescale _ _ (referenceWaist_pos γ b d).ne'

/-- The waist scale changes by a factor `exp (O(d))` over the force ball. -/
theorem referenceWaist_ratio :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ F : IndependentDoublingForces γ b, ‖F‖ ≤ d^2 →
      |Real.log (waist γ b (branchRadius γ b) d F / referenceWaist γ b d)| ≤ C*d ∧
      1/2 ≤ waist γ b (branchRadius γ b) d F / referenceWaist γ b d ∧
      waist γ b (branchRadius γ b) d F / referenceWaist γ b d ≤ 2 := by
  obtain ⟨B,hB,H⟩ := input_lipschitz γ b
  refine ⟨B,hB,?_⟩
  have hs : Tendsto (fun d : ℝ => B*d) (𝓝[>] 0) (𝓝 0) := by
    have h0 : Tendsto (fun d : ℝ => d) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa using h0.const_mul B
  filter_upwards [H,self_mem_nhdsWithin,hs.eventually_lt_const (show (0:ℝ) < 1/2 by norm_num)]
    with d h hd small F hF
  change 0 < d at hd
  have h1 := h F 0 hF (by rw [norm_zero]; positivity)
  rw [sub_zero] at h1
  let x := doublingVarsigma (input γ b (branchRadius γ b) d F)
  let y := doublingVarsigma (input γ b (branchRadius γ b) d 0)
  have e1 : waist γ b (branchRadius γ b) d F / referenceWaist γ b d = Real.exp ((x-y)/d) := by
    change Real.exp (x/d) / Real.exp (y/d) = _
    rw [← Real.exp_sub,sub_div]
  have h2 : |(x-y)/d| ≤ B*d := by
    rw [abs_div,abs_of_pos hd,div_le_iff₀ hd]
    exact h1.trans ((mul_le_mul_of_nonneg_left hF hB.le).trans (by rw [pow_two]; exact (mul_assoc _ _ _).ge))
  obtain ⟨h3,h4⟩ := abs_le.mp h2
  rw [e1,Real.log_exp]
  refine ⟨h2,?_,?_⟩
  · linarith [Real.add_one_le_exp ((x-y)/d)]
  · calc Real.exp ((x-y)/d) ≤ Real.exp (1/2) := Real.exp_le_exp.mpr (by linarith)
      _ ≤ 2 := by
        have h5 := Real.add_one_le_exp (-(1/2) : ℝ)
        have h6 : Real.exp (1/2) * Real.exp (-(1/2)) = 1 := by
          rw [← Real.exp_add]
          simp
        nlinarith [Real.exp_pos (1/2)]

/-- The reference scale is itself a waist scale with a negative exponent, and the
normalized data keep their bounds up to a factor two. -/
theorem referenceData_window :
    ∃ L : ℝ, 0 < L ∧ ∀ᶠ d : ℝ in 𝓝[>] 0,
      doublingVarsigma (input γ b (branchRadius γ b) d 0) ≤ -(doublingSourceGamma γ b / 2) ∧
      ∀ F : IndependentDoublingForces γ b, ‖F‖ ≤ d^2 →
      ∀ z : AdmissibleCriticalDoublingCoordinates γ b d, z.val = input γ b (branchRadius γ b) d F →
        let A := referenceData γ b d z
        |A.background| ≤ L ∧ (∑ j, |A.boundaryWeight j|) ≤ L ∧ (∑ i, |A.fullWeight i|) ≤ L := by
  obtain ⟨L,_,hL,e,he,E⟩ := Classical.choose_spec (estimates γ b)
  obtain ⟨_,_,R⟩ := referenceWaist_ratio γ b
  have gp := half_pos (doublingSourceGamma_pos γ b)
  refine ⟨2*L,by positivity,?_⟩
  filter_upwards [E,R,he.eventually_lt_const gp] with d est ratio small
  constructor
  · have h1 := (est 0 (by rw [norm_zero]; positivity)).2.1
    have h2 := (doublingCoordinateDifference_abs_le (input γ b (branchRadius γ b) d 0)
      (regularPolygonDoublingCoordinates γ b)).1.trans (h1.trans small.le)
    change |doublingVarsigma (input γ b (branchRadius γ b) d 0) - (-doublingSourceGamma γ b)| ≤ _ at h2
    linarith [(abs_le.mp h2).2]
  intro F hF z hz
  obtain ⟨_,_,z',hz',_,_,h1,h2,h3⟩ := est F hF
  obtain rfl : z' = z := Subtype.ext (hz'.trans hz.symm)
  obtain ⟨_,h4,h5⟩ := ratio F hF
  let l := finiteDoublingWaistScale (doublingVarsigma z'.val) d / referenceWaist γ b d
  have el : l = waist γ b (branchRadius γ b) d F / referenceWaist γ b d := by
    unfold l waist
    rw [hz]
  have hl : |l| ≤ 2 := by
    rw [el,abs_of_nonneg (by linarith)]
    exact h5
  have key {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) : |l| * x ≤ 2*y :=
    mul_le_mul hl h hx (by norm_num)
  refine ⟨?_,?_,?_⟩
  · change |l * _| ≤ _
    rw [abs_mul]
    exact key (abs_nonneg _) h1
  · change ∑ j, |l * _| ≤ _
    simp only [abs_mul,← Finset.mul_sum]
    exact key (Finset.sum_nonneg fun _ _ => abs_nonneg _) h2
  · change ∑ i, |l * _| ≤ _
    simp only [abs_mul,← Finset.mul_sum]
    exact key (Finset.sum_nonneg fun _ _ => abs_nonneg _) h3

/-- The coordinates of the normalized data: the exponent at zero force, and the weights
and the background multiplied by the ratio of the scales. -/
def referenceCoordinates (d : ℝ) (y : FiniteDoublingCoordinates (ZMod γ) (ZMod b)) :
    FiniteDoublingCoordinates (ZMod γ) (ZMod b) :=
  let l := finiteDoublingWaistScale (doublingVarsigma y) d / referenceWaist γ b d
  (doublingVarsigma (input γ b (branchRadius γ b) d 0),l * doublingBackground y,
    (fun i => l * doublingFullWeight y i),(fun j => l * doublingBoundaryWeight y j),
    doublingOffset y,doublingAngle y,doublingBoundaryAngle y)


/-- The normalized coordinates converge to the regular polygon as well. -/
theorem reference_deviation :
    ∃ e : ℝ → ℝ, Tendsto e (𝓝[>] 0) (𝓝 0) ∧ ∀ᶠ d : ℝ in 𝓝[>] 0,
      ∀ F : IndependentDoublingForces γ b, ‖F‖ ≤ d^2 →
      ∀ z : AdmissibleCriticalDoublingCoordinates γ b d, z.val = input γ b (branchRadius γ b) d F →
        ‖referenceCoordinates γ b d z.val - regularPolygonDoublingCoordinates γ b‖ ≤ e d := by
  obtain ⟨_,_,_,e,he,E⟩ := Classical.choose_spec (estimates γ b)
  obtain ⟨C,hC,R⟩ := referenceWaist_ratio γ b
  let W := ‖regularPolygonDoublingCoordinates γ b‖ + 1
  have hW : 0 < W := by unfold W; positivity
  have h0 : Tendsto (fun d : ℝ => d) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hr : Tendsto (fun d : ℝ => Real.exp (C*d) - 1) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((Real.continuous_exp.tendsto _).comp (h0.const_mul C)).sub_const 1
  refine ⟨fun d => (Real.exp (C*d)-1)*W + e d,by simpa using (hr.mul_const W).add he,?_⟩
  filter_upwards [E,R,he.eventually_lt_const one_pos,self_mem_nhdsWithin] with d est ratio small hd F hF z hz
  change 0 < d at hd
  let l := finiteDoublingWaistScale (doublingVarsigma z.val) d / referenceWaist γ b d
  have el : l = waist γ b (branchRadius γ b) d F / referenceWaist γ b d := by
    unfold l waist
    rw [hz]
  obtain ⟨h1,_,_⟩ := ratio F hF
  rw [← el] at h1
  have lp : 0 < l := div_pos (finiteDoublingWaistScale_pos _ _) (referenceWaist_pos γ b d)
  have hl : |l-1| ≤ Real.exp (C*d) - 1 := by
    obtain ⟨h2,h3⟩ := abs_le.mp h1
    have up : l ≤ Real.exp (C*d) := (Real.log_le_iff_le_exp lp).mp h3
    have low : 1 - C*d ≤ l := by linarith [Real.add_one_le_exp (Real.log l),Real.exp_log lp]
    exact abs_le.mpr ⟨by linarith [Real.add_one_le_exp (C*d)],by linarith⟩
  have dev : ‖z.val - regularPolygonDoublingCoordinates γ b‖ ≤ e d := by
    rw [hz]
    exact (est F hF).2.1
  have dev0 := (est 0 (by rw [norm_zero]; positivity)).2.1
  have zn : ‖z.val‖ ≤ W := (norm_le_norm_sub_add _ (regularPolygonDoublingCoordinates γ b)).trans
    (by unfold W; linarith)
  have coord := doublingCoordinateDifference_abs_le z.val 0
  simp only [sub_zero] at coord
  have q := doublingCoordinateDifference_abs_le z.val (regularPolygonDoublingCoordinates γ b)
  have q0 := doublingCoordinateDifference_abs_le (input γ b (branchRadius γ b) d 0)
    (regularPolygonDoublingCoordinates γ b)
  have pos : 0 ≤ (Real.exp (C*d)-1)*W := mul_nonneg ((abs_nonneg _).trans hl) hW.le
  have key {x y : ℝ} (hx : |x| ≤ W) (hxy : |x-y| ≤ e d) : |l*x-y| ≤ (Real.exp (C*d)-1)*W + e d := by
    have e1 : l*x-y = (l-1)*x + (x-y) := by ring
    rw [e1]
    refine (abs_add_le _ _).trans (add_le_add ?_ hxy)
    rw [abs_mul]
    exact mul_le_mul hl hx (abs_nonneg _) ((abs_nonneg _).trans hl)
  have rest {x : ℝ} (hx : x ≤ ‖z.val - regularPolygonDoublingCoordinates γ b‖) :
      x ≤ (Real.exp (C*d)-1)*W + e d := by linarith
  have tail : ‖z.val.2.2.2.2 - (regularPolygonDoublingCoordinates γ b).2.2.2.2‖ ≤
      ‖z.val - regularPolygonDoublingCoordinates γ b‖ :=
    (norm_snd_le (z.val.2.2.2 - (regularPolygonDoublingCoordinates γ b).2.2.2)).trans
      ((norm_snd_le (z.val.2.2 - (regularPolygonDoublingCoordinates γ b).2.2)).trans
        ((norm_snd_le (z.val.2 - (regularPolygonDoublingCoordinates γ b).2)).trans
          (norm_snd_le (z.val - regularPolygonDoublingCoordinates γ b))))
  refine norm_prod_le_iff.mpr ⟨?_,norm_prod_le_iff.mpr ⟨?_,norm_prod_le_iff.mpr ⟨?_,
    norm_prod_le_iff.mpr ⟨?_,rest tail⟩⟩⟩⟩
  · exact (q0.1.trans dev0).trans (by linarith)
  · exact key (by simpa [doublingBackground] using coord.2.1.trans zn) (q.2.1.trans dev)
  · exact (pi_norm_le_iff_of_nonneg (by linarith [(norm_nonneg _).trans dev])).mpr fun i =>
      key (by simpa [doublingFullWeight] using (coord.2.2.1 i).trans zn) ((q.2.2.1 i).trans dev)
  · exact (pi_norm_le_iff_of_nonneg (by linarith [(norm_nonneg _).trans dev])).mpr fun j =>
      key (by simpa [doublingBoundaryWeight] using (coord.2.2.2.1 j).trans zn) ((q.2.2.2.1 j).trans dev)

end ForceBallField
end SteklovLean.Realization.Finite
