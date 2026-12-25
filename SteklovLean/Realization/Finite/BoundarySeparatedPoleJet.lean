module

public import SteklovLean.Realization.Finite.BoundaryFirstJet
public import SteklovLean.Realization.Finite.BoundaryPoleSeparatedExpansion
public import SteklovLean.Realization.Finite.NativeFiniteFieldBoundary

@[expose] public section

noncomputable section
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
open Set Filter Function Asymptotics
open scoped Topology
namespace SteklovLean.Realization.Finite

/-- The tangential component of the separated model is the actual derivative
of the boundary trace of the original pole. -/
theorem boundaryPoleSeparatedSmoothModel_tangential_eq_boundary_deriv {c ψ : ℝ}
    (hc : (1/2:ℝ) ≤ c) (hc1 : c < 1)
    (hψ : (ψ : Real.Angle) ≠ 0) (hψstrip : |ψ| < 2*Real.pi)
    (v : AddCircle (2*Real.pi)) :
    fderiv ℝ (boundaryPoleSeparatedSmoothModel c ψ) 0 (0,1) =
      deriv (fun y => boundaryCylinderPolePullback c v (Real.artanh c) y) ψ := by
  let F : ℝ × ℝ → ℝ := fun w => boundaryCylinderPolePullback c v (Real.artanh c+w.1) (ψ+w.2)
  let L := fderiv ℝ (boundaryPoleSeparatedSmoothModel c ψ) 0
  have hF := boundaryPolePullback_separated_hasFDerivWithinAt hc hc1 hψ hψstrip v
  change HasFDerivWithinAt F L {w : ℝ × ℝ | 0 ≤ w.1} 0 at hF
  have hline : HasDerivWithinAt (fun t : ℝ => ((0,t):ℝ × ℝ)) (0,1) Set.univ 0 := by
    exact ((hasDerivAt_const (0:ℝ) (0:ℝ)).prodMk (hasDerivAt_id (0:ℝ))).hasDerivWithinAt
  have hm : MapsTo (fun t : ℝ => ((0,t):ℝ × ℝ)) Set.univ {w : ℝ × ℝ | 0 ≤ w.1} := by
    intro t ht
    norm_num
  have hF' : HasFDerivWithinAt F L {w : ℝ × ℝ | 0 ≤ w.1} ((fun t : ℝ => ((0,t):ℝ × ℝ)) 0) := by
    have hp : ((0,0):ℝ × ℝ) = 0 := by ext <;> rfl
    change HasFDerivWithinAt F L {w : ℝ × ℝ | 0 ≤ w.1} (0,0)
    rw [hp]
    exact hF
  have hcurve := (hF'.comp_hasDerivWithinAt (f := fun t : ℝ => ((0,t):ℝ × ℝ)) 0 hline hm).hasDerivAt (by simp)
  have hshift : HasDerivAt (fun t : ℝ => ψ+t) 1 0 := by
    simpa using (hasDerivAt_id (0:ℝ)).const_add ψ
  have hd := boundaryCylinderPolePullback_boundary_differentiableAt (show 0 < c by linarith) hc1 v hψ
  have hd' : HasDerivAt (fun y => boundaryCylinderPolePullback c v (Real.artanh c) y)
      (deriv (fun y => boundaryCylinderPolePullback c v (Real.artanh c) y) ψ)
      ((fun t : ℝ => ψ+t) 0) := by simpa using hd.hasDerivAt
  have hc' := hd'.comp 0 hshift
  have h1 := hcurve.deriv
  have h2 := hc'.deriv
  dsimp [F,L,Function.comp_def] at h1 h2
  simp only [add_zero,mul_one] at h1 h2
  exact h1.symm.trans h2

/-- The full separated boundary pole has the exact Robin normal coefficient
and the actual tangential boundary derivative in its quadratic-log expansion. -/
theorem boundaryPolePullback_separated_explicit_quadratic_log {c ψ : ℝ}
    (hc : (1/2:ℝ) ≤ c) (hc1 : c < 1) (hd : criticality c ≠ 0)
    (hψ : (ψ : Real.Angle) ≠ 0) (hψstrip : |ψ| < 2*Real.pi)
    (v : AddCircle (2*Real.pi)) :
    (fun w : ℝ × ℝ => boundaryCylinderPolePullback c v (Real.artanh c+w.1) (ψ+w.2) -
      boundaryCylinderPolePullback c v (Real.artanh c) ψ -
      c*boundaryCylinderPolePullback c v (Real.artanh c) ψ*w.1 -
      deriv (fun y => boundaryCylinderPolePullback c v (Real.artanh c) y) ψ*w.2)
      =O[𝓝[{w : ℝ × ℝ | 0 ≤ w.1}] (0,0)]
        (fun w => (1+|Real.log ‖w‖|)*‖w‖^2) := by
  have h := boundaryPolePullback_separated_first_order_quadratic_log hc hc1 hψ hψstrip v
  let L := fderiv ℝ (boundaryPoleSeparatedSmoothModel c ψ) 0
  have h1 : L (1,0) = c*boundaryCylinderPolePullback c v (Real.artanh c) ψ :=
    boundaryPoleSeparatedSmoothModel_normal_robin hc hc1 hd hψ hψstrip v
  have h2 : L (0,1) = deriv (fun y => boundaryCylinderPolePullback c v (Real.artanh c) y) ψ :=
    boundaryPoleSeparatedSmoothModel_tangential_eq_boundary_deriv hc hc1 hψ hψstrip v
  have hL (w : ℝ × ℝ) : L w = (c*boundaryCylinderPolePullback c v (Real.artanh c) ψ)*w.1 +
      deriv (fun y => boundaryCylinderPolePullback c v (Real.artanh c) y) ψ*w.2 := by
    have hw : w = w.1 • ((1,0):ℝ × ℝ)+w.2 • ((0,1):ℝ × ℝ) := by ext <;> simp
    conv_lhs => rw [hw]
    rw [map_add,map_smul,map_smul,h1,h2]
    simp only [smul_eq_mul]
    ring
  apply h.congr_left
  intro w
  dsimp only
  rw [hL]
  simp only [Prod.fst_zero,Prod.snd_zero,add_zero]
  ring

/-- A finite weighted family of original separated boundary poles has the
summed physical first jet and a common quadratic-logarithmic remainder. -/
theorem finiteBoundaryPoles_separated_explicit_quadratic_log {c : ℝ} {J : Type*}
    [Fintype J] (hc : (1/2:ℝ) ≤ c) (hc1 : c < 1) (hd : criticality c ≠ 0)
    (v : J → AddCircle (2*Real.pi)) (ψ a : J → ℝ)
    (hψ : ∀ j, (ψ j : Real.Angle) ≠ 0)
    (hstrip : ∀ j, |ψ j| < 2*Real.pi) :
    (fun w : ℝ × ℝ => (∑ j, a j*boundaryCylinderPolePullback c (v j)
        (Real.artanh c+w.1) (ψ j+w.2)) -
      (∑ j, a j*boundaryCylinderPolePullback c (v j) (Real.artanh c) (ψ j)) -
      c*(∑ j, a j*boundaryCylinderPolePullback c (v j) (Real.artanh c) (ψ j))*w.1 -
      (∑ j, a j*deriv (fun y => boundaryCylinderPolePullback c (v j) (Real.artanh c) y) (ψ j))*w.2)
      =O[𝓝[{w : ℝ × ℝ | 0 ≤ w.1}] (0,0)]
        (fun w => (1+|Real.log ‖w‖|)*‖w‖^2) := by
  classical
  let E : J → ℝ × ℝ → ℝ := fun j w => a j*(boundaryCylinderPolePullback c (v j)
      (Real.artanh c+w.1) (ψ j+w.2)-boundaryCylinderPolePullback c (v j) (Real.artanh c) (ψ j)-
      c*boundaryCylinderPolePullback c (v j) (Real.artanh c) (ψ j)*w.1-
      deriv (fun y => boundaryCylinderPolePullback c (v j) (Real.artanh c) y) (ψ j)*w.2)
  have he (j : J) : E j =O[𝓝[{w : ℝ × ℝ | 0 ≤ w.1}] (0,0)]
      (fun w => (1+|Real.log ‖w‖|)*‖w‖^2) := by
    exact (boundaryPolePullback_separated_explicit_quadratic_log hc hc1 hd (hψ j) (hstrip j) (v j)).const_mul_left (a j)
  have hsum := Asymptotics.IsBigO.sum (s := Finset.univ) (fun j _ => he j)
  apply hsum.congr_left
  intro w
  simp only [Finset.sum_apply,E, mul_sub,Finset.sum_sub_distrib]
  have hcross : (∑ j, a j*(c*boundaryCylinderPolePullback c (v j) (Real.artanh c) (ψ j)*w.1)) =
      (c*(∑ j, a j*boundaryCylinderPolePullback c (v j) (Real.artanh c) (ψ j)))*w.1 := by
    rw [Finset.mul_sum,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j hj
    ring
  rw [hcross]
  congr 1
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j hj
  ring

/-- The weighted boundary-source part of the actual finite native field in
one common physical half-cylinder chart. -/
def nativeSeparatedBoundarySum {c : ℝ} {J : Type*} [Fintype J]
    (θ : AddCircle (2*Real.pi)) (v : J → AddCircle (2*Real.pi)) (a : J → ℝ)
    (w : ℝ × ℝ) : ℝ :=
  if hw : 0 ≤ w.1 then
    ∑ j, a j*boundaryCylinderPoleFieldExtension c (v j)
      (⟨Real.artanh c+w.1,show Real.artanh c ≤ Real.artanh c+w.1 from le_add_of_nonneg_right hw⟩, θ+(w.2 : AddCircle (2*Real.pi)))
  else 0

/-- The actual finite boundary-source field, at any point separated from
all its sources, has the summed Robin/tangential first jet with a quadratic-log
remainder. Each source angle is represented by an explicitly compatible lift. -/
theorem nativeSeparatedBoundarySum_explicit_quadratic_log {c : ℝ} {J : Type*}
    [Fintype J] (hc : (1/2:ℝ) ≤ c) (hc1 : c < 1) (hd : criticality c ≠ 0)
    (θ : AddCircle (2*Real.pi)) (v : J → AddCircle (2*Real.pi)) (ψ a : J → ℝ)
    (hphase : ∀ j, v j+(ψ j : AddCircle (2*Real.pi)) = θ)
    (hψ : ∀ j, (ψ j : Real.Angle) ≠ 0) (hstrip : ∀ j, |ψ j| < 2*Real.pi) :
    (fun w : ℝ × ℝ => nativeSeparatedBoundarySum (c := c) θ v a w - nativeSeparatedBoundarySum (c := c) θ v a 0 -
      c*nativeSeparatedBoundarySum (c := c) θ v a 0*w.1 -
      (∑ j, a j*deriv (fun y => boundaryCylinderPolePullback c (v j) (Real.artanh c) y) (ψ j))*w.2)
      =O[𝓝[{w : ℝ × ℝ | 0 ≤ w.1}] (0,0)]
        (fun w => (1+|Real.log ‖w‖|)*‖w‖^2) := by
  classical
  have hval (w : ℝ × ℝ) (hw : 0 ≤ w.1) : nativeSeparatedBoundarySum (c := c) θ v a w =
      ∑ j, a j*boundaryCylinderPolePullback c (v j) (Real.artanh c+w.1) (ψ j+w.2) := by
    rw [nativeSeparatedBoundarySum,dif_pos hw]
    apply Finset.sum_congr rfl
    intro j hj
    congr 1
    rw [boundaryCylinderPolePullback, dite_eq_left (show Real.artanh c ≤ Real.artanh c+w.1 by linarith)]
    congr 1
    apply Prod.ext
    · exact Subtype.ext rfl
    · change θ+(w.2 : AddCircle (2*Real.pi)) = v j+((ψ j+w.2 : ℝ) : AddCircle (2*Real.pi))
      rw [AddCircle.coe_add,← add_assoc,hphase]
  have hzero := hval 0 (by norm_num)
  simp only [Prod.fst_zero,Prod.snd_zero,add_zero] at hzero
  have h := finiteBoundaryPoles_separated_explicit_quadratic_log hc hc1 hd v ψ a hψ hstrip
  apply h.congr'
  · filter_upwards [self_mem_nhdsWithin] with w hw
    rw [← hval w hw,← hzero]
  · exact Filter.Eventually.of_forall (fun _ => rfl)


end SteklovLean.Realization.Finite


