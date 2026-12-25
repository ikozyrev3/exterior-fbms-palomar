module

public import SteklovLean.Realization.Finite.ArticleVerticalCuts
public import SteklovLean.Realization.Finite.BoundaryPoleSeparatedExpansion
public import SteklovLean.Realization.Finite.InteriorBoundaryPhysicalSum
public import SteklovLean.Realization.Finite.InteriorBoundaryUniformPole

@[expose] public section

/-! Two-point bounds for actual pole traces on the boundary of the half-cylinder.
Only the two evaluation points have to avoid the deleted arcs. -/
noncomputable section
open Set Filter Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SteklovLean.Realization.Finite.BridgeScale

theorem log_ratio_bound {a b r : ℝ} (hr : 0 < r) (ha : r ≤ a) (hb : r ≤ b) :
    |Real.log a - Real.log b| ≤ r⁻¹*|a-b| := by
  have ha' := hr.trans_le ha
  have hb' := hr.trans_le hb
  have aux (x y : ℝ) (hx : r ≤ x) (hy : r ≤ y) :
      Real.log x - Real.log y ≤ r⁻¹*|x-y| := by
    have hx' := hr.trans_le hx
    have hy' := hr.trans_le hy
    rw [← Real.log_div hx'.ne' hy'.ne',inv_mul_eq_div]
    refine (Real.log_le_sub_one_of_pos (div_pos hx' hy')).trans ?_
    rw [div_sub_one hy'.ne']
    exact (div_le_div_of_nonneg_right (le_abs_self _) hy'.le).trans
      (div_le_div_of_nonneg_left (abs_nonneg _) hr hy)
  have h := aux b a hb ha
  rw [abs_sub_comm] at h
  exact abs_le.mpr ⟨by linarith,aux a b ha hb⟩

theorem angleChord_lift_lipschitz (x y : ℝ) :
    |angleChord (x : Real.Angle)-angleChord (y : Real.Angle)| ≤ |x-y| := by
  rw [angleChord_coe,angleChord_coe]
  refine (abs_norm_sub_norm_le _ _).trans ?_
  rw [sub_sub_sub_cancel_left]
  have h := angleChord_coe_le_abs (x-y)
  rw [angleChord_coe] at h
  have e : Complex.exp ((y : ℂ)*Complex.I) - Complex.exp ((x : ℂ)*Complex.I) =
      Complex.exp ((y : ℂ)*Complex.I) *
      (1-Complex.exp (((x-y : ℝ) : ℂ)*Complex.I)) := by
    rw [mul_sub,mul_one,← Complex.exp_add,Complex.ofReal_sub]
    congr 2
    ring
  rw [e,norm_mul,Complex.norm_exp_ofReal_mul_I,one_mul]
  exact h

theorem boundary_trace_difference :
    ∃ C : ℝ, 0 < C ∧ ∀ {c r x y : ℝ}, 1/2 ≤ c → c < 1 → 0 < r →
      |x| ≤ 2*Real.pi → |y| ≤ 2*Real.pi →
      r ≤ angleChord (x : Real.Angle) → r ≤ angleChord (y : Real.Angle) →
      ∀ v, |boundaryCylinderPolePullback c v (Real.artanh c) x -
        boundaryCylinderPolePullback c v (Real.artanh c) y| ≤ (r⁻¹+C)*|x-y| := by
  obtain ⟨B,hB,H⟩ := boundaryPoleCubicSeries_angular_uniform_lipschitz
  refine ⟨3*Real.pi/2+B,by positivity,?_⟩
  intro c r x y hc hc1 hr hx hy ha hb v
  have eq (a : ℝ) (h : r ≤ angleChord (a : Real.Angle)) :
      boundaryCylinderPolePullback c v (Real.artanh c) a =
      c/(2*criticality c) + Real.log (angleChord (a : Real.Angle)) +
        c*boundaryDampedSquareSeries 0 a + boundaryPoleCubicSeries c 0 a := by
    have hn : (a : Real.Angle) ≠ 0 := fun he => by rw [he,angleChord_zero] at h; linarith
    have he := boundaryPolePullback_twoVariable_series_decomposition_closed hc hc1
      le_rfl (Or.inr hn) v
    simp only [add_zero,radialW_boundary (by linarith : 0 < c) hc1,dampedLogKernel,
      neg_zero,Real.exp_zero,Complex.ofReal_one,one_mul] at he
    rw [he,angleChord_coe]
    ring
  have h₁ := (log_ratio_bound hr ha hb).trans (mul_le_mul_of_nonneg_left
    (angleChord_lift_lipschitz x y) (inv_pos.mpr hr).le)
  have h₂ := mul_le_mul_of_nonneg_left (boundaryDampedSquareSeries_boundary_lipschitz hx hy)
    (show 0 ≤ c by linarith)
  have h₃ := H c 0 x y hc hc1 le_rfl
  have h₄ := mul_le_of_le_one_left (show 0 ≤ 3*Real.pi/2*|x-y| by positivity) hc1.le
  rw [eq x ha,eq y hb]
  rw [abs_le] at h₁ h₃ ⊢
  obtain ⟨hl,hu⟩ := abs_le.mp (show |c*(boundaryDampedSquareSeries 0 x -
    boundaryDampedSquareSeries 0 y)| ≤ 3*Real.pi/2*|x-y| by
      rw [abs_mul,abs_of_nonneg (by linarith : 0 ≤ c)]
      exact h₂.trans h₄)
  constructor <;> linarith

theorem interior_trace_difference :
    ∃ C : ℝ, 0 < C ∧ ∀ {c : ℝ}, 1/2 ≤ c → c < 1 →
      ∀ (p : InteriorCylinderPole c), Real.artanh c+1 ≤ (p.1.1 : ℝ) →
      ∀ (θ : AddCircle (2*Real.pi)) (t : ℝ), |t| ≤ 1/2 →
        let x := Real.Angle.toReal (θ-p.1.2)
        |interiorCylinderPolePullback c p (Real.artanh c) (x+t) -
          interiorCylinderPolePullback c p (Real.artanh c) x| ≤ C*|t| := by
  obtain ⟨A,hA,HA⟩ := interiorPole_boundary_far_uniform_coefficients
  obtain ⟨B,hB,HB⟩ := interiorPolePullback_boundary_far_uniform_quadratic
  refine ⟨A+B,by positivity,?_⟩
  intro c hc hc1 p hp θ t ht x
  let g := fun y => interiorCylinderPolePullback c p (Real.artanh c) y
  have h₁ : |deriv g x| ≤ A := (HA c hc hc1 p hp θ).2.trans
    (mul_le_of_le_one_right hA.le (Real.exp_le_one_iff.mpr (by linarith)))
  have hw : ‖((0,t) : ℝ × ℝ)‖ = |t| := by simp [Prod.norm_def,Real.norm_eq_abs]
  have h₂ := HB c hc hc1 p hp x (0,t) le_rfl (hw.le.trans ht)
  simp only [hw,add_zero,mul_zero,sub_zero] at h₂
  have hu := mul_le_of_le_one_right hB.le (Real.exp_le_one_iff.mpr
    (show -((p.1.1 : ℝ)-Real.artanh c) ≤ 0 by linarith))
  have h₃ : |g (x+t)-g x-deriv g x*t| ≤ B*|t| :=
    h₂.trans (mul_le_mul hu (by nlinarith [abs_nonneg t]) (sq_nonneg _) hB.le)
  have h₄ : |deriv g x*t| ≤ A*|t| := by rw [abs_mul]; gcongr
  change |g (x+t)-g x| ≤ _
  rw [abs_le] at h₃ h₄ ⊢
  constructor <;> linarith

def edgeShift (θ : Real.Angle) (t : ℝ) : Real.Angle := θ + (t : Real.Angle)

theorem boundary_trace_lift (c : ℝ) (v θ : Real.Angle) (t : ℝ) :
    boundaryCylinderPoleFieldExtension c v (boundaryCylinderPoint c (edgeShift θ t)) =
      boundaryCylinderPolePullback c v (Real.artanh c) ((θ-v).toReal+t) := by
  rw [boundaryCylinderPolePullback,dite_eq_left le_rfl,AddCircle.coe_add,
    show ((θ-v).toReal : AddCircle (2*Real.pi)) = θ-v from Real.Angle.coe_toReal _]
  have e : v + (θ-v+(t : Real.Angle)) = edgeShift θ t := by unfold edgeShift; abel
  rw [← e]
  rfl

theorem interior_trace_lift {c : ℝ} (p : InteriorCylinderPole c) (θ : AddCircle (2*Real.pi)) (t : ℝ) :
    interiorCylinderPoleFieldExtension c p (boundaryCylinderPoint c (edgeShift θ t)) =
      interiorCylinderPolePullback c p (Real.artanh c) (Real.Angle.toReal (θ-p.1.2)+t) := by
  let v : AddCircle (2*Real.pi) := p.1.2
  rw [interiorCylinderPolePullback,dite_eq_left le_rfl,AddCircle.coe_add,
    show (Real.Angle.toReal (θ-v) : AddCircle (2*Real.pi)) = θ-v from Real.Angle.coe_toReal _]
  have e : v + (θ-v+(t : AddCircle (2*Real.pi))) = edgeShift θ t := by unfold edgeShift; abel
  rw [← e]
  rfl

theorem boundary_baseAway_chord {c ρ : ℝ} {U V : Type} {A : FiniteDoublingData c U V}
    (hc : 0 < c) (hc1 : c < 1) (θ : AddCircle (2*Real.pi))
    (h : boundaryCylinderPoint c θ ∈ baseAway A ρ) (j : V) :
    ρ ≤ angleChord (θ-A.boundaryAngle j) := by
  let p := boundaryCylinderPoint c (A.boundaryAngle j)
  let q := boundaryCylinderPoint c θ
  refine (h (.inr j)).trans ?_
  change centreDistance p q ≤ _
  have ha : 0 ≤ angleChord (θ-A.boundaryAngle j) := norm_nonneg _
  apply (sq_le_sq₀ dist_nonneg ha).mp
  rw [ambient_chord_identity]
  change (annulusRadius c (Real.artanh c)-annulusRadius c (Real.artanh c))^2 +
    annulusRadius c (Real.artanh c)*annulusRadius c (Real.artanh c)*
      angleChord (θ-A.boundaryAngle j)^2 +
      (neckScale c * (Real.artanh c-Real.artanh c))^2 ≤ _
  rw [annulusRadius_boundary hc hc1]
  simp only [sub_self,mul_zero,zero_pow (by decide : 2 ≠ 0),zero_add,add_zero]
  exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith)

variable {U V : Type} [Fintype U] [Fintype V]

def edgeBound {c : ℝ} (A : FiniteDoublingData c U V) (τ d η : ℝ) :=
  ∀ (i : Fin 2) (θ : AddCircle (2*Real.pi)) (t : ℝ), |t| ≤ 1/2 →
    boundaryCylinderPoint c θ ∈ baseAway A (Real.sqrt τ) →
    boundaryCylinderPoint c (edgeShift θ t) ∈ baseAway A (Real.sqrt τ) →
    |doublingSheets τ d A i (boundaryCylinderPoint c (edgeShift θ t)) -
      doublingSheets τ d A i (boundaryCylinderPoint c θ)| ≤ η*|t|

theorem edgeBound_of_weights {L η : ℝ} (hL : 0 < L) (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {c τ d : ℝ}, 1/2 ≤ c → c < 1 → 0 < τ → Real.sqrt τ ≤ δ →
      ∀ A : FiniteDoublingData c U V,
      (∀ k, Real.artanh c+1 ≤ ((A.fullPole k).1.1 : ℝ)) →
      (∑ j, |A.boundaryWeight j|) ≤ L → (∑ k, |A.fullWeight k|) ≤ L →
      edgeBound A τ d η := by
  obtain ⟨B,hB,H⟩ := boundary_trace_difference
  obtain ⟨C,hC,J⟩ := interior_trace_difference
  refine ⟨min 1 (η/(L*(1+B+C))),by positivity,?_⟩
  intro c τ d hc hc1 hτ hδ A hp hb hf i θ t ht hx hy
  let r := Real.sqrt τ
  have hr : 0 < r := Real.sqrt_pos.mpr hτ
  have hc0 : 0 < c := by linarith
  let x := boundaryCylinderPoint c θ
  let y := boundaryCylinderPoint c (edgeShift θ t)
  have h0 : edgeShift θ 0 = θ := by simp [edgeShift]
  let P := fun j => boundaryCylinderPoleFieldExtension c (A.boundaryAngle j)
  let I := fun k => interiorCylinderPoleFieldExtension c (A.fullPole k)
  have hP (j) : |P j y - P j x| ≤ (r⁻¹+B)*|t| := by
    let v : Real.Angle := A.boundaryAngle j
    let a := Real.Angle.toReal (θ-A.boundaryAngle j)
    have ha : |a| ≤ Real.pi := Real.Angle.abs_toReal_le_pi _
    have hu : |a+t| ≤ 2*Real.pi := by linarith [abs_add_le a t,Real.pi_gt_three]
    have he : (a : Real.Angle) = θ-A.boundaryAngle j := Real.Angle.coe_toReal _
    have he' : ((a+t : ℝ) : Real.Angle) = edgeShift θ t - v := by
      rw [Real.Angle.coe_add,he]
      change (θ-A.boundaryAngle j)+(t : AddCircle (2*Real.pi)) =
        θ+(t : AddCircle (2*Real.pi))-A.boundaryAngle j
      abel
    have hu' := H hc hc1 hr hu (show |a| ≤ 2*Real.pi by linarith [Real.pi_pos])
      (by rw [he']; exact boundary_baseAway_chord hc0 hc1 _ hy j)
      (by rw [he]; exact boundary_baseAway_chord hc0 hc1 _ hx j) v
    have heq : P j x = boundaryCylinderPolePullback c v (Real.artanh c) a := by
      have e := boundary_trace_lift c v θ 0
      rw [h0,add_zero] at e
      exact e
    rw [heq,show P j y = boundaryCylinderPolePullback c v (Real.artanh c) (a+t) from
      boundary_trace_lift c v θ t]
    rwa [add_sub_cancel_left] at hu'
  have hI (k) : |I k y-I k x| ≤ C*|t| := by
    have h := J hc hc1 (A.fullPole k) (hp k) θ t ht
    have e := interior_trace_lift (A.fullPole k) θ 0
    rw [h0,add_zero] at e
    unfold I x y
    rw [interior_trace_lift,e]
    exact h
  have h₁ := weighted_abs_bound A.boundaryWeight (fun j => P j y-P j x) hb
    (by positivity : 0 ≤ (r⁻¹+B)*|t|) hP
  have h₂ := weighted_abs_bound A.fullWeight (fun k => I k y-I k x) hf
    (by positivity : 0 ≤ C*|t|) hI
  have h₃ : |normalizedFiniteDoublingField d A y-normalizedFiniteDoublingField d A x| ≤
      L*((r⁻¹+B)*|t|)+L*(C*|t|) := by
    refine le_trans (le_of_eq ?_) ((abs_add_le _ _).trans (add_le_add h₁ h₂))
    congr 1
    simp only [normalizedFiniteDoublingField,mul_sub,Finset.sum_sub_distrib,P,I]
    have e : x.1 = y.1 := rfl
    rw [e]
    ring
  have h₄ : τ * (L*((r⁻¹+B)*|t|)+L*(C*|t|)) ≤ η*|t| := by
    obtain ⟨hr1,hr2⟩ := le_min_iff.mp hδ
    have hle : r*(L*(1+B+C)) ≤ η := (le_div_iff₀ (by positivity)).mp hr2
    have hr' : r^2 ≤ r := by change r ≤ 1 at hr1; nlinarith
    have htau : τ = r^2 := (Real.sq_sqrt hτ.le).symm
    rw [htau,show r^2 * (L*((r⁻¹+B)*|t|)+L*(C*|t|)) =
        (r*L+r^2*(L*(B+C)))*|t| by field_simp; ring]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    linarith [mul_le_mul_of_nonneg_right hr' (show 0 ≤ L*(B+C) by positivity)]
  have hh : |finiteDoublingField τ d A y-finiteDoublingField τ d A x| ≤ η*|t| := by
    rw [finiteDoublingField,finiteDoublingField,← mul_sub,abs_mul,abs_of_pos hτ]
    exact (mul_le_mul_of_nonneg_left h₃ hτ.le).trans h₄
  unfold doublingSheets
  split
  · rw [neg_sub_neg,abs_sub_comm]
    exact hh
  · exact hh

open ForceBallField

theorem matched_edgeBound (γ b : ℕ) [NeZero γ] [NeZero b] {η : ℝ} (hη : 0 < η) :
    ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ F : IndependentDoublingForces γ b, ‖F‖ ≤ d^2 →
      ∃ z : AdmissibleCriticalDoublingCoordinates γ b d,
        z.val = input γ b (branchRadius γ b) d F ∧ criticalDoublingResidualMap d z = (0,0,F) ∧
        let A := ForceBallField.referenceData γ b d z
        let τ := ForceBallField.referenceWaist γ b d
        edgeBound A τ d η := by
  obtain ⟨r,L,rfl,_,hL,P⟩ := matched_proper_cuts_weights γ b
  obtain ⟨δ,hδ,H⟩ := edgeBound_of_weights (U := ZMod γ) (V := ZMod b) hL hη
  obtain ⟨_,_,_,e,he,hdata⟩ := Classical.choose_spec (estimates γ b)
  filter_upwards [P,hdata,he.eventually_lt_const one_pos,high_centres one_pos,
    waist_eventually_small (half_pos (doublingSourceGamma_pos γ b)) hδ,self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0:ℝ)<1/2)).filter_mono nhdsWithin_le_nhds]
    with d p h he' hhigh hs hd hd1 F hF
  change 0 < d at hd
  have hc := realizationCriticalParameter_mem_Ioo (show d ∈ Ioo (0:ℝ) 1 from ⟨hd,by linarith⟩)
  obtain ⟨z,hz,heq,_,_,hv,_,hb,hf,_⟩ := p F hF
  refine ⟨z,hz,heq,H (realizationCriticalParameter_ge_half hd1.le) hc.2
    (finiteDoublingWaistScale_pos _ _) (hs _ hv) _ ?_ hb hf⟩
  intro k
  have hdev : ‖z.val - regularPolygonDoublingCoordinates γ b‖ ≤ e d := by
    rw [hz]
    exact (h F hF).2.1
  have A := doublingCoordinateDifference_abs_le z.val (regularPolygonDoublingCoordinates γ b)
  have hq := ((A.2.2.2.2.1 k).trans hdev).trans he'.le
  change |doublingOffset z.val k - 0| ≤ 1 at hq
  exact (hhigh _ (show |realizationCriticalHeight d + doublingOffset z.val k -
    realizationCriticalHeight d| ≤ 1 by simpa using hq)).1.le

theorem genusZero_edgeBound (b : ℕ) [NeZero b] {η : ℝ} (hη : 0 < η) :
    ∀ᶠ d : ℝ in 𝓝[>] 0, edgeBound (genusZeroNativeData b d) (genusZeroWaist b d) d η := by
  obtain ⟨δ,hδ,H⟩ := edgeBound_of_weights (U := Fin 0) (V := ZMod b)
    (show 0 < (b:ℝ)+1 by positivity) hη
  filter_upwards [waist_eventually_small (genusZeroGamma_pos b) hδ,self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0:ℝ)<1/2)).filter_mono nhdsWithin_le_nhds]
    with d hs hd hd1
  change 0 < d at hd
  have hc := realizationCriticalParameter_mem_Ioo (show d ∈ Ioo (0:ℝ) 1 from ⟨hd,by linarith⟩)
  refine H (realizationCriticalParameter_ge_half hd1.le) hc.2 (genusZeroWaist_pos _ _)
    (hs _ le_rfl) _ (fun k => Fin.elim0 k) ?_ ?_
  · simp [genusZeroNativeData,ZMod.card]
  · simp [genusZeroNativeData]
    positivity

end SteklovLean.Realization.Finite.BridgeScale
