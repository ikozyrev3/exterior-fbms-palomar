module

public import SteklovLean.Realization.Finite.ArticleHalfPoleDifference
public import SteklovLean.Realization.Finite.InteriorBoundaryStripJets

@[expose] public section

/-! Two-point control of the signed sheet heights on the retained closed collar. -/
noncomputable section
open Set Filter Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SteklovLean.Realization.Finite.BridgeScale

open FraserSargentProperEmbedding (HalfCylinder)
open ForceBallField
variable {c : ℝ} {U V : Type}

theorem interior_collar_difference :
    ∃ C : ℝ, 0 < C ∧ ∀ {c : ℝ}, 1/2 ≤ c → c < 1 →
      ∀ i : InteriorCylinderPole c, Real.artanh c + 1 ≤ (i.1.1 : ℝ) →
      ∀ p q : HalfCylinder (Real.artanh c), (p.1 : ℝ) ≤ Real.artanh c + 1/2 →
      (q.1 : ℝ) ≤ Real.artanh c + 1/2 →
      |interiorCylinderPoleFieldExtension c i q - interiorCylinderPoleFieldExtension c i p|
        ≤ C * collarMetric p q := by
  obtain ⟨C,hC,H⟩ := interiorCylinderPolePullback_far_strip_jets 1
  refine ⟨C,hC,?_⟩
  intro c hc hc1 i hi p q hp hq
  let a := Real.artanh c
  let S := Icc a (a+1/2) ×ˢ (univ : Set ℝ)
  let P := fun x : ℝ × ℝ => interiorCylinderPolePullback c i x.1 x.2
  have hu : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc (show a < a+1/2 by linarith)).prod uniqueDiffOn_univ
  have hs : Convex ℝ S := (convex_Icc _ _).prod convex_univ
  obtain ⟨hf,hb⟩ := H c hc hc1 i hi
  have hD (x) (hx : x ∈ S) : ‖fderivWithin ℝ P S x‖ ≤ C := by
    rw [← norm_iteratedFDerivWithin_one P (hu x hx)]
    exact (hb x hx).trans (mul_le_of_le_one_right hC.le (Real.exp_le_one_iff.mpr (by linarith)))
  let x := Real.Angle.toReal (p.2-i.1.2)
  let t := Real.Angle.toReal (q.2-p.2)
  have hx : (x : AddCircle (2*Real.pi)) = p.2-i.1.2 := Real.Angle.coe_toReal _
  have hy : ((x+t : ℝ) : AddCircle (2*Real.pi)) = q.2-i.1.2 := by
    rw [AddCircle.coe_add,hx,show (t : AddCircle (2*Real.pi)) = q.2-p.2 from Real.Angle.coe_toReal _]
    abel
  have lift (z : HalfCylinder (Real.artanh c)) (u : ℝ)
      (h : (u : AddCircle (2*Real.pi)) = z.2-i.1.2) :
      P (z.1,u) = interiorCylinderPoleFieldExtension c i z := by
    change interiorCylinderPolePullback c i z.1 u = _
    rw [interiorCylinderPolePullback,dite_eq_left (show Real.artanh c ≤ z.1 from z.1.property),h,add_sub_cancel]
  have H' := hs.norm_image_sub_le_of_norm_fderivWithin_le (hf.differentiableOn (by norm_num))
    hD (show ((p.1 : ℝ),x) ∈ S from ⟨⟨p.1.property,hp⟩,trivial⟩)
    (show ((q.1 : ℝ),x+t) ∈ S from ⟨⟨q.1.property,hq⟩,trivial⟩)
  change ‖P (q.1,x+t) - P (p.1,x)‖ ≤ _ at H'
  rw [lift q _ hy,lift p _ hx,Real.norm_eq_abs] at H'
  refine H'.trans (mul_le_mul_of_nonneg_left ?_ hC.le)
  simp only [Prod.norm_def,Prod.fst_sub,Prod.snd_sub,Real.norm_eq_abs,add_sub_cancel_left]
  exact max_le (le_add_of_nonneg_right (abs_nonneg _)) (le_add_of_nonneg_left (abs_nonneg _))

theorem upsilon_collar_difference {d : ℝ} (hc : 1/2 ≤ c) (hc1 : c < 1)
    (hd : 0 < d) (hd1 : d < 1/2) (he : criticality c = d)
    (p q : HalfCylinder (Real.artanh c)) (hq : (q.1 : ℝ) ≤ Real.artanh c + 1/2) :
    |upsilon c q.1 - upsilon c p.1| ≤ 4 * collarMetric p q := by
  let x : ℝ := p.1
  let y : ℝ := q.1
  let B := 2*c-d*(y-Real.artanh c)
  have hb : |B| ≤ 3 := by
    have hy : Real.artanh c ≤ y := q.1.property
    change y ≤ _ at hq
    unfold B
    rw [abs_le]
    constructor <;> nlinarith
  rw [show upsilon c y - upsilon c x =
      B*(radialW y-radialW x) - d*(y-x)*radialW x by unfold upsilon B; rw [he]; ring]
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_mul,abs_mul,abs_of_pos hd]
  refine (add_le_add (mul_le_mul hb (radialW_abs_sub_le x y) (abs_nonneg _) (by norm_num))
    (mul_le_of_le_one_right (by positivity) (radialW_abs_le_one x))).trans ?_
  change 3*|y-x| + d*|y-x| ≤ 4*(|y-x|+_)
  nlinarith [abs_nonneg (y-x),abs_nonneg (Real.Angle.toReal (q.2-p.2))]

variable [Fintype U] [Fintype V]

def collarBound (A : FiniteDoublingData c U V) (τ d η : ℝ) :=
  ∀ (i : Fin 2), ∀ p ∈ collarSet A (Real.sqrt τ), ∀ q ∈ collarSet A (Real.sqrt τ),
    |doublingSheets τ d A i q - doublingSheets τ d A i p| ≤ η*collarMetric p q

theorem collarBound_eventually {G L η : ℝ} (hg : 0 < G) (hL : 0 < L) (hη : 0 < η) :
    ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ v : ℝ, v ≤ -G →
      ∀ A : FiniteDoublingData (realizationCriticalParameter d) U V,
      |A.background| ≤ L → (∑ j, |A.boundaryWeight j|) ≤ L →
      (∑ k, |A.fullWeight k|) ≤ L →
      (∀ k, Real.artanh (realizationCriticalParameter d)+1 ≤ ((A.fullPole k).1.1 : ℝ)) →
      collarBound A (finiteDoublingWaistScale v d) d η := by
  obtain ⟨C,hC,H⟩ := interior_collar_difference
  filter_upwards [boundaryContribution_eventually (U := U) (V := V) hg hL (half_pos hη),
    waist_le_parameter hg,waist_eventually_small hg (show 0 < η/2/(4*L+L*C) by positivity),
    self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0:ℝ)<1/2)).filter_mono nhdsWithin_le_nhds]
    with d hb hw hs hd hd1 v hv A hbg hbw hfw hi i p hp q hq
  change 0 < d at hd
  let c := realizationCriticalParameter d
  let τ := finiteDoublingWaistScale v d
  let r := Real.sqrt τ
  let m := collarMetric p q
  have hm : 0 ≤ m := by unfold m collarMetric; positivity
  have ht : 0 < τ := finiteDoublingWaistScale_pos v d
  have hr : 0 < r := Real.sqrt_pos.mpr ht
  have hrd : r ≤ d := hw v hv
  have hsq : τ = r^2 := (Real.sq_sqrt ht.le).symm
  have hc := realizationCriticalParameter_mem_Ioo (show d ∈ Ioo (0:ℝ) 1 from ⟨hd,by linarith⟩)
  have hl := realizationCriticalParameter_ge_half hd1.le
  let I := fun k => interiorCylinderPoleFieldExtension c (A.fullPole k)
  have hf := weighted_abs_bound A.fullWeight (fun k => I k q-I k p) hfw
    (by positivity : 0 ≤ C*m) (fun k => H hl hc.2 (A.fullPole k) (hi k) p q hp.2 hq.2)
  simp only [mul_sub,Finset.sum_sub_distrib,I] at hf
  have hu := upsilon_collar_difference hl hc.2 hd hd1
    (realizationCriticalParameter_criticality (by linarith)) p q hq.2
  have hb' := hb v hv A hbw p hp q hq
  have he : |finiteDoublingField τ d A q - finiteDoublingField τ d A p| ≤ η*m := by
    have heq : finiteDoublingField τ d A q - finiteDoublingField τ d A p =
        τ/d*A.background*(upsilon c q.1-upsilon c p.1) +
        (boundaryContribution A τ q-boundaryContribution A τ p) +
        τ*((∑ k, A.fullWeight k * I k q)-(∑ k, A.fullWeight k * I k p)) := by
      unfold finiteDoublingField normalizedFiniteDoublingField boundaryContribution I c
      ring
    rw [heq]
    apply (abs_add_le _ _).trans
    apply (add_le_add_left (abs_add_le _ _) _).trans
    rw [abs_mul,abs_mul,abs_of_pos (div_pos ht hd),abs_mul τ,abs_of_pos ht]
    have htr : τ/d ≤ r := (div_le_iff₀ hd).mpr (by rw [hsq,sq]; gcongr)
    have ht' : τ ≤ r := by nlinarith
    have hsmall : r*(4*L+L*C) ≤ η/2 := (le_div_iff₀ (by positivity)).mp (hs v hv)
    refine (add_le_add (add_le_add (mul_le_mul
      (mul_le_mul htr hbg (abs_nonneg _) hr.le) hu (abs_nonneg _) (by positivity)) hb')
      (mul_le_mul ht' hf (abs_nonneg _) hr.le)).trans ?_
    change r*L*(4*m)+η/2*m+r*(L*(C*m)) ≤ η*m
    linarith only [mul_le_mul_of_nonneg_right hsmall hm]
  unfold doublingSheets
  split
  · rw [neg_sub_neg,abs_sub_comm]
    exact he
  · exact he

theorem matched_collarBound (γ b : ℕ) [NeZero γ] [NeZero b] {η : ℝ} (hη : 0 < η) :
    ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ F : IndependentDoublingForces γ b, ‖F‖ ≤ d^2 →
      ∃ z : AdmissibleCriticalDoublingCoordinates γ b d,
        z.val = input γ b (branchRadius γ b) d F ∧ criticalDoublingResidualMap d z = (0,0,F) ∧
        let A := ForceBallField.referenceData γ b d z
        let τ := ForceBallField.referenceWaist γ b d
        collarBound A τ d η := by
  obtain ⟨r,L,rfl,_,hL,P⟩ := matched_proper_cuts_weights γ b
  obtain ⟨_,_,_,e,he,hdata⟩ := Classical.choose_spec (estimates γ b)
  filter_upwards [P,hdata,he.eventually_lt_const one_pos,high_centres one_pos,
    collarBound_eventually (U := ZMod γ) (V := ZMod b)
      (half_pos (doublingSourceGamma_pos γ b)) hL hη]
    with d p h he' hhigh H F hF
  obtain ⟨z,hz,heq,_,_,hv,hg,hb,hf,_⟩ := p F hF
  refine ⟨z,hz,heq,H _ hv _ hg hb hf ?_⟩
  intro k
  have hdev : ‖z.val - regularPolygonDoublingCoordinates γ b‖ ≤ e d := by
    rw [hz]
    exact (h F hF).2.1
  have A := doublingCoordinateDifference_abs_le z.val (regularPolygonDoublingCoordinates γ b)
  have hq := ((A.2.2.2.2.1 k).trans hdev).trans he'.le
  change |doublingOffset z.val k - 0| ≤ 1 at hq
  exact (hhigh _ (show |realizationCriticalHeight d + doublingOffset z.val k -
    realizationCriticalHeight d| ≤ 1 by simpa using hq)).1.le

theorem genusZero_collarBound (b : ℕ) [NeZero b] {η : ℝ} (hη : 0 < η) :
    ∀ᶠ d : ℝ in 𝓝[>] 0, collarBound (genusZeroNativeData b d) (genusZeroWaist b d) d η := by
  let L := |(-genusZeroGamma b)| + b + 1
  have hl : 0 < L := by unfold L; positivity
  have hlim := (genusZeroBackground_tendsto b).abs.eventually_lt_const
    (show |(-genusZeroGamma b)| < L by unfold L; linarith [Nat.cast_nonneg (α := ℝ) b])
  have gp := genusZeroGamma_pos b
  filter_upwards [hlim,collarBound_eventually (U := Fin 0) (V := ZMod b) gp hl hη]
    with d hbg H
  refine H _ le_rfl (genusZeroNativeData b d) hbg.le ?_ ?_ (fun k => Fin.elim0 k)
  · simp [genusZeroNativeData,ZMod.card]
    unfold L
    linarith [abs_nonneg (-genusZeroGamma b)]
  · simpa [genusZeroNativeData] using hl.le

end SteklovLean.Realization.Finite.BridgeScale
