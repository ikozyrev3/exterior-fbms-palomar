module

public import SteklovLean.Realization.Finite.ArticleConnectedRims
public import SteklovLean.Realization.Finite.BoundarySharpHeight
public import SteklovLean.Realization.Finite.ForceBallHolder
public import SteklovLean.Realization.Finite.SharpMiddle
public import SteklovLean.Realization.Finite.SheetNhds
public import SteklovLean.Realization.Finite.StripJacobiField

@[expose] public section

/-!
# The native field of a doubling in terms of the chord distance to the centres

For all doubling data whose full poles are at the height `T+O(1)`, the lifted normalized field on
`artanh c ≤ t ≤ T+3` has derivatives of order `n` at most `C W (d⁻¹+|log ρ|) ρ^{-n}` at chord distance `ρ`
from all the poles; `W` is the sum of the absolute values of the background and of the weights. The set of
full poles may be empty, so the genus zero data are included.
-/

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite.FieldChord
open LowerStrip (weighted angle interior_eq background field)
open FraserSargentProperEmbedding (HalfCylinder)
open StackOuter (cylinderPoint cylinderPoint_eq)
open BridgeScale (seamPole)
open ScaledHolder
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
local notation "Plane" => ℝ × ℝ
variable {I J : Type} [Fintype I] [Fintype J]

/-- Derivatives of the native field below the full poles, in terms of the chord distance to the
boundary poles. -/
theorem strip_jets (n : ℕ) :
    ∃ U B C D : ℝ, 0 < U ∧ 0 < B ∧ 0 < C ∧ 0 < D ∧ ∀ᶠ d : ℝ in 𝓝[>] 0,
      let c := realizationCriticalParameter d
      ∀ A : FiniteDoublingData c I J,
      (∀ i, realizationCriticalHeight d - 1 ≤ ((A.fullPole i).1.1 : ℝ)) →
      ∀ (t θ ρ : ℝ) (ht : Real.artanh c ≤ t), t ≤ realizationCriticalHeight d - 3 →
      0 < ρ → ρ ≤ 1 →
      (∀ j, ρ ≤ cylinderPoleChordSeparation (boundaryCylinderPoint c (A.boundaryAngle j))
        (⟨t,ht⟩,(θ : AddCircle (2*Real.pi)))) →
      field d A (t,θ) = normalizedFiniteDoublingField d A (⟨t,ht⟩,(θ : AddCircle (2*Real.pi))) ∧
      ContDiffAt ℝ ∞ (field d A) (t,θ) ∧
      ‖iteratedFDeriv ℝ n (field d A) (t,θ)‖ ≤
        |A.background|/d*U + (∑ j, |A.boundaryWeight j|)*(B/(2*d)+C*(3+|Real.log ρ|)/ρ^n) +
          (∑ i, |A.fullWeight i|)*D := by
  obtain ⟨U,hU,hu⟩ := background n
  obtain ⟨B,C,hB,hC,hb⟩ := BoundaryCollar.sharp_critical n
  obtain ⟨D,hD,hi⟩ := BulkInterior.critical_bound n
  refine ⟨U,B,C,D,hU,hB,hC,hD,?_⟩
  filter_upwards [hi,self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0:ℝ) < 1/2)).filter_mono nhdsWithin_le_nhds]
    with d hI hd hd1
  intro c A hA t θ ρ ht ht' hρ hρ1 hdis
  change 0 < d at hd
  let β := fun j => -Real.Angle.toReal (A.boundaryAngle j)
  let α := fun i => -Real.Angle.toReal (A.fullPole i).1.2
  let G := fun z : ℝ × ℝ => BoundaryCollar.field c z.1 z.2
  let H := fun i => BulkInterior.extensionField c (A.fullPole i).1.1
  have hb' (j : J) := hb d hd hd1.le t (β j+θ) ρ ht hρ hρ1 (by
    have h := hdis j
    unfold cylinderPoleChordSeparation at h
    simp only [boundaryCylinderPoint,abs_of_nonneg (sub_nonneg.mpr ht)] at h
    rw [show ((β j+θ : ℝ) : Real.Angle) = ((θ : ℝ) : Real.Angle)-(show Real.Angle from A.boundaryAngle j) by
      unfold β
      rw [Real.Angle.coe_add,Real.Angle.coe_neg,Real.Angle.coe_toReal]
      abel]
    exact h)
  have hi' (i : I) := hI _ (hA i) t (α i+θ) ht ht'
  have hG := weighted n A.boundaryWeight β (fun _ => G) t θ (B/(2*d)+C*(3+|Real.log ρ|)/ρ^n)
    (fun j => (hb' j).2)
  have hH := weighted n A.fullWeight α H t θ D (fun i => (hi' i).2)
  have hF : ContDiffAt ℝ ∞ (fun z : ℝ × ℝ => A.background/d * upsilon c z.1) (t,θ) := by fun_prop
  refine ⟨?_,(hF.add hG.1).add hH.1,?_⟩
  · unfold field normalizedFiniteDoublingField
    congr 1
    · congr 1
      apply Finset.sum_congr rfl
      intro j _
      have he := (hb' j).1 (A.boundaryAngle j)
      rw [boundaryCylinderPolePullback,dite_eq_left ht] at he
      unfold β at he
      rw [angle] at he
      exact congrArg (A.boundaryWeight j * ·) he
    · apply Finset.sum_congr rfl
      intro i _
      have he := (hi' i).1 (A.fullPole i).1.2
      exact congrArg (A.fullWeight i * ·) (he.trans (interior_eq (A.fullPole i) t θ ht))
  · unfold field
    rw [fun_iteratedFDeriv_add_apply ((hF.add hG.1).of_le (by simp)) (hH.1.of_le (by simp)),
      fun_iteratedFDeriv_add_apply (hF.of_le (by simp)) (hG.1.of_le (by simp))]
    exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
      (add_le_add (hu d hd hd1.le _ _ _ ht (by linarith)) hG.2)) hH.2)

/-- Total mass of the data of a doubling field. -/
def mass {c : ℝ} (A : FiniteDoublingData c I J) : ℝ :=
  |A.background|+(∑ j, |A.boundaryWeight j|)+∑ i, |A.fullWeight i|

theorem mass_nonneg {c : ℝ} (A : FiniteDoublingData c I J) : 0 ≤ mass A := by
  unfold mass
  positivity

/-- The points up to the height `T+3` at chord distance at least `ρ` from all poles. -/
def chordRegion {d : ℝ} (A : FiniteDoublingData (realizationCriticalParameter d) I J) (ρ : ℝ) : Set Plane :=
  {x | Real.artanh (realizationCriticalParameter d) ≤ x.1 ∧ x.1 ≤ realizationCriticalHeight d+3 ∧
    ∀ e, ρ ≤ cylinderPoleChordSeparation (seamPole A e)
      (cylinderPoint (Real.artanh (realizationCriticalParameter d)) x)}

theorem middle_jets (n : ℕ) :
    ∃ U B D : ℝ, 0 < U ∧ 0 < B ∧ 0 < D ∧ ∀ᶠ d : ℝ in 𝓝[>] 0,
      let c := realizationCriticalParameter d
      ∀ A : FiniteDoublingData c I J,
      (∀ i, |((A.fullPole i).1.1 : ℝ)-realizationCriticalHeight d| ≤ 1) →
      ∀ (t θ ρ : ℝ) (ht : Real.artanh c ≤ t), |t-realizationCriticalHeight d| ≤ 3 → 0 < ρ → ρ ≤ 1 →
      (∀ i, ρ ≤ cylinderPoleChordSeparation (A.fullPole i).1 (⟨t,ht⟩,(θ : AddCircle (2*Real.pi)))) →
      StripJacobi.translated d A (t,θ) =
        normalizedFiniteDoublingField d A (⟨t,ht⟩,(θ : AddCircle (2*Real.pi))) ∧
      ContDiffAt ℝ ∞ (StripJacobi.translated d A) (t,θ) ∧
      ‖iteratedFDeriv ℝ n (StripJacobi.translated d A) (t,θ)‖ ≤
        |A.background|/d*U + B/d*(∑ j, |A.boundaryWeight j|) +
          (∑ i, |A.fullWeight i|)*(D*(1+|Real.log ρ|)/ρ^n) := by
  obtain ⟨U,B,D,hU,hB,hD,h⟩ := SharpMiddle.bound (I := I) (J := J) n
  refine ⟨U,B,D,hU,hB,hD,?_⟩
  filter_upwards [h,self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0:ℝ) < 1/2)).filter_mono nhdsWithin_le_nhds,
    Real.tendsto_log_nhdsGT_zero.eventually_le_atBot (-1)] with d hj hd hd1 hl
  change 0 < d at hd
  intro c A src t θ ρ ht htop hρ hρ1 hg
  let u := finiteDoublingNormalizedFieldChartLift d A
  let p : Plane := (-realizationCriticalHeight d,0)
  let x : Plane := p+(t,θ)
  have x1 : x.1 = t-realizationCriticalHeight d := by simp only [x,p,Prod.fst_add]; ring
  have x2 : x.2 = θ := by simp only [x,p,Prod.snd_add,zero_add]
  have tt : realizationCriticalHeight d+x.1 = t := by rw [x1]; ring
  let y : Plane := (x.1,Real.Angle.toReal (x.2 : Real.Angle))
  have gap (i) : ρ ≤ SharpMiddle.gap A y i := by
    have h' : Real.artanh c ≤ realizationCriticalHeight d+x.1 := by rw [tt]; exact ht
    let z := finitePoleTargetSourceCoordinates (realizationCriticalHeight d+x.1)
      ((A.fullPole i).1.1 : ℝ) x.2 (A.fullPole i).1.2
    have hsrc : articlePoleSourcePoint z (A.fullPole i).1.1.2 = (A.fullPole i).1 :=
      Prod.ext (Subtype.ext rfl) (Real.Angle.coe_toReal _)
    have htar : articlePoleTargetPoint z h' = (⟨t,ht⟩,(θ : AddCircle (2*Real.pi))) := by
      refine (WholeStrip.target x h').symm.trans ?_
      rw [WholeStrip.target x h']
      exact Prod.ext (Subtype.ext tt) (by change (x.2 : AddCircle (2*Real.pi)) = _; rw [x2])
    have e : SharpMiddle.gap A x i =
        cylinderPoleChordSeparation (A.fullPole i).1 (⟨t,ht⟩,(θ : AddCircle (2*Real.pi))) :=
      (articlePoleNativeChordSeparation_eq_cylinderPoleChordSeparation z (A.fullPole i).1.1.2 h').trans
        (by rw [hsrc,htar])
    have h := (hg i).trans_eq e.symm
    simpa only [SharpMiddle.gap,y,articlePoleNativeChordSeparation,finitePoleTargetSourceCoordinates,
      Real.Angle.coe_sub,Real.Angle.coe_toReal] using h
  obtain ⟨sm,jet⟩ := hj A src y ρ (by change |x.1| ≤ 3; rw [x1]; exact htop)
    (Real.Angle.abs_toReal_le_pi (x.2 : Real.Angle)) hρ hρ1 gap
  have smx : ContDiffAt ℝ ∞ u x := by
    let a : Plane := (0,y.2-x.2)
    have eq : u = fun z => u (z+a) := by
      funext z
      unfold u finiteDoublingNormalizedFieldChartLift
      congr 1
      apply Prod.ext
      · simp [finiteInteriorPoleFamilyPhysicalTargetPoint,a]
      · change (z.2 : Real.Angle) = ((z.2+(y.2-x.2) : ℝ) : Real.Angle)
        rw [Real.Angle.coe_add,Real.Angle.coe_sub]
        simp [y,Real.Angle.coe_toReal]
    rw [eq]
    have xy : x+a = y := by ext <;> simp [a,y]
    change ContDiffAt ℝ ∞ u y at sm
    rw [← xy] at sm
    exact sm.comp x (f := fun z => z+a) (by fun_prop)
  have inside : Real.artanh c < realizationCriticalHeight d+x.1 := by
    have hh : 3 < 10*Real.log (1/d) := by rw [one_div,Real.log_inv]; linarith
    rw [tt]
    have := (abs_le.mp htop).1
    unfold realizationCriticalHeight at this
    linarith
  have he : StripJacobi.translated d A =ᶠ[𝓝 (t,θ)] fun z => u (p+z) := by
    filter_upwards [(show ContinuousAt (fun z : Plane => realizationCriticalHeight d+(p+z).1) (t,θ) by
      fun_prop).eventually (lt_mem_nhds inside)] with z hz
    exact WholeStrip.overlap hd hd1 A src _ hz
  refine ⟨?_,?_,?_⟩
  · rw [he.eq_of_nhds]
    change normalizedFiniteDoublingField d A (finiteInteriorPoleFamilyPhysicalTargetPoint d x) = _
    rw [WholeStrip.target x inside.le]
    congr 1
    exact Prod.ext (Subtype.ext tt) (by change (x.2 : AddCircle (2*Real.pi)) = _; rw [x2])
  · exact (smx.comp (t,θ) (f := fun z => p+z) (by fun_prop)).congr_of_eventuallyEq he
  · rw [(he.iteratedFDeriv ℝ n).eq_of_nhds,iteratedFDeriv_comp_add_left]
    change ‖iteratedFDeriv ℝ n u x‖ ≤ _
    unfold u
    rw [← (ForceBallField.wrap A x n).2]
    exact jet

/-- **Derivatives of the native field up to the height `T+3`.** -/
theorem region_jets (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ A : FiniteDoublingData (realizationCriticalParameter d) I J,
      (∀ i, |((A.fullPole i).1.1 : ℝ)-realizationCriticalHeight d| ≤ 1) →
      ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 → ∀ x ∈ chordRegion A ρ,
      StripJacobi.translated d A x = normalizedFiniteDoublingField d A
        (cylinderPoint (Real.artanh (realizationCriticalParameter d)) x) ∧
      ContDiffAt ℝ ∞ (StripJacobi.translated d A) x ∧
      ρ^n*‖iteratedFDeriv ℝ n (StripJacobi.translated d A) x‖ ≤ C*mass A*(d⁻¹+|Real.log ρ|) := by
  obtain ⟨U,B,C,D,hU,hB,hC,hD,h⟩ := strip_jets (I := I) (J := J) n
  obtain ⟨U',B',D',hU',hB',hD',h'⟩ := middle_jets (I := I) (J := J) n
  let K := U+B+3*C+D+U'+B'+D'
  have K0 : 0 < K := by positivity
  refine ⟨K,K0,?_⟩
  filter_upwards [h,h',self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0:ℝ) < 1/2)).filter_mono nhdsWithin_le_nhds] with d hs hm hd hd1
  change 0 < d at hd
  intro A src ρ hρ hρ1 x hx
  obtain ⟨t,θ⟩ := x
  obtain ⟨ht,top,sep⟩ := hx
  rw [cylinderPoint_eq ht] at sep ⊢
  have p0 : 0 < ρ^n := by positivity
  have p1 : ρ^n ≤ 1 := pow_le_one₀ hρ.le hρ1
  have di : 1 ≤ d⁻¹ := (one_le_inv₀ hd).mpr (by linarith)
  have l0 := abs_nonneg (Real.log ρ)
  let E := d⁻¹+|Real.log ρ|
  have E1 : 1 ≤ E := by linarith
  let a := |A.background|
  let b := ∑ j, |A.boundaryWeight j|
  let e := ∑ i, |A.fullWeight i|
  have a0 : 0 ≤ a := abs_nonneg _
  have b0 : 0 ≤ b := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have e0 : 0 ≤ e := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have r₁ : ρ^n*d⁻¹ ≤ E := (mul_le_of_le_one_left (by positivity) p1).trans (by linarith)
  have r₂ : ρ^n ≤ E := p1.trans E1
  have goal : K*mass A*E = K*a*E+K*b*E+K*e*E := by unfold mass; ring
  by_cases hc : t ≤ realizationCriticalHeight d-3
  · obtain ⟨eq,sm,jet⟩ := hs A (fun i => by linarith [(abs_le.mp (src i)).1]) t θ ρ ht hc hρ hρ1
      (fun j => sep (.inr j))
    have he : StripJacobi.translated d A =ᶠ[𝓝 (t,θ)] field d A := by
      filter_upwards [continuous_fst.continuousAt.eventually (gt_mem_nhds
        (show (t,θ).1 < realizationCriticalHeight d-2 by dsimp; linarith))] with x hx
      unfold StripJacobi.translated WholeStrip.extension
      rw [ite_eq_left (by simp; linarith),← add_assoc]
      simp; exact congrArg (field d A) (zero_add x)
    refine ⟨he.eq_of_nhds.trans eq,sm.congr_of_eventuallyEq he,?_⟩
    rw [(he.iteratedFDeriv ℝ n).eq_of_nhds]
    refine (mul_le_mul_of_nonneg_left jet p0.le).trans ?_
    change ρ^n*(a/d*U+b*(B/(2*d)+C*(3+|Real.log ρ|)/ρ^n)+e*D) ≤ K*mass A*E
    have s : ρ^n*(a/d*U+b*(B/(2*d)+C*(3+|Real.log ρ|)/ρ^n)+e*D) =
        a*U*(ρ^n*d⁻¹)+b*(B/2)*(ρ^n*d⁻¹)+b*C*(3+|Real.log ρ|)+e*D*ρ^n := by
      field_simp
      try ring
    rw [s,goal]
    have m₁ := mul_le_mul_of_nonneg_left r₁ (mul_nonneg a0 hU.le)
    have m₂ := mul_le_mul_of_nonneg_left r₁ (mul_nonneg b0 (half_pos hB).le)
    have m₃ := mul_le_mul_of_nonneg_left (show 3+|Real.log ρ| ≤ 3*E by simp only [E]; linarith)
      (mul_nonneg b0 hC.le)
    have m₄ := mul_le_mul_of_nonneg_left r₂ (mul_nonneg e0 hD.le)
    have k₁ : U ≤ K := by simp only [K]; linarith
    have k₂ : B/2+3*C ≤ K := by simp only [K]; linarith
    have k₃ : D ≤ K := by simp only [K]; linarith
    have E0 : 0 ≤ E := by linarith
    have n₁ := mul_le_mul_of_nonneg_left k₁ (mul_nonneg a0 E0)
    have n₂ := mul_le_mul_of_nonneg_left k₂ (mul_nonneg b0 E0)
    have n₃ := mul_le_mul_of_nonneg_left k₃ (mul_nonneg e0 E0)
    linarith
  · obtain ⟨eq,sm,jet⟩ := hm A src t θ ρ ht (abs_le.mpr ⟨by linarith,by
      change t ≤ _ at top; linarith⟩) hρ hρ1 (fun i => sep (.inl i))
    refine ⟨eq,sm,?_⟩
    refine (mul_le_mul_of_nonneg_left jet p0.le).trans ?_
    change ρ^n*(a/d*U'+B'/d*b+e*(D'*(1+|Real.log ρ|)/ρ^n)) ≤ K*mass A*E
    have s : ρ^n*(a/d*U'+B'/d*b+e*(D'*(1+|Real.log ρ|)/ρ^n)) =
        a*U'*(ρ^n*d⁻¹)+b*B'*(ρ^n*d⁻¹)+e*D'*(1+|Real.log ρ|) := by field_simp
    rw [s,goal]
    have m₁ := mul_le_mul_of_nonneg_left r₁ (mul_nonneg a0 hU'.le)
    have m₂ := mul_le_mul_of_nonneg_left r₁ (mul_nonneg b0 hB'.le)
    have m₃ := mul_le_mul_of_nonneg_left (show 1+|Real.log ρ| ≤ E by simp only [E]; linarith)
      (mul_nonneg e0 hD'.le)
    have k₁ : U' ≤ K := by simp only [K]; linarith
    have k₂ : B' ≤ K := by simp only [K]; linarith
    have k₃ : D' ≤ K := by simp only [K]; linarith
    have E0 : 0 ≤ E := by linarith
    have n₁ := mul_le_mul_of_nonneg_left k₁ (mul_nonneg a0 E0)
    have n₂ := mul_le_mul_of_nonneg_left k₂ (mul_nonneg b0 E0)
    have n₃ := mul_le_mul_of_nonneg_left k₃ (mul_nonneg e0 E0)
    linarith

/-- **The scaled norm of the native field on small patches.** The size `r` of the patch may be any
number at most the chord distance `ρ` to the poles. -/
theorem region_holder (k : ℕ) {α : ℝ} (ha : 0 < α) (ha1 : α < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ A : FiniteDoublingData (realizationCriticalParameter d) I J,
      (∀ i, |((A.fullPole i).1.1 : ℝ)-realizationCriticalHeight d| ≤ 1) →
      ∀ ρ r : ℝ, 0 < r → r ≤ ρ → ρ ≤ 1 → ∀ S : Set Plane, IsOpen S → Convex ℝ S → S ⊆ chordRegion A ρ →
      (∀ x ∈ S, ∀ y ∈ S, dist x y ≤ 2*r) →
      MemScaledHolder S k α r (StripJacobi.translated d A) ∧
        scaledHolderNorm S k α r (StripJacobi.translated d A) ≤ C*mass A*(d⁻¹+|Real.log ρ|) := by
  classical
  choose C hC h using region_jets (I := I) (J := J)
  let N := Finset.range (k+2)
  let L := 1+∑ j ∈ N, C j
  have lp : 0 < L := add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun j _ => (hC j).le)
  refine ⟨((k:ℝ)+1+2^(1-α))*L,by positivity,?_⟩
  filter_upwards [(Filter.eventually_all_finset N).mpr (fun j _ => h j),self_mem_nhdsWithin] with d hj hd
  change 0 < d at hd
  intro A src ρ r hr hrρ hρ1 S ho hv sub diam
  have hρ : 0 < ρ := hr.trans_le hrρ
  have m0 := mass_nonneg A
  have E0 : 0 ≤ d⁻¹+|Real.log ρ| := by positivity
  have diff : ContDiffOn ℝ (↑(k+1 : ℕ)) (StripJacobi.translated d A) S := fun x hx =>
    ((hj 0 (Finset.mem_range.mpr (by omega)) A src ρ hρ hρ1 x (sub hx)).2.1.of_le
      (by simp)).contDiffWithinAt
  rw [mul_assoc,mul_assoc]
  refine scaled_holder_from_jets_uniform hv ho ha ha1 hr (by positivity) diam diff ?_
  intro j hle x hx
  rw [iteratedFDerivWithin_of_isOpen _ ho hx]
  have jm : j ∈ N := Finset.mem_range.mpr (by omega)
  have cj : C j ≤ L := (Finset.single_le_sum (s := N)
    (fun i _ => (hC i).le) jm).trans (le_add_of_nonneg_left zero_le_one)
  have b := (hj j jm A src ρ hρ hρ1 x (sub hx)).2.2
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr.le hrρ j) (norm_nonneg _)).trans (b.trans ?_)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_right cj (mul_nonneg m0 E0)

end SteklovLean.Realization.Finite.FieldChord
