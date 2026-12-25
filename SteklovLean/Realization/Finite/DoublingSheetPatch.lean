module

public import SteklovLean.Realization.Finite.FieldChordJets
public import SteklovLean.Realization.Finite.FieldPatch

@[expose] public section

/-!
# The outer sheets of a doubling on small half-balls below the ends

`doubling_patch` applies `field_patch` to the native field of any doubling data whose full poles are at
height `T+O(1)`, at points with `t ≤ T+2` and chord distance at least `2ρ` from all poles. All constants are
independent of `d`; the loss is the explicit factor `M³`, `M ≍ W (d⁻¹+|log ρ|)`.
-/

noncomputable section
open Set Filter Metric Topology
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite.StackOuter
open AnnulusGraph ScaledHolder BridgeScale InitialError FieldChord
open FraserSargentProperEmbedding (HalfCylinder)
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
local notation "Plane" => ℝ × ℝ
variable {I J : Type} [Fintype I] [Fintype J]

/-- The factor of the normalized field on the sheet `i` of a doubling. -/
def sheetFactor (τ : ℝ) (i : Fin 2) : ℝ := if i = 0 then -τ else τ

theorem sheetFactor_abs {τ : ℝ} (h : 0 ≤ τ) (i : Fin 2) : |sheetFactor τ i| = τ := by
  unfold sheetFactor
  split_ifs
  · rw [abs_neg,abs_of_nonneg h]
  · exact abs_of_nonneg h

theorem doublingSheets_factor {c : ℝ} (τ d : ℝ) (A : FiniteDoublingData c I J) (i : Fin 2)
    (q : HalfCylinder (Real.artanh c)) :
    doublingSheets τ d A i q = sheetFactor τ i*normalizedFiniteDoublingField d A q := by
  unfold doublingSheets sheetFactor finiteDoublingField
  split_ifs <;> ring

/-- The chord distance to a pole is Lipschitz in the lifted coordinates. -/
theorem separation_lipschitz {T : ℝ} (p : HalfCylinder T) {x y : Plane} (hx : x ∈ upperHalf T)
    (hy : y ∈ upperHalf T) :
    |cylinderPoleChordSeparation p (cylinderPoint T x)-cylinderPoleChordSeparation p (cylinderPoint T y)| ≤
      2*dist x y := by
  rw [cylinderPoint_eq hx,cylinderPoint_eq hy]
  obtain ⟨s,φ⟩ := p
  obtain ⟨a,rfl⟩ := Quotient.exists_rep φ
  have h₁ := angleChord_lift_lipschitz (x.2-a) (y.2-a)
  rw [sub_sub_sub_cancel_right] at h₁
  have h₂ : |(|x.1-(s:ℝ)|-|y.1-(s:ℝ)|)| ≤ |x.1-y.1| := by
    refine (abs_abs_sub_abs_le _ _).trans (le_of_eq ?_)
    rw [sub_sub_sub_cancel_right]
  have h₃ : |x.1-y.1| ≤ dist x y := le_max_left _ _
  have h₄ : |x.2-y.2| ≤ dist x y := le_max_right _ _
  change |(|x.1-(s:ℝ)|+angleChord ((x.2-a : ℝ) : Real.Angle))-
    (|y.1-(s:ℝ)|+angleChord ((y.2-a : ℝ) : Real.Angle))| ≤ _
  rw [add_sub_add_comm]
  exact (abs_add_le _ _).trans (by linarith)

/-- **The sheets of a doubling on half-balls below the ends.** -/
theorem doubling_patch {α : ℝ} (ha : 0 < α) (ha1 : α < 1) :
    ∃ r₀ ε C K : ℝ, 0 < r₀ ∧ r₀ ≤ 1/40 ∧ 0 < ε ∧ 0 < C ∧ 1 ≤ K ∧ ∀ᶠ d : ℝ in 𝓝[>] 0,
      let c := realizationCriticalParameter d
      ∀ A : FiniteDoublingData c I J, (∀ i, |((A.fullPole i).1.1 : ℝ)-realizationCriticalHeight d| ≤ 1) →
      ∀ {ρ r a M P : ℝ} {x : Plane}, x ∈ upperHalf (Real.artanh c) → x.1 ≤ realizationCriticalHeight d+2 →
      ρ ≤ 1 → (∀ e, 2*ρ ≤ cylinderPoleChordSeparation (seamPole A e) (cylinderPoint (Real.artanh c) x)) →
      0 < r → r ≤ r₀ → 4*r ≤ ρ → C*mass A*(d⁻¹+|Real.log ρ|) ≤ M → 1 ≤ M → 1 ≤ P → |a| ≤ P*r^2 →
      |a| *M ≤ ε*r →
      sheetEstimate α c r (annulusRadius c x.1) K (C*P*a^2*M^3) (a • StripJacobi.translated d A)
        (upperHalf (Real.artanh c) ∩ closedBall x r) ∧
      ∀ y ∈ upperHalf (Real.artanh c) ∩ closedBall x r,
        ContDiffAt ℝ 2 (a • StripJacobi.translated d A) y ∧
        ∀ᶠ z in 𝓝[upperHalf (Real.artanh c)] y,
          a*normalizedFiniteDoublingField d A (cylinderPoint (Real.artanh c) z) =
            (a • StripJacobi.translated d A) z := by
  obtain ⟨r₀,ε,C₁,K,hr₀,hr₁,hε,hC₁,hK,main⟩ := field_patch ha ha1
  obtain ⟨C₂,hC₂,hold⟩ := region_holder (I := I) (J := J) 2 ha ha1
  obtain ⟨_,_,jets⟩ := region_jets (I := I) (J := J) 0
  refine ⟨r₀,ε,C₁+C₂,K,hr₀,hr₁,hε,by positivity,hK,?_⟩
  filter_upwards [hold,jets,StripJacobi.translated_closed (I := I) (J := J),self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0:ℝ) < 1/2)).filter_mono nhdsWithin_le_nhds]
    with d hd hj hJ d0 d1
  change 0 < d at d0
  intro c A src ρ r a M P x hx top hρ1 sep hr hrr hrρ hM hM1 hP ha2 hsm
  have hc : c ∈ Ioo (0:ℝ) 1 := realizationCriticalParameter_mem_Ioo ⟨d0,by linarith⟩
  have hc2 : 1/2 ≤ c := realizationCriticalParameter_ge_half d1.le
  have ρ0 : 0 < ρ := by linarith
  let D := upperHalf (Real.artanh c)
  have near (y : Plane) (hy : y ∈ D ∩ closedBall x r) (e) :
      ρ < cylinderPoleChordSeparation (seamPole A e) (cylinderPoint (Real.artanh c) y) := by
    have h := (abs_le.mp (separation_lipschitz (seamPole A e) hx hy.1)).2
    have h₁ : dist x y ≤ r := mem_closedBall'.mp hy.2
    linarith [sep e]
  have height (y : Plane) (hy : y ∈ D ∩ closedBall x r) : y.1 < realizationCriticalHeight d+3 := by
    have h₁ : |y.1-x.1| ≤ r := (le_max_left _ _).trans (mem_closedBall.mp hy.2)
    linarith [(abs_le.mp h₁).2]
  have reg (y : Plane) (hy : y ∈ D ∩ closedBall x r) : y ∈ chordRegion A ρ :=
    ⟨hy.1,(height y hy).le,fun e => (near y hy e).le⟩
  have point (y : Plane) (hy : y ∈ chordRegion A ρ) := hj A src ρ ρ0 hρ1 y hy
  obtain ⟨ho,hv,hT,hb,hdi,hxT⟩ := half_ball hr hx
  obtain ⟨mem,nor⟩ := hd A src ρ r hr (by linarith) hρ1 _ ho hv (fun y hy => reg y (interior_subset hy)) hdi
  have m0 := mass_nonneg A
  have E0 : 0 ≤ mass A*(d⁻¹+|Real.log ρ|) := by positivity
  have hM₂ : C₂*mass A*(d⁻¹+|Real.log ρ|) ≤ M := by
    have := mul_nonneg hC₁.le E0
    linarith
  have est := main hc2 hc.2 (critical_neck_lower d0 d1) hx hr hrr (fun y hy =>
    ⟨(point y (reg y hy)).2.1.of_le (by simp),hJ A src y.1 y.2 hy.1 (point y (reg y hy)).2.1⟩)
    mem (nor.trans hM₂) hM1 hP ha2 hsm
  refine ⟨est.mono (annulusRadius_pos hc.1 hc.2 _) (by linarith) le_rfl ?_ hr.le,fun y hy =>
    ⟨((point y (reg y hy)).2.1.of_le (by simp)).const_smul a,?_⟩⟩
  · have : 0 ≤ C₂*(P*a^2*M^3) := by
      have : 0 ≤ M := by linarith
      have : 0 ≤ P := by linarith
      positivity
    linarith
  · have ev (e) : ∀ᶠ z in 𝓝[D] y,
        ρ < cylinderPoleChordSeparation (seamPole A e) (cylinderPoint (Real.artanh c) z) := by
      have t : Tendsto (cylinderPoint (Real.artanh c)) (𝓝[D] y) (𝓝 (cylinderPoint (Real.artanh c) y)) :=
        (cylinderPoint_nhds hy.1).le
      exact t.eventually ((cylinderPoleChordSeparation_continuous (seamPole A e)).continuousAt.eventually
        (lt_mem_nhds (near y hy e)))
    have eh : ∀ᶠ z : Plane in 𝓝[D] y, z.1 < realizationCriticalHeight d+3 :=
      (continuous_fst.continuousAt.eventually (gt_mem_nhds (height y hy))).filter_mono nhdsWithin_le_nhds
    filter_upwards [eventually_all.mpr ev,eh,self_mem_nhdsWithin] with z h₁ h₂ h₃
    exact congrArg (a*·) (point z ⟨h₃,h₂.le,fun e => (h₁ e).le⟩).1.symm

end SteklovLean.Realization.Finite.StackOuter
