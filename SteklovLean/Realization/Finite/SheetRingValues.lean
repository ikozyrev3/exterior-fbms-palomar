module

public import SteklovLean.Realization.Finite.FieldSource
public import SteklovLean.Realization.Finite.StackSeamValues

@[expose] public section

/-!
# The mean curvature of a sheet in the coordinate of a bridge

Local estimates of the auxiliary source of a graph in small balls of the parameters give a bound and a Hölder bound for
the mean curvature on a connected set of points, in another coordinate `y`. The size of the balls may depend on the
point, as long as the size in space is a constant `s`.
-/

noncomputable section
open Set Filter Metric Topology
open scoped ContDiff InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace SteklovLean.Realization.Finite.StackOuter
open BridgeScale AnnulusGraph InitialError BridgeCurvature
local notation "Plane" => ℝ × ℝ
local notation "Ω" => articleSectionTwoAuxiliaryAmbientOmega

theorem sheet_ring_values {α : ℝ} (ha : 0 < α) (ha1 : α < 1) : ∃ C : ℝ, 0 < C ∧
    ∀ {M : Set ExteriorAmbient} {ν : ExteriorAmbient → ExteriorAmbient} {H : ExteriorAmbient → ℝ},
      unitNormalOn M ν → (∀ X ∈ M, curvatureAt M (ν X) X (H X)) →
    ∀ {c s K B N : ℝ} {f : Plane → ℝ} {l : Plane → Plane} {r m : Plane → ℝ} {O R : Set Plane},
      0 < c → c < 1 → 0 < s → K*s ≤ 13 → 0 ≤ B → IsPreconnected O → O ⊆ R → R ⊆ closure O →
      (∀ y ∈ R, 0 < r y ∧ m y*r y = s ∧ l y ∈ upperHalf (Real.artanh c) ∧ ContDiffAt ℝ 2 f (l y) ∧
        sheetEstimate α c (r y) (m y) K B f (upperHalf (Real.artanh c) ∩ closedBall (l y) (r y))) →
      (∀ y ∈ R, ∀ z ∈ R, dist (l y) (l z) ≤ N*r y*dist y z) → ContinuousOn l R →
      ContinuousOn (fun y => auxSheet c f (l y)) R → (∀ y ∈ R, auxSheet c f (l y) ∈ M) →
      (∀ y ∈ O, map (auxSheet c f) (𝓝[upperHalf (Real.artanh c)] (l y)) = 𝓝[M] (auxSheet c f (l y))) →
      ∀ y ∈ R, |s^2*H (auxSheet c f (l y))| ≤ C*B ∧ ∀ z ∈ R,
        |s^2*H (auxSheet c f (l y))-s^2*H (auxSheet c f (l z))| ≤ C*B*(N*dist y z)^α := by
  obtain ⟨C,hC,dv⟩ := omega_divide
  refine ⟨2*C,by positivity,?_⟩
  intro M ν H hν hH c s K B N f l r m O R hc hc1 hs hK hB pre sub clo data ld cl cΨ memM nh
  let Φ := auxSheet c f
  let Ψ : Plane → ExteriorAmbient := fun y => Φ (l y)
  have self (y : Plane) (hy : y ∈ R) : l y ∈ upperHalf (Real.artanh c) ∩ closedBall (l y) (r y) :=
    ⟨(data y hy).2.2.1,mem_closedBall_self (data y hy).1.le⟩
  obtain ⟨σ,hσ,sgn⟩ := curvature_in_chart (Φ := Φ) (n := fun x => referenceNormal c f x.1 x.2)
    (D := upperHalf (Real.artanh c)) (T := l '' O) hν hH (upperHalf_convex _) (upperHalf_fat _)
    (pre.image l (cl.mono sub)) (by rintro _ ⟨y,hy,rfl⟩; exact (data y (sub hy)).2.2.1)
    (by
      rintro _ ⟨y,hy,rfl⟩
      obtain ⟨_,_,_,sm,est⟩ := data y (sub hy)
      refine (referenceNormal_continuousAt hc hc1 sm fun h => ?_).continuousWithinAt
      have := (est.1 _ (self y (sub hy))).2.2.2
      rw [h,inner_zero_right] at this
      exact lt_irrefl _ this)
    (by
      rintro _ ⟨y,hy,rfl⟩
      obtain ⟨_,h₁,h₂,h₃⟩ := (data y (sub hy)).2.2.2.2.1 _ (self y (sub hy))
      exact ⟨h₁,injective_of_detJet h₁ h₂,h₂,h₃⟩)
    (by rintro _ ⟨y,hy,rfl⟩; exact nh y hy)
  have vs (y : Plane) (hy : y ∈ O) : Ω (Ψ y)*(s^2*H (Ψ y)) = σ*auxSource c f (l y).1 (l y).2 s := by
    have := sgn (l y) (mem_image_of_mem _ hy)
    change H (Ψ y) = _ at this
    rw [this]
    unfold auxSource
    ring
  have b₀ (y : Plane) (hy : y ∈ O) : |Ω (Ψ y)*(s^2*H (Ψ y))| ≤ B := by
    have h := (data y (sub hy)).2.2.2.2.2.2.1 _ (self y (sub hy))
    rw [(data y (sub hy)).2.1] at h
    rwa [vs y hy,abs_mul,hσ,one_mul]
  have one (y : Plane) (hy : y ∈ O) : |s^2*H (Ψ y)| ≤ C*B :=
    (dv (Y := Ψ y) (h' := s^2*H (Ψ y)) (t := 0) hB le_rfl zero_le_one ha ha1 (by simp) (b₀ y hy) (b₀ y hy)
      (by rw [sub_self,abs_zero,Real.zero_rpow ha.ne',mul_zero])).1
  have CB : 0 ≤ C*B := by positivity
  have two (y : Plane) (hy : y ∈ O) (z : Plane) (hz : z ∈ O) :
      |s^2*H (Ψ y)-s^2*H (Ψ z)| ≤ 2*C*B*(N*dist y z)^α := by
    obtain ⟨hr,hm,_,_,est⟩ := data y (sub hy)
    set t := dist (l y) (l z)/r y with ht
    have t0 : 0 ≤ t := by positivity
    have tl : t ≤ N*dist y z := by
      rw [ht,div_le_iff₀ hr]
      exact (ld y (sub hy) z (sub hz)).trans (le_of_eq (by ring))
    have tα := Real.rpow_le_rpow t0 tl ha.le
    have p0 : 0 ≤ t^α := Real.rpow_nonneg t0 α
    refine le_trans ?_ (mul_le_mul_of_nonneg_left tα (by positivity))
    rcases le_total t 1 with t1 | t1
    · have mz : l z ∈ upperHalf (Real.artanh c) ∩ closedBall (l y) (r y) :=
        ⟨(data z (sub hz)).2.2.1,mem_closedBall'.mpr ((div_le_one hr).mp t1)⟩
      have h₁ : ‖Ψ y-Ψ z‖ ≤ 13*t := by
        refine (est.2.1 _ (self y (sub hy)) _ mz).2.trans ?_
        have e : K*m y*dist (l y) (l z) = K*s*t := by rw [ht,← hm]; field_simp
        rw [e]
        exact mul_le_mul_of_nonneg_right hK t0
      have h₂ := (dv hB t0 t1 ha ha1 h₁ (b₀ y hy) (b₀ z hz) (by
        rw [vs y hy,vs z hz,← mul_sub,abs_mul,hσ,one_mul]
        have h := est.2.2.2 _ (self y (sub hy)) _ mz
        rwa [hm] at h)).2
      have : 0 ≤ C*B*t^α := by positivity
      linarith
    · have h₁ : 1 ≤ t^α := Real.one_le_rpow t1 ha.le
      calc _ ≤ C*B+C*B := (abs_sub _ _).trans (add_le_add (one y hy) (one z hz))
        _ = 2*C*B*1 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h₁ (by positivity)
  exact pair_closure ha sub clo (continuousOn_const.mul ((curvature_continuous hν hH).comp cΨ memM))
    fun y hy => ⟨(one y hy).trans (by linarith),fun z hz => two y hy z hz⟩

end SteklovLean.Realization.Finite.StackOuter
